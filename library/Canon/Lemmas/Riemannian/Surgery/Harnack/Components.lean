/-
Hamilton's Harnack expressions of a Ricci flow in coordinates.
-/
import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra

/-!
# The Harnack tensor in coordinates

* `Riemannian.Coord.harnack`: the components on space-time of the tensor made of `Rm`, `t P` and
  `t² M` for a Ricci flow in coordinates.
* `Riemannian.Coord.spaceTimeForm`: the metric of space and the square of the time.
* `Riemannian.Coord.FlowData.evalAt_harnackTensor`: they are the values of the abstract tensor.
-/

open scoped ContDiff Topology
open Set Function TensorCalc Finset

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The metric of space and the square of the time, as a form on space-time. -/
noncomputable def spaceTimeForm (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) :
    Option (Fin n) → Option (Fin n) → ℝ
  | some i, some j => gram g y i j
  | none, none => 1
  | _, _ => 0

/-- Hamilton's `P_jkl = ∇_l R_jk - ∇_k R_jl`. -/
noncomputable def ricciCurl (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (j k l : Fin n)
    (y : Space n) : ℝ :=
  cov g (ricComp g) ![l, j, k] y - cov g (ricComp g) ![k, j, l] y

/-- Hamilton's `t² M_ij`, with `M_ij = ∂_t R_ij + R_ia R_aj - ½ ∇_i ∇_j R + R_ij / 2t`. -/
noncomputable def harnackTimeBlock (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
    (t : ℝ) (i j : Fin n) (y : Space n) : ℝ :=
  t ^ 2 * (derivWithin (fun s => ric (G s) i j y) I t +
      ∑ a, (∑ b, ginv (G t) b a y * ric (G t) i b y) * ric (G t) a j y -
      1 / 2 * hess (G t) (scal (G t)) i j y) + 1 / 2 * t * ric (G t) i j y

/-- The components on space-time of the Harnack tensor. -/
noncomputable def harnack (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ)
    (t : ℝ) (y : Space n) :
    Option (Fin n) → Option (Fin n) → Option (Fin n) → Option (Fin n) → ℝ
  | some i, some j, some k, some l => rmComp (G t) ![i, j, k, l] y
  | none, some j, some k, some l => t * ricciCurl (G t) j k l y
  | some i, none, some k, some l => -(t * ricciCurl (G t) i k l y)
  | some i, some j, none, some l => t * ricciCurl (G t) l i j y
  | some i, some j, some k, none => -(t * ricciCurl (G t) k i j y)
  | none, some j, some k, none => harnackTimeBlock G I t j k y
  | none, some j, none, some l => -harnackTimeBlock G I t j l y
  | some i, none, none, some l => harnackTimeBlock G I t i l y
  | some i, none, some k, none => -harnackTimeBlock G I t i k y
  | none, none, _, _ => 0
  | _, _, none, none => 0

namespace FlowData

variable {α : FlowData n}

theorem evalAt_ricDeriv (p : α.dom) (a j k : Fin n) :
    evalAt p (α.leviCivita.ricDeriv a j k) = cov (α.G p.1.1) (ricComp (α.G p.1.1)) ![a, j, k] p.1.2 := by
  simp only [LeviCivita.ricDeriv, Coord.cov, map_sub, map_sum, map_add, map_mul, evalAt_Γ,
    evalAt_ric, Fin.sum_univ_two, sum_add_distrib]
  rw [evalAt_d (F := fun t z => ric (α.G t) j k z) fun q => evalAt_ric q j k]
  simp [ricComp, Fin.tail]
  rfl

theorem evalAt_harnackM (p : α.dom) (i j : Fin n) :
    evalAt p (α.leviCivita.harnackM α.timeDeriv α.time i j) =
      harnackTimeBlock α.G α.I p.1.1 i j p.1.2 := by
  have h1 : ∀ (b : Fin n) (q : α.dom), evalAt q (α.leviCivita.d b α.leviCivita.scalar) =
      pd b (scal (α.G q.1.1)) q.1.2 := fun b q =>
    evalAt_d (F := fun t => scal (α.G t)) (fun q => evalAt_scalar q) b q
  have h2 : evalAt p (α.timeDeriv (α.leviCivita.ric i j)) =
      derivWithin (fun s => ric (α.G s) i j p.1.2) α.I p.1.1 :=
    ((hasDerivWithinAt_evalAt (F := fun t z => ric (α.G t) i j z) (fun q => evalAt_ric q i j)
      p).derivWithin (α.family.uniqueDiffWithinAt p.2.1)).symm
  simp only [LeviCivita.harnackM, LeviCivita.ricUp, harnackTimeBlock, map_add, map_sub, map_mul,
    map_pow, map_sum, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, evalAt_time, h2,
    evalAt_G, evalAt_ric, evalAt_Γ]
  rw [evalAt_d (F := fun t => pd j (scal (α.G t))) (h1 j)]
  simp only [h1]
  rfl

/-- The values of the abstract Harnack tensor. -/
theorem evalAt_harnackTensor (p : α.dom) (b c k l : Option (Fin n)) :
    evalAt p (α.leviCivita.harnackTensor α.timeDeriv α.time b c k l) =
      harnack α.G α.I p.1.1 p.1.2 b c k l := by
  rcases b with _ | b <;> rcases c with _ | c <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [LeviCivita.harnackTensor, harnack, map_neg, map_zero, evalAt_harnackM,
      LeviCivita.harnackP, map_mul, map_sub, evalAt_time, evalAt_ricDeriv, ricciCurl]
  exact evalAt_rmLow p ![b, c, k, l]

/-- The values of the form of space-time. -/
theorem evalAt_spaceTimeMetric (p : α.dom) (b c : Option (Fin n)) :
    evalAt p (α.leviCivita.spaceTimeMetric b c) = spaceTimeForm (α.G p.1.1) p.1.2 b c := by
  rcases b with _ | b <;> rcases c with _ | c <;>
    simp only [LeviCivita.spaceTimeMetric, spaceTimeForm, map_zero, map_one]
  exact evalAt_g p b c

end FlowData

end Coord

end Riemannian
