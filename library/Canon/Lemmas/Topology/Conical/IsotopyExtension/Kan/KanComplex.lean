/-
The spaces of open embeddings are Kan complexes when isotopies extend.
-/
import Canon.Lemmas.Topology.Conical.SimplexParameters
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Pieces
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Spaces of open embeddings are Kan complexes

In the barycentric coordinates other than the one of the omitted face, a horn of families of open
embeddings of `X` into `Y` is a compatible set of families on coordinate hyperplanes, and so is
filled when isotopies extend in `Y`.

## Main results

* `Topology.IsotopyExtensionIn.kanComplex_embeddingSpace`.
-/

open CategoryTheory Opposite Simplicial Set

noncomputable section

namespace Topology

/-- An affine map given by an injective map of vertices keeps the coordinates. -/
theorem barycentric_simplexMap_apply {p q : ℕ} {θ : Fin (q + 1) → Fin (p + 1)}
    (hθ : Function.Injective θ) (s : Fin q → ℝ) (b : Fin (q + 1)) :
    barycentric (simplexMap θ s) (θ b) = barycentric s b := by
  simp [barycentric_simplexMap, hθ.eq_iff]

section Facet

variable {n : ℕ} (j : Fin (n + 2))

/-- The affine retraction of a simplex onto a facet. -/
def facetRetraction : (Fin (n + 1) → ℝ) → Fin n → ℝ :=
  simplexMap (Function.invFun j.succAbove)

theorem contDiff_facetRetraction : ContDiff ℝ (⊤ : ℕ∞) (facetRetraction j) :=
  contDiff_simplexMap _

theorem facetRetraction_simplexMap (t : Fin n → ℝ) :
    facetRetraction j (simplexMap j.succAbove t) = t := by
  rw [facetRetraction, ← simplexMap_comp,
    Function.LeftInverse.comp_eq_id (Function.leftInverse_invFun Fin.succAbove_right_injective),
    simplexMap_id]

theorem simplexMap_facetRetraction {s : Fin (n + 1) → ℝ} (hs : barycentric s j = 0) :
    simplexMap j.succAbove (facetRetraction j s) = s := by
  obtain ⟨t, rfl⟩ := exists_simplexMap_succAbove hs
  rw [facetRetraction_simplexMap]

end Facet

section Coordinates

variable {n : ℕ} (i : Fin (n + 2))

/-- The point with given barycentric coordinates other than the `i`-th. -/
def ofHornCoords (u : {a : Fin (n + 2) // a ≠ i} → ℝ) : Fin (n + 1) → ℝ :=
  fun a => if h : a.succ = i then 1 - ∑ b, u b else u ⟨a.succ, h⟩

/-- The barycentric coordinates other than the `i`-th. -/
def hornCoords (s : Fin (n + 1) → ℝ) : {a : Fin (n + 2) // a ≠ i} → ℝ :=
  fun a => barycentric s a

theorem barycentric_ofHornCoords (u : {a : Fin (n + 2) // a ≠ i} → ℝ) :
    barycentric (ofHornCoords i u) = fun a => if h : a = i then 1 - ∑ b, u b else u ⟨a, h⟩ := by
  set v : Fin (n + 2) → ℝ := fun a => if h : a = i then 1 - ∑ b, u b else u ⟨a, h⟩
  have hv : ∑ a, v a = 1 := by
    rw [Fintype.sum_eq_add_sum_subtype_ne v i]
    have h : ∑ b : {a // a ≠ i}, v b = ∑ b, u b :=
      Finset.sum_congr rfl fun b _ => by simp [v, b.2]
    rw [h]
    simp [v]
  exact barycentric_tail hv

theorem barycentric_ofHornCoords_apply (u : {a : Fin (n + 2) // a ≠ i} → ℝ)
    (a : {a : Fin (n + 2) // a ≠ i}) : barycentric (ofHornCoords i u) a = u a := by
  simp [barycentric_ofHornCoords, a.2]

theorem ofHornCoords_hornCoords (s : Fin (n + 1) → ℝ) :
    ofHornCoords i (hornCoords i s) = s := by
  refine barycentric_injective ?_
  rw [barycentric_ofHornCoords]
  funext a
  split_ifs with h
  · have hs := sum_barycentric s
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at hs
    subst h
    simp only [hornCoords]
    linarith
  · rfl

theorem contDiff_hornCoords : ContDiff ℝ (⊤ : ℕ∞) (hornCoords i) :=
  contDiff_pi.2 fun a => contDiff_barycentric a.1

theorem contDiff_ofHornCoords : ContDiff ℝ (⊤ : ℕ∞) (ofHornCoords i) := by
  refine contDiff_pi.2 fun a => ?_
  unfold ofHornCoords
  split_ifs
  · exact contDiff_const.sub (ContDiff.sum fun b _ => contDiff_apply ℝ ℝ b)
  · exact contDiff_apply ℝ ℝ _

end Coordinates

/-- The facets of two facets: the smaller one first or the larger one first. -/
theorem simplexMap_succAbove_comm {n : ℕ} {j k : Fin (n + 3)} (hjk : j < k)
    (t : Fin n → ℝ) :
    simplexMap j.succAbove (simplexMap (k.pred (Fin.ne_zero_of_lt hjk)).succAbove t) =
      simplexMap k.succAbove (simplexMap (j.castPred (Fin.ne_last_of_lt hjk)).succAbove t) := by
  rw [← simplexMap_comp, ← simplexMap_comp]
  congr 1
  funext a
  have h := SimplexCategory.δ_comp_δ (i := j.castPred (Fin.ne_last_of_lt hjk))
    (j := k.pred (Fin.ne_zero_of_lt hjk)) (by
      simp only [Fin.le_def, Fin.val_pred, Fin.coe_castPred]
      have hjk' : (j : ℕ) < k := hjk
      omega)
  rw [Fin.succ_pred, Fin.castSucc_castPred] at h
  exact (congrFun (congrArg (fun q : ⦋n⦌ ⟶ ⦋n + 2⦌ => ⇑q.toOrderHom) h) a).symm

variable {X Y : ConicallySmoothStratifiedSpace}

/-- A simplex as a family of open embeddings. -/
abbrev simplexFamily {n : ℕ} (φ : Δ[n] ⟶ embeddingSpace X Y) :
    (Fin n → ℝ) × X.carrier → Y.carrier :=
  (SSet.yonedaEquiv φ).1

theorem simplexFamily_δ_comp {n : ℕ} (j : Fin (n + 2)) (φ : Δ[n + 1] ⟶ embeddingSpace X Y)
    (z : (Fin n → ℝ) × X.carrier) :
    simplexFamily (SSet.stdSimplex.δ j ≫ φ) z =
      simplexFamily φ (simplexMap j.succAbove z.1, z.2) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective φ
  rw [simplexFamily, simplexFamily, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- **The space of open embeddings is a Kan complex** if isotopies extend in the target. -/
theorem IsotopyExtensionIn.kanComplex_embeddingSpace
    (hY : IsotopyExtensionIn Y univ) : SSet.KanComplex (embeddingSpace X Y) := by
  refine SSet.KanComplex.iff.2 fun n i f hf => ?_
  let D : {a : Fin (n + 2) // a ≠ i} →
      ({a : Fin (n + 2) // a ≠ i} → ℝ) × X.carrier → Y.carrier := fun a z =>
    simplexFamily (f a a.2) (facetRetraction a.1 (ofHornCoords i (hyperplaneProj a z.1)), z.2)
  have hD : ∀ a, IsOpenEmbeddingFamily ({a : Fin (n + 2) // a ≠ i} → ℝ) (D a) := fun a =>
    (SSet.yonedaEquiv (f a a.2)).2.pullback (A := fun u => facetRetraction a.1
      (ofHornCoords i (hyperplaneProj a u)))
      ((contDiff_facetRetraction _).comp
        ((contDiff_ofHornCoords i).comp (hyperplaneProj a).contDiff))
  have hlt : ∀ (j k : {a : Fin (n + 2) // a ≠ i}) (u : {a : Fin (n + 2) // a ≠ i} → ℝ)
      (x : X.carrier), j.1 < k.1 → u j = 0 → u k = 0 → D j (u, x) = D k (u, x) := by
    intro j k u x hjk huj huk
    obtain _ | n := n
    · exfalso
      have hi := j.2
      have hi' := k.2
      omega
    have hsj : barycentric (ofHornCoords i u) j.1 = 0 := by
      rw [barycentric_ofHornCoords_apply]
      exact huj
    have hsk : barycentric (ofHornCoords i u) k.1 = 0 := by
      rw [barycentric_ofHornCoords_apply]
      exact huk
    simp only [D, hyperplaneProj_eq_self huj, hyperplaneProj_eq_self huk]
    generalize ofHornCoords i u = s at hsj hsk
    have h0 := Fin.ne_zero_of_lt hjk
    set k' := k.1.pred h0
    set j' := j.1.castPred (Fin.ne_last_of_lt hjk)
    have hk' : j.1.succAbove k' = k.1 := Fin.succAbove_pred_of_lt _ _ hjk
    have hu : barycentric (facetRetraction j.1 s) k' = 0 := by
      rw [← barycentric_simplexMap_apply (θ := j.1.succAbove) Fin.succAbove_right_injective,
        simplexMap_facetRetraction _ hsj, hk', hsk]
    obtain ⟨t, ht⟩ : ∃ t, simplexMap k'.succAbove t = facetRetraction j.1 s :=
      ⟨_, simplexMap_facetRetraction _ hu⟩
    have hk : facetRetraction k.1 s = simplexMap j'.succAbove t := by
      rw [← simplexMap_facetRetraction _ hsj, ← ht, simplexMap_succAbove_comm hjk,
        facetRetraction_simplexMap]
    rw [hk, ← ht]
    have h := congrArg (fun φ => simplexFamily φ (t, x))
      ((SSet.horn.isCompatible_iff f).1 hf j.1 k.1 j.2 k.2 hjk)
    simp only [simplexFamily_δ_comp] at h
    exact h
  have : Nonempty {a : Fin (n + 2) // a ≠ i} := nonempty_subtype.2 (exists_ne i)
  obtain ⟨F, hF, hFD⟩ := hY.exists_global_family_on_hyperplanes hD (fun a u x => by
    simp only [D, hyperplaneProj_eq_self (hyperplaneProj_self a u)]) fun j k u x hj hk => by
    rcases lt_trichotomy j.1 k.1 with h | h | h
    · exact hlt j k u x h hj hk
    · rw [Subtype.ext h]
    · exact (hlt k j u x h hk hj).symm
  refine ⟨SSet.yonedaEquiv.symm
    (⟨fun z => F (hornCoords i z.1, z.2), hF.pullback (contDiff_hornCoords i)⟩ :
      (embeddingSpace X Y) _⦋n + 1⦌), fun j hj => ?_⟩
  refine SSet.yonedaEquiv.injective (Subtype.ext (funext fun z => ?_))
  show simplexFamily _ z = simplexFamily (f j hj) z
  rw [simplexFamily_δ_comp, simplexFamily]
  erw [Equiv.apply_symm_apply]
  show F (hornCoords i (simplexMap j.succAbove z.1), z.2) = _
  have h : hornCoords i (simplexMap j.succAbove z.1) ⟨j, hj⟩ = 0 := by
    simp [hornCoords, barycentric_simplexMap, Fin.succAbove_ne]
  rw [hFD ⟨j, hj⟩ _ _ h]
  simp only [D, hyperplaneProj_eq_self h, ofHornCoords_hornCoords, facetRetraction_simplexMap]

end Topology
