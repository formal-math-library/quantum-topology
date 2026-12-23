import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Skein.SLnWeb.WebTrace

/-!
# The value of a graph in a space and the trace function of a web

For chosen paths from the base point to all points of a space `X`, `Skein.SLnWeb.evalMap` gives a
number for every graph mapped to `X` and every representation of the fundamental group in `SL_n`.
The official trace function `Skein.GraphRep.webTrace` is defined for the graphs of `𝒢_n`, whose
vertices are sources and sinks of valency `n`, and only needs paths to the vertices and circles.
The two agree on `𝒢_n`, whatever the chosen paths. Outside `𝒢_n` the first one depends on the paths.

## Main results

* `SharedLemmas.WebTrace.evalMap_eq_webTrace`: on the graphs of `𝒢_n` the two agree.
* `SharedLemmas.WebTrace.exists_evalMap_interval_ne`: a graph outside `𝒢_2` whose value depends on the
  paths.
-/

universe u v

open scoped MatrixGroups

noncomputable section

namespace SharedLemmas.WebTrace

open Skein Skein.SikoraGraph Skein.SLnWeb

variable {K : Type v} [CommRing K] {n : ℕ} {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- For a graph of `𝒢_n` mapped to a space, the value for any chosen paths to all points is the
trace function for any chosen paths to the vertices and circles. -/
theorem evalMap_eq_webTrace (c : ∀ x : X, Path.Homotopic.Quotient x₀ x) (D : GraphRep X n)
    (α : D.BasePaths x₀) :
    (evalMap c D.graph D.map : (FundamentalGroup.Concat X x₀ →* SL(n, K)) → K) = D.webTrace α :=
  funext fun ρ => (webTrace_eq_evalMap c D α ρ).symm

/-- The graph with one edge and its two ends as vertices, mapped along a path. -/
def edgeMap {a b : X} (p : Path a b) : C(interval.Realization, X) :=
  liftCells (D := interval) ⟨Sum.elim (fun v ↦ bif v then b else a)
    (Sum.elim (fun x ↦ p x.2) fun x ↦ x.1.elim), continuous_of_discreteTopology.sumElim
      ((p.continuous.comp continuous_snd).sumElim
        (continuous_of_discreteTopology.comp continuous_fst))⟩ fun _ _ h ↦ by
    cases h with
    | src e => exact p.source
    | tgt e => exact p.target
    | loop l => exact l.elim

/-- The alternating tensor at an end of the graph with one edge, for `n = 2`. -/
theorem vertexTensor_interval (b : Bool) (f : interval.E × Bool → Fin 2) :
    interval.vertexTensor K 2 b f = (-1) ^ (f ((), b) : ℕ) := by
  classical
  have h : ∀ i : Fin 2, (∑ τ : Equiv.Perm (Fin 2), if i = τ 0 then ((τ.sign : ℤ) : K) else 0) =
      (-1) ^ (i : ℕ) := by
    intro i
    rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by decide,
      Finset.sum_pair (by decide)]
    fin_cases i <;> simp
  have h1 : ∀ τ : Equiv.Perm (Fin 2), (∀ e : interval.E, interval.vertexOf (e, b) = b →
      ∃ k : Fin 2, interval.incidenceIndex (e, b) = k + 1 ∧ f (e, b) = τ k) ↔ f ((), b) = τ 0 := by
    refine fun τ => ⟨fun h => ?_, fun h e _ => ⟨0, rfl, h⟩⟩
    obtain ⟨k, hk, hf⟩ := h () (by cases b <;> rfl)
    obtain rfl : k = 0 := Fin.ext (Nat.succ_injective hk).symm
    exact hf
  have h2 : ∃ e : interval.E, interval.vertexOf (e, b) = b := ⟨(), by cases b <;> rfl⟩
  have h3 : ¬∃ e : interval.E, interval.vertexOf (e, !b) = b := by
    rintro ⟨_, h⟩
    cases b <;> exact Bool.noConfusion h
  unfold SikoraGraph.vertexTensor
  have h4 : ∀ g : Bool → K, ∏ b', g b' = g b * g (!b) := by
    intro g
    cases b <;> simp [mul_comm]
  rw [h4, if_pos h2, if_neg h3, mul_one]
  simp only [h1]
  exact h _

/-- The value of the graph with one edge, for `n = 2`, in terms of the matrix of the edge. -/
theorem evalMap_edgeMap (c : ∀ x : X, Path.Homotopic.Quotient x₀ x) {a b : X} (p : Path a b)
    (ρ : FundamentalGroup.Concat X x₀ →* SL(2, K)) :
    evalMap c interval (edgeMap p) ρ =
      ∑ i : Fin 2, ∑ j : Fin 2,
        (ρ (pathClass c (Path.Homotopic.Quotient.mk p)) : Matrix (Fin 2) (Fin 2) K) i j *
          ((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ)) := by
  classical
  let : Fintype interval.E := inferInstanceAs (Fintype Unit)
  let : DecidableEq interval.E := inferInstanceAs (DecidableEq Unit)
  let : Fintype interval.V := inferInstanceAs (Fintype Bool)
  have : IsEmpty interval.L := inferInstanceAs (IsEmpty Empty)
  have h : ∀ e : interval.E, curveClass c (cell (edgeMap p) (.inl e)) =
      pathClass c (Path.Homotopic.Quotient.mk p) := fun e => curveClass_of_path c p
  rw [evalMap, evalClasses, finprod_of_isEmpty, one_mul, networkSum_eq]
  simp only [h]
  let e : Fin 2 × Fin 2 ≃ (interval.E × Bool → Fin 2) :=
    { toFun := fun x y => bif y.2 then x.2 else x.1
      invFun := fun f => (f ((), false), f ((), true))
      left_inv := fun x => rfl
      right_inv := fun f => funext fun ⟨_, b⟩ => by cases b <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) ?_ ?_
  · exact Fintype.prod_unique (ι := Unit) _
  · refine (Fintype.prod_bool _).trans ?_
    rw [vertexTensor_interval, vertexTensor_interval, mul_comm]
    rfl

/-- For a path that does not end at the base point, the chosen paths can give any element of the
fundamental group. -/
theorem exists_pathClass_eq [PathConnectedSpace X] {b : X} (hb : b ≠ x₀) (p : Path x₀ b)
    (q : Path x₀ x₀) :
    ∃ c : ∀ x : X, Path.Homotopic.Quotient x₀ x,
      pathClass c (Path.Homotopic.Quotient.mk p) = FundamentalGroup.Concat.mk q := by
  classical
  let c : ∀ x : X, Path.Homotopic.Quotient x₀ x := Function.update
    (Function.update (fun x => Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)) x₀
      (Path.Homotopic.Quotient.refl x₀)) b (Path.Homotopic.Quotient.mk (q.symm.trans p))
  have h1 : c x₀ = Path.Homotopic.Quotient.refl x₀ := by
    simp only [c, Function.update_of_ne hb.symm, Function.update_self]
  have h2 : c b = Path.Homotopic.Quotient.mk (q.symm.trans p) := Function.update_self ..
  refine ⟨c, congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r)) ?_⟩
  rw [h1, h2, Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- Outside `𝒢_n` the value depends on the chosen paths: in the circle, for `n = 2`, the graph with
one edge, mapped to a path between two different points, has different values. -/
theorem exists_evalMap_interval_ne :
    ∃ (m : C(interval.Realization, Circle)) (c c' : ∀ x : Circle, Path.Homotopic.Quotient 1 x)
      (ρ : FundamentalGroup.Concat Circle 1 →* SL(2, ℤ)),
      evalMap c interval m ρ ≠ evalMap c' interval m ρ := by
  let p := PathConnectedSpace.somePath 1 (Circle.exp Real.pi)
  let e : FundamentalGroup.Concat Circle 1 ≃* Multiplicative ℤ :=
    (MulEquiv.op (Circle.fundamentalGroupEquiv 1)).trans MulOpposite.opMulEquiv.symm
  obtain ⟨q, hq⟩ : ∃ q : Path (1 : Circle) 1,
      FundamentalGroup.Concat.mk q = e.symm (Multiplicative.ofAdd 1) := by
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (e.symm (Multiplicative.ofAdd 1)).unop)
    exact ⟨q, congrArg (fun r => MulOpposite.op (FundamentalGroup.fromPath r)) hq⟩
  obtain ⟨c, hc⟩ := exists_pathClass_eq Circle.exp_pi_ne_one p (Path.refl 1)
  obtain ⟨c', hc'⟩ := exists_pathClass_eq Circle.exp_pi_ne_one p q
  let ρ : FundamentalGroup.Concat Circle 1 →* SL(2, ℤ) :=
    (zpowersHom SL(2, ℤ) ModularGroup.T).comp e.toMonoidHom
  have h1 : ρ (FundamentalGroup.Concat.mk (Path.refl 1)) = 1 := map_one ρ
  have h2 : ρ (FundamentalGroup.Concat.mk q) = ModularGroup.T := by
    rw [hq]
    exact (congrArg (zpowersHom SL(2, ℤ) ModularGroup.T) (e.apply_symm_apply _)).trans
      (zpow_one ModularGroup.T)
  refine ⟨edgeMap p, c, c', ρ, ?_⟩
  rw [evalMap_edgeMap, evalMap_edgeMap, hc, hc', h1, h2, ModularGroup.coe_T]
  simp [Fin.sum_univ_two]

end SharedLemmas.WebTrace
