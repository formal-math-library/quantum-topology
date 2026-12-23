import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.PlaneTurn
import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RelativeVanishing
import Mathlib.Analysis.Convex.Contractible

/-!
# One-cocycles of pairs of nonzero complex numbers

On the pairs of nonzero complex numbers a closed one-cochain is a combination of the turns of the
two coordinates up to the coboundary of a function of points: on the plane of the logarithms it is
such a coboundary, and the periods add the two multipliers.

## Main results

* `Canon.exists_eq_segment_sub`: a closed one-cochain of a convex space is a coboundary;
* `Canon.exists_eq_turns_of_isClosedOn`
-/

noncomputable section

open Set
open scoped Real

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The segment from `x` to `y`, as an edge. -/
def segmentEdge (x y : E) : SingularSimplex E 1 :=
  ⟨fun t => t 0 • x + t 1 • y,
    (((continuous_apply 0).comp continuous_subtype_val).smul continuous_const).add
      (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)⟩

theorem segmentEdge_vertex (x y : E) (i : Fin 2) :
    segmentEdge x y (simplexVertex i) = ![x, y] i := by
  fin_cases i <;> simp [segmentEdge, simplexVertex]

/-- In a real normed space a closed one-cochain takes on an edge the difference of its values on
the segments from the origin to the ends. -/
theorem exists_eq_segment_sub {u : SingularSimplex E 1 → ℝ} (hu : IsClosedOn u univ)
    (e : SingularSimplex E 1) :
    u e = u (segmentEdge 0 (e (simplexVertex 1))) - u (segmentEdge 0 (e (simplexVertex 0))) := by
  set z : singularChains E 1 := SingularSimplex.toChain e -
    SingularSimplex.toChain (segmentEdge 0 (e (simplexVertex 1))) +
      SingularSimplex.toChain (segmentEdge 0 (e (simplexVertex 0)))
  have hv : ∀ σ τ : SingularSimplex E 1, ∀ i j, σ (simplexVertex i) = τ (simplexVertex j) →
      σ.vertex i = τ.vertex j := fun σ τ i j h => ContinuousMap.ext fun p => by
    show σ (stdSimplex.map (fun _ => i) p) = τ (stdSimplex.map (fun _ => j) p)
    rw [Subsingleton.elim p (simplexVertex 0)]
    simpa [simplexVertex, stdSimplex.map_vertex] using h
  have hz : singularBoundary E 0 z = 0 := by
    simp only [z, map_add, map_sub, SingularSimplex.singularBoundary_eq_vertex]
    rw [hv (segmentEdge 0 _) e 1 1 (segmentEdge_vertex _ _ 1),
      hv (segmentEdge 0 (e (simplexVertex 0))) e 1 0 (segmentEdge_vertex _ _ 1),
      hv (segmentEdge 0 (e (simplexVertex 1))) (segmentEdge 0 (e (simplexVertex 0))) 0 0
        (by rw [segmentEdge_vertex, segmentEdge_vertex]; rfl)]
    abel
  have : ContractibleSpace (univ : Set E) :=
    (convex_univ).contractibleSpace univ_nonempty
  obtain ⟨w, hw, hwz⟩ := exists_boundary_eq_of_contractible (V := univ)
    (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top z) (show z ∈ reducedCycles E 1 from hz)
  have h := hu w hw
  rw [hwz] at h
  simp only [z, map_add, map_sub, evalChain_toChain] at h
  linarith

/-- The pairs of nonzero complex numbers. -/
def nonzeroPairs : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- A closed one-cochain of the pairs of nonzero numbers is a combination of the turns of the
coordinates up to a function of the ends. -/
theorem exists_eq_turns_of_isClosedOn {u : SingularSimplex nonzeroPairs 1 → ℝ}
    (hu : IsClosedOn u univ) :
    ∃ (A B : ℝ) (k : nonzeroPairs → ℝ), ∀ e : SingularSimplex nonzeroPairs 1,
      u e = A * planeTurns ⟨fun p : nonzeroPairs => p.1.1, by fun_prop⟩ e +
        B * planeTurns ⟨fun p : nonzeroPairs => p.1.2, by fun_prop⟩ e +
          (k (e (simplexVertex 1)) - k (e (simplexVertex 0))) := by
  let P : C(ℂ × ℂ, nonzeroPairs) :=
    ⟨fun x => ⟨(Complex.exp x.1, Complex.exp x.2), Complex.exp_ne_zero _, Complex.exp_ne_zero _⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
  let v : SingularSimplex (ℂ × ℂ) 1 → ℝ := fun e => u (P.comp e)
  have hv : IsClosedOn v univ := fun c _ => by
    have h := hu (pushChain P 2 c) (by rw [chainsWithin_univ]; exact AddSubgroup.mem_top _)
    rw [← pushChain_singularBoundary] at h
    exact (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain v)
      (g := (evalChain u).comp (pushChain P 1)) fun σ => by simp [v]) _).trans h
  let k₀ : ℂ × ℂ → ℝ := fun x => v (segmentEdge 0 x)
  let T₁ : ℂ × ℂ := (2 * π * Complex.I, 0)
  let T₂ : ℂ × ℂ := (0, 2 * π * Complex.I)
  set A := k₀ T₁ - k₀ 0
  set B := k₀ T₂ - k₀ 0
  -- a translation by a period changes the function by a constant
  have hper : ∀ T : ℂ × ℂ, (∀ x, P (x + T) = P x) → ∀ x, k₀ (x + T) = k₀ x + (k₀ T - k₀ 0) := by
    intro T hT x
    have h := exists_eq_segment_sub hv (segmentEdge T (x + T))
    have h' := exists_eq_segment_sub hv (segmentEdge 0 x)
    rw [segmentEdge_vertex, segmentEdge_vertex] at h h'
    have e : v (segmentEdge T (x + T)) = v (segmentEdge 0 x) := by
      refine congrArg u (ContinuousMap.ext fun t => ?_)
      show P (t 0 • T + t 1 • (x + T)) = P (t 0 • 0 + t 1 • x)
      have hs := stdSimplex.sum_eq_one t
      rw [Fin.sum_univ_two] at hs
      rw [show t 0 • T + t 1 • (x + T) = t 0 • (0 : ℂ × ℂ) + t 1 • x + T by
        linear_combination (norm := module) hs • T, hT]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h h'
    simp only [k₀] at *
    linarith
  have hT₁ : ∀ x, P (x + T₁) = P x := fun x => Subtype.ext (Prod.ext
    (by simp [P, T₁, Complex.exp_add]) (by simp [P, T₁]))
  have hT₂ : ∀ x, P (x + T₂) = P x := fun x => Subtype.ext (Prod.ext
    (by simp [P, T₂]) (by simp [P, T₂, Complex.exp_add]))
  have hmul : ∀ (T : ℂ × ℂ), (∀ x, P (x + T) = P x) → ∀ (m : ℤ) x,
      k₀ (x + m • T) = k₀ x + m * (k₀ T - k₀ 0) := fun T hT m => by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      intro x
      rw [add_zsmul, one_zsmul, ← add_assoc, hper T hT, ih]
      push_cast
      ring
    | pred m ih =>
      intro x
      have h := hper T hT (x + (-(m : ℤ) - 1) • T)
      rw [add_assoc, ← add_one_zsmul, sub_add_cancel, ih] at h
      push_cast at h ⊢
      linarith
  -- corrected by the multipliers it is periodic
  let K : ℂ × ℂ → ℝ := fun x => k₀ x - (A * x.1.im + B * x.2.im) / (2 * π)
  let k : nonzeroPairs → ℝ := fun p => K (Complex.log p.1.1, Complex.log p.1.2)
  have hK : ∀ x, K x = k (P x) := by
    intro x
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero x.1)).symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero x.2)).symm
    set y : ℂ × ℂ := (Complex.log (Complex.exp x.1), Complex.log (Complex.exp x.2))
    have hx : x = y + m • T₁ + n • T₂ := Prod.ext
      (by simp [y, T₁, T₂, zsmul_eq_mul]; exact hm) (by simp [y, T₁, T₂, zsmul_eq_mul]; exact hn)
    show K x = K y
    rw [hx]
    simp only [K, hmul T₂ hT₂, hmul T₁ hT₁]
    simp [T₁, T₂, A, B, zsmul_eq_mul]
    field_simp
    ring
  refine ⟨A, B, k, fun e => ?_⟩
  let a : C(nonzeroPairs, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨p.1.1, p.2.1⟩, by fun_prop⟩
  let b : C(nonzeroPairs, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨p.1.2, p.2.2⟩, by fun_prop⟩
  let L : SingularSimplex (ℂ × ℂ) 1 := (simplexLog a e).prodMk (simplexLog b e)
  have hL : P.comp L = e := ContinuousMap.ext fun t => Subtype.ext
    (Prod.ext (exp_simplexLog a e t) (exp_simplexLog b e t))
  have h1 := exists_eq_segment_sub hv L
  rw [show v L = u e from congrArg u hL] at h1
  rw [planeTurns_eq (simplexLog a e) (fun t => exp_simplexLog a e t),
    planeTurns_eq (simplexLog b e) (fun t => exp_simplexLog b e t), h1]
  have hk : ∀ i, k (e (simplexVertex i)) = K (L (simplexVertex i)) := fun i => by
    rw [hK, ← DFunLike.congr_fun hL (simplexVertex i)]; rfl
  rw [hk, hk]
  simp [K, k₀, L, Complex.sub_im]
  ring

end Canon

end
