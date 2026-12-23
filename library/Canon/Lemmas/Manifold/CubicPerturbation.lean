/-
Cubic polynomials in functions on a manifold, moving in time, with finitely many real parameters.
-/
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Perturbations by cubic polynomials

A family of functions on a manifold is brought into general position by adding cubic polynomials
in finitely many maps to a vector space, which move linearly in time and are cut off at the times
`0` and `1`.  These perturbations form a space of finite dimension, and depend smoothly on real
parameters, time and point; no norm on the coefficients of the polynomials is needed.

## Main results

* `exists_span_cubic`: the cubic polynomials are the combinations of finitely many functions.
* `exists_cubicPerturbation`: the space of perturbations.
-/

noncomputable section

open Module
open scoped Manifold ContDiff

universe u

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- The cubic polynomials without constant term, given by a linear form, a quadratic form and a
quadratic form for each coordinate, are the combinations of finitely many smooth functions, which
vanish at the origin. -/
theorem exists_span_cubic :
    ∃ (κ : Type) (_ : Fintype κ) (f : κ → E → ℝ), Nonempty κ ∧ (∀ k, ContDiff ℝ ∞ (f k)) ∧
      (∀ k, f k 0 = 0) ∧
      ∀ q : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ),
        ∃ a : κ → ℝ, ∀ y, ∑ k, a k * f k y =
          q.1 y + q.2.1 y y + ∑ i, (finBasis ℝ E).coord i y * q.2.2 i y y := by
  let e := finBasis ℝ E
  have hl (l : E →L[ℝ] ℝ) (y : E) : l y = ∑ j, l (e j) * e.repr y j := by
    conv_lhs => rw [← e.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hB (B : E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
      B y y = ∑ j, ∑ k, B (e j) (e k) * (e.repr y j * e.repr y k) := by
    have h : B y = ∑ j, e.repr y j • B (e j) := by
      conv_lhs => rw [← e.sum_repr y]
      simp only [map_sum, map_smul]
    rw [h, sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_apply, hl, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨_, inferInstance, Sum.elim (fun j y => e.repr y j) (Sum.elim
    (fun j : _ × _ => fun y => e.repr y j.1 * e.repr y j.2)
    fun j : _ × _ × _ => fun y => e.repr y j.1 * (e.repr y j.2.1 * e.repr y j.2.2)),
    ⟨.inl ⟨0, finrank_pos⟩⟩, ?_, ?_, fun q => ⟨Sum.elim (fun j => q.1 (e j)) (Sum.elim
      (fun j => q.2.1 (e j.1) (e j.2)) fun j => q.2.2 j.1 (e j.2.1) (e j.2.2)), fun y => ?_⟩⟩
  · have hx : ∀ j, ContDiff ℝ ∞ fun y => e.repr y j := fun j =>
      (e.coord j).toContinuousLinearMap.contDiff
    rintro (j | j | j)
    exacts [hx j, (hx _).mul (hx _), (hx _).mul ((hx _).mul (hx _))]
  · rintro (j | j | j) <;> simp
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  rw [hl q.1 y, hB q.2.1 y, add_assoc]
  refine congrArg (_ + ·) (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_))
  rw [hB (q.2.2 i) y, Basis.coord_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {E}

/-- **Perturbations by cubic polynomials.**  For finitely many smooth maps `ψ i` of a manifold to
a vector space there is a linear family of functions of time and point, smooth in all variables,
which vanishes at the times `0` and `1` and where all `ψ i` vanish, and which contains for each
`i` the cubic polynomials in `ψ i` moving linearly in time, times `t (1 - t)`. -/
theorem exists_cubicPerturbation {ι : Type u} {V H M : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [TopologicalSpace M]
    [ChartedSpace H M] [Fintype ι] {ψ : ι → M → E} (hψ : ∀ i, ContMDiff I 𝓘(ℝ, E) ∞ (ψ i)) :
    ∃ (κ : Type u) (_ : Fintype κ) (L : (κ → ℝ) →ₗ[ℝ] ℝ → M → ℝ), (Nonempty ι → Nonempty κ) ∧
      ContMDiff (𝓘(ℝ, (κ → ℝ) × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ((κ → ℝ) × ℝ) × M => L q.1.1 q.1.2 q.2) ∧
      (∀ p, L p 0 = 0) ∧ (∀ p, L p 1 = 0) ∧ (∀ p t x, (∀ i, ψ i x = 0) → L p t x = 0) ∧
      ∀ i, ∀ q q' : (E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] ℝ) × (Fin (finrank ℝ E) → E →L[ℝ] E →L[ℝ] ℝ),
        ∃ p, ∀ t x, L p t x = t * (1 - t) *
          (q.1 (ψ i x) + q.2.1 (ψ i x) (ψ i x) +
              ∑ j, (finBasis ℝ E).coord j (ψ i x) * q.2.2 j (ψ i x) (ψ i x) +
            t * (q'.1 (ψ i x) + q'.2.1 (ψ i x) (ψ i x) +
              ∑ j, (finBasis ℝ E).coord j (ψ i x) * q'.2.2 j (ψ i x) (ψ i x))) := by
  classical
  obtain ⟨κ, _, f, ⟨k₀⟩, hf, hf0, hspan⟩ := exists_span_cubic E
  have h0 (x : M) (hx : ∀ i, ψ i x = 0) (i : ι) (k : κ) : f k (ψ i x) = 0 := by rw [hx, hf0]
  refine ⟨ι × κ ⊕ ι × κ, inferInstance,
    { toFun := fun p t x => t * (1 - t) * (∑ k, p (.inl k) * f k.2 (ψ k.1 x) +
        t * ∑ k, p (.inr k) * f k.2 (ψ k.1 x))
      map_add' := fun p p' => funext fun t => funext fun x => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c p => funext fun t => funext fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }, fun ⟨i⟩ => ⟨.inl (i, k₀)⟩, ?_, fun p => funext fun x => ?_, fun p => funext fun x => ?_,
    fun p t x hx => ?_, fun i q q' => ?_⟩
  · have ht : ContMDiff (𝓘(ℝ, (ι × κ ⊕ ι × κ → ℝ) × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        fun q : ((ι × κ ⊕ ι × κ → ℝ) × ℝ) × M => q.1.2 := contDiff_snd.contMDiff.comp contMDiff_fst
    have hs (s : ι × κ → ι × κ ⊕ ι × κ) :
        ContMDiff (𝓘(ℝ, (ι × κ ⊕ ι × κ → ℝ) × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          fun q : ((ι × κ ⊕ ι × κ → ℝ) × ℝ) × M => ∑ k, q.1.1 (s k) * f k.2 (ψ k.1 q.2) :=
      ContMDiff.sum fun k _ =>
        (((contDiff_apply ℝ ℝ (s k)).comp contDiff_fst).contMDiff.comp contMDiff_fst).mul
          ((hf k.2).contMDiff.comp ((hψ k.1).comp contMDiff_snd))
    exact (ht.mul (contMDiff_const.sub ht)).mul ((hs _).add (ht.mul (hs _)))
  · simp
  · simp
  · simp [h0 x hx]
  · obtain ⟨a, ha⟩ := hspan q
    obtain ⟨a', ha'⟩ := hspan q'
    refine ⟨Sum.elim (fun k => if k.1 = i then a k.2 else 0) fun k => if k.1 = i then a' k.2 else 0,
      fun t x => ?_⟩
    have hs (a : κ → ℝ) : ∑ k : ι × κ, (if k.1 = i then a k.2 else 0) * f k.2 (ψ k.1 x) =
        ∑ k, a k * f k (ψ i x) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [← ha, ← ha', ← hs, ← hs]
    rfl

end
