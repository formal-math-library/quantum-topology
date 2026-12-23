/-
Heegaard splittings whose space is a line, and sesquilinear forms on such lines.
-/
import Canon.Lemmas.WRT.EmptyVector
import Canon.Lemmas.WRT.HopfForm
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.Bracket.Free
import Canon.Lemmas.QuantumRep.SixthRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Lines among the spaces of Heegaard splittings

At a complex parameter with `A² = A - 1`, a primitive sixth root of unity, every framed link of
the 3-sphere has the class of the empty link, so the space of every Heegaard splitting is spanned
by the vector of the empty link and every framed link acts by the identity.  On a line a
Hermitian form for which the operators have prescribed scalar adjoints is written down.

* `WRT.HeegaardSplitting.skeinOperator_eq_one_of_sixth`, `WRT.HeegaardSplitting.eq_smul_of_sixth`.
* `WRT.HeegaardSplitting.exists_form_of_line`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace WRT

namespace HeegaardSplitting

open Skein
open BHMVSpace (collarAction)

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g) {A : ℂˣ}

omit [FiniteDimensional ℝ E₀] in
/-- At `A² = A - 1` every framed link of the 3-sphere has the class of the empty link. -/
theorem mk_sphere_eq_of_sixth
    {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA : (A : ℂ) ^ 2 = A - 1)
    (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    SkeinModule.mk oN ℂ A L = SkeinModule.mk oN ℂ A ∅ := by
  obtain ⟨e, -, -, he, -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) oN A
  have hr : SkeinModule.mk oN ℂ A L =
      e (SkeinModule.mk oN ℂ A L) • SkeinModule.mk oN ℂ A ∅ :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  have h3 := SkeinModule.pow_three_eq_neg_one_of_sq_eq_sub_one hA
  have h := congrArg (SkeinModule.augmentation oN ℂ A h3) hr
  rw [SkeinModule.augmentation_mk, map_smul, SkeinModule.augmentation_mk_empty,
    SkeinModule.add_inv_eq_one_of_sq_eq_sub_one A hA, one_pow, smul_eq_mul, mul_one] at h
  rw [hr, ← h, one_smul]

/-- At `A² = A - 1` every framed link of the first handlebody represents the vector of the empty
link. -/
theorem mk_mk_eq_of_sixth (hA : (A : ℂ) ^ 2 = A - 1) (K : FramedLink (𝓡 3) s.lower) :
    BHMVSpace.mk s ℂ A (SkeinModule.mk s.lowerOrientation ℂ A K) =
      BHMVSpace.ofLink s ℂ A ∅ := by
  refine (Submodule.Quotient.eq _).2 (LinearMap.mem_ker.2 ?_)
  refine SkeinModule.hom_ext s.upperOrientation ℂ A fun L₂ => ?_
  obtain ⟨L, hL⟩ := s.exists_framedLink_union K L₂
  obtain ⟨L', hL'⟩ := s.exists_framedLink_union ∅ L₂
  rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply,
    s.isUnionPairing_hopfPairing ℂ A K L₂ L hL, s.isUnionPairing_hopfPairing ℂ A ∅ L₂ L' hL',
    mk_sphere_eq_of_sixth hA L, mk_sphere_eq_of_sixth hA L', sub_self]

/-- At `A² = A - 1` the vectors are the multiples of the vector of the empty link. -/
theorem eq_smul_of_sixth (hA : (A : ℂ) ^ 2 = A - 1) (v : BHMVSpace s ℂ A) :
    ∃ a : ℂ, v = a • BHMVSpace.ofLink s ℂ A ∅ := by
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) v
  refine SkeinModule.induction_on
    (p := fun u => ∃ a : ℂ, BHMVSpace.mk s ℂ A u = a • BHMVSpace.ofLink s ℂ A ∅)
    s.lowerOrientation ℂ A u ?_ ?_ ?_
  · exact fun K => ⟨1, by rw [one_smul, mk_mk_eq_of_sixth s hA K]⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
  · rintro r x ⟨a, ha⟩
    exact ⟨r * a, by rw [map_smul, ha, smul_smul]⟩

/-- At `A² = A - 1` every framed link of the thickened surface acts by the identity. -/
theorem skeinOperator_eq_one_of_sixth (hA : (A : ℂ) ^ 2 = A - 1)
    (L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) = 1 := by
  have := s.compactSpace
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    L (L' := ∅) (by rw [FramedLink.coe_empty]; exact disjoint_empty _)
  have h0 : skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)
      (BHMVSpace.ofLink s ℂ A ∅) = BHMVSpace.ofLink s ℂ A ∅ := by
    rw [BHMVSpace.ofLink, s.skeinOperator_mk ℂ A,
      s.isCollarAction_collarAction ℂ A L ∅ K
        (by rw [FramedLink.coe_empty]; exact disjoint_empty _) hK, mk_mk_eq_of_sixth s hA K]
    rfl
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, rfl⟩ := s.eq_smul_of_sixth hA v
  rw [map_smul, h0, Module.End.one_apply]

/-- **A form on a line.**  If the vector of the empty link spans the space and every framed link
`L` acts by a scalar `μ L` whose conjugate is the scalar of the mirror image, then for every real
`c` there is a Hermitian form in which the mirror image gives the adjoint, with the value `c` on
the vector of the empty link; it is positive definite when `c` is positive. -/
theorem exists_form_of_line (hspan : ∀ v, ∃ a : ℂ, v = a • BHMVSpace.ofLink s ℂ A ∅)
    (μ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℂ)
    (hμ : ∀ L, skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) = μ L • 1)
    (hconj : ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) →
        starRingEnd ℂ (μ L') = μ L) (c : ℝ) :
    ∃ B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ,
      (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      (∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) →
          ∀ v w, B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
            B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w)) ∧
      B (BHMVSpace.ofLink s ℂ A ∅) (BHMVSpace.ofLink s ℂ A ∅) = c ∧
      (0 < c → ∀ v, v ≠ 0 → 0 < (B v v).re) := by
  have hne : BHMVSpace.ofLink s ℂ A ∅ ≠ 0 := s.mk_mk_empty_ne_zero ℂ A
  let e : BHMVSpace s ℂ A ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ _ (BHMVSpace.ofLink s ℂ A ∅))
      ⟨smul_left_injective ℂ hne, fun v => (hspan v).imp fun a ha => ha.symm⟩).symm
  have he : e (BHMVSpace.ofLink s ℂ A ∅) = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (one_smul ℂ _).symm
  refine ⟨LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun v w => (c : ℂ) * e v * starRingEnd ℂ (e w)) ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro v v' w
    rw [map_add]
    ring
  · intro a v w
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    ring
  · intro v w w'
    rw [map_add, map_add]
    ring
  · intro a v w
    simp only [map_smul, smul_eq_mul, map_mul]
    ring
  · intro v w
    simp only [LinearMap.mk₂'ₛₗ_apply, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring
  · intro L L' hL v w
    simp only [LinearMap.mk₂'ₛₗ_apply, hμ, LinearMap.smul_apply, Module.End.one_apply, map_smul,
      smul_eq_mul, map_mul, hconj L L' hL]
    ring
  · simp only [LinearMap.mk₂'ₛₗ_apply, he, map_one, mul_one]
  · intro hc v hv
    simp only [LinearMap.mk₂'ₛₗ_apply, mul_assoc, Complex.mul_conj]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hc (Complex.normSq_pos.2 fun h => hv (e.map_eq_zero_iff.1 h))

end HeegaardSplitting

end WRT
