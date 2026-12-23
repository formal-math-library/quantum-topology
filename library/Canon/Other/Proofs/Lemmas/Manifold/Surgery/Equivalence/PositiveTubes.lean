import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Exchange
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSwap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# Positive tubes in a surgery exchange

The tubes of a surgery exchange may be reflected so that the old ones are positive. The exchange
of circle factors reverses orientation, so the new ones are then negative.

## Main results

* `Canon.IsSurgeryExchange.exists_positive`
* `Canon.IsTubeSystem.isOrientationPreserving_onSolidTorus`: a positive tube read on the solid
  torus is positive.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open SolidTorus (coverManifoldOrientation coverBasis coverOrientation)

/-- A linear map of negative determinant reverses the orientation of `ℝ × ℂ`. -/
theorem preservesOrientationAt_neg_cover {A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ}
    (hA : LinearMap.det (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap < 0) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (-coverManifoldOrientation) A p := by
  have hd : differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A p = (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) :=
    mfderiv_eq_fderiv.trans A.fderiv
  refine (preservesOrientationAt_or_neg ?_).resolve_left fun hpos => ?_
  · rw [hd]
    exact A.bijective
  unfold PreservesOrientationAt at hpos
  rw [hd] at hpos
  exact hA.not_gt ((preservesOrientation_self_iff_det_pos _ _).1
    (show PreservesOrientation _ coverOrientation coverOrientation from hpos))

/-- The core reversed, the disc kept. -/
def coreReflection : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

/-- The core kept, the disc conjugated. -/
def discReflection : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.conjCLE

@[simp] theorem coreReflection_apply (p : ℝ × ℂ) : coreReflection p = (-p.1, p.2) := rfl

@[simp] theorem discReflection_apply (p : ℝ × ℂ) : discReflection p = (p.1, conj p.2) := rfl

theorem det_coreReflection_neg :
    LinearMap.det (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coverBasis]

theorem det_discReflection_neg :
    LinearMap.det (discReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, coverBasis]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

namespace IsTubeSystem

/-- A tube is positive everywhere or negative everywhere. -/
theorem positive_or_negative (h : IsTubeSystem τ) (o : ManifoldOrientation (𝓡 3) M) (i : Fin n) :
    (∀ p, PreservesOrientationAt coverManifoldOrientation o (τ i) p) ∨
      ∀ p, PreservesOrientationAt coverManifoldOrientation (-o) (τ i) p := by
  have hall : ∀ o₁ : ManifoldOrientation (𝓡 3) M,
      PreservesOrientationAt coverManifoldOrientation o₁ (τ i) 0 →
      ∀ p, PreservesOrientationAt coverManifoldOrientation o₁ (τ i) p := fun o₁ h0 p =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => ((h.isLocalDiffeomorph i).contMDiff.of_le (by simp)) y)
      (fun y _ => bijective_differential (h.isLocalDiffeomorph i y) (by simp)) (mem_univ _) h0
      (mem_univ p)
  rcases preservesOrientationAt_or_neg (o := coverManifoldOrientation) (o' := o)
    (bijective_differential (h.isLocalDiffeomorph i 0) (by simp)) with h' | h'
  · exact .inl (hall o h')
  · exact .inr (hall _ h')

omit [IsManifold (𝓡 3) ∞ M] in
/-- Tubes precomposed with reflections are tubes. -/
theorem comp_reflection (h : IsTubeSystem τ) (A : Fin n → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ)
    (hA : ∀ i, A i = ContinuousLinearEquiv.refl ℝ _ ∨ A i = coreReflection ∨ A i = discReflection) :
    IsTubeSystem fun i => τ i ∘ A i where
  isLocalDiffeomorph i p :=
    ((A i).toDiffeomorph.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)
  periodic i t z := by
    rcases hA i with e | e | e <;> simp only [comp_apply, e]
    · exact h.periodic i t z
    · change τ i (-(t + 1), z) = τ i (-t, z)
      rw [← h.periodic i (-(t + 1)) z]
      ring_nf
    · exact h.periodic i t _
  eq_imp i j p q e := by
    obtain ⟨rfl, hz, k, hk⟩ := h.eq_imp i j _ _ e
    rcases hA i with e' | e' | e' <;> rw [e'] at hz hk
    · exact ⟨rfl, hz, k, hk⟩
    · refine ⟨rfl, hz, -k, ?_⟩
      simp at hk
      push_cast
      linarith
    · exact ⟨rfl, (starRingEnd ℂ).injective hz, k, hk⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A periodic tube read on the solid torus is a local diffeomorphism. -/
theorem isLocalDiffeomorph_onSolidTorus (h : IsTubeSystem τ) (i : Fin n) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Link.onSolidTorus (τ i)) := fun y => by
  obtain ⟨p, rfl⟩ := Link.surjective_tubeCover y
  refine (CircleSurgery.isLocalDiffeomorph_tubeCover p).of_comp_right ?_
  rw [show Link.onSolidTorus (τ i) ∘ Link.tubeCover = τ i from
    funext (Link.onSolidTorus_tubeCover (h.periodic i))]
  exact h.isLocalDiffeomorph i p

omit [IsManifold (𝓡 3) ∞ M] in
/-- A periodic tube read on the solid torus is injective. -/
theorem injective_onSolidTorus (h : IsTubeSystem τ) (i : Fin n) :
    Injective (Link.onSolidTorus (τ i)) := fun a b e => by
  obtain ⟨-, hz, k, hk⟩ := h.eq_imp i i _ _ e
  exact Prod.ext (Link.circle_eq_of_arg hk) hz

/-- A positive tube read on the solid torus is positive. -/
theorem isOrientationPreserving_onSolidTorus (h : IsTubeSystem τ) {i : Fin n}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation o (τ i) p) :
    IsOrientationPreserving SolidTorus.orientation o (Link.onSolidTorus (τ i)) := fun y => by
  obtain ⟨x, rfl⟩ := SolidTorus.surjective_cover y
  let A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (by positivity))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℂ)
  have hA : 0 < LinearMap.det (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap := by
    rw [← LinearMap.det_toMatrix coverBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, coverBasis, A]
    positivity
  have hAp : PreservesOrientationAt coverManifoldOrientation coverManifoldOrientation A x := by
    unfold PreservesOrientationAt
    rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A x = (A : ℝ × ℂ →L[ℝ] ℝ × ℂ) from
      mfderiv_eq_fderiv.trans A.fderiv]
    exact (preservesOrientation_self_iff_det_pos
      (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap coverOrientation).2 hA
  have hcomp : Link.onSolidTorus (τ i) ∘ SolidTorus.cover = τ i ∘ A := funext fun z => by
    rw [comp_apply, comp_apply,
      show SolidTorus.cover z = Link.tubeCover (A z) from
        Prod.ext (by
          change Circle.exp z.1 = Circle.exp (2 * Real.pi * ((2 * Real.pi)⁻¹ • z.1))
          rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]) rfl,
      Link.onSolidTorus_tubeCover (h.periodic i)]
  refine PreservesOrientationAt.of_comp_right (f := SolidTorus.cover)
    (o := coverManifoldOrientation) (SolidTorus.preserves_orientation_cover x) ?_
    ((h.isLocalDiffeomorph_onSolidTorus i _).mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp))
  rw [hcomp]
  exact (hp _).comp hAp ((h.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
    (A : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt

end IsTubeSystem

namespace IsSurgeryExchange

/-- If an old tube is positive, the new one is negative. -/
theorem negative_of_positive [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ) {i : Fin n}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation o (τ i) p) (p : ℝ × ℂ) :
    PreservesOrientationAt coverManifoldOrientation (-o') (σ i) p := by
  refine (h.target_tubes.positive_or_negative o' i).resolve_left (fun hpos => ?_) p
  set q : ℝ × ℂ := (0, 1)
  have hq : τ i q ∈ puncturedPart τ := mem_iUnion.2 ⟨i, q, by simp [q], rfl⟩
  have hoff := h.source_tubes.puncturedPart_subset (h.source_tubes.swapTubes_mem hq)
  have heq : σ i =ᶠ[𝓝 q] ψ ∘ swapTubes τ ∘ τ i := by
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (show q.2 ≠ (0 : ℂ) by simp [q])] with z (hz : z.2 ≠ 0)
    obtain ⟨r, u, hr, e⟩ := exists_eq_mul_unitPoint hz
    rw [show z = (z.1, (r : ℂ) * unitPoint u) from Prod.ext rfl e]
    simp only [comp_apply, h.source_tubes.swapTubes_polar i _ _ hr]
    exact h.exchange i z.1 u r hr
  have hsw := h.source_tubes.preservesOrientationAt_swapTubes o hq
  have hswd : MDifferentiableAt (𝓡 3) (𝓡 3) (swapTubes τ) (τ i q) :=
    (h.source_tubes.contMDiffAt_swapTubes hq).mdifferentiableAt (by simp)
  have hτd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) q :=
    (h.source_tubes.isLocalDiffeomorph i q).mdifferentiableAt (by simp)
  have h1 : PreservesOrientationAt (-coverManifoldOrientation) o (swapTubes τ ∘ τ i) q :=
    hsw.comp (preservesOrientationAt_neg_neg_iff.2 (hp q)) hswd hτd
  have h2 : PreservesOrientationAt (-coverManifoldOrientation) o' (σ i) q :=
    (PreservesOrientationAt.comp (g := ψ) (f := swapTubes τ ∘ τ i)
      (h.preservesOrientationAt hoff) h1
      ((h.isLocalDiffeomorphAt _ hoff).mdifferentiableAt (by simp))
      (hswd.comp q hτd)).congr heq
  exact (hpos q).not_neg (preservesOrientationAt_neg_left_iff.1 h2)

/-- The tubes may be reflected so that the old ones are positive and the new ones negative. -/
theorem exists_positive [T2Space M] (h : IsSurgeryExchange o o' τ σ ψ) :
    ∃ (τ' : Fin n → ℝ × ℂ → M) (σ' : Fin n → ℝ × ℂ → N),
      IsSurgeryExchange o o' τ' σ' ψ ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation o (τ' i) p) ∧
      (∀ i p, PreservesOrientationAt coverManifoldOrientation (-o') (σ' i) p) ∧
      (∀ i p, ∃ q, τ' i p = τ i q) ∧
      ∀ i z, ∃ w, ∀ t, σ' i (t, z) = σ i (t, w) := by
  classical
  set s : Fin n → Prop := fun i => ∀ p, PreservesOrientationAt coverManifoldOrientation o (τ i) p
  set A : Fin n → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    fun i => if s i then ContinuousLinearEquiv.refl ℝ _ else coreReflection with hA
  set B : Fin n → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    fun i => if s i then ContinuousLinearEquiv.refl ℝ _ else discReflection with hB
  have hτ' : IsTubeSystem fun i => τ i ∘ A i :=
    h.source_tubes.comp_reflection A fun i => by simp only [hA]; split_ifs <;> simp
  have hσ' : IsTubeSystem fun i => σ i ∘ B i :=
    h.target_tubes.comp_reflection B fun i => by simp only [hB]; split_ifs <;> simp
  have hcτ : tubeCores (fun i => τ i ∘ A i) = tubeCores τ := by
    refine iUnion_congr fun i => ?_
    by_cases hs : s i
    · simp [hA, hs]
    · simp only [hA, hs, if_false, comp_apply, coreReflection_apply]
      exact (neg_surjective.range_comp fun t => τ i (t, 0))
  have hcσ : tubeCores (fun i => σ i ∘ B i) = tubeCores σ := by
    refine iUnion_congr fun i => ?_
    by_cases hs : s i <;> simp [hB, hs]
  have hG : IsSurgeryExchange o o' (fun i => τ i ∘ A i) (fun i => σ i ∘ B i) ψ :=
    { source_tubes := hτ'
      target_tubes := hσ'
      isLocalDiffeomorphAt := hcτ ▸ h.isLocalDiffeomorphAt
      injOn := hcτ ▸ h.injOn
      image_compl := by rw [hcτ, hcσ]; exact h.image_compl
      preservesOrientation := hcτ ▸ h.preservesOrientation
      exchange := fun i t u r hr => by
        by_cases hs : s i
        · simpa [hA, hB, hs] using h.exchange i t u r hr
        · simp only [hA, hB, hs, if_false, comp_apply, coreReflection_apply, discReflection_apply,
            map_mul, Complex.conj_ofReal]
          rw [← h.exchange i t (-u) r hr]
          congr 2
          rw [unitPoint, unitPoint, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, mul_neg] }
  have hpos : ∀ i p, PreservesOrientationAt coverManifoldOrientation o (τ i ∘ A i) p := by
    intro i p
    by_cases hs : s i
    · simpa [hA, hs] using hs p
    · have hneg := (h.source_tubes.positive_or_negative o i).resolve_left hs
      simp only [hA, hs, if_false]
      have h' := preservesOrientationAt_neg_neg_iff.2 (hneg (coreReflection p))
      rw [neg_neg] at h'
      exact h'.comp (preservesOrientationAt_neg_cover det_coreReflection_neg p)
        ((h.source_tubes.isLocalDiffeomorph i _).mdifferentiableAt (by simp))
        (coreReflection : ℝ × ℂ →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  refine ⟨_, _, hG, hpos, fun i => hG.negative_of_positive (hpos i), fun i p => ⟨A i p, rfl⟩,
    fun i z => ?_⟩
  by_cases hs : s i
  · exact ⟨z, fun t => by simp [hB, hs]⟩
  · exact ⟨conj z, fun t => by simp [hB, hs]⟩

end IsSurgeryExchange

end Canon
