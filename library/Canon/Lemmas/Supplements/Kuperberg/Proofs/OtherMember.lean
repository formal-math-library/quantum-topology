/-
The scalars of Kuperberg's invariant for the two members of a presented mean of framings.
-/
import Canon.Lemmas.Supplements.Kuperberg.PartnerTurn
import Canon.Lemmas.Supplements.Kuperberg.Proofs.FramingPower
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.RotorNumber

/-!
# The two names of a presented mean

A framed Heegaard diagram presents the mean `(F + G) / 2` of two framings. The framing number of `G`
is that of `F` minus four, so the degrees differ by one. If the mean is named by `G` and not by `F`,
then the scalar of every framing is multiplied by the same number `q`.

## Main results

* `Supplements.hasFramingNumber_of_isPartner`: the framing number of the second member.
* `Supplements.smul_id_eq_of_isPresentedFraming`: the scalars for the other choice of names.
-/

open CategoryTheory MonoidalCategory Manifold Manifold3.KKT Metric Set Kuperberg
open FurtherProofs.KuperbergFramed
open Kuperberg.IsPresentedFraming (modelCombing)
open AdditionalLemmas.Hennings (qUnit)
open scoped Manifold ContDiff Quaternion

universe v u

noncomputable section

namespace Supplements

/-- The unit quaternion is not zero. -/
theorem partnerUnit_ne_zero (v : VecThree) : partnerUnit v ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_partnerUnit v).trans_ne one_ne_zero)

/-- The number of the turn which leads from a framing to its partner. -/
theorem hasLocalNumber_partnerUnit : HasLocalNumber (fun v => rotor (partnerUnit v)) (-4) := by
  have h1 : negativeSet partnerUnit = {0} := by
    ext v
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ partnerUnit_eq_neg_one_iff
    · have h1 : partnerUnit v = ((partnerUnit v).re : ℍ[ℝ]) := by
        have h1 := coe_re_add_imag_vec (partnerUnit v)
        rw [h.1, show imag 0 = 0 by ext <;> simp, add_zero] at h1
        exact h1.symm
      have h2 := norm_partnerUnit v
      rw [h1, Quaternion.norm_coe, Real.norm_of_nonpos h.2.le] at h2
      rw [h1, ← neg_neg (partnerUnit v).re, h2, Quaternion.coe_neg, Quaternion.coe_one]
    · rw [negativeSet, mem_ofPred_eq, h]
      exact ⟨by ext i; fin_cases i <;> simp [vec_apply], by simp⟩
  have h2 : 0 < (fderiv ℝ (fun v => vec (partnerUnit v)) 0).det := by
    have h3 := det_rotor (imag (EuclideanSpace.single 1 1))
    rw [ContinuousLinearMap.det] at h3
    rw [hasFDerivAt_vec_partnerUnit.fderiv]
    change 0 < LinearMap.det ((4 : ℝ) •
      (rotor (imag (EuclideanSpace.single 1 1)) : VecThree →ₗ[ℝ] VecThree))
    rw [LinearMap.det_smul, h3]
    simp [Quaternion.normSq_def']
  have h3 : negativeCount partnerUnit = 1 := by
    rw [negativeCount, h1, finsum_mem_singleton, sign_pos h2]
    rfl
  have h4 := hasLocalNumber_rotor_of_continuous continuous_partnerUnit partnerUnit_ne_zero
    (isCompact_closedBall 0 (3 / 4)) (fun v => partnerUnit_eq_one) isOpen_ball
    contDiffOn_partnerUnit (by rw [h1]; simp) (by
      rw [h1]
      rintro _ rfl
      exact h2.ne')
  rw [h3] at h4
  simpa using h4

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {F G : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {χ : VecThree → M}

/-- **The framing number of the second member of a presented mean** is that of the first member
minus four: the degrees of the two framings differ by one. -/
theorem hasFramingNumber_of_isPartner {p : ℝ} (hp : HasFramingNumber o F p)
    (hχ : ContMDiff (𝓡 3) (𝓡 3) ∞ χ) (hi : Function.Injective χ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o χ)
    (hm : ∀ v, ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧ F (χ v) (EuclideanSpace.single 0 1) =
      c • mfderiv (𝓡 3) (𝓡 3) χ v (modelCombing v))
    (hG : IsPresentedFraming.IsPartner o F G χ) : HasFramingNumber o G (p - 4) := by
  have h1 := hp.pushChange (B := fun v => rotor (partnerUnit v)) isOpen_univ
    (fun v => ho.isLocalDiffeomorph hχ v) hi.injOn (fun v _ => ho v)
    (isCompact_closedBall (0 : VecThree) (3 / 4)) (subset_univ _)
    (continuous_rotor.comp continuous_partnerUnit) (fun v => det_rotor_pos (partnerUnit_ne_zero v))
    (fun v hv => by rw [partnerUnit_eq_one hv, rotor_one]) hasLocalNumber_partnerUnit
  have h2 : pushChange χ univ (fun v => rotor (partnerUnit v)) =
      fun p => rotor (Function.extend χ partnerUnit (fun _ => 1) p) := by
    funext p
    by_cases h : ∃ v, χ v = p
    · obtain ⟨v, rfl⟩ := h
      rw [pushChange_apply hi.injOn (mem_univ v), hi.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, rotor_one]
      exact Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => h ⟨v, hv⟩
  rw [h2, ← sub_eq_add_neg] at h1
  exact h1.congr (framingHomotopic_rotor_partnerUnit hp.isFraming hχ hi ho hm hG).symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F' G' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- **The other name of a presented mean.** Let a framed Heegaard diagram with the scalar `w`
present the mean of `F'` and `G'`. The invariant takes `w` for the scalar of `F'`. If one takes it
for the scalar of `G'`, then the scalar of every framing is multiplied by `q`. -/
theorem smul_id_eq_of_isPresentedFraming [ConnectedSpace M]
    (hk : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C))
    (h : IsPresentedFraming o F' G' H₁ H₂ α β) {w z : k}
    (hw : Integrals.IsDiagramValue P k o F' H₁ H₂ α β w) (hF : FramingHomotopic o F G')
    (hz : P.IsFramedValue k o F z) :
    w • 𝟙 (𝟙_ C) = (qUnit P : End (𝟙_ C)) ≫ (z • 𝟙 (𝟙_ C)) := by
  obtain ⟨hF', -, -, χ, -, ⟨hχ, hi, ho, -, -, hm, -⟩, hG⟩ := id h
  obtain ⟨p, hp⟩ := exists_hasFramingNumber hF'
  have h1 := hasFramingNumber_of_isPartner hp hχ hi ho hm hG
  have h2 := framingHomotopic_rotor_partnerUnit hF' hχ hi ho hm hG
  have hw' : P.IsFramedValue k o F' w := ⟨F', G', g, H₁, H₂, α, β, .refl hF', h, hw⟩
  obtain ⟨E, E', g', K₁, K₂, γ, δ, hE, hz⟩ := hz
  have hz' : P.IsFramedValue k o
      (frameMul F' fun p => rotor (Function.extend χ partnerUnit (fun _ => 1) p)) z :=
    ⟨E, E', g', K₁, K₂, γ, δ, (h2.symm.trans hF.symm).trans hE, hz⟩
  have h3 := FramingPower.smul_id_eq_of_isFramedValue (n := -1) hk
    (continuous_extend_const (Kuperberg.isOpenEmbedding_of_preserves hχ hi ho)
      continuous_partnerUnit (isCompact_closedBall _ _) fun v => partnerUnit_eq_one)
    (fun x => ?_) hp (by simpa [sub_eq_add_neg] using h1.congr h2) hw' hz'
  · have h4 : (qUnit P : End (𝟙_ C)) ≫ ((qUnit P ^ (-1 : ℤ) : (End (𝟙_ C))ˣ) : End (𝟙_ C)) =
        𝟙 (𝟙_ C) := by
      rw [zpow_neg_one]
      exact (qUnit P).inv_mul
    rw [h3, ← Category.assoc, h4, Category.id_comp]
  · by_cases h : ∃ v, χ v = x
    · obtain ⟨v, rfl⟩ := h
      rw [hi.extend_apply, Quaternion.normSq_eq_norm_mul_self, norm_partnerUnit, one_mul]
    · rw [Function.extend_apply' _ _ _ h, map_one]

end Supplements
