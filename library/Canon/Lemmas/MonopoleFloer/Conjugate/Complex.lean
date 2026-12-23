/-
The complexes of conjugate data.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Degree
import Canon.Lemmas.MonopoleFloer.Conjugate.Morse
import Canon.Lemmas.MonopoleFloer.Conjugate.Orientation
import Canon.Lemmas.MonopoleFloer.Conjugate.Tame
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.Rate

/-!
# Complexes of conjugate data

Right multiplication of the spinors by a map to the unit quaternions turns the field of a spin-c
structure.  If the map is homotopic to one, the complexes of the data before and after have the same
generators, trajectories and degrees, and the levels differ by a constant.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.turned`: the datum with another field.
* `FurtherProofs.MonopoleKnot.SliceDatum.conjugateClass`: the generators of conjugate data.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.conjugate`: regular data.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsComplex.conjugate`: the complex.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_withLevel_mem_complexes`: the complexes for small
  changes of the perturbation.
-/

open Manifold MeasureTheory MonopoleFloer Quaternion SeibergWitten
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {g : D.Slice → ℍ[ℝ]} {X : (y : D.Slice) → TangentSpace (𝓡 3) y}
  {q q' : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {A : Set (MonopoleFloer.Field D.Slice)}
  (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, X y⟩ : TangentBundle (𝓡 3) D.Slice))
  (hX0 : ∀ y, X y ≠ 0) (hq' : IsTame D.isLocalFrameOn X q')
  (hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn X g x ∈ A)

variable (D) in
/-- The datum with another field and perturbation and other allowed pairs. -/
abbrev turned : SliceDatum := { D with
  field := X, contMDiff_field := hX, field_ne_zero := hX0, perturbation := q', isTame := hq',
  allowed := A, gaugeField_mem := hA }

section Conjugate

variable (h : AreConjugate D.isLocalFrameOn g D.field X D.perturbation q')

section Degrees

include h

/-- **Degrees of conjugate pairs.** -/
theorem hasDegree_conjugateField_iff (hg : VortexSurface.IsUnitHomotopic g)
    (hg' : VortexSurface.IsUnitHomotopic fun y => star (g y)) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {k : ℤ} :
    (D.turned hX hX0 hq' hA).HasDegree (conjugateField D.isLocalFrameOn D.field g x) k ↔
      D.HasDegree x k := by
  refine ⟨fun hk => ?_, fun hk => hk.conjugateField hg hX hX0 hq' h hx⟩
  have h1 := HasDegree.conjugateField (D := D.turned hX hX0 hq' hA) hg' D.contMDiff_field
    D.field_ne_zero D.isTame h.symm (hx.conjugateField h.contMDiff_direction h.contMDiff) hk
  rwa [h.conjugateField_conjugateField] at h1

/-- The pairs of bounded degree for conjugate data. -/
theorem conjugateField_mem_upTo_iff (hg : VortexSurface.IsUnitHomotopic g)
    (hg' : VortexSurface.IsUnitHomotopic fun y => star (g y)) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {m : ℤ} : conjugateField D.isLocalFrameOn D.field g x ∈
      ((D.turned hX hX0 hq' hA).upTo m).allowed ↔ x ∈ (D.upTo m).allowed := by
  refine exists_congr fun θ => and_congr_right fun hθ => exists_congr fun k =>
    and_congr_right fun _ => ?_
  rw [← hasDegree_conjugateField_iff hX hX0 hq' hA h hg hg'
    (isSmoothField_gaugeField h.contMDiff_direction hθ hx)]
  exact iff_of_eq (congrArg (fun x => HasDegree _ x k) (conjugateField_gaugeField
    (he := D.isLocalFrameOn) (x := x) h.normSq_eq_one h.imQ_direction θ).symm)

/-- Values of conjugate pairs. -/
theorem value_conjugateField {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) (m : ℤ) :
    (D.turned hX hX0 hq' hA).value (conjugateField D.isLocalFrameOn D.field g x) m =
      D.value x m +
        (D.turned hX hX0 hq' hA).value (conjugateField D.isLocalFrameOn D.field g 0) 0 := by
  have h1 := h.sub_eq_sub D.isGradientOf_functional
    (D.turned hX hX0 hq' hA).isGradientOf_functional hx (y := 0) ⟨contMDiff_const, contMDiff_const⟩
  simp only [SliceDatum.value, Int.cast_zero, mul_zero, add_zero]
  linarith

end Degrees

variable (h' : ∀ x, IsSmoothField x →
  (conjugateField D.isLocalFrameOn D.field g x ∈ A ↔ x ∈ D.allowed))

/-- The generators of conjugate data. -/
@[simps! -isSimp]
def conjugateClass : D.CriticalClass ≃ (D.turned hX hX0 hq' hA).CriticalClass :=
  Equiv.subtypeEquiv h.classEquiv fun a => by
    constructor
    · rintro ⟨x, hx, ha⟩
      exact ⟨_, (h' x (isMonopole_of_isCriticalPoint ha.choose).smooth).2 hx,
        h.isRepresentedBy_blowUp_iff.2 ha⟩
    · rintro ⟨x', hx, ha⟩
      obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
      have ha := h.isRepresentedBy_blowUp_iff.1 ha
      exact ⟨x, (h' x (isMonopole_of_isCriticalPoint ha.choose).smooth).1 hx, ha⟩

include h h' in
/-- **Regular data.** -/
theorem IsRegular.conjugate (hD : D.IsRegular) : (D.turned hX hX0 hq' hA).IsRegular where
  isMorse := ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩, fun x' _ hx' => by
    obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
    have h1 := h.symm.isStationary hx'
    rw [h.conjugateField_conjugateField] at h1
    exact h.isMorseAt D.isTame.smooth hq'.smooth (hD.isMorse.isMorseAt x trivial h1)⟩
  spinor_ne_zero {x'} hx hx' h0 := by
    obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
    have h1 := h.symm.isStationary hx'
    rw [h.conjugateField_conjugateField] at h1
    exact hD.spinor_ne_zero ((h' x h1.smooth).1 hx) h1 (by
      rw [← h.conjugateField_conjugateField x]
      exact funext fun y => (congrArg (· * star (g y)) (congrFun h0 y)).trans (zero_mul _))
  isRegular a b := by
    obtain ⟨a, rfl⟩ := (conjugateClass hX hX0 hq' hA h h').surjective a
    obtain ⟨b, rfl⟩ := (conjugateClass hX hX0 hq' hA h h').surjective b
    intro γ hγ
    have h1 := h.symm.isTrajectory hγ
    change IsTrajectory _ _ _ (h.symm.classMap (h.classMap a.1))
      (h.symm.classMap (h.classMap b.1)) _ at h1
    rw [h.classMap_classMap, h.classMap_classMap] at h1
    have h2 := h.isRegularAt h1 (hD.isRegular a b _ h1)
    have h3 := h.symm.conjugatePoint_comp_conjugatePoint γ
    simp only [star_star] at h3
    rwa [h3] at h2
  mem_allowed {x' y' z'} hx hz := by
    obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
    obtain ⟨y, rfl⟩ := h.exists_conjugateField_eq y'
    have h1 := h.symm.isFlowLine hz
    simp only [h.conjugateField_conjugateField] at h1
    have hs := isSmoothField_slice h1.smooth
    exact (h' y (h1.tendsto_atTop.isSmoothField D.isLocalFrameOn hs)).2 (hD.mem_allowed
      ((h' x (h1.tendsto_atBot.isSmoothField D.isLocalFrameOn hs)).1 hx) h1)

/-- **The complex of conjugate data.** -/
theorem IsComplex.conjugate (hg : VortexSurface.IsUnitHomotopic g)
    (hg' : VortexSurface.IsUnitHomotopic fun y => star (g y)) {N : ℕ} {R : Type*} [CommRing R]
    {K : LevelComplex N R} {d : D.OrientationData} {p : D.Slice}
    {σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}} {κ c : ℝ}
    {i : K.Generator ≃ D.CriticalClass} (hK : D.IsComplex d σ κ c K i)
    (hN : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) :
    (D.turned hX hX0 hq' hA).IsComplex (h.orientation hX d) ⟨_, h.isGenericSection σ.2⟩ κ
      (c - κ * (D.turned hX hX0 hq' hA).value (conjugateField D.isLocalFrameOn D.field g 0) 0) K
        (i.trans (conjugateClass hX hX0 hq' hA h h')) where
  differential_apply a b := (hK.differential_apply a b).trans (congrArg _ (h.integralRigid d
    D.isTame hN (i a).notMem_stableClasses).symm)
  action_apply a b := (hK.action_apply a b).trans (congrArg _ (h.integralCut d D.isTame hN
    (i a).notMem_stableClasses σ).symm)
  degree_eq {a x' k} hx hk := by
    obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
    have hx : (i a).IsRepresentedBy x := h.isRepresentedBy_blowUp_iff.1 hx
    exact hK.degree_eq hx
      ((hasDegree_conjugateField_iff hX hX0 hq' hA h hg hg' hx.isMonopole.smooth).1 hk)
  level_eq {a x' k} hx hk l := by
    obtain ⟨x, rfl⟩ := h.exists_conjugateField_eq x'
    have hx : (i a).IsRepresentedBy x := h.isRepresentedBy_blowUp_iff.1 hx
    rw [hK.level_eq hx
        ((hasDegree_conjugateField_iff hX hX0 hq' hA h hg hg' hx.isMonopole.smooth).1 hk),
      value_conjugateField hX hX0 hq' hA h hx.isMonopole.smooth]
    ring

end Conjugate

section SmallChanges

variable (hp : IsTame D.isLocalFrameOn X D.perturbation)
  (h : AreConjugate D.isLocalFrameOn g D.field X D.perturbation D.perturbation)
  {N : ℕ} {R : Type*} [CommRing R] {K : LevelComplex N R} {δ : ℝ}

include h in
/-- Small changes of the perturbation for a turned field. -/
private theorem isSmallChange_of_areConjugate
    (hq : AreConjugate D.isLocalFrameOn g D.field X q q')
    (hδ : (D.turned hX hX0 hp hA).IsSmallChange δ q') : D.IsSmallChange δ q := by
  have hdiff : AreConjugate D.isLocalFrameOn g D.field X (q - D.perturbation)
      (q' - D.perturbation) :=
    { hq with
      perturbation := fun x => (congrArg₂ (· - ·) (hq.perturbation x) (h.perturbation x)).trans
        (conjugateVariation_sub _ _).symm }
  have hnorm (y : D.Slice) (ψ : ℍ[ℝ]) : ‖ψ * g y‖ = ‖ψ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_mul_right_of_normSq_eq_one (hq.normSq_eq_one y)]
  refine ⟨?_, fun {x} hx => ?_, fun {x} hx => ?_⟩
  · obtain ⟨c, hc, h7⟩ := hδ.exists_fieldNorm_sub_le
    refine ⟨c, hc, fun x hx => ?_⟩
    have h8 := h7 _ (hx.conjugateField hq.contMDiff_direction hq.contMDiff)
    have h9 := (fieldNorm_zero_conjugateVariation (e := D.frame) hq.normSq_eq_one
      ((q - D.perturbation) x)).symm.trans
        (congrArg (fieldNorm D.frame 0) (hdiff.perturbation x).symm)
    refine h9.trans_le (h8.trans_eq ?_)
    refine congrArg (fun r => c * (√r + 1)) (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact congrArg (· ^ 2) (hnorm y (x.2 y))
  · obtain ⟨x₀, h7, θ, hθ, h8⟩ := hδ.exists_isStationary (hq.isStationary hx)
    refine ⟨_, h.symm.isStationary h7, θ, hθ, fun y => ?_⟩
    have h9 := conjugateField_gaugeField (he := D.isLocalFrameOn) (x := x) hq.normSq_eq_one
      hq.imQ_direction θ
    have h10 := h.symm.conjugateField_conjugateField x₀
    simp only [star_star] at h10
    have h11 : gaugeField D.isLocalFrameOn X θ
        (conjugateField D.isLocalFrameOn D.field g x) - x₀ = conjugateVariation g
          (gaugeField D.isLocalFrameOn D.field θ x -
            conjugateField D.isLocalFrameOn X (fun y => star (g y)) x₀) := by
      rw [← h9]
      nth_rw 1 [← h10]
      exact conjugateField_sub _ _
    exact ⟨(congrArg (fun w : MonopoleFloer.Field D.Slice => ‖w.1 y‖) h11).symm.trans_lt (h8 y).1,
      ((hnorm y _).symm.trans
        (congrArg (fun w : MonopoleFloer.Field D.Slice => ‖w.2 y‖) h11).symm).trans_lt (h8 y).2⟩
  · obtain ⟨c, hc, h7⟩ := hδ.exists_fieldDerivative_le (hq.isStationary hx)
    refine ⟨c, hc, fun k hk => ?_⟩
    have h8 := h7 _ (isSmoothField_conjugateVariation hq.contMDiff hk)
    have h9 := fieldDerivative_conjugateField hq.normSq_eq_one hdiff.perturbation ![k] x
    rw [show (fun i => conjugateVariation g (![k] i)) = ![conjugateVariation g k] from
      funext fun i => by rw [Subsingleton.elim i 0]; rfl] at h9
    have h10 := (congrArg (fieldNorm D.frame 0) h9).trans
      (fieldNorm_zero_conjugateVariation hq.normSq_eq_one _)
    exact h10.symm.trans_le (h8.trans_eq (congrArg (c * ·)
      (fieldNorm_zero_conjugateVariation hq.normSq_eq_one k)))

/-- The complex with all levels changed by one number. -/
private theorem IsComplex.withLevel_add {D : SliceDatum} {d : D.OrientationData} {p : D.Slice}
    {σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ}} {κ c : ℝ}
    {i : K.Generator ≃ D.CriticalClass} (hK : D.IsComplex d σ κ c K i) (r : ℝ) :
    D.IsComplex d σ κ (c + r) (K.withLevel (· + r)) i :=
  { hK with
    level_eq := fun hx hk l => (congrArg (· + r) (hK.level_eq hx hk l)).trans (add_assoc _ _ _) }

/-- The complexes with all levels changed by one number. -/
theorem withLevel_add_mem_complexes {D : SliceDatum} {κ c : ℝ} {m : ℤ}
    (hK : K ∈ D.complexes κ c m N R δ) (r : ℝ) :
    K.withLevel (· + r) ∈ D.complexes κ (c + r) m N R δ := by
  obtain ⟨q, hq, hs, ha, hR, d, z, σ, i, hK⟩ := hK
  exact ⟨q, hq, hs, ha, hR, d, z, σ, i, hK.withLevel_add r⟩

include h in
/-- **The complexes of a turned field** are those of the datum, up to a small change of the levels.
The constant in the levels is changed by the value at the pair conjugate to zero. -/
theorem exists_withLevel_mem_complexes (hg : VortexSurface.IsUnitHomotopic g)
    (hg' : VortexSurface.IsUnitHomotopic fun y => star (g y)) (κ c : ℝ) (m : ℤ) (N : ℕ)
    (R : Type*) [CommRing R] : ∃ C ≥ 0, ∀ δ > 0,
      ∀ K ∈ (D.turned hX hX0 hp hA).complexes κ (c - κ * (D.turned hX hX0 hp hA).value
        (conjugateField D.isLocalFrameOn D.field g 0) 0) m N R δ,
        ∃ s, |s| ≤ C * δ ∧ K.withLevel (· + s) ∈ D.complexes κ c m N R δ := by
  have hx₀ : IsSmoothField (conjugateField D.isLocalFrameOn D.field g 0) :=
    IsSmoothField.conjugateField h.contMDiff_direction h.contMDiff
      (x := 0) ⟨contMDiff_const, contMDiff_const⟩
  set x₀ := conjugateField D.isLocalFrameOn D.field g 0
  set B := (fieldNorm D.frame 0 x₀ + 1) * fieldNorm D.frame 0 x₀
  have hB : 0 ≤ B := mul_nonneg (add_nonneg (Real.sqrt_nonneg _) zero_le_one) (Real.sqrt_nonneg _)
  refine ⟨|κ| * B, by positivity, fun δ hδ K hK => ?_⟩
  let D' : SliceDatum := D.turned hX hX0 hp hA
  obtain ⟨p', hq', hch, ha, hR, d, z, σ, i, hK⟩ := hK
  set q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice := fun x =>
    conjugateVariation (fun y => star (g y)) (p' (conjugateField D.isLocalFrameOn D.field g x))
  have hc : AreConjugate D.isLocalFrameOn g D.field X q p' :=
    areConjugate_carryBack h.contMDiff_direction D.field_ne_zero h.contMDiff h.normSq_eq_one
      h.imQ_direction p'
  have hq : IsTame D.isLocalFrameOn D.field q := hc.symm.isTame hq'
  set v := (D'.perturb hq').value x₀ 0
  have hv : |κ * (D'.value x₀ 0 - v)| ≤ |κ| * B * δ := by
    obtain ⟨b, hb, h7⟩ := hch.exists_fieldNorm_sub_le
    have h8 := abs_value_perturb_sub_le (D := D') hq' hδ.le (fun x hx => (h7 x hx).trans
      (mul_le_mul_of_nonneg_right hb.le (by positivity))) hx₀ 0
    rw [abs_mul, mul_assoc, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (h8.trans_eq ((mul_assoc _ _ _).trans (mul_comm _ _)))
      (abs_nonneg κ)
  refine ⟨κ * (D'.value x₀ 0 - v), hv, q, hq, isSmallChange_of_areConjugate hX hX0 hA hp h hc hch,
    hc.symm.isAdmissiblePerturbation ha, ?_⟩
  have hg'' : VortexSurface.IsUnitHomotopic fun y => star (star (g y)) := by
    simpa only [star_star] using hg
  have hA' (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :=
    conjugateField_mem_upTo_iff (D := D'.perturb hq') D.contMDiff_field D.field_ne_zero hq
      D.gaugeField_mem hc.symm (m := m) hg' hg'' hx
  have h7 := (IsComplex.conjugate (D := (D'.perturb hq').upTo m) D.contMDiff_field D.field_ne_zero
    hq ((D.perturb hq).upTo m).gaugeField_mem hc.symm hA' hg' hg'' hK ha).withLevel_add
      (κ * (D'.value x₀ 0 - v))
  let W := (D.perturb hq).value (conjugateField D.isLocalFrameOn X (fun y => star (g y)) 0) 0
  have hW : v + W = 0 := by
    have h8 := value_conjugateField (D := (D'.perturb hq').upTo m) D.contMDiff_field
      D.field_ne_zero hq ((D.perturb hq).upTo m).gaugeField_mem hc.symm hx₀ 0
    refine h8.symm.trans ((congrArg (fun y => (D.perturb hq).value y 0)
      (hc.conjugateField_conjugateField 0)).trans ?_)
    rw [SliceDatum.value, sub_self, Int.cast_zero, mul_zero, add_zero]
  have h8 : c - κ * D'.value x₀ 0 - κ * W + κ * (D'.value x₀ 0 - v) = c := by
    linear_combination -κ * hW
  exact ⟨IsRegular.conjugate (D := (D'.perturb hq').upTo m) D.contMDiff_field D.field_ne_zero hq
    ((D.perturb hq).upTo m).gaugeField_mem hc.symm hA' hR, _, z, _, _, h8 ▸ h7⟩

end SmallChanges

end FurtherProofs.MonopoleKnot.SliceDatum
