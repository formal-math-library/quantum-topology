/-
Sections with the same closed orbits.
-/
import Canon.Lemmas.SeibergWitten.HomologousConjugation
import Canon.Lemmas.SeibergWitten.VortexLine.Shrink
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitTurn
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitTwist
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOfSpinor

/-!
# Sections with the same closed orbits

The quotient of two sections with the same closed orbits, for two fields, is a map to the unit
quaternions that conjugates the fields, so the fields represent the same class. Conversely such a
map changes a section for one field to a section for the other.

## Main results

* `SeibergWitten.VortexSurface.IsOrbitSection.mk_eq`: the class of the field.
* `SeibergWitten.VortexSurface.IsOrbitSection.exists_of_mk_eq`: the section for the other field.
-/

open Complex Manifold Set Topology
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

/-- The quotient of two quaternions, divided by its length. -/
private def quotient (a b : ℍ[ℝ]) : ℍ[ℝ] := (‖a‖ / ‖b‖) • (a⁻¹ * b)

private theorem normSq_quotient {a b : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) :
    Quaternion.normSq (quotient a b) = 1 := by
  have ha' := norm_ne_zero_iff.2 ha
  have hb' := norm_ne_zero_iff.2 hb
  rw [quotient, Quaternion.normSq_eq_norm_mul_self, norm_smul, norm_mul, norm_inv, norm_div,
    norm_norm, norm_norm]
  field_simp

private theorem star_quotient_mul {a b x w w' : ℍ[ℝ]} (ha : a ≠ 0) (hb : b ≠ 0) (h : x * b = b * w)
    (h' : x * a = a * w') : w = star (quotient a b) * w' * quotient a b := by
  have h1 : star (quotient a b) * quotient a b = 1 := by
    rw [Quaternion.star_mul_self, normSq_quotient ha hb, Quaternion.coe_one]
  have h2 : quotient a b * w = w' * quotient a b := by
    rw [quotient, smul_mul_assoc, mul_smul_comm, mul_assoc, ← h, ← mul_assoc, ← mul_assoc]
    congr 2
    rw [inv_mul_eq_iff_eq_mul₀ ha, ← mul_assoc, ← h', mul_assoc, mul_inv_cancel₀ ha, mul_one]
  rw [mul_assoc, ← h2, ← mul_assoc, h1, one_mul]

private theorem mul_conj {g s x w w' : ℍ[ℝ]} (hg : Quaternion.normSq g = 1) (h : x * s = s * w)
    (hw : w' = star g * w * g) : x * (s * g) = s * g * w' := by
  rw [← mul_assoc, h, hw, mul_assoc, mul_assoc s g, ← mul_assoc g, ← mul_assoc g,
    Quaternion.self_mul_star, hg, Quaternion.coe_one, one_mul]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e}
  (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
  {u u' : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
  (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
  (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
  (hus' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y))
  (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0])
  (huT' : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u' (T i p) = ![-1, 0, 0])
  {m : ι → ℕ} {σ σ' : Y → ℍ[ℝ]}
include hd hus hus' huT huT'

/-- **Sections with the same closed orbits** have fields of the same class. -/
theorem IsOrbitSection.mk_eq (hσ : IsOrbitSection he u v T m σ)
    (hσ' : IsOrbitSection he u' v T m σ') :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu' := by
  obtain ⟨g, w, hg, hg1, hw0, hws, hw, hT⟩ := hσ.exists_turn hd hu.2.1 hus huT
  obtain ⟨g', w', hg', hg1', hw0', hws', hw', hT'⟩ := hσ'.exists_turn hd hu'.2.1 hus' huT'
  have h1 : SmoothEulerStructure.mk w (isRelativeVectorField_of_contMDiff hws hw0) =
      SmoothEulerStructure.mk u hu :=
    Quotient.sound (homologous_of_conjugation he hus hu.2.1 hws hw0 hg.continuous hg1 hw)
  have h1' : SmoothEulerStructure.mk w' (isRelativeVectorField_of_contMDiff hws' hw0') =
      SmoothEulerStructure.mk u' hu' :=
    Quotient.sound (homologous_of_conjugation he hus' hu'.2.1 hws' hw0' hg'.continuous hg1' hw')
  rw [← h1, ← h1']
  -- the sections agree near their zeros
  choose d hd0 hdT using hT
  choose d' hd0' hdT' using hT'
  set a : Y → ℍ[ℝ] := fun y => σ' y * g' y with ha
  set b : Y → ℍ[ℝ] := fun y => σ y * g y with hb
  have hg0 (y : Y) : g y ≠ 0 := fun h => by simpa [h] using hg1 y
  have hg0' (y : Y) : g' y ≠ 0 := fun h => by simpa [h] using hg1' y
  have hab : ∀ y, b y = 0 → ∀ᶠ z in 𝓝 y, a z = b z ∧ direction he w z = direction he w' z := by
    intro y hy
    obtain ⟨i, t, -, rfl⟩ := hσ.exists_eq y ((mul_eq_zero.1 hy).resolve_right (hg0 y))
    have h2 : 0 < min (min (d i) (d' i)) (T i).radius :=
      lt_min (lt_min (hd0 i) (hd0' i)) (T i).radius_pos
    filter_upwards [((T i).isOpen_image he (min_le_right (min (d i) (d' i)) _)).mem_nhds
      ⟨(t, 0), by simpa using h2, rfl⟩]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨h3, h4⟩, -⟩ := by simpa only [lt_min_iff] using (show ‖p.2‖ < _ from hp)
    rw [ha, hb]
    exact ⟨(hdT' i p h4).2.trans (hdT i p h3).2.symm, (hdT i p h3).1.trans (hdT' i p h4).1.symm⟩
  have ha0 (y : Y) (hy : b y ≠ 0) : a y ≠ 0 := fun h => by
    obtain ⟨i, t, -, rfl⟩ := hσ'.exists_eq y ((mul_eq_zero.1 h).resolve_right (hg0' y))
    exact hy (((hdT i (t, 0) (by simpa using hd0 i)).2.trans
      (hdT' i (t, 0) (by simpa using hd0' i)).2.symm).trans h)
  have hbc : Continuous b := hσ.contMDiff.continuous.mul hg.continuous
  have hac : Continuous a := hσ'.contMDiff.continuous.mul hg'.continuous
  classical
  set G : Y → ℍ[ℝ] := fun y => if b y = 0 then 1 else quotient (a y) (b y) with hG
  have hG1 (y : Y) : Quaternion.normSq (G y) = 1 := by
    by_cases hy : b y = 0
    · simp only [hG, if_pos hy, map_one]
    · simp only [hG, if_neg hy]
      exact normSq_quotient (ha0 y hy) hy
  refine Quotient.sound (homologous_of_conjugation he hws' hw0' hws hw0 (g := G) ?_ hG1 fun y => ?_)
  · refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : b y = 0
    · refine (continuousAt_const (y := (1 : ℍ[ℝ]))).congr ?_
      filter_upwards [hab y hy] with z hz
      by_cases h2 : b z = 0
      · simp only [hG, if_pos h2]
      · simp only [hG, if_neg h2, hz.1, quotient, div_self (norm_ne_zero_iff.2 h2), one_smul,
          inv_mul_cancel₀ h2]
    · refine ContinuousAt.congr (f := fun y => quotient (a y) (b y)) ?_ ?_
      · exact (hac.continuousAt.norm.div hbc.continuousAt.norm (norm_ne_zero_iff.2 hy)).smul
          ((hac.continuousAt.inv₀ (ha0 y hy)).mul hbc.continuousAt)
      · filter_upwards [hbc.continuousAt.eventually_ne hy] with z hz
        simp only [hG, if_neg hz]
  · by_cases hy : b y = 0
    · simp only [hG, if_pos hy, star_one, one_mul, mul_one]
      rw [(hab y hy).self_of_nhds.2]
    · simp only [hG, if_neg hy]
      exact star_quotient_mul (ha0 y hy) hy (mul_conj (hg1 y) (hσ.imQ_mul y) (hw y))
        (mul_conj (hg1' y) (hσ'.imQ_mul y) (hw' y))

/-- **Fields of the same class** have sections with the same closed orbits. -/
theorem IsOrbitSection.exists_of_mk_eq (hσ : IsOrbitSection he u v T m σ)
    (h : SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu')
    (hvT : ∀ i, ∀ p : ℝ × ℂ, ‖p.2‖ < (T i).radius → v (T i p) = ![1, 0, 0]) :
    ∃ σ', IsOrbitSection he u' v T m σ' := by
  obtain ⟨g, hg, hg1, hgu⟩ := exists_conjugating_of_homologous he hus hu.2.1 hus' hu'.2.1
    (Quotient.exact h)
  choose d k hd0 hdk using hσ.eventually_eq
  choose δ hδ hδT using huT
  choose δ' hδ' hδT' using huT'
  -- near the orbits the quaternions are complex numbers
  have hgJK (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ i) (hp' : ‖p.2‖ < δ' i) :
      (g (T i p)).imJ = 0 ∧ (g (T i p)).imK = 0 := by
    have h1 := hgu (T i p)
    rw [hδT i p hp, hδT' i p hp'] at h1
    have h2 := congrArg (g (T i p) * ·) h1
    simp only [← mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one, one_mul] at h2
    have h3 := congrArg QuaternionAlgebra.imJ h2
    have h4 := congrArg QuaternionAlgebra.imK h2
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK] at h3 h4
    exact ⟨by linarith, by linarith⟩
  set γ : Y → ℂ := fun y => ⟨(g y).re, (g y).imI⟩ with hγ
  have hγc : Continuous γ := equivRealProdCLM.symm.continuous.comp
    ((Quaternion.continuous_re.comp hg.continuous).prodMk
      (Quaternion.continuous_imI.comp hg.continuous))
  have hgT (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < δ i) (hp' : ‖p.2‖ < δ' i) (q : ℍ[ℝ]) :
      q * g (T i p) = spinorSMul ![-1, 0, 0] (γ (T i p)) q := by
    obtain ⟨h1, h2⟩ := hgJK i p hp hp'
    rw [spinorSMul]
    congr 1
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, h1, h2, hγ]
  have key (i : ι) : ∃ s > 0, s < min (min (d i) (δ i)) (min (δ' i) (T i).radius) ∧
      SmoothEulerStructure.HasTurns
        (fun t : ℝ => γ (T i (0, s * exp (2 * Real.pi * t * I)))) 0 := by
    have h0 : 0 < min (min (d i) (δ i)) (min (δ' i) (T i).radius) :=
      lt_min (lt_min (hd0 i) (hδ i)) (lt_min (hδ' i) (T i).radius_pos)
    have hc : γ (T i (0, 0)) ≠ 0 := fun h1 => by
      have h2 := hg1 (T i (0, 0))
      obtain ⟨h3, h4⟩ := hgJK i (0, 0) (by simpa using hδ i) (by simpa using hδ' i)
      rw [Quaternion.normSq_def', h3, h4, show (g (T i (0, 0))).re = 0 from congrArg re h1,
        show (g (T i (0, 0))).imI = 0 from congrArg im h1] at h2
      norm_num at h2
    have h1 : ContinuousAt (fun z : ℂ => (γ (T i (0, 0)))⁻¹ * γ (T i (0, z))) 0 :=
      continuousAt_const.mul (hγc.continuousAt.comp (ContinuousAt.comp
        (f := fun z : ℂ => ((0 : ℝ), z))
        (LinearTube.contMDiffAt (by simpa using (T i).radius_pos)).continuousAt (by fun_prop)))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_mem
      (isOpen_slitPlane.mem_nhds (by rw [inv_mul_cancel₀ hc]; exact one_mem_slitPlane)))
    obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hε h0)
    have hz (t : ℝ) : ‖(s * exp (2 * Real.pi * t * I) : ℂ)‖ = s := by
      have h3 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
        exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
      rw [norm_mul, h3, mul_one, norm_real, Real.norm_of_nonneg hs.le]
    have hs1 := hs'.trans_le (min_le_right _ _)
    refine ⟨s, hs, hs1, ?_⟩
    have h3 := SmoothEulerStructure.HasTurns.of_slitPlane
      (f := fun t : ℝ => (γ (T i (0, 0)))⁻¹ * γ (T i (0, s * exp (2 * Real.pi * t * I))))
      (continuous_const.mul (hγc.comp ((T i).contMDiffOn.continuousOn.comp_continuous (by fun_prop)
        fun t => (hz t).trans_lt (hs1.trans_le ((min_le_right _ _).trans (min_le_right _ _))))))
      (fun t => h2 (by rw [dist_zero_right, hz]; exact hs'.trans_le (min_le_left _ _))) fun t => by
        have h3 : exp (2 * Real.pi * (t + 1 : ℝ) * I) = exp (2 * Real.pi * t * I) := by
          rw [← exp_periodic (2 * Real.pi * t * I)]
          push_cast
          ring_nf
        simp only [h3]
    exact ((SmoothEulerStructure.HasTurns.const hc).mul h3).congr fun t => mul_inv_cancel_left₀ hc _
  choose s hs hsd hsg using key
  have hρ (i : ι) {x : ℝ} (hx : x < min (min (d i) (δ i)) (min (δ' i) (T i).radius)) :
      x < d i ∧ x < δ i ∧ x < δ' i ∧ x < (T i).radius := by
    simpa only [lt_min_iff, and_assoc] using hx
  have hsz (i : ι) (t : ℝ) : ‖(s i * exp (2 * Real.pi * t * I) : ℂ)‖ = s i := by
    have h3 : ‖exp (2 * Real.pi * t * I)‖ = 1 := by
      exact_mod_cast norm_exp_ofReal_mul_I (2 * Real.pi * t)
    rw [norm_mul, h3, mul_one, norm_real, Real.norm_of_nonneg (hs i).le]
  have h0 (i : ι) := (hs i).trans (hsd i)
  have hle (i : ι) : min (min (d i) (δ i)) (min (δ' i) (T i).radius) ≤ (T i).radius :=
    (min_le_right _ _).trans (min_le_right _ _)
  have ⟨σ', hσ', _⟩ := exists_isOrbitSection_of_hasTurns (he := he) (u := u') (v := v)
    (T := fun i => (T i).shrink (h0 i) (hle i))
    (fun i j hij => (hd hij).mono (image_mono fun p hp => lt_of_lt_of_le hp (hle i))
      (image_mono fun p hp => lt_of_lt_of_le hp (hle j)))
    (fun i p hp => hvT i p (hρ i hp).2.2.2) (fun i p hp => hδT' i p (hρ i hp).2.2.1)
    (α := fun y => σ y * g y) (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hσ.contMDiff hg)
    (fun y => mul_conj (hg1 y) (hσ.imQ_mul y) (hgu y)) (r := fun i => s i / 2)
    (fun i => ⟨half_pos (hs i), (half_lt_self (hs i)).trans (hsd i)⟩)
    (fun y hy => by
      have hg0 : g y ≠ 0 := fun h => by simpa [h] using hg1 y
      obtain ⟨i, t, -, rfl⟩ := hσ.exists_eq y ((mul_eq_zero.1 hy).resolve_right hg0)
      exact ⟨i, (t, 0), by simpa using half_pos (hs i), rfl⟩) (m := m)
    (w := fun i t => γ (T i (0, s i * exp (2 * Real.pi * t * I))) *
      (s i * exp (2 * Real.pi * t * I)) ^ m i)
    (fun i => ?_) (fun i => ⟨s i, half_lt_self (hs i), hsd i, fun t => ?_⟩)
  · exact ⟨σ', hσ'.contMDiff, hσ'.imQ_mul, hσ'.exists_eq, hσ'.eventually_eq⟩
  · have h1 : SmoothEulerStructure.HasTurns (fun t : ℝ => s i * exp (2 * Real.pi * t * I)) 1 :=
      ⟨fun t => Real.log (s i) + 2 * Real.pi * t * I, by fun_prop, fun t => by
        rw [exp_add, ← ofReal_exp, Real.exp_log (hs i)], fun t => by push_cast; ring⟩
    simpa only [zpow_natCast, mul_one, zero_add] using (hsg i).mul (h1.zpow (m i))
  · obtain ⟨h1, h2, h3, -⟩ := hρ i (hsd i)
    rw [← hsz i t] at h1 h2 h3
    change σ (T i _) * g (T i _) = _
    rw [hgT i (0, _) h2 h3, hdk i (0, _) h1, spinorSMul_orbitSpinor]
    simp

end SeibergWitten.VortexSurface
