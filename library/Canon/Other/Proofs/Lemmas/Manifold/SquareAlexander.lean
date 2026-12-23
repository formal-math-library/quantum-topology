import Canon.Other.Proofs.Lemmas.Manifold.DiscTriangulation.Polygons

/-!
# The mapping class group of the square

A homeomorphism of the disc that fixes the circle pointwise is isotopic to the identity relative to
any points of the circle, by the Alexander trick; so an isotopy given on the circle extends over the
disc, with its end on the circle prolonged to any homeomorphism. So is one that keeps each of the
four sides of the square: first the circle is straightened by interpolating the horizontal
coordinate.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon

namespace MarkedSurface

/-- A continuous family of bijections from the identity that fixes the marked points is an isotopy
relative to the marked points. -/
theorem isIsotopicToId_of_bijective {S : MarkedSurface} {φ : S.carrier ≃ₜ S.carrier}
    (Φ : I → S.carrier → S.carrier) (hc : Continuous fun p : I × S.carrier => Φ p.1 p.2)
    (hb : ∀ t, Function.Bijective (Φ t)) (h₀ : ∀ x, Φ 0 x = x) (h₁ : ∀ x, Φ 1 x = φ x)
    (hm : ∀ t, ∀ p ∈ S.marked, Φ t p = p) : IsIsotopicToId φ := by
  have hbij : Function.Bijective fun p : I × S.carrier => (p.1, Φ p.1 p.2) := by
    refine ⟨fun p q h => ?_, fun p => ?_⟩
    · obtain ⟨ht, hx⟩ := Prod.mk.inj h
      exact Prod.ext ht ((hb q.1).1 (by rwa [ht] at hx))
    · obtain ⟨x, hx⟩ := (hb p.1).2 p.2
      exact ⟨(p.1, x), Prod.ext rfl hx⟩
  have hc' : Continuous (Equiv.ofBijective _ hbij) := continuous_fst.prodMk hc
  exact ⟨hc'.homeoOfEquivCompactToT2, fun _ => rfl, fun x => Prod.ext rfl (h₀ x),
    fun x => Prod.ext rfl (h₁ x), fun t p hp => Prod.ext rfl (hm t p hp)⟩

end MarkedSurface

namespace SmoothDisc

section Alexander

variable (χ : SmoothDisc ≃ₜ SmoothDisc)

/-- The displacement of a homeomorphism of the disc, extended to the plane along radii. -/
def displacement (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (χ (clamp v)).val - (clamp v).val

/-- The Alexander isotopy at time `t`, on the plane. -/
def shrink (t : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v + t • displacement χ (t⁻¹ • v)

lemma add_displacement {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) :
    v + displacement χ v = (χ (clamp v)).val := by
  rw [displacement, val_clamp hv, add_sub_cancel]

variable {χ}
variable (hχ : ∀ z : SmoothDisc, ‖z.val‖ = 1 → χ z = z)
include hχ

lemma displacement_eq_zero {v : EuclideanSpace ℝ (Fin 2)} (hv : 1 ≤ ‖v‖) :
    displacement χ v = 0 := by
  rw [displacement, hχ _ ?_, sub_self]
  show ‖(max 1 ‖v‖)⁻¹ • v‖ = 1
  rw [max_eq_right hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

lemma injective_add_displacement :
    Function.Injective fun v => v + displacement χ v := by
  intro v w h
  simp only at h
  rcases le_or_gt ‖v‖ 1 with hv | hv <;> rcases le_or_gt ‖w‖ 1 with hw | hw
  · rw [add_displacement χ hv, add_displacement χ hw] at h
    rw [← val_clamp hv, ← val_clamp hw, χ.injective (val_injective h)]
  · rw [add_displacement χ hv, displacement_eq_zero hχ hw.le, add_zero] at h
    exact absurd (h ▸ (χ (clamp v)).norm_val_le) hw.not_ge
  · rw [add_displacement χ hw, displacement_eq_zero hχ hv.le, add_zero] at h
    exact absurd (h.symm ▸ (χ (clamp w)).norm_val_le) hv.not_ge
  · rwa [displacement_eq_zero hχ hv.le, displacement_eq_zero hχ hw.le, add_zero, add_zero] at h

lemma shrink_eq_self {t : ℝ} (ht : 0 ≤ t) {v : EuclideanSpace ℝ (Fin 2)} (hv : t ≤ ‖v‖) :
    shrink χ t v = v := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [shrink]
  · rw [shrink, displacement_eq_zero hχ ?_, smul_zero, add_zero]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ht, ← div_eq_inv_mul, le_div_iff₀ ht', one_mul]
    exact hv

lemma injective_shrink {t : ℝ} (ht : 0 ≤ t) : Function.Injective (shrink χ t) := by
  intro v w h
  rcases ht.eq_or_lt with rfl | ht'
  · simpa [shrink] using h
  · have e : ∀ u, shrink χ t u = t • (t⁻¹ • u + displacement χ (t⁻¹ • u)) := fun u => by
      rw [shrink, smul_add, smul_inv_smul₀ ht'.ne']
    rw [e, e] at h
    exact smul_right_injective _ (inv_ne_zero ht'.ne')
      (injective_add_displacement hχ (smul_right_injective _ ht'.ne' h))

omit hχ in
lemma shrink_eq_of_lt {t : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < t) :
    shrink χ t v = t • (χ (clamp (t⁻¹ • v))).val := by
  have ht : 0 < t := (norm_nonneg v).trans_lt hv
  rw [← add_displacement χ ?_, smul_add, smul_inv_smul₀ ht.ne', shrink]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg ht.le, ← div_eq_inv_mul, div_le_one ht]
  exact hv.le

lemma norm_shrink_le {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (z : SmoothDisc) :
    ‖shrink χ t z.val‖ ≤ 1 := by
  rcases le_or_gt t ‖z.val‖ with h | h
  · rw [shrink_eq_self hχ ht h]
    exact z.norm_val_le
  · rw [shrink_eq_of_lt h, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_one₀ ht1 (norm_nonneg _) (χ _).norm_val_le

lemma exists_shrink_eq {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (w : SmoothDisc) :
    ∃ z : SmoothDisc, shrink χ t z.val = w.val := by
  rcases le_or_gt t ‖w.val‖ with h | h
  · exact ⟨w, shrink_eq_self hχ ht h⟩
  · have ht' : 0 < t := (norm_nonneg _).trans_lt h
    have hn : ‖t⁻¹ • w.val‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg ht, ← div_eq_inv_mul, div_lt_one ht']
      exact h
    set u := χ.symm (clamp (t⁻¹ • w.val))
    have hu : χ u = clamp (t⁻¹ • w.val) := χ.apply_symm_apply _
    have hu1 : ‖u.val‖ < 1 := by
      refine lt_of_le_of_ne u.norm_val_le fun e => ?_
      have := congrArg (fun z : SmoothDisc => ‖z.val‖) ((hχ u e).symm.trans hu)
      simp only [val_clamp hn.le, e] at this
      linarith
    have hz : ‖t • u.val‖ < t := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      exact mul_lt_of_lt_one_right ht' hu1
    refine ⟨clamp (t • u.val), ?_⟩
    rw [val_clamp (hz.le.trans ht1), shrink_eq_of_lt hz, inv_smul_smul₀ ht'.ne', clamp_val, hu,
      val_clamp hn.le, smul_inv_smul₀ ht'.ne']

omit hχ in
lemma continuous_shrink :
    Continuous fun p : I × SmoothDisc => shrink χ p.1 p.2.val := by
  have hd : Continuous (displacement χ) :=
    (continuous_val.comp (χ.continuous.comp continuous_clamp)).sub
      (continuous_val.comp continuous_clamp)
  refine (continuous_val.comp continuous_snd).add (continuous_iff_continuousAt.2 fun p => ?_)
  rcases eq_or_ne (p.1 : ℝ) 0 with h0 | h0
  · have hb : ∀ v, ‖displacement χ v‖ ≤ 2 := fun v => by
      refine (norm_sub_le _ _).trans ?_
      linarith [(χ (clamp v)).norm_val_le, (clamp v).norm_val_le]
    rw [ContinuousAt, h0, zero_smul]
    refine squeeze_zero_norm (a := fun q : I × SmoothDisc => (q.1 : ℝ) * 2) (fun q => ?_) ?_
    · rw [norm_smul, Real.norm_of_nonneg q.1.2.1]
      exact mul_le_mul_of_nonneg_left (hb _) q.1.2.1
    · exact Continuous.tendsto' (by fun_prop) p 0 (by simp [h0])
  · have h1 : ContinuousAt (fun q : I × SmoothDisc => (q.1 : ℝ)) p := by fun_prop
    exact h1.smul (hd.continuousAt.comp
      ((h1.inv₀ h0).smul (continuous_val.comp continuous_snd).continuousAt))

/-- The Alexander trick: fixing the circle pointwise implies being isotopic to the identity,
relative to any points of the circle. -/
theorem isIsotopicToId_of_eqOn_circle {P : Finset SmoothDisc} (hP : ∀ p ∈ P, ‖p.val‖ = 1) :
    MarkedSurface.IsIsotopicToId (S := discSurface P) χ := by
  have hle : ∀ (t : I) (z : SmoothDisc), ‖shrink χ t z.val‖ ≤ 1 :=
    fun t z => norm_shrink_le hχ t.2.1 t.2.2 z
  refine MarkedSurface.isIsotopicToId_of_bijective (S := discSurface P)
    (fun t z => clamp (shrink χ t z.val)) (continuous_clamp.comp continuous_shrink)
    (fun t => ⟨fun z w h => ?_, fun w => ?_⟩) (fun z => ?_) (fun z => ?_) fun t p hp => ?_
  · exact val_injective (injective_shrink hχ t.2.1
      ((val_clamp (hle t z)).symm.trans ((congrArg val h).trans (val_clamp (hle t w)))))
  · obtain ⟨z, hz⟩ := exists_shrink_eq hχ t.2.1 t.2.2 w
    exact ⟨z, by simp only [hz]; exact clamp_val w⟩
  · simp only [Set.Icc.coe_zero, shrink, zero_smul, add_zero]
    exact clamp_val z
  · simp only [Set.Icc.coe_one, shrink, inv_one, one_smul]
    rw [add_displacement χ z.norm_val_le]
    exact (clamp_val _).trans (congrArg χ (clamp_val z))
  · show clamp (shrink χ t p.val) = p
    rw [shrink_eq_self hχ t.2.1 (t.2.2.trans (hP p hp).ge)]
    exact clamp_val p

end Alexander

/-- The point of the unit circle over `x` in `[-1, 1]`, above for `s = 1` and below for
`s = -1`. -/
def circlePoint (s x : ℝ) : SmoothDisc := point x (s * √(1 - x ^ 2))

lemma val_circlePoint {s x : ℝ} (hs : s ^ 2 = 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    (circlePoint s x).val = planePoint x (s * √(1 - x ^ 2)) ∧ ‖(circlePoint s x).val‖ = 1 := by
  have h : x ^ 2 + (s * √(1 - x ^ 2)) ^ 2 = 1 := by
    rw [mul_pow, hs, Real.sq_sqrt (by nlinarith [hx.1, hx.2])]; ring
  have hv : (circlePoint s x).val = planePoint x (s * √(1 - x ^ 2)) := val_point h.le
  refine ⟨hv, ?_⟩
  rw [norm_eq_one_iff, hv]
  simpa using h

lemma val_zero_mem_Icc (z : SmoothDisc) : z.val 0 ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 1)]

lemma eq_circlePoint {s : ℝ} (hs : s ^ 2 = 1) {z : SmoothDisc} (hz : ‖z.val‖ = 1)
    (h : 0 ≤ s * z.val 1) : z = circlePoint s (z.val 0) := by
  have hx := z.val_zero_mem_Icc
  refine val_injective ((plane_ext ?_ ?_).trans (val_circlePoint hs hx).1.symm)
  · simp
  · have h1 := (norm_eq_one_iff z).1 hz
    have h2 : √(1 - z.val 0 ^ 2) = s * z.val 1 := by
      rw [show 1 - z.val 0 ^ 2 = (s * z.val 1) ^ 2 by rw [mul_pow, hs]; linarith,
        Real.sqrt_sq h]
    rw [planePoint_one, h2, ← mul_assoc, ← sq, hs, one_mul]

lemma exists_sign (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, .inl rfl, by linarith⟩
  · exact ⟨-1, .inr rfl, by linarith⟩

section Circle

/-- The point of the circle on the ray through a point other than the centre. -/
def radial (z : SmoothDisc) : SmoothDisc := clamp (‖z.val‖⁻¹ • z.val)

lemma val_radial {z : SmoothDisc} (hz : z.val ≠ 0) :
    (radial z).val = ‖z.val‖⁻¹ • z.val ∧ ‖(radial z).val‖ = 1 := by
  have h : ‖‖z.val‖⁻¹ • z.val‖ = 1 := norm_smul_inv_norm hz
  exact ⟨val_clamp h.le, by rw [radial, val_clamp h.le, h]⟩

/-- The cone on a family of maps of the circle. -/
def circleCone (β : I → SmoothDisc → SmoothDisc) (t : I) (z : SmoothDisc) : SmoothDisc :=
  clamp (‖z.val‖ • (β t (radial z)).val)

variable {β : I → SmoothDisc → SmoothDisc}
  (hβc : ContinuousOn (fun p : I × SmoothDisc => β p.1 p.2) {p | ‖p.2.val‖ = 1})
  (hβ : ∀ t, BijOn (β t) {z | ‖z.val‖ = 1} {z | ‖z.val‖ = 1})

include hβ in
lemma norm_smul_circle (t : I) (z : SmoothDisc) :
    ‖‖z.val‖ • (β t (radial z)).val‖ = ‖z.val‖ := by
  rcases eq_or_ne z.val 0 with h0 | h0
  · simp [h0]
  · rw [norm_smul, (hβ t).mapsTo (val_radial h0).2, norm_norm, mul_one]

include hβ in
lemma val_circleCone (t : I) (z : SmoothDisc) :
    (circleCone β t z).val = ‖z.val‖ • (β t (radial z)).val :=
  val_clamp ((norm_smul_circle hβ t z).trans_le z.norm_val_le)

omit β in
lemma circleCone_of_norm (β : I → SmoothDisc → SmoothDisc) {t : I} {z : SmoothDisc}
    (hz : ‖z.val‖ = 1) : circleCone β t z = β t z := by
  rw [circleCone, hz, radial, hz, inv_one, one_smul, clamp_val, one_smul, clamp_val]

include hβc hβ in
lemma continuous_circleCone : Continuous fun p : I × SmoothDisc => circleCone β p.1 p.2 := by
  refine continuous_clamp.comp (continuous_iff_continuousAt.2 fun p => ?_)
  have hn : Continuous fun q : I × SmoothDisc => ‖q.2.val‖ :=
    (continuous_val.comp continuous_snd).norm
  rcases eq_or_ne p.2.val 0 with h0 | h0
  · rw [ContinuousAt, h0, norm_zero, zero_smul]
    refine squeeze_zero_norm (fun q => (norm_smul_circle hβ q.1 q.2).le) ?_
    exact hn.tendsto' p 0 (by simp [h0])
  · refine hn.continuousAt.smul (continuous_val.continuousAt.comp ?_)
    have hr : ContinuousOn (fun q : I × SmoothDisc => ((q.1, radial q.2) : I × SmoothDisc))
        {q | q.2.val ≠ 0} :=
      continuous_fst.continuousOn.prodMk (continuous_clamp.comp_continuousOn
        ((hn.continuousOn.inv₀ fun q hq => norm_ne_zero_iff.2 hq).smul
          (continuous_val.comp continuous_snd).continuousOn))
    exact (hβc.comp hr fun q hq => (val_radial hq).2).continuousAt
      ((isOpen_compl_singleton.preimage (continuous_val.comp continuous_snd)).mem_nhds h0)

include hβ in
lemma bijective_circleCone (t : I) : Function.Bijective (circleCone β t) := by
  obtain ⟨-, hinj, hsurj⟩ := hβ t
  refine ⟨fun z w h => ?_, fun v => ?_⟩
  · have hv := congrArg val h
    rw [val_circleCone hβ, val_circleCone hβ] at hv
    have he : ‖z.val‖ = ‖w.val‖ := by
      rw [← norm_smul_circle hβ t z, hv, norm_smul_circle hβ]
    rcases eq_or_ne z.val 0 with h0 | h0
    · rw [h0, norm_zero] at he
      exact val_injective (h0.trans (norm_eq_zero.1 he.symm).symm)
    · have hw0 : w.val ≠ 0 := fun e => h0 (norm_eq_zero.1 (by rw [he, e, norm_zero]))
      rw [← he] at hv
      have hr := congrArg val (hinj (val_radial h0).2 (val_radial hw0).2
        (val_injective (smul_right_injective _ (norm_ne_zero_iff.2 h0) hv)))
      rw [(val_radial h0).1, (val_radial hw0).1, ← he] at hr
      exact val_injective (smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 h0)) hr)
  · rcases eq_or_ne v.val 0 with h0 | h0
    · exact ⟨v, val_injective (by rw [val_circleCone hβ, h0, norm_zero, zero_smul])⟩
    · obtain ⟨z, hz, hze⟩ := hsurj (val_radial h0).2
      have hz1 : ‖z.val‖ = 1 := hz
      have hn' : ‖‖v.val‖ • z.val‖ = ‖v.val‖ := by rw [norm_smul, hz1, norm_norm, mul_one]
      refine ⟨clamp (‖v.val‖ • z.val), val_injective ?_⟩
      have hr : radial (clamp (‖v.val‖ • z.val)) = z := by
        rw [radial, val_clamp (hn'.trans_le v.norm_val_le), hn', inv_smul_smul₀
          (norm_ne_zero_iff.2 h0), clamp_val]
      rw [val_circleCone hβ, hr, hze, val_clamp (hn'.trans_le v.norm_val_le), hn',
        (val_radial h0).1, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]

include hβc hβ in
/-- A path of bijections of the circle from the identity to the restriction of a homeomorphism of
the disc extends to a path of bijections of the disc from the identity to the homeomorphism. -/
theorem exists_isotopy_of_circle {ψ : SmoothDisc ≃ₜ SmoothDisc}
    (h0 : ∀ z, ‖z.val‖ = 1 → β 0 z = z) (h1 : ∀ z, ‖z.val‖ = 1 → β 1 z = ψ z) :
    ∃ Φ : I → SmoothDisc → SmoothDisc, Continuous (fun p : I × SmoothDisc => Φ p.1 p.2) ∧
      (∀ t, Function.Bijective (Φ t)) ∧ (∀ z, Φ 0 z = z) ∧ (∀ z, Φ 1 z = ψ z) ∧
      ∀ t z, ‖z.val‖ = 1 → Φ t z = β t z := by
  have hc := continuous_circleCone hβc hβ
  have hb := bijective_circleCone hβ
  have hc₁ : Continuous (circleCone β 1) :=
    Continuous.comp (g := fun p : I × SmoothDisc => circleCone β p.1 p.2) (f := Prod.mk (1 : I)) hc
      (Continuous.prodMk_right 1)
  obtain ⟨C, hC⟩ : ∃ C : SmoothDisc ≃ₜ SmoothDisc, ∀ z, C z = circleCone β 1 z :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (circleCone β 1) (hb 1)) hc₁,
      fun _ => rfl⟩
  obtain ⟨χ, hχd⟩ : ∃ χ : SmoothDisc ≃ₜ SmoothDisc, ∀ z, C (χ z) = ψ z :=
    ⟨ψ.trans C.symm, fun z => C.apply_symm_apply (ψ z)⟩
  have hχ : ∀ z : SmoothDisc, ‖z.val‖ = 1 → χ z = z := fun z hz => by
    refine C.injective ?_
    rw [hχd, hC, circleCone_of_norm β hz, h1 z hz]
  have hle : ∀ (t : I) (z : SmoothDisc), ‖shrink χ t z.val‖ ≤ 1 :=
    fun t z => norm_shrink_le hχ t.2.1 t.2.2 z
  obtain ⟨A, hA⟩ : ∃ A : I → SmoothDisc → SmoothDisc, ∀ t z, A t z = clamp (shrink χ t z.val) :=
    ⟨_, fun _ _ => rfl⟩
  have hAc : Continuous fun p : I × SmoothDisc => A p.1 p.2 :=
    (continuous_clamp.comp continuous_shrink).congr fun p => (hA p.1 p.2).symm
  have hAb : ∀ t, Function.Bijective (A t) := fun t => by
    refine ⟨fun z w h => ?_, fun w => ?_⟩
    · rw [hA, hA] at h
      exact val_injective (injective_shrink hχ t.2.1
        ((val_clamp (hle t z)).symm.trans ((congrArg val h).trans (val_clamp (hle t w)))))
    · obtain ⟨z, hz⟩ := exists_shrink_eq hχ t.2.1 t.2.2 w
      exact ⟨z, by rw [hA, hz, clamp_val]⟩
  refine ⟨fun t z => circleCone β t (A t z),
    Continuous.comp (g := fun p : I × SmoothDisc => circleCone β p.1 p.2)
      (f := fun p : I × SmoothDisc => (p.1, A p.1 p.2)) hc (continuous_fst.prodMk hAc),
    fun t => (hb t).comp (hAb t), fun z => ?_, fun z => ?_, fun t z hz => ?_⟩
  · show circleCone β 0 (A 0 z) = z
    rw [hA, Set.Icc.coe_zero, shrink, zero_smul, add_zero, clamp_val]
    refine val_injective ?_
    rw [val_circleCone hβ]
    rcases eq_or_ne z.val 0 with hz | hz
    · rw [hz, norm_zero, zero_smul]
    · rw [h0 _ (val_radial hz).2, (val_radial hz).1, smul_inv_smul₀ (norm_ne_zero_iff.2 hz)]
  · show circleCone β 1 (A 1 z) = ψ z
    rw [hA, Set.Icc.coe_one, shrink, inv_one, one_smul, one_smul,
      add_displacement χ z.norm_val_le, clamp_val, clamp_val, ← hC, hχd]
  · show circleCone β t (A t z) = β t z
    rw [hA, shrink_eq_self hχ t.2.1 (t.2.2.trans hz.ge), clamp_val, circleCone_of_norm β hz]

end Circle

section Straighten

variable {ψ : SmoothDisc ≃ₜ SmoothDisc}

/-- The horizontal coordinate on the way from a point to its image. -/
def mixX (ψ : SmoothDisc ≃ₜ SmoothDisc) (t : I) (z : SmoothDisc) : ℝ :=
  (1 - (t : ℝ)) * z.val 0 + t * (ψ z).val 0

lemma mixX_mem (t : I) (z : SmoothDisc) : mixX ψ t z ∈ Icc (-1 : ℝ) 1 :=
  convex_Icc (-1 : ℝ) 1 z.val_zero_mem_Icc (ψ z).val_zero_mem_Icc (sub_nonneg.2 t.2.2) t.2.1
    (sub_add_cancel 1 _)

/-- The point of the circle over `mixX`, on the side of the horizontal axis where the given point
lies. -/
def bend (ψ : SmoothDisc ≃ₜ SmoothDisc) (t : I) (z : SmoothDisc) : SmoothDisc :=
  if 0 ≤ z.val 1 then circlePoint 1 (mixX ψ t z) else circlePoint (-1) (mixX ψ t z)

lemma norm_bend (t : I) (z : SmoothDisc) : ‖(bend ψ t z).val‖ = 1 := by
  rw [bend]
  split_ifs <;> exact (val_circlePoint (by norm_num) (mixX_mem t z)).2

variable (hn : ∀ z : SmoothDisc, ‖z.val‖ = 1 → ‖(ψ z).val‖ = 1)
  (hs : ∀ s : ℝ, ∀ z : SmoothDisc, ‖z.val‖ = 1 → 0 < s * z.val 1 → 0 < s * (ψ z).val 1)
  (hfix : ∀ z ∈ squarePoints, ψ z = z)

include hfix in
lemma mixX_of_axis (t : I) {z : SmoothDisc} (hz : ‖z.val‖ = 1) (h : z.val 1 = 0) :
    mixX ψ t z = z.val 0 ∧ z.val 0 ^ 2 = 1 := by
  have h1 := (norm_eq_one_iff z).1 hz
  have h2 : z.val 0 ^ 2 = 1 := by rw [h] at h1; linarith
  refine ⟨?_, h2⟩
  have hmem : z ∈ squarePoints := by
    rcases sq_eq_one_iff.1 h2 with e | e
    · exact mem_squarePoints.2 (.inr (.inl (plane_ext (by simpa) (by simpa))))
    · exact mem_squarePoints.2 (.inl (plane_ext (by simpa) (by simpa)))
  rw [mixX, hfix z hmem]; ring

include hfix in
lemma bend_eq_circlePoint (t : I) {s : ℝ} (hs : s = 1 ∨ s = -1) {z : SmoothDisc}
    (hz : ‖z.val‖ = 1) (h : 0 ≤ s * z.val 1) : bend ψ t z = circlePoint s (mixX ψ t z) := by
  rcases eq_or_ne (z.val 1) 0 with h0 | h0
  · obtain ⟨he, h2⟩ := mixX_of_axis hfix t hz h0
    rw [bend, if_pos h0.ge, circlePoint, circlePoint, he, h2]
    simp
  · rcases hs with rfl | rfl
    · rw [bend, if_pos (by linarith)]
    · rw [bend, if_neg fun h' => h0 (le_antisymm (by linarith) h')]

include hn hs hfix in
lemma strictMonoOn_image {s : ℝ} (hs1 : s = 1 ∨ s = -1) :
    StrictMonoOn (fun x => (ψ (circlePoint s x)).val 0) (Icc (-1) 1) := by
  have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hc : Continuous fun x => (ψ (circlePoint s x)).val 0 :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_val).comp (ψ.continuous.comp
      (continuous_clamp.comp (continuous_planePoint continuous_id (by fun_prop))))
  have hend : ∀ x : ℝ, x ^ 2 = 1 → (ψ (circlePoint s x)).val 0 = x := fun x hx => by
    have hx' : x ∈ Icc (-1 : ℝ) 1 := by
      rcases sq_eq_one_iff.1 hx with rfl | rfl <;> norm_num
    have hv := (val_circlePoint hs2 hx').1
    have hm : circlePoint s x ∈ squarePoints := by
      rw [mem_squarePoints, hv, hx]
      rcases sq_eq_one_iff.1 hx with rfl | rfl <;> simp
    rw [hfix _ hm, hv]; rfl
  have hside : ∀ x ∈ Icc (-1 : ℝ) 1, 0 ≤ s * (ψ (circlePoint s x)).val 1 := fun x hx => by
    obtain ⟨hv, hn1⟩ := val_circlePoint hs2 hx
    rcases (Real.sqrt_nonneg (1 - x ^ 2)).eq_or_lt with h0 | h0
    · have hx2 : x ^ 2 = 1 := by
        have := Real.sqrt_eq_zero'.1 h0.symm; nlinarith [hx.1, hx.2]
      have hm : circlePoint s x ∈ squarePoints := by
        rw [mem_squarePoints, hv, hx2]
        rcases sq_eq_one_iff.1 hx2 with rfl | rfl <;> simp
      rw [hfix _ hm, hv, planePoint_one, ← h0]; simp
    · exact (hs s _ hn1 (by rw [hv, planePoint_one, ← mul_assoc, ← sq, hs2, one_mul]; exact h0)).le
  refine hc.continuousOn.strictMonoOn_of_injOn_Icc (by norm_num) ?_ fun x hx y hy h => ?_
  · rw [hend _ (by norm_num), hend _ (by norm_num)]; norm_num
  · have e : ψ (circlePoint s x) = ψ (circlePoint s y) := by
      rw [eq_circlePoint hs2 (hn _ (val_circlePoint hs2 hx).2) (hside x hx),
        eq_circlePoint hs2 (hn _ (val_circlePoint hs2 hy).2) (hside y hy)]
      exact congrArg (circlePoint s) h
    have := congrArg (fun z : SmoothDisc => z.val 0) (ψ.injective e)
    simpa [(val_circlePoint hs2 hx).1, (val_circlePoint hs2 hy).1] using this

include hn hs hfix in
lemma strictMonoOn_mixX (t : I) {s : ℝ} (hs1 : s = 1 ∨ s = -1) :
    StrictMonoOn (fun x => mixX ψ t (circlePoint s x)) (Icc (-1) 1) := by
  have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  intro x hx y hy hxy
  have h := strictMonoOn_image hn hs hfix hs1 hx hy hxy
  simp only [mixX, (val_circlePoint hs2 hx).1, (val_circlePoint hs2 hy).1, planePoint_zero]
  rcases t.2.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 t.2.2))
      (mul_lt_mul_of_pos_left h h0)

include hn hs hfix in
lemma bijOn_bend (t : I) : BijOn (bend ψ t) {z | ‖z.val‖ = 1} {z | ‖z.val‖ = 1} := by
  refine ⟨fun z _ => norm_bend t z, fun z hz w hw h => ?_, fun v hv => ?_⟩
  · have hsign : ∀ u : SmoothDisc, ‖u.val‖ = 1 → u.val 1 ≠ 0 →
        0 < u.val 1 * (bend ψ t u).val 1 := fun u hu hu0 => by
      obtain ⟨s, hs1, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * u.val 1 := by
        rcases lt_or_gt_of_ne hu0 with h | h
        · exact ⟨-1, .inr rfl, by linarith⟩
        · exact ⟨1, .inl rfl, by linarith⟩
      have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have hmono := strictMonoOn_mixX hn hs hfix t hs1
      have hu' := eq_circlePoint hs2 hu hpos.le
      have hx := u.val_zero_mem_Icc
      have h1 := (norm_eq_one_iff u).1 hu
      have hne : u.val 0 ^ 2 ≠ 1 := fun e => hu0 (by nlinarith)
      have hax : ∀ x : ℝ, x ^ 2 = 1 → mixX ψ t (circlePoint s x) = x := fun x hx2 => by
        have hx' : x ∈ Icc (-1 : ℝ) 1 := by
          rcases sq_eq_one_iff.1 hx2 with rfl | rfl <;> norm_num
        have hv := val_circlePoint hs2 hx'
        rw [(mixX_of_axis hfix t hv.2 (by rw [hv.1, hx2]; simp)).1, hv.1, planePoint_zero]
      have hl : -1 < mixX ψ t u := by
        have := hmono (left_mem_Icc.2 (by norm_num)) hx
          (lt_of_le_of_ne hx.1 fun e => hne (by rw [← e]; norm_num))
        simpa [← hu', hax] using this
      have hr : mixX ψ t u < 1 := by
        have := hmono hx (right_mem_Icc.2 (by norm_num))
          (lt_of_le_of_ne hx.2 fun e => hne (by rw [e]; norm_num))
        simpa [← hu', hax] using this
      rw [bend_eq_circlePoint hfix t hs1 hu hpos.le, (val_circlePoint hs2 (mixX_mem t u)).1,
        planePoint_one, ← mul_assoc, mul_comm (u.val 1)]
      exact mul_pos hpos (Real.sqrt_pos.2 (by nlinarith))
    obtain ⟨s, hs1, hz1, hw1⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * z.val 1 ∧
        0 ≤ s * w.val 1 := by
      by_contra hc
      push Not at hc
      have hp := hc 1 (.inl rfl)
      have hm := hc (-1) (.inr rfl)
      have hz0 : z.val 1 ≠ 0 := fun e => by
        rcases le_total 0 (w.val 1) with h' | h'
        · linarith [hp (by linarith)]
        · linarith [hm (by linarith)]
      have hw0 : w.val 1 ≠ 0 := fun e => by
        rcases le_total 0 (z.val 1) with h' | h'
        · linarith [hp (by linarith)]
        · linarith [hm (by linarith)]
      have a := hsign z hz hz0
      have b := hsign w hw hw0
      rw [← h] at b
      rcases lt_or_gt_of_ne hz0 with h' | h'
      · nlinarith [hm (by linarith)]
      · nlinarith [hp (by linarith)]
    have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    rw [bend_eq_circlePoint hfix t hs1 hz hz1, bend_eq_circlePoint hfix t hs1 hw hw1] at h
    have he := congrArg (fun z : SmoothDisc => z.val 0) h
    simp only [(val_circlePoint hs2 (mixX_mem t _)).1, planePoint_zero] at he
    rw [eq_circlePoint hs2 hz hz1, eq_circlePoint hs2 hw hw1] at he ⊢
    rw [(strictMonoOn_mixX hn hs hfix t hs1).injOn z.val_zero_mem_Icc w.val_zero_mem_Icc he]
  · obtain ⟨s, hs1, hv1⟩ := exists_sign (v.val 1)
    have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have hc : Continuous fun x => mixX ψ t (circlePoint s x) := by
      have hp : Continuous fun x => circlePoint s x :=
        continuous_clamp.comp (continuous_planePoint continuous_id (by fun_prop))
      have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_val
      exact (continuous_const.mul (h0.comp hp)).add
        (continuous_const.mul (h0.comp (ψ.continuous.comp hp)))
    have hax : ∀ x : ℝ, x ^ 2 = 1 → x ∈ Icc (-1 : ℝ) 1 →
        mixX ψ t (circlePoint s x) = x := fun x hx2 hx' => by
      have hv := val_circlePoint hs2 hx'
      rw [(mixX_of_axis hfix t hv.2 (by rw [hv.1, hx2]; simp)).1, hv.1, planePoint_zero]
    obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
      (show v.val 0 ∈ Icc (mixX ψ t (circlePoint s (-1))) (mixX ψ t (circlePoint s 1)) by
        rw [hax _ (by norm_num) (by norm_num), hax _ (by norm_num) (by norm_num)]
        exact v.val_zero_mem_Icc)
    refine ⟨circlePoint s x, (val_circlePoint hs2 hx).2, ?_⟩
    replace hxe : mixX ψ t (circlePoint s x) = v.val 0 := hxe
    rw [bend_eq_circlePoint hfix t hs1 (val_circlePoint hs2 hx).2, hxe,
      ← eq_circlePoint hs2 hv hv1]
    rw [(val_circlePoint hs2 hx).1, planePoint_one, ← mul_assoc, ← sq, hs2, one_mul]
    exact Real.sqrt_nonneg _

include hfix in
lemma continuousOn_bend :
    ContinuousOn (fun p : I × SmoothDisc => bend ψ p.1 p.2) {p | ‖p.2.val‖ = 1} := by
  have h1 : Continuous fun p : I × SmoothDisc => p.2.val 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_val.comp continuous_snd)
  have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_val
  have hm : Continuous fun p : I × SmoothDisc => mixX ψ p.1 p.2 := by
    have ht : Continuous fun p : I × SmoothDisc => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).mul (h0.comp continuous_snd)).add
      (ht.mul (h0.comp (ψ.continuous.comp continuous_snd)))
  have hcp : ∀ s : ℝ, Continuous fun p : I × SmoothDisc => circlePoint s (mixX ψ p.1 p.2) :=
    fun s => continuous_clamp.comp (continuous_planePoint hm (by fun_prop))
  rw [continuousOn_iff_continuous_domRestrict]
  refine (((hcp 1).comp continuous_subtype_val).if_le ((hcp (-1)).comp continuous_subtype_val)
    (continuous_const (y := (0 : ℝ))) (h1.comp continuous_subtype_val) ?_).congr fun p => ?_
  · rintro ⟨⟨t, z⟩, hz⟩ e
    simp only [Function.comp_apply] at e ⊢
    have := bend_eq_circlePoint hfix t (.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) hz
      (by rw [← e]; simp)
    rw [← this, bend, if_pos e.le]
  · rfl

include hfix in
lemma bend_zero {z : SmoothDisc} (hz : ‖z.val‖ = 1) : bend ψ 0 z = z := by
  obtain ⟨s, hs1, hz1⟩ := exists_sign (z.val 1)
  rw [bend_eq_circlePoint hfix 0 hs1 hz hz1, show mixX ψ 0 z = z.val 0 by simp [mixX],
    ← eq_circlePoint (by rcases hs1 with rfl | rfl <;> norm_num) hz hz1]

include hn hs hfix in
lemma bend_one {z : SmoothDisc} (hz : ‖z.val‖ = 1) : bend ψ 1 z = ψ z := by
  obtain ⟨s, hs1, hz1⟩ := exists_sign (z.val 1)
  have hs2 : s ^ 2 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  rw [bend_eq_circlePoint hfix 1 hs1 hz hz1, show mixX ψ 1 z = (ψ z).val 0 by simp [mixX]]
  refine (eq_circlePoint hs2 (hn z hz) ?_).symm
  rcases hz1.eq_or_lt with h | h
  · have h0 : z.val 1 = 0 := by rcases hs1 with rfl | rfl <;> linarith
    obtain ⟨he, h2⟩ := mixX_of_axis hfix 1 hz h0
    have h3 := (norm_eq_one_iff _).1 (hn z hz)
    rw [show (ψ z).val 0 = z.val 0 by simpa [mixX] using he, h2] at h3
    rw [show (ψ z).val 1 = 0 by simpa using h3, mul_zero]
  · exact (hs s z hz h).le

omit ψ in
lemma norm_of_mem_squarePoints {p : SmoothDisc} (hp : p ∈ squarePoints) : ‖p.val‖ = 1 := by
  rw [norm_eq_one_iff]
  rcases mem_squarePoints.1 hp with h | h | h | h <;> simp [h]

include hfix in
lemma bend_of_mem (t : I) {p : SmoothDisc} (hp : p ∈ squarePoints) : bend ψ t p = p := by
  have hn' := norm_of_mem_squarePoints hp
  obtain ⟨s, hs1, hz1⟩ := exists_sign (p.val 1)
  rw [bend_eq_circlePoint hfix t hs1 hn' hz1, mixX, hfix p hp, ← add_mul,
    sub_add_cancel, one_mul,
    ← eq_circlePoint (by rcases hs1 with rfl | rfl <;> norm_num) hn' hz1]

include hn hs hfix in
/-- A homeomorphism of the disc that fixes the four marked points of the square and respects the
two halves of the circle is isotopic to the identity relative to the marked points. -/
theorem isIsotopicToId_of_halves :
    MarkedSurface.IsIsotopicToId (S := discSurface squarePoints) ψ := by
  obtain ⟨Φ, hc, hb, h0, h1, hΦ⟩ := exists_isotopy_of_circle (β := bend ψ) (continuousOn_bend hfix)
    (bijOn_bend hn hs hfix) (fun z hz => bend_zero hfix hz) (ψ := ψ)
    fun z hz => bend_one hn hs hfix hz
  exact MarkedSurface.isIsotopicToId_of_bijective (S := discSurface squarePoints) Φ hc hb h0 h1
    fun t p hp => (hΦ t p (norm_of_mem_squarePoints hp)).trans (bend_of_mem hfix t hp)

end Straighten

/-- The open quarter of the circle in the quadrant with signs `a` and `b`. -/
def quarterSide (a b : ℝ) : Set SmoothDisc :=
  {z | z.val 0 ^ 2 + z.val 1 ^ 2 = 1 ∧ 0 < a * z.val 0 ∧ 0 < b * z.val 1}

lemma closure_quarterSide {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    closure (quarterSide a b) = {z | ‖z.val‖ = 1 ∧ 0 ≤ a * z.val 0 ∧ 0 ≤ b * z.val 1} := by
  have h0 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_val
  have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_val
  refine subset_antisymm (closure_minimal (fun z hz =>
    ⟨(norm_eq_one_iff z).2 hz.1, hz.2.1.le, hz.2.2.le⟩) ?_) fun z hz => ?_
  · exact (isClosed_eq continuous_val.norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_const.mul h0)).inter
        (isClosed_le continuous_const (continuous_const.mul h1)))
  · obtain ⟨hz, hza, hzb⟩ := hz
    set d := planePoint a b
    have hz1 : z.val ≠ 0 := norm_ne_zero_iff.1 (by rw [hz]; norm_num)
    have ht : Tendsto (fun e : ℝ => clamp (‖z.val + e • d‖⁻¹ • (z.val + e • d))) (𝓝[>] 0)
        (𝓝 z) := by
      have hc : ContinuousAt (fun e : ℝ => clamp (‖z.val + e • d‖⁻¹ • (z.val + e • d))) 0 := by
        refine continuous_clamp.continuousAt.comp ?_
        have : ContinuousAt (fun e : ℝ => z.val + e • d) 0 := by fun_prop
        exact (this.norm.inv₀ (by simpa using hz1)).smul this
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hz, clamp_val] using this
    refine mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun e he => ?_)
    have he' : (0 : ℝ) < e := he
    have hpa : 0 < a * (z.val + e • d) 0 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, d, planePoint_zero, smul_eq_mul]
      nlinarith [mul_pos he' (mul_self_pos.2 ha)]
    have hpb : 0 < b * (z.val + e • d) 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, d, planePoint_one, smul_eq_mul]
      nlinarith [mul_pos he' (mul_self_pos.2 hb)]
    have hne : z.val + e • d ≠ 0 := fun h => by rw [h] at hpa; simp at hpa
    have hn : ‖‖z.val + e • d‖⁻¹ • (z.val + e • d)‖ = 1 := norm_smul_inv_norm hne
    have hp : 0 < ‖z.val + e • d‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hne)
    refine ⟨by rw [← norm_sq_plane, val_clamp hn.le, hn, one_pow], ?_, ?_⟩ <;>
      rw [val_clamp hn.le, PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    exacts [mul_pos hp hpa, mul_pos hp hpb]

lemma squareSide_eq_quarterSide : squareSide 1 = quarterSide 1 1 ∧
    squareSide 2 = quarterSide (-1) 1 ∧ squareSide 3 = quarterSide (-1) (-1) ∧
      squareSide 4 = quarterSide 1 (-1) := by
  simp [squareSide, quarterSide]

/-- A homeomorphism of the square that keeps each of its sides and permutes its corners is isotopic
to the identity relative to the corners. -/
theorem isIsotopicToId_of_image_squareSide {ψ : SmoothDisc ≃ₜ SmoothDisc}
    (hm : ψ '' (squarePoints : Set SmoothDisc) = squarePoints)
    (hψ : ∀ i : Fin 5, i ≠ 0 → ψ '' squareSide i = squareSide i) :
    MarkedSurface.IsIsotopicToId (S := discSurface squarePoints) ψ := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := squareSide_eq_quarterSide
  have hcl : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → ∀ z : SmoothDisc, ‖z.val‖ = 1 →
      0 ≤ a * z.val 0 → 0 ≤ b * z.val 1 → 0 ≤ a * (ψ z).val 0 ∧ 0 ≤ b * (ψ z).val 1 := by
    intro a b ha hb z hz hza hzb
    have hq : ψ '' quarterSide a b = quarterSide a b := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [e₁ ▸ hψ 1 (by decide), e₄ ▸ hψ 4 (by decide), e₂ ▸ hψ 2 (by decide),
        e₃ ▸ hψ 3 (by decide)]
    have hc := closure_quarterSide (a := a) (b := b) (by rcases ha with rfl | rfl <;> norm_num)
      (by rcases hb with rfl | rfl <;> norm_num)
    have : ψ z ∈ ψ '' closure (quarterSide a b) :=
      mem_image_of_mem ψ (by rw [hc]; exact ⟨hz, hza, hzb⟩)
    rw [ψ.image_closure, hq, hc] at this
    exact this.2
  have hp : ∀ p ∈ squarePoints, ψ p = p := fun p hp => by
    have hn := norm_of_mem_squarePoints hp
    refine val_injective ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := And.intro (hcl 1 1 (.inl rfl) (.inl rfl) p hn)
      (And.intro (hcl 1 (-1) (.inl rfl) (.inr rfl) p hn)
        (And.intro (hcl (-1) 1 (.inr rfl) (.inl rfl) p hn)
          (hcl (-1) (-1) (.inr rfl) (.inr rfl) p hn)))
    rcases mem_squarePoints.1 hp with h | h | h | h <;>
      rcases mem_squarePoints.1 (hm.subset (mem_image_of_mem ψ hp)) with h' | h' | h' | h' <;>
        first
        | exact h'.trans h.symm
        | (revert h₁ h₂ h₃ h₄; norm_num [h, h'])
  have hside : ∀ z : SmoothDisc, ‖z.val‖ = 1 → z ∈ squarePoints ∨
      ∃ i : Fin 5, i ≠ 0 ∧ z ∈ squareSide i := fun z hz =>
    mem_squareSide_boundary z ((norm_eq_one_iff z).1 hz)
  refine isIsotopicToId_of_halves (fun z hz => ?_) (fun s z hz hsz => ?_) hp
  · rcases hside z hz with h | ⟨i, hi, h⟩
    · rwa [hp z h]
    · have := (hψ i hi).subset (mem_image_of_mem ψ h)
      rw [norm_eq_one_iff]
      fin_cases i <;> first | exact absurd rfl hi | exact this.1
  · rcases hside z hz with h | ⟨i, hi, h⟩
    · rwa [hp z h]
    · have := (hψ i hi).subset (mem_image_of_mem ψ h)
      fin_cases i <;> simp [squareSide] at this h hi <;> nlinarith [this.2.2, h.2.2]

end SmoothDisc

end Canon
