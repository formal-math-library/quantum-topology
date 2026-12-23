/-
A homeomorphism of the plane that preserves the unit circle is isotopic, on the one-point
compactification, to one that fixes the circle pointwise, up to a complex conjugation.
-/
import Canon.Lemmas.Topology.SphereMappingClass.Extension
import Canon.Lemmas.Topology.TorusUntwist
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Homeomorphisms of the plane that preserve the unit circle

A homeomorphism `g` of the plane that maps the unit circle onto itself restricts to a
homeomorphism `θ` of the circle, of degree `1` or `-1`.  If the degree is `1`, the inverse of `θ`
has a strictly increasing lift `F` to the real line that commutes with the translations by the
multiples of `2π`; the convex combinations `(1 - s) t + s F t` cover homeomorphisms of the
circle that join the identity to the inverse of `θ`, and their radial extensions
`r ζ ↦ r θₛ ζ` are homeomorphisms of the plane that preserve the norm.  Such a family extends
to an isotopy of the one-point compactification, and following `g` by its last stage gives a
homeomorphism that fixes every point of the circle.  If the degree is `-1`, the same applies to
`g` after the complex conjugation.

## Main statements

* `Circle.exists_radial_extension`: the radial extensions of the maps `ζ ↦ ζ exp (i s δ ζ)` of
  the circle, when these are bijections, form a continuous family of homeomorphisms of the
  plane that preserve the norm.
* `Circle.exists_norm_preserving_isotopy`: a homeomorphism of the circle of degree `1` extends to
  the last stage of an isotopy of the plane that starts at the identity and preserves the norm.
* `Circle.exists_isotopicB_refl_onePointCongr`: a homeomorphism of the circle of degree `1` is
  the restriction of a homeomorphism of the plane whose extension to the one-point
  compactification is isotopic to the identity.
* `Homeomorph.exists_isotopicB_fix_sphere`: a homeomorphism of the plane that maps the unit
  circle onto itself is isotopic, on the one-point compactification, to one that fixes every
  point of the circle, or to such a homeomorphism after the complex conjugation.
-/

open Metric Topology unitInterval

namespace Circle

/-- The displacement `F t - t` of a continuous function of the real line that commutes with the
translations by the integer multiples of `2π` is a continuous function on the circle. -/
theorem exists_displacement {F : ℝ → ℝ} (hF : Continuous F)
    (hshift : ∀ (t : ℝ) (k : ℤ), F (t + k * (2 * Real.pi)) = F t + k * (2 * Real.pi)) :
    ∃ δ : C(Circle, ℝ), ∀ t, δ (Circle.exp t) = F t - t := by
  let G : C(ℝ, ℝ) := ⟨fun t => F t - t, by fun_prop⟩
  have hfac : Function.FactorsThrough G Circle.exp := by
    intro a b hab
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hab
    change F _ - _ = F _ - _
    rw [hshift]
    ring
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  exact ⟨hq.lift G hfac, fun t => congrArg (fun k : C(ℝ, ℝ) => k t) (hq.lift_comp G hfac)⟩

/-- The direction `exp (i arg z)` of a nonzero complex number `z` is `z / ‖z‖`. -/
theorem coe_exp_arg {z : ℂ} (hz : z ≠ 0) : (Circle.exp z.arg : ℂ) = z / ‖z‖ := by
  have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  rw [eq_div_iff hz', mul_comm, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

/-- The direction of a nonzero complex number is turned by multiplication with a number of the
unit circle. -/
theorem exp_arg_mul_coe {z : ℂ} (hz : z ≠ 0) (ζ : Circle) :
    Circle.exp (z * ζ).arg = Circle.exp z.arg * ζ := by
  apply Circle.ext
  rw [coe_exp_arg (mul_ne_zero hz ζ.coe_ne_zero), Circle.coe_mul, coe_exp_arg hz, norm_mul,
    ζ.norm_coe, mul_one, div_mul_eq_mul_div]

/-- The direction of a positive multiple of a number of the unit circle. -/
theorem exp_arg_ofReal_mul_coe {r : ℝ} (hr : 0 < r) (ζ : Circle) :
    Circle.exp ((r : ℂ) * ζ).arg = ζ := by
  rw [Complex.arg_real_mul _ hr, Circle.exp_arg]

/-- The direction of a complex number depends continuously on it away from the origin. -/
theorem continuousAt_exp_arg {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun w : ℂ => Circle.exp w.arg) z := by
  have hind : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
  refine hind.continuousAt_iff.2 ?_
  have h1 : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (by exact_mod_cast norm_ne_zero_iff.2 hz)
  refine h1.congr ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  exact (coe_exp_arg hw).symm

/-- A continuous bijection of a proper normed space that preserves the norm is a
homeomorphism: it is a proper map. -/
theorem _root_.isHomeomorph_of_bijective_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {f : E → E} (hc : Continuous f) (hb : Function.Bijective f)
    (hn : ∀ z, ‖f z‖ = ‖z‖) : IsHomeomorph f := by
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hc, ?_, hb⟩
  refine (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hc) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun z hz => ?_
  have h1 := hR hz
  rw [mem_closedBall_zero_iff] at h1 ⊢
  rwa [← hn]

/-- **Coning off an isotopy of the circle.**  Let `δ` be a continuous real function on the
circle such that every map `ζ ↦ ζ exp (i s δ ζ)`, `0 ≤ s ≤ 1`, is a bijection of the circle.
Then the maps `r ζ ↦ r ζ exp (i s δ ζ)` are homeomorphisms of the plane that preserve the norm
and depend continuously on `s`. -/
theorem exists_radial_extension (δ : C(Circle, ℝ))
    (hbij : ∀ s : I, Function.Bijective fun ζ : Circle => ζ * Circle.exp (s * δ ζ)) :
    ∃ H : C(I × ℂ, ℂ), (∀ z, H (0, z) = z) ∧ (∀ (s : I) (z : ℂ), ‖H (s, z)‖ = ‖z‖) ∧
      (∀ s : I, IsHomeomorph fun z => H (s, z)) ∧
      ∀ (s : I) (ζ : Circle), H (s, ζ) = ζ * Circle.exp (s * δ ζ) := by
  let h : I × ℂ → ℂ := fun p => p.2 * (Circle.exp (p.1 * δ (Circle.exp p.2.arg)) : ℂ)
  have hnorm : ∀ p, ‖h p‖ = ‖p.2‖ := fun p => by
    simp only [h]
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hcont : Continuous h := by
    rw [continuous_iff_continuousAt]
    rintro ⟨s, z⟩
    by_cases hz : z = 0
    · subst hz
      have h0 : h (s, 0) = 0 := by simp [h]
      rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [hnorm]
      have h1 : Filter.Tendsto (fun p : I × ℂ => ‖p.2‖) (𝓝 (s, 0)) (𝓝 ‖(0 : ℂ)‖) :=
        continuous_snd.norm.continuousAt
      simpa using h1
    · have h1 : ContinuousAt (fun p : I × ℂ => Circle.exp p.2.arg) (s, z) :=
        ContinuousAt.comp (f := Prod.snd) (continuousAt_exp_arg hz) continuousAt_snd
      have h2 : ContinuousAt
          (fun p : I × ℂ => Circle.exp (p.1 * δ (Circle.exp p.2.arg))) (s, z) :=
        Circle.exp.continuous.continuousAt.comp
          ((continuous_subtype_val.comp continuous_fst).continuousAt.mul
            (δ.continuous.continuousAt.comp h1))
      exact continuousAt_snd.mul (continuous_subtype_val.continuousAt.comp h2)
  -- the direction of the image of a nonzero point
  have hdir : ∀ (s : I) (z : ℂ), z ≠ 0 → Circle.exp (h (s, z)).arg =
      Circle.exp z.arg * Circle.exp (s * δ (Circle.exp z.arg)) := fun s z hz =>
    exp_arg_mul_coe hz _
  have hinj : ∀ s : I, Function.Injective fun z => h (s, z) := by
    intro s z w hzw
    have hn : ‖z‖ = ‖w‖ := by rw [← hnorm (s, z), ← hnorm (s, w)]; exact congrArg norm hzw
    by_cases hz : z = 0
    · rw [hz, norm_zero] at hn
      rw [hz, norm_eq_zero.1 hn.symm]
    · have hw : w ≠ 0 := fun hw => hz (norm_eq_zero.1 (by rw [hn, hw, norm_zero]))
      have h1 : Circle.exp z.arg = Circle.exp w.arg := by
        apply (hbij s).1
        change Circle.exp z.arg * Circle.exp (s * δ (Circle.exp z.arg)) =
          Circle.exp w.arg * Circle.exp (s * δ (Circle.exp w.arg))
        rw [← hdir s z hz, ← hdir s w hw]
        exact congrArg (fun u : ℂ => Circle.exp u.arg) hzw
      rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, hn,
        ← Circle.coe_exp, ← Circle.coe_exp, h1]
  have hsurj : ∀ s : I, Function.Surjective fun z => h (s, z) := by
    intro s w
    by_cases hw : w = 0
    · exact ⟨0, by simp [h, hw]⟩
    · obtain ⟨ζ, hζ⟩ := (hbij s).2 (Circle.exp w.arg)
      have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine ⟨(‖w‖ : ℂ) * ζ, ?_⟩
      change (‖w‖ : ℂ) * ζ * (Circle.exp (s * δ (Circle.exp ((‖w‖ : ℂ) * ζ).arg)) : ℂ) = w
      rw [exp_arg_ofReal_mul_coe hpos, mul_assoc, ← Circle.coe_mul]
      change (‖w‖ : ℂ) * ((fun ζ : Circle => ζ * Circle.exp (s * δ ζ)) ζ : Circle) = w
      rw [hζ, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨⟨h, hcont⟩, fun z => ?_, fun s z => hnorm (s, z), fun s => ?_, fun s ζ => ?_⟩
  · simp [h]
  · exact isHomeomorph_of_bijective_of_norm_eq (hcont.comp (Continuous.prodMk_right s))
      ⟨hinj s, hsurj s⟩ fun z => hnorm (s, z)
  · change (ζ : ℂ) * (Circle.exp (s * δ (Circle.exp (ζ : ℂ).arg)) : ℂ) = _
    rw [Circle.exp_arg]

/-- **The radial isotopy to a homeomorphism of the circle of degree one.**  For a homeomorphism
`θ` of the circle of degree `1` the radial extensions of the homeomorphisms covered by the convex
combinations `(1 - s) t + s F t` of the identity and the strictly increasing lift `F` of `θ` join
the identity of the plane to an extension of `θ` by homeomorphisms that preserve the norm. -/
theorem exists_norm_preserving_isotopy (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ H : C(I × ℂ, ℂ), (∀ z, H (0, z) = z) ∧ (∀ (s : I) (z : ℂ), ‖H (s, z)‖ = ‖z‖) ∧
      (∀ s : I, IsHomeomorph fun z => H (s, z)) ∧ ∀ ζ : Circle, H (1, ζ) = θ ζ := by
  obtain ⟨F, hFc, hFm, hF, hshift⟩ := exists_strictMono_lift θ hθ
  obtain ⟨δ, hδ⟩ := exists_displacement hFc hshift
  have key : ∀ (s : I) (t : ℝ), Circle.exp t * Circle.exp (s * δ (Circle.exp t)) =
      Circle.exp ((1 - s) * t + s * F t) := by
    intro s t
    rw [hδ, ← Circle.exp_add]
    congr 1
    ring
  have hbij : ∀ s : I, Function.Bijective fun ζ : Circle => ζ * Circle.exp (s * δ ζ) := by
    intro s
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hmono : StrictMono fun t : ℝ => (1 - s) * t + s * F t := by
      intro x y hxy
      have h1 : F x < F y := hFm hxy
      have h2 : (s : ℝ) * F x ≤ s * F y := mul_le_mul_of_nonneg_left h1.le hs0
      have h3 : (1 - (s : ℝ)) * x ≤ (1 - s) * y :=
        mul_le_mul_of_nonneg_left hxy.le (by linarith)
      rcases hs0.eq_or_lt with h0 | h0
      · simp only [← h0]
        linarith
      · have h4 : (s : ℝ) * F x < s * F y := mul_lt_mul_of_pos_left h1 h0
        simp only
        linarith
    have hsh : ∀ (t : ℝ) (k : ℤ), (1 - s) * (t + k * (2 * Real.pi)) +
        s * F (t + k * (2 * Real.pi)) = (1 - s) * t + s * F t + k * (2 * Real.pi) := by
      intro t k
      rw [hshift]
      ring
    have hsurj := surjective_of_add_int_mul_two_pi
      (G := fun t : ℝ => (1 - s) * t + s * F t) (by fun_prop) hsh
    constructor
    · intro ζ ξ hζξ
      obtain ⟨x, rfl⟩ := Circle.exp_surjective ζ
      obtain ⟨y, rfl⟩ := Circle.exp_surjective ξ
      simp only at hζξ
      rw [key, key] at hζξ
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hζξ
      have hxy : x = y + m * (2 * Real.pi) := hmono.injective (hm.trans (hsh y m).symm)
      rw [hxy, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    · intro ξ
      obtain ⟨y, rfl⟩ := Circle.exp_surjective ξ
      obtain ⟨x, hx⟩ := hsurj y
      refine ⟨Circle.exp x, ?_⟩
      simp only
      rw [key]
      exact congrArg Circle.exp hx
  obtain ⟨H, H0, Hnorm, Hhom, Hcirc⟩ := exists_radial_extension δ hbij
  refine ⟨H, H0, Hnorm, Hhom, fun ζ => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
  rw [Hcirc, ← Circle.coe_mul, key, ← hF]
  simp

/-- **The cone of a homeomorphism of the circle of degree one.**  A homeomorphism `θ` of the
circle of degree `1` is the restriction of a homeomorphism of the plane that is isotopic to the
identity on the one-point compactification: the last stage of
`Circle.exists_norm_preserving_isotopy`. -/
theorem exists_isotopicB_refl_onePointCongr (θ : Circle ≃ₜ Circle)
    (hθ : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ c : ℂ ≃ₜ ℂ, (∀ ζ : Circle, c ζ = θ ζ) ∧
      (Homeomorph.refl ℂ).onePointCongr.IsotopicB c.onePointCongr := by
  obtain ⟨H, H0, Hnorm, Hhom, H1⟩ := exists_norm_preserving_isotopy θ hθ
  exact ⟨(Hhom 1).homeomorph _, H1,
    Homeomorph.isotopicB_onePointCongr_of_proper _ _ H H0 (fun z => rfl) Hhom
      fun R => ⟨R, fun t z hz => by rw [Hnorm]; exact hz⟩⟩

end Circle

namespace Homeomorph

/-- A homeomorphism of the plane that maps the unit circle onto itself restricts to a
homeomorphism of the circle. -/
theorem exists_circle_restriction (g : ℂ ≃ₜ ℂ) (hg : g '' sphere 0 1 = sphere 0 1) :
    ∃ θ : Circle ≃ₜ Circle, ∀ ζ : Circle, (θ ζ : ℂ) = g ζ := by
  have h1 : ∀ ζ : Circle, g ζ ∈ Submonoid.unitSphere ℂ := fun ζ =>
    show g ζ ∈ sphere (0 : ℂ) 1 from
      hg ▸ Set.mem_image_of_mem g (mem_sphere_zero_iff_norm.2 ζ.norm_coe)
  have h2 : ∀ ζ : Circle, g.symm ζ ∈ Submonoid.unitSphere ℂ := fun ζ => by
    have h3 : (ζ : ℂ) ∈ g '' sphere 0 1 := hg.symm ▸ mem_sphere_zero_iff_norm.2 ζ.norm_coe
    obtain ⟨w, hw, hwζ⟩ := h3
    rw [← hwζ, g.symm_apply_apply]
    exact hw
  exact ⟨{ toFun := fun ζ => ⟨g ζ, h1 ζ⟩
           invFun := fun ζ => ⟨g.symm ζ, h2 ζ⟩
           left_inv := fun ζ => Circle.ext (g.symm_apply_apply _)
           right_inv := fun ζ => Circle.ext (g.apply_symm_apply _)
           continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (g.symm.continuous.comp continuous_subtype_val).subtype_mk _ },
    fun ζ => rfl⟩

/-- A homeomorphism of the plane whose restriction to the unit circle is a homeomorphism of
degree `1` is isotopic, on the one-point compactification, to a homeomorphism of the plane that
fixes every point of the unit circle: compose with the cone of the inverse of the restriction. -/
theorem exists_isotopicB_fix_sphere_of_degree_eq_one (g : ℂ ≃ₜ ℂ) (θ : Circle ≃ₜ Circle)
    (hθ : ∀ ζ : Circle, (θ ζ : ℂ) = g ζ) (hdeg : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ g' : ℂ ≃ₜ ℂ, (∀ z ∈ sphere (0 : ℂ) 1, g' z = z) ∧
      g.onePointCongr.IsotopicB g'.onePointCongr := by
  have hsymm : Circle.degree (θ.symm : C(Circle, Circle)) = 1 := by
    have h : Circle.degree (θ : C(Circle, Circle)) *
        Circle.degree (θ.symm : C(Circle, Circle)) = 1 := by
      rw [← Circle.degree_comp]
      have e : (θ : C(Circle, Circle)).comp (θ.symm : C(Circle, Circle)) =
          ContinuousMap.id Circle := by
        ext z
        simp
      rw [e, Circle.degree_id]
    rwa [hdeg, one_mul] at h
  obtain ⟨c, hc, hiso⟩ := Circle.exists_isotopicB_refl_onePointCongr θ.symm hsymm
  refine ⟨g.trans c, fun z hz => ?_, ?_⟩
  · obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ) = z := ⟨⟨z, hz⟩, rfl⟩
    have h1 := hc (θ ζ)
    rw [hθ, θ.symm_apply_apply] at h1
    exact h1
  · have h1 := (IsotopicB.refl g.onePointCongr).trans_homeomorph hiso
    have h2 : g.onePointCongr.trans (Homeomorph.refl ℂ).onePointCongr = g.onePointCongr := by
      ext x
      induction x using OnePoint.rec <;> rfl
    have h3 : g.onePointCongr.trans c.onePointCongr = (g.trans c).onePointCongr := by
      ext x
      induction x using OnePoint.rec <;> rfl
    rwa [h2, h3] at h1

/-- **Homeomorphisms of the plane that preserve the unit circle.**  A homeomorphism of the plane
that maps the unit circle onto itself is isotopic, on the one-point compactification, to a
homeomorphism `g'` that fixes every point of the unit circle, or to `g'` after the complex
conjugation: the restriction to the circle has degree `1` or `-1`, and in the second case the
composite with the conjugation has degree `1`. -/
theorem exists_isotopicB_fix_sphere (g : ℂ ≃ₜ ℂ) (hg : g '' sphere 0 1 = sphere 0 1) :
    ∃ g' : ℂ ≃ₜ ℂ, (∀ z ∈ sphere (0 : ℂ) 1, g' z = z) ∧
      (g.onePointCongr.IsotopicB g'.onePointCongr ∨
        g.onePointCongr.IsotopicB (Complex.conjCLE.toHomeomorph.trans g').onePointCongr) := by
  obtain ⟨θ, hθ⟩ := exists_circle_restriction g hg
  rcases Circle.degree_homeomorph θ with hdeg | hdeg
  · obtain ⟨g', h1, h2⟩ := exists_isotopicB_fix_sphere_of_degree_eq_one g θ hθ hdeg
    exact ⟨g', h1, Or.inl h2⟩
  · have hinv : Circle.degree (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) :
        C(Circle, Circle)) = 1 := by
      have e : (((Homeomorph.inv Circle).trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
          (θ : C(Circle, Circle)).comp
            ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
        ext z
        simp
      rw [e, Circle.degree_comp, hdeg, Circle.degree_zpow]
      norm_num
    obtain ⟨g', h1, h2⟩ := exists_isotopicB_fix_sphere_of_degree_eq_one
      (Complex.conjCLE.toHomeomorph.trans g) ((Homeomorph.inv Circle).trans θ)
      (fun ζ => by
        change (θ ζ⁻¹ : ℂ) = g (Complex.conjCLE (ζ : ℂ))
        rw [hθ, Circle.coe_inv_eq_conj]
        rfl) hinv
    refine ⟨g', h1, Or.inr ?_⟩
    have h3 := (IsotopicB.refl Complex.conjCLE.toHomeomorph.onePointCongr).trans_homeomorph h2
    have h4 : Complex.conjCLE.toHomeomorph.onePointCongr.trans
        (Complex.conjCLE.toHomeomorph.trans g).onePointCongr = g.onePointCongr := by
      ext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        change ((g (Complex.conjCLE (Complex.conjCLE z)) : ℂ) : OnePoint ℂ) = (g z : ℂ)
        simp
    have h5 : Complex.conjCLE.toHomeomorph.onePointCongr.trans g'.onePointCongr =
        (Complex.conjCLE.toHomeomorph.trans g').onePointCongr := by
      ext x
      induction x using OnePoint.rec <;> rfl
    rwa [h4, h5] at h3

end Homeomorph
