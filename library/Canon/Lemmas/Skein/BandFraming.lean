/-
The planar band along a round circle and the once-twisted band along the same circle are not
carried into each other by a homeomorphism of space.
-/
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Canon.Lemmas.Topology.AnnulusEdges
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two bands along one circle

The unknot `FramedLink.unknot` is a planar band along a round circle. `BandFraming.twistedUnknot`
has the same core and makes one full turn about it. No homeomorphism of `ℝ × ℝ × ℝ` carries one
ribbon onto the other (`BandFraming.not_exists_homeomorph_image_ribbon`).

The invariant is elementary. A homeomorphism between two embedded annuli maps edges to edges
(`AnnulusCore.exists_boundary_lifts`). Each edge of the planar band shrinks to a point in the
complement of the other edge. The upper edge of the twisted band does not: the function
`BandFraming.lowerEdgeCoord` vanishes only on the lower edge, and on the upper edge it winds
once about `0`.
-/

open Set Real unitInterval

noncomputable section

namespace BandFraming

/-- The two values `1` and `-1` as points of the interval `[-1, 1]`. -/
def side (τ : ℝ) : Icc (-1 : ℝ) 1 := AnnulusCore.clamp τ

/-- A continuous family of loops from the edge `η` of the annulus `β` to a point, missing the
edge `-η`. -/
def EdgeShrinks {X : Type*} [TopologicalSpace X] (β : C(Circle × Icc (-1 : ℝ) 1, X)) (η : ℝ) :
    Prop :=
  ∃ H : C(I × Circle, X), (∀ z, H (0, z) = β (z, side η)) ∧ (∀ z z', H (1, z) = H (1, z')) ∧
    ∀ t z w, H (t, z) ≠ β (w, side (-η))

/-- If both edges of one annulus shrink in the complement of each other, so does the upper edge
of every annulus onto which a homeomorphism carries it. -/
theorem edgeShrinks_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {β : C(Circle × Icc (-1 : ℝ) 1, X)} {β' : C(Circle × Icc (-1 : ℝ) 1, Y)}
    (hβ : Function.Injective β) (hβ' : Function.Injective β') (e : X ≃ₜ Y)
    (hr : e '' range β = range β') (hu : EdgeShrinks β 1) (hl : EdgeShrinks β (-1)) :
    EdgeShrinks β' 1 := by
  set γ : C(Circle × Icc (-1 : ℝ) 1, Y) := (e : C(X, Y)).comp β with hγ
  have hγi : Function.Injective γ := e.injective.comp hβ
  have hrange : range γ = range β' := by
    rw [← hr, ← range_comp]; rfl
  obtain ⟨k, hk⟩ := AnnulusCore.exists_transition γ β' hβ' hrange.le
  obtain ⟨h, hh⟩ := AnnulusCore.exists_transition β' γ hγi hrange.ge
  obtain ⟨τ, d, θp, θm, hτ, -, -, -, -, -, hp, hm⟩ :=
    AnnulusCore.exists_boundary_lifts (h := h) (h' := k)
      (fun a => hβ' (by rw [hk, hh])) (fun a => hγi (by rw [hh, hk]))
  have edge : ∀ (η ρ : ℝ) (θ : ℝ → ℝ),
      (∀ s, h (AnnulusCore.point (s, η)) = AnnulusCore.point (θ s, ρ)) →
      ∀ z, h (z, side η) = ((h (z, side η)).1, side ρ) := by
    intro η ρ θ hθ z
    obtain ⟨u, rfl⟩ := Circle.exp_surjective z
    have hu : (Circle.exp u, side η) = AnnulusCore.point (u / (2 * π), η) := by
      simp only [AnnulusCore.point, side]
      rw [mul_div_cancel₀ u (by positivity : (2 * π) ≠ 0)]
    rw [hu, hθ]
    rfl
  obtain ⟨H, h0, h1, hne⟩ : EdgeShrinks β τ := by rcases hτ with rfl | rfl <;> assumption
  refine ⟨⟨fun x => e (H (x.1, (h (x.2, side 1)).1)), by fun_prop⟩, fun z => ?_,
    fun z z' => congrArg e (h1 _ _), fun t z w heq => ?_⟩
  · rw [← hh (z, side 1), edge 1 τ θp hp z]
    exact congrArg e (h0 _)
  · rw [← hh (w, side (-1)), edge (-1) (-τ) θm hm w] at heq
    exact hne t _ _ (e.injective heq)

/-- The planar annulus of the unknot: radius `exp (1/4 + t/4)`, height `0`. -/
def planar : C(Circle × Icc (-1 : ℝ) 1, ℝ × ℝ × ℝ) :=
  ⟨fun x => SolidTorus.toEuclidean (x.1, 1 / 4 + (x.2 : ℝ) / 4, 0), by fun_prop⟩

/-- The tube of the once-twisted band about the core of the unknot. -/
def twistTube : C(Circle × I × I, SolidTorus) :=
  ⟨fun x => (x.1,
    1 / 4 + ((x.2.1 : ℝ) - 1 / 2) * (x.1 : ℂ).re - ((x.2.2 : ℝ) - 1 / 2) / 4 * (x.1 : ℂ).im,
    ((x.2.1 : ℝ) - 1 / 2) * (x.1 : ℂ).im + ((x.2.2 : ℝ) - 1 / 2) / 4 * (x.1 : ℂ).re),
    by fun_prop⟩

/-- The map of the solid torus into space is injective. -/
theorem toEuclidean_injective : Function.Injective SolidTorus.toEuclidean := by
  rintro ⟨θ, a, b⟩ ⟨θ', a', b'⟩ h
  obtain ⟨h1, h⟩ := Prod.mk.inj h
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  dsimp only at h1 h2 h3
  have hc : (Real.exp a : ℂ) * θ = (Real.exp a' : ℂ) * θ' := by
    apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1, h2]
  have hn := congrArg norm hc
  simp only [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_one] at hn
  obtain rfl := Real.exp_injective hn
  obtain rfl : θ = θ' :=
    Circle.ext (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos a).ne') hc)
  obtain rfl : b = b' := neg_inj.1 h3
  rfl

/-- The unknot with one full twist of its band. -/
def twistedUnknot : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := SolidTorus.toEuclidean.comp twistTube
  injective := by
    rintro ⟨⟨⟩, z, s, u⟩ ⟨⟨⟩, z', s', u'⟩ h
    have h' : twistTube (z, s, u) = twistTube (z', s', u') := toEuclidean_injective h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h'
    obtain ⟨ha, hb⟩ := Prod.mk.inj h'
    dsimp only at ha hb
    have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    obtain rfl : s = s' := Subtype.ext (by
      linear_combination (z : ℂ).re * ha + (z : ℂ).im * hb -
        ((s : ℝ) - (s' : ℝ)) * hn)
    obtain rfl : u = u' := Subtype.ext (by
      linear_combination -4 * (z : ℂ).im * ha + 4 * (z : ℂ).re * hb -
        ((u : ℝ) - (u' : ℝ)) * hn)
    rfl

/-- The annulus of the twisted band. -/
def twisted : C(Circle × Icc (-1 : ℝ) 1, ℝ × ℝ × ℝ) :=
  ⟨fun x => SolidTorus.toEuclidean
    (x.1, 1 / 4 + (x.2 : ℝ) / 4 * (x.1 : ℂ).re, (x.2 : ℝ) / 4 * (x.1 : ℂ).im), by fun_prop⟩

/-- The planar annulus is embedded. -/
theorem planar_injective : Function.Injective planar := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj (toEuclidean_injective h)
  obtain ⟨h, -⟩ := Prod.mk.inj h
  obtain rfl : t = t' := Subtype.ext (by linarith)
  rfl

/-- The twisted annulus is embedded. -/
theorem twisted_injective : Function.Injective twisted := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  obtain ⟨rfl, h⟩ := Prod.mk.inj (toEuclidean_injective h)
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  dsimp only at ha hb
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  obtain rfl : t = t' := Subtype.ext (by
    linear_combination 4 * (z : ℂ).re * ha + 4 * (z : ℂ).im * hb - ((t : ℝ) - (t' : ℝ)) * hn)
  rfl

/-- A point of the band in the coordinate `t ∈ [-1, 1]` across it. -/
theorem exists_band_eq (t : Icc (-1 : ℝ) 1) :
    ∃ s : I, (FramedLink.band s : ℝ) = 1 / 2 + (t : ℝ) / 4 :=
  ⟨⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩, by
    simp only [FramedLink.band]; ring⟩

/-- The coordinate across the band of a point of the band. -/
theorem exists_eq_band (s : I) :
    ∃ t : Icc (-1 : ℝ) 1, (FramedLink.band s : ℝ) = 1 / 2 + (t : ℝ) / 4 :=
  ⟨⟨2 * (s : ℝ) - 1, by constructor <;> linarith [s.2.1, s.2.2]⟩, by
    simp only [FramedLink.band]; ring⟩

/-- The ribbon of the unknot is the planar annulus. -/
theorem ribbon_unknot : FramedLink.unknot.ribbon = range planar := by
  ext x
  constructor
  · rintro ⟨k, z, s, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_band s
    refine ⟨(z, t), congrArg SolidTorus.toEuclidean ?_⟩
    simp only [SolidTorus.core, ContinuousMap.coe_mk, ht]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))
  · rintro ⟨⟨z, t⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_band_eq t
    refine ⟨(), z, s, congrArg SolidTorus.toEuclidean ?_⟩
    simp only [SolidTorus.core, ContinuousMap.coe_mk, hs]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- The ribbon of the twisted unknot is the twisted annulus. -/
theorem ribbon_twistedUnknot : twistedUnknot.ribbon = range twisted := by
  ext x
  constructor
  · rintro ⟨k, z, s, rfl⟩
    obtain ⟨t, ht⟩ := exists_eq_band s
    refine ⟨(z, t), congrArg SolidTorus.toEuclidean ?_⟩
    simp only [twistTube, ContinuousMap.coe_mk, ht]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))
  · rintro ⟨⟨z, t⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_band_eq t
    refine ⟨(), z, s, congrArg SolidTorus.toEuclidean ?_⟩
    simp only [twistTube, ContinuousMap.coe_mk, hs]
    exact Prod.ext rfl (Prod.ext (by ring) (by ring))

/-- Either edge of the planar band shrinks to a point in the complement of the other: lift it
off the plane while scaling it down to its centre. -/
theorem edgeShrinks_planar {η : ℝ} (hη : η = 1 ∨ η = -1) : EdgeShrinks planar η := by
  have hs : ∀ ρ : ℝ, (ρ = 1 ∨ ρ = -1) → ((side ρ : Icc (-1 : ℝ) 1) : ℝ) = ρ := fun ρ h => by
    rw [side, AnnulusCore.clamp_of_mem (by rcases h with rfl | rfl <;> norm_num)]
  set r : ℝ := Real.exp (1 / 4 + η / 4)
  refine ⟨⟨fun x => ((1 - (x.1 : ℝ)) * (r * (x.2 : ℂ).re), (1 - (x.1 : ℝ)) * (r * (x.2 : ℂ).im),
    (x.1 : ℝ)), by fun_prop⟩, fun z => ?_, fun z z' => by simp, fun t z w h => ?_⟩
  · simp [planar, SolidTorus.toEuclidean, hs η hη, r]
  · simp only [planar, SolidTorus.toEuclidean, ContinuousMap.coe_mk, Prod.mk.injEq, neg_zero,
      hs (-η) (by rcases hη with rfl | rfl <;> norm_num)] at h
    obtain ⟨h1, h2, h3⟩ := h
    rw [h3, sub_zero, one_mul] at h1 h2
    have hc : (r : ℂ) * z = (Real.exp (1 / 4 + -η / 4) : ℂ) * w := by
      apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1, h2]
    have hn := congrArg norm hc
    simp only [r, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one] at hn
    have := Real.exp_injective hn
    rcases hη with rfl | rfl <;> linarith

/-- The distance to the vertical axis, cut off below at `1/2`. -/
def radius (p : ℝ × ℝ × ℝ) : ℝ := max ‖(⟨p.1, p.2.1⟩ : ℂ)‖ (1 / 2)

/-- A pair of coordinates that vanishes exactly on the lower edge of the twisted band. -/
def lowerEdgeCoord (p : ℝ × ℝ × ℝ) : ℂ :=
  ⟨Real.log (radius p) - 1 / 4 + p.1 / radius p / 4, p.2.2 - p.2.1 / radius p / 4⟩

/-- The cut-off distance to the axis is continuous. -/
theorem continuous_radius : Continuous radius := by
  have : Continuous fun p : ℝ × ℝ × ℝ => (⟨p.1, p.2.1⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))
  exact this.norm.max continuous_const

/-- The cut-off distance to the axis is positive. -/
theorem radius_pos (p : ℝ × ℝ × ℝ) : 0 < radius p :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- The pair of coordinates is continuous. -/
theorem continuous_lowerEdgeCoord : Continuous lowerEdgeCoord := by
  have h0 : ∀ p, radius p ≠ 0 := fun p => (radius_pos p).ne'
  have hr := continuous_radius
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((((hr.log h0).sub continuous_const).add
      ((continuous_fst.div hr h0).div_const 4)).prodMk
      ((continuous_snd.comp continuous_snd).sub
        (((continuous_fst.comp continuous_snd).div hr h0).div_const 4)))

/-- Where the pair of coordinates vanishes lies the lower edge of the twisted band. -/
theorem exists_of_lowerEdgeCoord_eq_zero {p : ℝ × ℝ × ℝ} (h : lowerEdgeCoord p = 0) :
    ∃ w, twisted (w, side (-1)) = p := by
  obtain ⟨x, y, z⟩ := p
  set m := radius (x, y, z) with hm
  have hre : Real.log m - 1 / 4 + x / m / 4 = 0 := congrArg Complex.re h
  have him : z - y / m / 4 = 0 := congrArg Complex.im h
  have hm0 : 0 < m := radius_pos _
  have hle : |x / m| ≤ 1 := by
    rw [abs_div, abs_of_pos hm0, div_le_one hm0]
    exact (Complex.abs_re_le_norm ⟨x, y⟩).trans (le_max_left _ _)
  have h1 : 1 ≤ m := by
    rw [← Real.exp_log hm0]
    exact Real.one_le_exp (by linarith [(abs_le.1 hle).2])
  have hnorm : ‖(⟨x, y⟩ : ℂ)‖ = m := by
    rcases max_choice ‖(⟨x, y⟩ : ℂ)‖ (1 / 2 : ℝ) with e | e
    · exact e.symm
    · exfalso
      have : m = 1 / 2 := e
      linarith
  let w : Circle := ⟨(⟨x, y⟩ : ℂ) / m, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0, div_self hm0.ne'])⟩
  refine ⟨w, ?_⟩
  have hs : ((side (-1) : Icc (-1 : ℝ) 1) : ℝ) = -1 := by
    rw [side, AnnulusCore.clamp_of_mem (by norm_num)]
  have hwre : (w : ℂ).re = x / m := by simp [w]
  have hwim : (w : ℂ).im = y / m := by simp [w]
  simp only [twisted, SolidTorus.toEuclidean, ContinuousMap.coe_mk, hs, hwre, hwim]
  have he : (1 / 4 : ℝ) + -1 / 4 * (x / m) = Real.log m := by linarith
  rw [he, Real.exp_log hm0, mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ hm0.ne']
  exact Prod.ext rfl (Prod.ext rfl (by linarith))

/-- On the upper edge of the twisted band the pair of coordinates winds once about `0`. -/
theorem lowerEdgeCoord_upper (z : Circle) :
    lowerEdgeCoord (twisted (z, side 1)) = ((z⁻¹ : Circle) : ℂ) / 2 := by
  have hs : ((side 1 : Icc (-1 : ℝ) 1) : ℝ) = 1 := by
    rw [side, AnnulusCore.clamp_of_mem (by norm_num)]
  set a : ℝ := 1 / 4 + 1 / 4 * (z : ℂ).re with ha
  have hz := (abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)).1
  have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
  have hp : twisted (z, side 1) =
      (Real.exp a * (z : ℂ).re, Real.exp a * (z : ℂ).im, -(1 / 4 * (z : ℂ).im)) := by
    simp only [twisted, SolidTorus.toEuclidean, ContinuousMap.coe_mk, hs, a]
  have hr : radius (twisted (z, side 1)) = Real.exp a := by
    rw [hp, radius]
    have : (⟨Real.exp a * (z : ℂ).re, Real.exp a * (z : ℂ).im⟩ : ℂ) = Real.exp a * z := by
      apply Complex.ext <;> simp [Complex.exp_ofReal_re, Complex.exp_ofReal_im]
    dsimp only
    rw [this, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_one, max_eq_left (by linarith)]
  have hcoe : ((z⁻¹ : Circle) : ℂ) = (starRingEnd ℂ) (z : ℂ) := by
    rw [← Circle.coe_inv_eq_conj]
  rw [hcoe]
  apply Complex.ext
  · simp only [lowerEdgeCoord, hr, Real.log_exp]
    rw [hp]
    simp [a]
    ring
  · simp only [lowerEdgeCoord, hr]
    rw [hp]
    simp [mul_div_cancel_left₀ _ (Real.exp_pos a).ne']
    ring

/-- The upper edge of the twisted band does not shrink in the complement of the lower one. -/
theorem not_edgeShrinks_twisted : ¬ EdgeShrinks twisted 1 := by
  rintro ⟨H, h0, h1, hne⟩
  have hnz : ∀ x, lowerEdgeCoord (H x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw⟩ := exists_of_lowerEdgeCoord_eq_zero hx
    exact hne x.1 x.2 w hw.symm
  have hc : Continuous fun x => lowerEdgeCoord (H x) :=
    continuous_lowerEdgeCoord.comp H.continuous
  -- the family of directions, run backwards from its constant end
  let G : C(I × Circle, Circle) :=
    ⟨fun x => ⟨lowerEdgeCoord (H (unitInterval.symm x.1, x.2)) / ‖lowerEdgeCoord (H (unitInterval.symm x.1, x.2))‖,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hnz _))])⟩,
      Continuous.subtype_mk
        ((hc.comp (by fun_prop)).div (Complex.continuous_ofReal.comp (hc.comp (by fun_prop)).norm)
          fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hnz _))) _⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (G (0, 1))
  have hG0 : ∀ z, G (0, z) = Circle.exp a := fun z => by
    rw [ha]
    apply Subtype.ext
    change _ / _ = _ / _
    rw [unitInterval.symm_zero, h1 z 1]
  have hG1 : ∀ z, G (1, z) = z⁻¹ := fun z => by
    apply Subtype.ext
    change _ / _ = _
    rw [unitInterval.symm_one, h0, lowerEdgeCoord_upper, norm_div, Circle.norm_coe,
      Complex.norm_ofNat]
    push_cast
    field_simp
  set L := Circle.isCoveringMap_exp.liftHomotopy G (ContinuousMap.const Circle a) hG0
  have hL : ∀ z, Circle.exp (L (1, z)) = z⁻¹ := fun z => by
    rw [← hG1 z]
    exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G _ hG0) (1, z)
  let g : ℝ → ℝ := fun t => L (1, Circle.exp t) - L (1, Circle.exp (t + π))
  have hg : Continuous g := by fun_prop
  have hgπ : g π = -g 0 := by
    simp only [g, ← two_mul, Circle.exp_two_pi, zero_add, Circle.exp_zero]
    ring
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc (a := 0) (b := π) hg.continuousOn
    (show (0 : ℝ) ∈ uIcc (g 0) (g π) by
      rw [hgπ, mem_uIcc]
      rcases le_total 0 (g 0) with h | h
      · exact Or.inr ⟨by linarith, h⟩
      · exact Or.inl ⟨h, by linarith⟩)
  have he := hL (Circle.exp t)
  rw [sub_eq_zero.1 ht, hL, inv_inj, Circle.exp_add, mul_eq_left] at he
  have hre := congrArg (fun u : Circle => (u : ℂ).re) he
  simp [Circle.coe_exp, Complex.exp_pi_mul_I] at hre
  norm_num at hre

/-- No homeomorphism of space carries the ribbon of the unknot onto that of the twisted one. -/
theorem not_exists_homeomorph_image_ribbon :
    ¬ ∃ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ),
      e '' FramedLink.unknot.ribbon = twistedUnknot.ribbon := by
  rintro ⟨e, he⟩
  rw [ribbon_unknot, ribbon_twistedUnknot] at he
  exact not_edgeShrinks_twisted (edgeShrinks_of_homeomorph planar_injective twisted_injective e he
    (edgeShrinks_planar (Or.inl rfl)) (edgeShrinks_planar (Or.inr rfl)))

end BandFraming
