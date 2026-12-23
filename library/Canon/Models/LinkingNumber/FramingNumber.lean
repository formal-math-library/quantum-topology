/-
The framing number of a component of a framed link in space.
-/
import Canon.Lemmas.Knot.TurnedBand
import Canon.Lemmas.Skein.BandFraming
import Canon.Models.LinkingNumber.BandSelfLinking
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The framing number of a component of a framed link

The framing number of a component of a framed link in `ℝ³` is read off a parametrisation of its
band.  It does not depend on the parametrisation, and an isotopy of framed links does not change
it.  The band with one full turn about the unit circle has the framing number `1` or `-1`.

## Main definitions and results

* `FramedLink.isFramingNumber_eq_of_image_eq`: isotopic components have the same framing number.
* `FramedLink.turnedUnknot`: the unit circle with a band that makes one full turn.
* `FramedLink.isFramingNumber_turnedUnknot`: its framing number.
-/

open Set Function unitInterval

noncomputable section

namespace FramedLink

/-- The coordinates of a point of Euclidean space. -/
def spaceCoords : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℝ × ℝ where
  toFun x := (x 0, x 1, x 2)
  invFun p := !₂[p.1, p.2.1, p.2.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- **The framing number of a component is an isotopy invariant.**  If an isotopy of space carries
the annulus of one component onto that of another, their framing numbers are equal. -/
theorem isFramingNumber_eq_of_image_eq {L L' : FramedLink (ℝ × ℝ × ℝ)} {k : L.ι} {k' : L'.ι}
    {φ : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)} (hφ : (ContinuousMap.id (ℝ × ℝ × ℝ)).HomotopicWith φ
      fun f => ∃ e : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), ⇑e = ⇑f)
    (h : φ '' range (fun p : Circle × I => L.ribbonMap (k, p)) =
      range fun p : Circle × I => L'.ribbonMap (k', p))
    {n m : ℤ} (hn : L.IsFramingNumber k n) (hm : L'.IsFramingNumber k' m) : n = m := by
  obtain ⟨b, hb, hbr⟩ := hn
  obtain ⟨b', hb', hbr'⟩ := hm
  obtain ⟨H⟩ := hφ
  refine KnottedBand.isSelfLinkingNumber_eq_of_isotopy
    ⟨fun p => spaceCoords.symm (H (p.1, spaceCoords p.2)), by fun_prop⟩ (fun t x y e => ?_)
    (fun x => ?_) ?_ hb hb'
  · obtain ⟨e', he'⟩ := H.prop t
    have h1 : H (t, spaceCoords x) = H (t, spaceCoords y) := spaceCoords.symm.injective e
    have h2 : ∀ p, H (t, p) = e' p := fun p => by rw [he']; rfl
    rw [h2, h2] at h1
    exact spaceCoords.injective (e'.injective h1)
  · simp
  · have e1 : range (fun p : Circle × I => L.ribbonMap (k, p)) =
        spaceCoords '' (b.toFun '' (univ ×ˢ Icc 0 1)) := by
      rw [← hbr, ← image_comp]
      rfl
    have e2 : range (fun p : Circle × I => L'.ribbonMap (k', p)) =
        spaceCoords '' (b'.toFun '' (univ ×ˢ Icc 0 1)) := by
      rw [← hbr', ← image_comp]
      rfl
    rw [e1, e2] at h
    have h3 := congrArg (fun s => spaceCoords.symm '' s) h
    simp only [← image_comp] at h3 ⊢
    simpa using h3

/-- The framing number of a component is determined by the framed link. -/
theorem isFramingNumber_unique {L : FramedLink (ℝ × ℝ × ℝ)} {k : L.ι} {n m : ℤ}
    (hn : L.IsFramingNumber k n) (hm : L.IsFramingNumber k m) : n = m :=
  isFramingNumber_eq_of_image_eq (φ := ContinuousMap.id _)
    (ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩) (image_id _) hn hm

/-- The unit circle with a band that makes one full turn about it, to the right for `0 < s` and to
the left for `s < 0`, thickened to a closed tube. -/
def turnedUnknot (s : ℝ) (hs : s ≠ 0) : FramedLink (ℝ × ℝ × ℝ) where
  ι := Unit
  toFun _ := SolidTorus.toEuclidean.comp ⟨fun x =>
    (x.1, ((x.2.1 : ℝ) - 1 / 2) * (x.1 : ℂ).re - ((x.2.2 : ℝ) - 1 / 2) * (x.1 : ℂ).im,
      s * (((x.2.1 : ℝ) - 1 / 2) * (x.1 : ℂ).im + ((x.2.2 : ℝ) - 1 / 2) * (x.1 : ℂ).re)),
    by fun_prop⟩
  injective := by
    rintro ⟨⟨⟩, z, a, c⟩ ⟨⟨⟩, z', a', c'⟩ h
    have h' := BandFraming.toEuclidean_injective h
    obtain ⟨rfl, h'⟩ := Prod.mk.inj h'
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    have h3 := mul_left_cancel₀ hs h2
    dsimp only at h1 h3
    have hz := KnottedBand.circle_re_sq_add_im_sq z
    obtain rfl : a = a' := Subtype.ext (by
      linear_combination (z : ℂ).re * h1 + (z : ℂ).im * h3 - ((a : ℝ) - (a' : ℝ)) * hz)
    obtain rfl : c = c' := Subtype.ext (by
      linear_combination -(z : ℂ).im * h1 + (z : ℂ).re * h3 - ((c : ℝ) - (c' : ℝ)) * hz)
    rfl

/-- The annulus of the turned unknot. -/
theorem ribbonMap_turnedUnknot (s : ℝ) (hs : s ≠ 0) (z : Circle) (u : I) :
    (turnedUnknot s hs).ribbonMap ((), z, u) =
      (Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).re,
        Real.exp ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).re) * (z : ℂ).im,
        -(s * ((2 * (u : ℝ) - 1) / 4 * (z : ℂ).im))) := by
  have h : ((band u : I) : ℝ) - 1 / 2 = (2 * (u : ℝ) - 1) / 4 := by
    show (1 + 2 * (u : ℝ)) / 4 - 1 / 2 = _
    ring
  simp only [ribbonMap, turnedUnknot, SolidTorus.toEuclidean, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, h, sub_self, zero_mul, sub_zero, add_zero]

/-- A framed link with the annulus of the turned unknot has the framing number `n` as soon as the
band with one turn has the self-linking number `n`. -/
theorem isFramingNumber_of_isSelfLinkingNumber_turned {s : ℝ} (hs : s ≠ 0) {n : ℤ}
    (h : (KnottedBand.turned s hs).IsSelfLinkingNumber n) :
    (turnedUnknot s hs).IsFramingNumber () n := by
  refine ⟨KnottedBand.turned s hs, h, ?_⟩
  have e : ∀ p : Circle × ℝ, ((KnottedBand.turned s hs).toFun p 0,
      (KnottedBand.turned s hs).toFun p 1, (KnottedBand.turned s hs).toFun p 2) =
      (Real.exp ((2 * p.2 - 1) / 4 * (p.1 : ℂ).re) * (p.1 : ℂ).re,
        Real.exp ((2 * p.2 - 1) / 4 * (p.1 : ℂ).re) * (p.1 : ℂ).im,
        -(s * ((2 * p.2 - 1) / 4 * (p.1 : ℂ).im))) := fun p => rfl
  ext x
  constructor
  · rintro ⟨⟨z, u⟩, ⟨-, hu⟩, rfl⟩
    exact ⟨(z, ⟨u, hu⟩), (ribbonMap_turnedUnknot s hs z ⟨u, hu⟩).trans (e (z, u)).symm⟩
  · rintro ⟨⟨z, u⟩, rfl⟩
    exact ⟨(z, (u : ℝ)), ⟨mem_univ _, u.2⟩, (e (z, u)).trans (ribbonMap_turnedUnknot s hs z u).symm⟩

/-- The band with one full turn to the right has the framing number `1`. -/
theorem isFramingNumber_turnedUnknot_of_pos {s : ℝ} (hs : s ≠ 0) (h : 0 < s) :
    (turnedUnknot s hs).IsFramingNumber () 1 :=
  isFramingNumber_of_isSelfLinkingNumber_turned hs (KnottedBand.isSelfLinkingNumber_turned_of_pos hs h)

/-- The band with one full turn to the left has the framing number `-1`. -/
theorem isFramingNumber_turnedUnknot_of_neg {s : ℝ} (hs : s ≠ 0) (h : s < 0) :
    (turnedUnknot s hs).IsFramingNumber () (-1) :=
  isFramingNumber_of_isSelfLinkingNumber_turned hs (KnottedBand.isSelfLinkingNumber_turned_of_neg hs h)

end FramedLink
