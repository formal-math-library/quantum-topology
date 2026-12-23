/-
Non-elliptic A2 webs as graphs in the disc.
-/
import Canon.Lemmas.Skein.Spider.A2.DiskImage
import Canon.Lemmas.Skein.Spider.A2.DiskSigns
import Canon.Lemmas.Skein.Spider.A2.DiskWeb
import Canon.Lemmas.Skein.Spider.A2.FaceColours
import Canon.Lemmas.Skein.Spider.Drawing.Disc
import Canon.Lemmas.Skein.Spider.Drawing.DiscIsotopy
import Canon.Lemmas.Skein.Spider.Drawing.Isotopy

/-!
# Non-elliptic A2 webs as graphs in the disc

The non-elliptic A2 webs with given ends, lists of layers up to the moves of planar isotopy, are the
basis webs of the source: the non-elliptic bipartite trivalent graphs in the disc with these ends,
up to isotopy relative to the boundary.

## Main results

* `Skein.A2.exists_equiv_a2BasisWeb`
-/

open Set Metric Topology

namespace Skein.A2

open PlanarWebSignature Kuperberg

variable {s : List ℤˣ} {φ : OpenPartialHomeomorph ℂ ℂ} {p : ℂ}

/-- The non-elliptic webs drawn in the disc by a given map of the half plane. -/
theorem exists_equiv_of_discMap
    (hs : {z | z.im ≤ 0} ⊆ φ.source) (hp : ‖p‖ = 1)
    (hi : φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p})
    (hr : ∀ z, z.im ≤ 0 → (‖φ z‖ = 1 ↔ z.im = 0))
    (hk : ∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) :
    ∃ e : {c : signature.WebClass [] s // IsNonElliptic c} ≃ A2BasisWeb (a2Word s),
      ∀ (d : signature.Web [] s) (h : IsNonElliptic (Quot.mk _ d)),
        ∃ h', e ⟨Quot.mk _ d, h⟩ = Quot.mk _ ⟨φ '' drawing d.1, h'⟩ := by
  have hL2 : ∀ d : signature.Web [] s,
      IsNonElliptic (Quot.mk _ d) ↔ IsA2NonEllipticWeb (a2Word s) (φ '' drawing d.1) := fun d =>
    isNonElliptic_iff_isA2NonEllipticWeb hs hp hi hr hk
  have him : ∀ d : signature.Web [] s, drawing d.1 ⊆ {z | z.im ≤ 0} := fun d z hz =>
    im_nonpos_of_mem_drawing hz
  have hG : ∀ G : {G // IsA2NonEllipticWeb (a2Word s) G}, (G : Set ℂ) ⊆ closedBall 0 1 := fun G =>
    G.2.1.1.1
  -- two non-elliptic webs are isotopic in the disc exactly when their classes agree
  have key : ∀ d d' : signature.Web [] s, IsNonElliptic (Quot.mk _ d) →
      IsNonElliptic (Quot.mk _ d') → (IsIsotopicRelBoundary (φ '' drawing d.1) (φ '' drawing d'.1) ↔
        (Quot.mk _ d : signature.WebClass [] s) = Quot.mk _ d') := fun d d' hd hd' => by
    rw [isIsotopicRelBoundary_image_iff hs hp hi hr (him d) (him d')]
    constructor
    · rintro ⟨h, h₀, hG⟩
      exact eq_of_image_drawing hd hd' h₀ hG
    · intro h
      exact Isotopic.exists_homeomorph (Quot.eqvGen_exact h)
  -- the isotopy of the source is an equivalence relation
  have hq : ∀ G G' : {G // IsA2NonEllipticWeb (a2Word s) G},
      (Quot.mk _ G : A2BasisWeb (a2Word s)) = Quot.mk _ G' → IsIsotopicRelBoundary G G' :=
    fun G G' h => by
      replace h := Quot.eqvGen_exact h
      induction h with
      | rel G G' h => exact h
      | refl G => exact .refl (hG G)
      | symm G G' _ ih => exact ih.symm (hG G)
      | trans G G' G'' _ _ ih ih' => exact ih.trans (hG G) (hG G') ih'
  choose r hr' using fun c : {c : signature.WebClass [] s // IsNonElliptic c} => Quot.exists_rep c.1
  have hr'' : ∀ c, IsNonElliptic (Quot.mk _ (r c)) := fun c => (hr' c).symm ▸ c.2
  let F : {c : signature.WebClass [] s // IsNonElliptic c} → A2BasisWeb (a2Word s) := fun c =>
    Quot.mk _ ⟨φ '' drawing (r c).1, (hL2 _).1 (hr'' c)⟩
  have hF : ∀ (d : signature.Web [] s) (h : IsNonElliptic (Quot.mk _ d)),
      F ⟨Quot.mk _ d, h⟩ = Quot.mk _ ⟨φ '' drawing d.1, (hL2 d).1 h⟩ := fun d h =>
    Quot.sound ((key _ d (hr'' _) h).2 (hr' _))
  refine ⟨Equiv.ofBijective F ⟨fun c c' h => ?_, fun w => ?_⟩, fun d h => ⟨(hL2 d).1 h, hF d h⟩⟩
  · have := (key _ _ (hr'' c) (hr'' c')).1 (hq _ _ h)
    exact Subtype.ext ((hr' c).symm.trans (this.trans (hr' c')))
  · obtain ⟨⟨G, hG'⟩, rfl⟩ := Quot.exists_rep w
    obtain ⟨d, hd⟩ := hG'.1.exists_web hs hp hi hr hk
    exact ⟨⟨Quot.mk _ d, (hL2 d).2 (hG'.of_isotopic hd)⟩,
      (hF _ _).trans (Quot.sound (hd.symm hG'.1.1.1))⟩

/-- **Non-elliptic webs are the basis webs of the source.** The isotopy classes of non-elliptic webs
without lower ends and with the upper ends `s` correspond to the basis webs `B(s)` of the source,
the non-elliptic bipartite trivalent graphs in the disc up to isotopy relative to the boundary. A
web corresponds to its own drawing, carried by a homeomorphism `φ` of the closed lower half plane
onto the closed disc less a point of the rim. The ends, in the order from left to right, go to the
roots of unity in the counter-clockwise order; so `φ` reverses the orientation. -/
theorem exists_equiv_a2BasisWeb (s : List ℤˣ) :
    ∃ (φ : OpenPartialHomeomorph ℂ ℂ) (p : ℂ)
      (e : {c : signature.WebClass [] s // IsNonElliptic c} ≃ A2BasisWeb (a2Word s)),
      {z | z.im ≤ 0} ⊆ φ.source ∧ φ '' {z | z.im ≤ 0} = closedBall 0 1 \ {p} ∧
      (∀ k < s.length, φ k = Complex.exp (2 * Real.pi * Complex.I * k / s.length)) ∧
      ∀ (d : signature.Web [] s) (h : IsNonElliptic (Quot.mk _ d)),
        ∃ h', e ⟨Quot.mk _ d, h⟩ = Quot.mk _ ⟨φ '' drawing d.1, h'⟩ := by
  obtain ⟨φ, p, hs, hp, hi, hr, hk⟩ := WebDrawing.exists_discMap s.length
  obtain ⟨e, he⟩ := exists_equiv_of_discMap hs hp hi hr hk
  exact ⟨φ, p, e, hs, hi, hk, he⟩

end Skein.A2
