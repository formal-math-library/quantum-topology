import Canon.Other.Proofs.Lemmas.Knot.Framing.BlackboardHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.ArcModel
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureTubes
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureUnion

/-!
# The tubes and the framing of the picture of the rings

A link that is the picture of the rings, so directed, lies on regular levels of the height. Its
tubes along the levels have the properties asked of a placement, and their framing is isotopic to
the blackboard framing.

## Main results

* `Canon.ChainMail.IsPictureLink.exists_tubes`
-/

open Set Real Filter InnerProductSpace
open scoped Topology ContDiff

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V} [Nontrivial V]

/-- The rings are where the height on space is defined. -/
theorem pictureRings_subset_pictureDomain : pictureRings T ⊆ pictureDomain T :=
  iUnion_subset fun _ _ hy => (pictureHeight_of_mem_ring hy).2

/-- The four kinds of points of the picture of the rings. -/
theorem mem_pictureRings_cases {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ pictureRings T) :
    (∃ x m, ∃ h ∈ legInterval (blockRow T) (capRow T) x m,
      legStrand strandDisc (blockRow T) (capRow T) x m h = y) ∨
    (∃ (c : T.Simplex 2) (m : Fin 3) (t : ℝ), |t| < 3 / 2 ∧
      archStrand strandDisc (capRow T) (c, true) m t = y) ∨
    (∃ (c : T.Simplex 2) (θ : ℝ), pairMeridian (capRow T) ((capRow T).idxOf (c, true)) θ = y) ∨
    ∃ (t : T.Simplex 3) (n : Fin 6), ∃ τ ∈ Ioo (3 / 16 : ℝ) (13 / 16), placedArc T t n τ = y := by
  rw [pictureRings_eq] at hy
  simp only [mem_union, mem_iUnion, mem_image, mem_range] at hy
  rcases hy with ((h | ⟨c, m, t, ht, e⟩) | h) | h
  exacts [.inl h, .inr (.inl ⟨c, m, t, abs_lt.2 ht, e⟩), .inr (.inr (.inl h)),
    .inr (.inr (.inr h))]

/-- **On the picture of the rings the height is smooth and regular.** -/
theorem regular_of_mem_pictureRings {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ pictureRings T) :
    y ∈ smoothRegion T ∧ fderiv ℝ (pictureHeight T) y ≠ 0 := by
  have hd := pictureRings_subset_pictureDomain hy
  rcases mem_pictureRings_cases hy with ⟨x, m, h, hh, rfl⟩ | ⟨c, m, t, ht, rfl⟩ | ⟨c, θ, rfl⟩ |
    ⟨t, n, τ, hτ, rfl⟩
  · obtain ⟨h₁, h₂⟩ := regular_legStrand hh hd
    exact ⟨h₁, fun e => by simp [e] at h₂⟩
  · obtain ⟨h₁, h₂⟩ := regular_archStrand ht hd
    exact ⟨h₁, fun e => by simp [e] at h₂⟩
  · obtain ⟨h₁, hx, -, hz⟩ := regular_pairMeridian hd
    refine ⟨h₁, fun e => ?_⟩
    simp [e] at hx hz
    simpa [hx, hz] using sin_sq_add_cos_sq θ
  · have hm := eventually_isModelPoint_coreArc (isPositive T t) n hτ
    have hpos : 0 < blockGauge (coreArc (isPositive T t) n τ) := by
      rw [blockGauge_coreArc]; norm_num
    exact ⟨upturn_mem_smoothRegion hm hpos hd, (fderiv_pictureHeight_upturn hm hpos hd).2⟩

theorem arcForward_five (b : Bool) : arcForward b 5 = true := by cases b <;> rfl

/-- **Tubes for the picture of the rings.** The tubes along the levels of the height are those of
a placement, and their framing is the blackboard framing up to isotopy. -/
theorem IsPictureLink.exists_tubes {L : Link} (hL : IsPictureLink T L)
    (h : ∀ i t, deriv (L.shadow i) t ≠ 0) :
    ∃ (comp : T.Simplex 1 ⊕ T.Simplex 2 ≃ Fin L.numComponents)
      (hW : ∀ i, IsFraming (L.curve i) (gradientFrame (pictureHeight T) (L.curve i)))
      (tube : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)),
      (∀ c, range (L.curve (comp c)) = pictureMap T '' {x | x.1 ∈ ring T c}) ∧
      L.HasTubeFramings tube
          (⟨L, fun i => gradientFrame (pictureHeight T) (L.curve i), hW⟩ :
            SpatialFramedLink).framingNumber ∧
        (∀ c, range (tube (comp c)) ⊆ pictureMap T ''
          {x | x.1 ∈ lowSet T (ringHeight T c + 1 / 25) ∧
            x.1 ∈ highSet T (ringHeight T c - 1 / 25)}) ∧
        (∀ c p x, pictureMap T x = tube (comp c) p →
          (x.1 ∈ lowSet T (ringHeight T c) ↔ p.2.im ≤ 0)) ∧
        (∀ c p x, pictureMap T x = tube (comp c) p →
          (x.1 ∈ highSet T (ringHeight T c) ↔ 0 ≤ p.2.im)) ∧
        (⟨L, fun i => gradientFrame (pictureHeight T) (L.curve i), hW⟩ :
            SpatialFramedLink).IsIsotopic (L.blackboard h) := by
  obtain ⟨comp, hcomp⟩ := hL.exists_comp
  have himage : L.image ⊆ pictureRings T := hL.image_eq.subset
  obtain ⟨hW, tube, hτ, h₁, h₂, h₃⟩ :=
    exists_pictureTubes comp hcomp fun y hy => regular_of_mem_pictureRings (himage hy)
  refine ⟨comp, hW, tube, hcomp, hτ, h₁, h₂, h₃,
    SpatialFramedLink.isIsotopic_blackboard_of_up _ h (fun i t => ?_) fun i u h0 => ?_⟩
  · exact (real_inner_comm _ _).trans (inner_normalVector_left _ _)
  have hc : ∀ s, pictureHeight T (L.curve i s) = ringHeight T (comp.symm i) := fun s => by
    refine (pictureHeight_of_mem_ring ?_).1
    rw [← hcomp, Equiv.apply_symm_apply]
    exact mem_range_self s
  have hy : L.curve i u ∈ pictureRings T := himage (mem_iUnion.2 ⟨i, u, rfl⟩)
  have hd := pictureRings_subset_pictureDomain hy
  rcases mem_pictureRings_cases hy with ⟨x, m, s, hs, e⟩ | ⟨c, m, s, hs, e⟩ | ⟨c, θ, e⟩ |
    ⟨t, n, τ, hτ', e⟩
  · exact absurd h0 (gradientFrame_legStrand hc hs e.symm hd).ne'
  · exact absurd h0 (gradientFrame_archStrand hc hs e.symm hd).ne'
  · exact .inl (gradientFrame_pairMeridian hc (hL.runsAlong_meridian c) e.symm hd h0)
  · refine gradientFrame_coreArc hc ?_ isOpen_Ioo (hL.runsAlong_placedArc t n) ?_
      (fun τ hτ => eventually_isModelPoint_coreArc _ n hτ)
      (himage.trans pictureRings_subset_pictureDomain) hτ' e.symm h0
    · rintro rfl
      exact arcForward_five _
    · rw [hL.image_eq, pictureRings_eq]
      exact fun y hy => .inr (mem_iUnion₂.2 ⟨t, n, hy⟩)

end Canon.ChainMail

end
