import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.ArcModel
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.CapsTraced
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.PictureUnion
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Shadows

/-!
# The pieces of the picture link

The link that is the picture of the rings follows the legs, the arches, the meridians and the
placed arcs of the blocks, and every point of it is on one of them; by the height in the plane of
the projection only some of them come into question.

## Main results

* `Canon.ChainMail.IsPictureLink.follows_leg` and the like;
* `Canon.ChainMail.IsPictureLink.pieces`, `Canon.ChainMail.IsPictureLink.placedArc_or_leg_of_low`;
* `Canon.ChainMail.IsPictureLink.exists_eq_legStrand_of_mid`,
  `Canon.ChainMail.IsPictureLink.exists_eq_of_high`.
-/

noncomputable section

namespace Canon.ChainMail

open Set Real

attribute [local instance high] instBEqOfDecidableEq

variable {V : Type} [DecidableEq V] [Fintype V] [Nontrivial V]
  {T : OrientedSingularManifold V} {L : Link}

omit [Nontrivial V] in
theorem groundPoint_placedArc_snd_le (t : T.Simplex 3) (n : Fin 6) {τ : ℝ}
    (hτ : τ ∈ Ioo (3 / 16 : ℝ) (13 / 16)) : (groundPoint (placedArc T t n τ)).2 ≤ 12 :=
  core_apply_one_le (pos := tetPlace T) t
    (eventually_isModelPoint_coreArc (isPositive T t) n hτ).self_of_nhds

omit [Nontrivial V] in
theorem stepStart_lt_archStrand (x : T.Simplex 2 × Bool) (m : Fin 3) {t : ℝ}
    (ht : |t| ≤ 3 / 2) :
    stepStart (capRow T).length < (groundPoint (archStrand strandDisc (capRow T) x m t)).2 := by
  obtain ⟨r0, r1⟩ := archRadius_mem ((capRow T).idxOf x) (abs_strandDisc_fst_le m)
  have := neg_three_halves_le_archRise ht
  simp [groundPoint, archStrand, archPoint, archHeight]
  nlinarith

omit [Nontrivial V] in
theorem stepStart_lt_pairMeridian (p : ℕ) (θ : ℝ) :
    stepStart (capRow T).length < (groundPoint (pairMeridian (capRow T) p θ)).2 := by
  have h := (meridianHeight_mem (L' := capRow T) θ).1
  simp [groundPoint, pairMeridian, meridianHeight] at h ⊢
  linarith

namespace IsPictureLink

variable (hL : IsPictureLink T L)
include hL

/-- Every point of the link is on one of the pieces. -/
theorem pieces {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ L.image) :
    (∃ (x : T.Simplex 2 × Bool) (m : Fin 3), ∃ h ∈ legInterval (blockRow T) (capRow T) x m,
      q = legStrand strandDisc (blockRow T) (capRow T) x m h) ∨
    (∃ (s : T.Simplex 2) (m : Fin 3), ∃ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2),
      q = archStrand strandDisc (capRow T) (s, true) m t) ∨
    (∃ (s : T.Simplex 2) (θ : ℝ), q = pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ) ∨
    ∃ (t : T.Simplex 3) (n : Fin 6), ∃ τ ∈ Ioo (3 / 16 : ℝ) (13 / 16), q = placedArc T t n τ := by
  rw [hL.image_eq, pictureRings_eq] at hq
  simp only [mem_union, mem_iUnion, mem_image, mem_range] at hq
  rcases hq with ((⟨x, m, h, hh, rfl⟩ | ⟨s, m, t, ht, rfl⟩) | ⟨s, θ, rfl⟩) | ⟨t, n, τ, hτ, rfl⟩
  exacts [.inl ⟨x, m, h, hh, rfl⟩, .inr (.inl ⟨s, m, t, ht, rfl⟩),
    .inr (.inr (.inl ⟨s, θ, rfl⟩)), .inr (.inr (.inr ⟨t, n, τ, hτ, rfl⟩))]

theorem follows_leg (x : T.Simplex 2 × Bool) (m : Fin 3) :
    L.Follows (strandForward x.2 m) (legStrand strandDisc (blockRow T) (capRow T) x m)
      (legInterval (blockRow T) (capRow T) x m) :=
  (hL.runsAlong_leg x m).follows ((contDiff_legStrand x m).differentiable (by simp)) fun h hh => by
    rw [hL.image_eq, pictureRings_eq]
    exact .inl (.inl (.inl (mem_iUnion₂.2 ⟨x, m, mem_image_of_mem _ hh⟩)))

theorem follows_arch (s : T.Simplex 2) (m : Fin 3) :
    L.Follows (strandForward true m) (archStrand strandDisc (capRow T) (s, true) m)
      (Ioo (-(3 / 2) : ℝ) (3 / 2)) :=
  (hL.runsAlong_arch s m).follows ((contDiff_archStrand (s, true) m).differentiable (by simp))
    fun t ht => by
      rw [hL.image_eq, pictureRings_eq]
      exact .inl (.inl (.inr (mem_iUnion₂.2 ⟨s, m, mem_image_of_mem _ ht⟩)))

theorem follows_meridian (s : T.Simplex 2) :
    L.Follows false (pairMeridian (capRow T) ((capRow T).idxOf (s, true))) univ :=
  (hL.runsAlong_meridian s).follows ((contDiff_pairMeridian _).differentiable (by simp))
    fun θ _ => by
      rw [hL.image_eq, pictureRings_eq]
      exact .inl (.inr (mem_iUnion.2 ⟨s, mem_range_self θ⟩))

theorem follows_placedArc (t : T.Simplex 3) (n : Fin 6) :
    L.Follows (arcForward (isPositive T t) n) (placedArc T t n) (Ioo (3 / 16) (13 / 16)) :=
  (hL.runsAlong_placedArc t n).follows ((contDiff_placedArc t n).differentiable (by simp))
    fun τ hτ => by
      rw [hL.image_eq, pictureRings_eq]
      exact .inr (mem_iUnion₂.2 ⟨t, n, mem_image_of_mem _ hτ⟩)

/-- Below the first line a point is on an arc of a block or on a leg. -/
theorem placedArc_or_leg_of_low (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ L.image)
    (h : (groundPoint q).2 ≤ 25) :
    (∃ t n, ∃ τ ∈ Ioo (3 / 16 : ℝ) (13 / 16), q = placedArc T t n τ) ∨
      ∃ z ∈ blockRow T, ∃ m, ∃ h ∈ legInterval (blockRow T) (capRow T) z m,
        q = legStrand strandDisc (blockRow T) (capRow T) z m h := by
  have h25 := twentyFive_le_stepStart (capRow T).length
  rcases hL.pieces hq with ⟨x, m, u, hu, rfl⟩ | ⟨s, m, t, ht, rfl⟩ | ⟨s, θ, rfl⟩ | h'
  · exact .inr ⟨x, mem_blockRow x, m, u, hu, rfl⟩
  · linarith [stepStart_lt_archStrand (s, true) m (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
  · linarith [stepStart_lt_pairMeridian (T := T) ((capRow T).idxOf (s, true)) θ]
  · exact .inl h'

/-- Between the blocks and the last step a point is on a leg, at its height. -/
theorem exists_eq_legStrand_of_mid (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ L.image)
    (h₀ : 25 ≤ (groundPoint q).2) (h₁ : (groundPoint q).2 ≤ stepStart (capRow T).length) :
    ∃ a : (T.Simplex 2 × Bool) × Fin 3,
      q = legStrand strandDisc (blockRow T) (capRow T) a.1 a.2 (groundPoint q).2 := by
  rcases hL.pieces hq with
    ⟨x, m, u, -, rfl⟩ | ⟨s, m, t, ht, rfl⟩ | ⟨s, θ, rfl⟩ | ⟨t, n, τ, hτ, rfl⟩
  · exact ⟨(x, m), by rw [groundPoint_legStrand]⟩
  · linarith [stepStart_lt_archStrand (s, true) m (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)]
  · linarith [stepStart_lt_pairMeridian (T := T) ((capRow T).idxOf (s, true)) θ]
  · linarith [groundPoint_placedArc_snd_le t n hτ]

/-- Above the last step a point is on an arch or a meridian of a pair. -/
theorem exists_eq_of_high (q : EuclideanSpace ℝ (Fin 3)) (hq : q ∈ L.image)
    (h₁ : stepStart (capRow T).length ≤ (groundPoint q).2) :
    (∃ s m t, q = archStrand strandDisc (capRow T) (s, true) m t) ∨
      ∃ s θ, q = pairMeridian (capRow T) ((capRow T).idxOf (s, true)) θ := by
  rcases hL.pieces hq with
    ⟨⟨s, b⟩, m, u, hu, rfl⟩ | ⟨s, m, t, -, rfl⟩ | ⟨s, θ, rfl⟩ | ⟨t, n, τ, hτ, rfl⟩
  · replace h₁ : stepStart (capRow T).length ≤ u := by rwa [groundPoint_legStrand] at h₁
    have e := legStrand_eq_archStrand isStrandPlacement_strandDisc (blockRow_perm_capRow T) (s, b)
        m h₁ hu.2.le
    cases b
    · obtain ⟨h2, h3⟩ := idxOf_capRow (T := T) s
      have e' := archStrand_mirror isStrandPlacement_strandDisc h2 h3 m.rev
      rw [Fin.rev_rev] at e'
      exact .inl ⟨s, m.rev, _, e.trans (congrFun e' _)⟩
    · exact .inl ⟨s, m, _, e⟩
  · exact .inl ⟨s, m, t, rfl⟩
  · exact .inr ⟨s, θ, rfl⟩
  · linarith [groundPoint_placedArc_snd_le t n hτ, twentyFive_le_stepStart (capRow T).length]

end IsPictureLink

end Canon.ChainMail

end
