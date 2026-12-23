/-
One-strand moves in a cell of which only the two ends are known to be pieces of bands.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.CellOfStrip
import Canon.Lemmas.Skein.TwistCount

/-!
# One-strand moves in a cell known at its two ends

Let a family of bands meet an oriented coordinate ball `φ` of a manifold in the image of a
picture which consists of a strip `S₀` of a cell `Γ` of the standard ball, inside the open cube
except at its two ends, and of a rest `Z` which misses the cell.  If the two flat ends of the
cell are affinely parametrised lengthwise pieces of bands of the family, then the cell is a cell
of the family (`Skein.KCF.exists_isCell_of_ends`, from `Skein.KCF.isCell_of_strip`); nothing is
assumed on the parametrisation of the bands inside the cell.  Two moves follow.

* `Skein.KCF.exists_move_of_ends`: the strip `S₀` may be replaced by a strip `S₁` of the cell
  which is joined to it by a family of germs of strips; the new framed link is isotopic to the
  old one, and its family of bands has the parametrisation of the old one at all parameters of
  the rest `Z`.
* `Skein.KCF.exists_isFramingTwist_of_ends`: if `S₀` is joined to the flat strip of the cell
  and the strip `S` of the cell to the straight strip with one full negative turn, then the
  framed link with the picture `Γ ∘ S ∪ Z` is, up to isotopy, a framed link of which the framed
  link of the family is, up to isotopy, a positive twist of the framing.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.KCF

open Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
  {Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {Z : Set (EuclideanSpace ℝ (Fin 3))}

omit [T2Space M] in
/-- A closed set which misses a cell of a family of bands stays, along the band of the cell, at a
positive distance from the window of parameters of the cell. -/
theorem IsCell.exists_pos_of_isClosed {γ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin n}
    {p₀ c₀ p₁ c₁ e : ℝ} (h : IsCell I o b γ i₀ p₀ c₀ p₁ c₁ e) {K : Set M} (hK : IsClosed K)
    (hdisj : Disjoint K (γ '' standardBall)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ s, |s| ≤ 1 → b i₀ (τ, s) ∈ K →
      ∀ k : ℤ, τ + (k : ℝ) ∉ Icc (min p₀ p₁ - δ) (max p₀ p₁ + δ) := by
  have hb := h.isBandFamily
  have hKd : ∀ τ s, |s| ≤ 1 → b i₀ (τ, s) ∈ K → τ ∉ uIcc p₀ p₁ := by
    intro τ s hs hτK hτ
    have h1 : b i₀ (τ, s) ∈ bandSet b ∩ γ '' standardBall := by
      rw [h.inter]
      exact ⟨(τ, s), ⟨hτ, abs_le.1 hs⟩, rfl⟩
    exact Set.disjoint_left.1 hdisj hτK h1.2
  set lo := min p₀ p₁ with hlo
  set hi := max p₀ p₁ with hhi
  set A : Set (ℝ × ℝ) := (Icc (lo - 1) (hi + 1) ×ˢ Icc (-1 : ℝ) 1) ∩ b i₀ ⁻¹' K with hA
  have hAc : IsCompact A :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (hK.preimage (hb.continuous i₀))
  have hAout : ∀ q ∈ A, 0 < max (lo - q.1) (q.1 - hi) := by
    rintro ⟨τ, s⟩ ⟨⟨-, hs⟩, hτK⟩
    have := hKd τ s (abs_le.2 hs) hτK
    rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at this
    rcases this with h | h
    · exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right (by linarith)
  obtain ⟨δ₀, hδ₀, hδ₀A⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ q ∈ A, δ₀ ≤ max (lo - q.1) (q.1 - hi) := by
    rcases A.eq_empty_or_nonempty with hAe | hAne
    · exact ⟨1, one_pos, by simp [hAe]⟩
    · have hcont : ContinuousOn (fun q : ℝ × ℝ => max (lo - q.1) (q.1 - hi)) A :=
        (Continuous.max (continuous_const.sub continuous_fst)
          (continuous_fst.sub continuous_const)).continuousOn
      obtain ⟨q₀, hq₀, hmin⟩ := hAc.exists_isMinOn hAne hcont
      exact ⟨_, hAout q₀ hq₀, fun q hq => hmin hq⟩
  refine ⟨min (δ₀ / 2) (1 / 2), by positivity, ?_⟩
  intro τ s hs hτK k hk
  have hle1 : min (δ₀ / 2) (1 / 2) ≤ δ₀ / 2 := min_le_left _ _
  have hle2 : min (δ₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hq : (τ + (k : ℝ), s) ∈ A := by
    refine ⟨⟨⟨by linarith [hk.1], by linarith [hk.2]⟩, abs_le.1 hs⟩, ?_⟩
    show b i₀ (τ + (k : ℝ), s) ∈ K
    rw [hb.apply_add_int]
    exact hτK
  have h1 := hδ₀A _ hq
  have h2 : max (lo - (τ + (k : ℝ))) (τ + (k : ℝ) - hi) ≤ δ₀ / 2 :=
    max_le (by linarith [hk.1]) (by linarith [hk.2])
  linarith

omit [T2Space M] in
/-- If a family of bands meets the coordinate ball `φ` in the image of a picture consisting of
a part `A` inside a cell `Γ` and of a rest `Z` which misses the cell, then it meets the cell in
the image of `A`. -/
theorem inter_image_cell (hφ : IsOrientedBall o φ) (hsub : Γ '' standardBall ⊆ standardBall)
    (hZ : Z ⊆ standardBall) (hdisj : Disjoint Z (Γ '' standardBall))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ Γ '' standardBall) {L : Set M}
    (hL : L ∩ φ '' standardBall = φ '' (A ∪ Z)) :
    L ∩ φ '' (Γ '' standardBall) = φ '' A := by
  apply Subset.antisymm
  · rintro x ⟨hx, p, hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hL.subset ⟨hx, p, hsub hp, rfl⟩
    have hqb : q ∈ standardBall := hq.elim (fun h => hsub (hA h)) fun h => hZ h
    have hqp' : q = p := hφ.2.2 hqb (hsub hp) hqp
    subst hqp'
    rcases hq with hq | hq
    · exact ⟨q, hq, rfl⟩
    · exact absurd hp (Set.disjoint_left.1 hdisj hq)
  · rintro x ⟨q, hq, rfl⟩
    exact ⟨(hL.superset ⟨q, Or.inl hq, rfl⟩).1, q, hA hq, rfl⟩

omit [T2Space M] in
/-- If a family of bands meets the coordinate ball `φ` in the image of a picture consisting of
a part `A` inside a cell `Γ` and of a rest `Z` which misses the cell, then outside the cell it
consists of its part outside the ball and of the image of the rest. -/
theorem diff_image_cell (hφ : IsOrientedBall o φ) (hsub : Γ '' standardBall ⊆ standardBall)
    (hZ : Z ⊆ standardBall) (hdisj : Disjoint Z (Γ '' standardBall))
    {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : A ⊆ Γ '' standardBall) {L : Set M}
    (hL : L ∩ φ '' standardBall = φ '' (A ∪ Z)) :
    L \ φ '' (Γ '' standardBall) = L \ φ '' standardBall ∪ φ '' Z := by
  apply Subset.antisymm
  · rintro x ⟨hx, hnot⟩
    by_cases hxb : x ∈ φ '' standardBall
    · obtain ⟨q, hq, rfl⟩ := hL.subset ⟨hx, hxb⟩
      rcases hq with hq | hq
      · exact absurd ⟨q, hA hq, rfl⟩ hnot
      · exact Or.inr ⟨q, hq, rfl⟩
    · exact Or.inl ⟨hx, hxb⟩
  · rintro x (⟨hx, hnot⟩ | ⟨q, hq, rfl⟩)
    · exact ⟨hx, fun hc => hnot (image_mono hsub hc)⟩
    · refine ⟨(hL.superset ⟨q, Or.inr hq, rfl⟩).1, ?_⟩
      rintro ⟨p, hp, hpq⟩
      have : p = q := hφ.2.2 (hsub hp) (hZ hq) hpq
      exact Set.disjoint_left.1 hdisj hq (this ▸ hp)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- The image of a strip of the standard ball under a cell lies in the cell. -/
theorem image_strip_subset_cell {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : IsStripOn 1 S ℓ) :
    Γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ⊆ Γ '' standardBall := by
  refine image_mono ?_
  rintro _ ⟨q, hq, rfl⟩
  exact hS.mem q.1 hq.1 q.2 (abs_le.2 hq.2)

/-- **A cell from its two ends.**  Let the family of bands `b` meet the oriented coordinate ball
`φ` in the image of a strip `S₀` of a cell `Γ` of the standard ball, which stays in the open cube
except at its two ends, and of a rest `Z` which misses the cell; let the two flat ends of the
cell be affinely parametrised lengthwise pieces of bands of the family.  Then the cell is a cell
of the family, which meets it in the strip. -/
theorem exists_isCell_of_ends (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b)
    (hΓ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ)
    (hsub : Γ '' standardBall ⊆ standardBall) (hZ : Z ⊆ standardBall)
    (hdisj : Disjoint Z (Γ '' standardBall))
    {S₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS₀ : IsStripOn 1 S₀ ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S₀ (t, s) k| < 3)
    (hbT : bandSet b ∩ φ '' standardBall =
      φ '' (Γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ Z))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = φ (Γ !₂[t, s / 4, 0]))
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = φ (Γ !₂[t, s / 4, 0])) :
    ∃ p₀ p₁ : ℝ, IsCell I o b (fun p => φ (Γ p)) i₀ p₀ w₀ p₁ w₁ e₀ ∧
      bandSet b ∩ (fun p => φ (Γ p)) '' standardBall =
        (fun p => φ (Γ p)) '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
  have hγ : IsOrientedBall o fun p => φ (Γ p) := hφ.comp_euclidean hΓ hsub
  have hset : bandSet b ∩ (fun p => φ (Γ p)) '' standardBall =
      (fun p => φ (Γ p)) '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← image_image φ Γ, ← image_image φ Γ]
    exact inter_image_cell hφ hsub hZ hdisj (image_strip_subset_cell hS₀) hbT
  obtain ⟨p₀, p₁, hcell⟩ :=
    isCell_of_strip hb hγ hS₀ hin hset hw₀ he₀ hw₁ he₁ hentry hexit
  exact ⟨p₀, p₁, hcell, hset⟩

/-- **A one-strand move in a cell known at its two ends.**  Let the family of bands `b` meet the
oriented coordinate ball `φ` in the image of a strip `S₀` of a cell `Γ` of the standard ball,
which stays in the open cube except at its two ends, and of a compact rest `Z` which misses the
cell; let the two flat ends of the cell be affinely parametrised lengthwise pieces of bands of
the family.  If the strip `S₀` is joined to the strip `S₁` of the cell by a family of germs of
strips, then the framed link of the family is isotopic to a framed link which differs from it
only in the ball, where it is the image of the picture `Γ ∘ S₁ ∪ Z`; it has a family of bands
`b'` which agrees with `b` at all parameters of the rest `Z`. -/
theorem exists_move_of_ends (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b)
    (hΓ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ)
    (hsub : Γ '' standardBall ⊆ standardBall) (hZ : Z ⊆ standardBall) (hZc : IsCompact Z)
    (hdisj : Disjoint Z (Γ '' standardBall))
    {S₀ S₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS₀ : IsStripOn 1 S₀ ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S₀ (t, s) k| < 3)
    (hbT : bandSet b ∩ φ '' standardBall =
      φ '' (Γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ Z))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = φ (Γ !₂[t, s / 4, 0]))
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = φ (Γ !₂[t, s / 4, 0]))
    (hS₁ : IsStripOn 1 S₁ ℓ) (hiso : StripIsotopic S₀ ℓ S₁ ℓ) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (hb' : IsBandFamily I b'),
      bandSet b' ∩ φ '' standardBall =
        φ '' (Γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ Z) ∧
      bandSet b' \ φ '' standardBall = bandSet b \ φ '' standardBall ∧
      (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M).IsotopicB ⟨bandSet b', n, b', hb', rfl⟩ ∧
      ∀ i τ s, |s| ≤ 1 → b i (τ, s) ∈ φ '' Z → b' i (τ, s) = b i (τ, s) := by
  obtain ⟨p₀, p₁, hcell, hset⟩ :=
    exists_isCell_of_ends hφ hb hΓ hsub hZ hdisj hS₀ hin hbT hw₀ he₀ hw₁ he₁ hentry hexit
  have hinj : InjOn φ standardBall := hφ.2.2
  have hγimg : (fun p => φ (Γ p)) '' standardBall = φ '' (Γ '' standardBall) :=
    (image_image φ Γ standardBall).symm
  have hSsub := image_strip_subset_cell (Γ := Γ) hS₁
  -- the rest of the picture stays away from the window
  have hKdisj : Disjoint (φ '' Z) ((fun p => φ (Γ p)) '' standardBall) := by
    rw [hγimg, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨p, hp, hpz⟩
    have : p = z := hinj (hsub hp) (hZ hz) hpz
    exact Set.disjoint_left.1 hdisj hz (this ▸ hp)
  obtain ⟨δ, hδ, hδK⟩ := hcell.exists_pos_of_isClosed
    (hZc.image hφ.1.continuous).isClosed hKdisj
  -- the move
  obtain ⟨b', t₀', c', e', hb', -, -, hset', hiso', -, hother, hoff⟩ :=
    hcell.exists_move hS₀ hS₁ hiso hset hδ
  have hdiff := diff_image_cell hφ hsub hZ hdisj (image_strip_subset_cell hS₀) hbT
  refine ⟨b', hb', ?_, ?_, hiso', ?_⟩
  · rw [hset', hγimg, hdiff, ← image_image φ Γ, union_assoc, union_inter_distrib_right,
      image_union, union_comm (φ '' Z)]
    have h1 : (bandSet b \ φ '' standardBall) ∩ φ '' standardBall = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_sdiff, mem_empty_iff_false, iff_false]
      tauto
    have h2 : (φ '' (Γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) ∪ φ '' Z) ∩
        φ '' standardBall =
        φ '' (Γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) ∪ φ '' Z :=
      inter_eq_left.2 (union_subset (image_mono (hSsub.trans hsub)) (image_mono hZ))
    rw [h1, h2, empty_union]
  · rw [hset', hγimg, hdiff, ← image_image φ Γ, union_assoc, union_sdiff_distrib]
    have h1 : (φ '' Z ∪ φ '' (Γ '' (S₁ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)))) \
        φ '' standardBall = ∅ :=
      sdiff_eq_empty.2 (union_subset (image_mono hZ) (image_mono (hSsub.trans hsub)))
    rw [h1, union_empty, sdiff_sdiff, union_self]
  · intro i τ s hs hτK
    by_cases hi : i = i₀
    · subst hi
      exact hoff τ s hs (hδK τ s hs hτK)
    · exact hother i hi τ s hs

/-- **A curl in a cell known at its two ends.**  Let the family of bands `b` meet the oriented
coordinate ball `φ` in the image of a strip `S₀` of a cell `Γ` of the standard ball, which stays
in the open cube except at its two ends and is joined to the flat strip of the cell, and of a
rest `Z` which misses the cell; let the two flat ends of the cell be affinely parametrised
lengthwise pieces of bands of the family.  If the strip `S` of the cell is joined to the
straight strip with one full negative turn by a family of germs of strips, then a framed link
`X` which differs from the link of `b` only in the ball, where it is the image of the picture
`Γ ∘ S ∪ Z`, is, up to isotopy, a framed link of which the link of `b` is, up to isotopy, a
positive twist of the framing. -/
theorem exists_isFramingTwist_of_ends (hφ : IsOrientedBall o φ) (hb : IsBandFamily I b)
    (hΓ : IsOrientedBall (Manifold.Orientation.euclidean 3) Γ)
    (hsub : Γ '' standardBall ⊆ standardBall) (hZ : Z ⊆ standardBall)
    (hdisj : Disjoint Z (Γ '' standardBall))
    {S₀ S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {ℓ : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS₀ : IsStripOn 1 S₀ ℓ)
    (hin : ∀ t ∈ Ioo (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ k, |S₀ (t, s) k| < 3)
    (hiso₀ : StripIsotopic S₀ ℓ
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ)
    (hbT : bandSet b ∩ φ '' standardBall =
      φ '' (Γ '' (S₀ '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ Z))
    {i₀ i₁ : Fin n} {a₀ w₀ e₀ a₁ w₁ e₁ : ℝ} (hw₀ : w₀ ≠ 0) (he₀ : |e₀| = 1) (hw₁ : w₁ ≠ 0)
    (he₁ : |e₁| = 1)
    (hentry : ∀ t ∈ Icc (-3 : ℝ) (-2), ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₀ (a₀ + w₀ * t, e₀ * s) = φ (Γ !₂[t, s / 4, 0]))
    (hexit : ∀ t ∈ Icc (2 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (a₁ + w₁ * t, e₁ * s) = φ (Γ !₂[t, s / 4, 0]))
    (hS : IsStripOn 1 S ℓ) (hiso : StripIsotopic S ℓ (angleStrip (turnAngle (-1))) ℓ)
    {X : FramedLink I M}
    (hX : (X : Set M) = bandSet b \ φ '' standardBall ∪
      φ '' (Γ '' (S '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) ∪ Z)) :
    ∃ X' L' : FramedLink I M, X'.IsotopicB X ∧
      L'.IsotopicB ⟨bandSet b, n, b, hb, rfl⟩ ∧ IsFramingTwist o X' L' := by
  obtain ⟨p₀, p₁, hcell, hset⟩ :=
    exists_isCell_of_ends hφ hb hΓ hsub hZ hdisj hS₀ hin hbT hw₀ he₀ hw₁ he₁ hentry hexit
  obtain ⟨b', t₀, c, e', hw, hdiff', -, -⟩ := hcell.exists_isWide one_pos
  have hγimg : (fun p => φ (Γ p)) '' standardBall = φ '' (Γ '' standardBall) :=
    (image_image φ Γ standardBall).symm
  have hdiff := diff_image_cell hφ hsub hZ hdisj (image_strip_subset_cell hS₀) hbT
  have hstrip : ∀ S' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      stripSet S' ℓ = S' '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
    intro S'
    rw [stripSet, iUnion_of_empty, union_empty]
  have e1 : (⟨bandSet b, n, b, hb, rfl⟩ : FramedLink I M) = surgeryLink hw hS₀ := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, hstrip, hdiff', ← hset]
    exact (sdiff_union_inter _ _).symm
  have e2 : X = surgeryLink hw hS := by
    refine FramedLink.ext ?_
    rw [coe_surgeryLink, hstrip, hdiff', hγimg, hdiff, hX, ← image_image φ Γ, union_assoc,
      image_union, union_comm (φ '' Z)]
  have hflat : StripIsotopic (angleStrip (turnAngleSucc (-1))) ℓ
      (fun q : ℝ × ℝ => (!₂[q.1, q.2 / 4, 0] : EuclideanSpace ℝ (Fin 3))) ℓ := by
    have h := stripIsotopic_angleStrip (k := 0) (contDiff_turnAngleSucc (-1))
      (contDiff_const (c := (0 : ℝ)))
      (fun t ht => by rw [turnAngleSucc_of_le (-1) (by linarith), turnAngle_of_le (-1) ht])
      (fun t ht => by rw [turnAngleSucc_of_ge (-1) (by linarith)]; simp) (fun _ _ => rfl)
      (fun _ _ => by simp) ℓ
    rw [angleStrip_zero] at h
    exact h
  refine ⟨surgeryLink hw (isStripOn_turnAngle (-1) ℓ),
    surgeryLink hw (isStripOn_turnAngleSucc (-1) ℓ), ?_, ?_,
    isFramingTwist_turnAngleSucc hw ℓ (-1)⟩
  · rw [e2]
    exact hiso.symm.isotopic hw (isStripOn_turnAngle (-1) ℓ) hS
  · rw [e1]
    exact (hflat.trans hiso₀.symm).isotopic hw (isStripOn_turnAngleSucc (-1) ℓ) hS₀

end Skein.KCF
