/-
The same side of a band is up on both strands of a crossing of a relative framed link.
-/
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Punctured.Planar
import Canon.Lemmas.Skein.RibbonSurgery.SidesArcs
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Topology.FinitePieces

/-!
# The same side is up at a crossing of a relative framed link

Let a relative framed link meet a coordinate cube `φ '' standardBall`, off the boundary of its
region, in the image of the standard crossing.  If the two smoothings of the crossing are
relative framed links with the same framed points, then the same side is up on both strands of
the crossing whenever the two strands lie on one component of the link or on two rectangles.
This is the hypothesis under which the bands of a smoothing are obtained from the bands of the
link by surgery.

On one closed band this is `Skein.mul_mul_mul_neg_of_crossing_of_eq`: the closed bands of the
parametrisations of the two smoothings sweep out the smoothed closed bands, and otherwise one of
them would contain a Möbius band.

On rectangles there is no Möbius band, and the directions of the framed points decide.  A band
of one of the two smoothings joins an end of the upper band of the crossing to an end of the
lower band, and beyond these two ends the rectangles of the link run to framed points without
coming back to the cube.  The two runs and the band of the smoothing form an embedded rectangle
`F`, which lies in one rectangle `g` of the smoothed link and ends on the two framed points at
the ends of `g`.  The map `g⁻¹ ∘ F` of the rectangle into itself carries the two short sides to
the two short sides; if the wrong side were up, it would turn one of them over, and the images of
the two long edges would be paths joining opposite corners of the rectangle.  Such paths meet
(`Skein.Punctured.exists_eq_of_crossing`), against injectivity.

## Main results

* `Skein.eq_of_image_subset_of_ends`: a rectangle inside a rectangle, from one short side to the
  other one, is not turned over.
* `Skein.IsRelLinkParam.exists_subset_image_of_isPreconnected`: a connected subset of a relative
  framed link through the centre of a framed point lies in one rectangle.
* `Skein.IsRelLinkParam.arcSet_eq_of_diff_eq`: a change of a relative framed link inside a ball
  which misses its rectangles does not change the set swept out by the rectangles.
* `Skein.IsRelLinkParam.exists_leg`: the part of a rectangle between a framed point and a ball,
  as an embedded rectangle.
* `Skein.IsRelLinkParam.mul_mul_mul_neg_of_chain`: the same side is up, if a band of a smoothing
  joins two ends of the bands of the crossing beyond which the rectangles leave the cube.
* `Skein.IsRelLinkParam.mul_mul_mul_neg_of_band`: the same side is up on both strands, if one
  closed band crosses itself.
* `Skein.IsRelLinkParam.mul_mul_mul_neg_of_crossing`: the same side is up on both strands of a
  crossing of one component, or of two rectangles, of a relative framed link whose two
  smoothings are relative framed links.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KRel

/-! ### A rectangle inside a rectangle is not turned over -/

/-- A continuous injective map of the rectangle `[0, 1] × [-1, 1]` to itself does not keep the
side `u = 0` in place, up to the sign `σ` of the transverse coordinate, and turn the side
`u = 1` over: the images of the two long edges would be paths joining opposite corners of the
rectangle, and such paths meet. -/
theorem not_injOn_of_turned {h : ℝ × ℝ → ℝ × ℝ} (hc : ContinuousOn h bandRect)
    (hm : MapsTo h bandRect bandRect) (hi : InjOn h bandRect) {σ : ℝ} (hσ : |σ| = 1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, h (0, t) = (0, σ * t))
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, h (1, t) = (1, -σ * t)) : False := by
  have hσ2 : σ * σ = 1 := mul_self_eq_one_of_abs_eq_one hσ
  have hσm : σ ∈ Icc (-1 : ℝ) 1 := abs_le.1 hσ.le
  have hσm' : -σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσm.2], by linarith [hσm.1]⟩
  have hedge : ∀ τ ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ((s, τ) : ℝ × ℝ) ∈ bandRect :=
    fun τ hτ s hs => ⟨hs, hτ⟩
  have hcont : ∀ τ ∈ Icc (-1 : ℝ) 1, ContinuousOn (fun s : ℝ => h (s, τ)) (Icc 0 1) :=
    fun τ hτ => hc.comp (by fun_prop) fun s hs => hedge τ hτ s hs
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Punctured.exists_eq_of_crossing (p := fun s => h (s, σ))
    (q := fun s => h (s, -σ)) (hcont σ hσm) (hcont (-σ) hσm')
    (fun t ht => by
      simp only [h0 σ hσm, h1 σ hσm]
      exact (hm (hedge (-σ) hσm' t ht)).1)
    (fun s hs => by
      simp only [h0 (-σ) hσm', h1 (-σ) hσm']
      have := (hm (hedge σ hσm s hs)).2
      have e1 : σ * -σ = -1 := by rw [mul_neg, hσ2]
      have e2 : -σ * -σ = 1 := by rw [neg_mul_neg, hσ2]
      rw [e1, e2]
      exact this)
  have := congrArg Prod.snd (hi (hedge σ hσm s hs) (hedge (-σ) hσm' t ht) hst)
  simp only at this
  have h2 : σ = 0 := by linarith
  rw [h2] at hσ2
  norm_num at hσ2

/-- **A rectangle inside a rectangle is not turned over.**  Let `f` and `g` be continuous
injective maps of the rectangle `[0, 1] × [-1, 1]` into a Hausdorff space, the image of `f`
lying in the image of `g`.  If the side `u = 0` of `f` is a short side of `g`, read with the
transverse sign `ε₀`, and the side `u = 1` of `f` is the other short side of `g`, read with the
transverse sign `ε₁`, then `ε₀ = ε₁`. -/
theorem eq_of_image_subset_of_ends {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : ℝ × ℝ → X} (hf : ContinuousOn f bandRect) (hg : ContinuousOn g bandRect)
    (hfi : InjOn f bandRect) (hgi : InjOn g bandRect) (himg : f '' bandRect ⊆ g '' bandRect)
    {η ε₀ ε₁ : ℝ} (hη : η = 0 ∨ η = 1) (hε₀ : |ε₀| = 1) (hε₁ : |ε₁| = 1)
    (h0 : ∀ t ∈ Icc (-1 : ℝ) 1, f (0, t) = g (η, ε₀ * t))
    (h1 : ∀ t ∈ Icc (-1 : ℝ) 1, f (1, t) = g (1 - η, ε₁ * t)) : ε₀ = ε₁ := by
  have hR : IsCompact (bandRect : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨h, hc, hm, hh⟩ := RibbonSurgery.exists_continuousOn_comp_eq hR hf hg hgi himg
  have hi : InjOn h bandRect := fun p hp q hq hpq =>
    hfi hp hq (by rw [← hh p hp, ← hh q hq, hpq])
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hηm : η ∈ Icc (0 : ℝ) 1 := by rcases hη with rfl | rfl <;> assumption
  have hηm' : 1 - η ∈ Icc (0 : ℝ) 1 := by
    rcases hη with rfl | rfl
    · rwa [sub_zero]
    · rwa [sub_self]
  have e0 : ∀ t ∈ Icc (-1 : ℝ) 1, h (0, t) = (η, ε₀ * t) := fun t ht =>
    hgi (hm ⟨z0, ht⟩) ⟨hηm, hmul hε₀ t ht⟩ ((hh _ ⟨z0, ht⟩).trans (h0 t ht))
  have e1 : ∀ t ∈ Icc (-1 : ℝ) 1, h (1, t) = (1 - η, ε₁ * t) := fun t ht =>
    hgi (hm ⟨z1, ht⟩) ⟨hηm', hmul hε₁ t ht⟩ ((hh _ ⟨z1, ht⟩).trans (h1 t ht))
  by_contra hne
  have hε : ε₁ = -ε₀ := by
    rcases abs_eq_abs.1 (hε₁.trans hε₀.symm) with h | h
    · exact absurd h.symm hne
    · exact h
  rcases hη with rfl | rfl
  · refine not_injOn_of_turned hc hm hi hε₀ e0 fun t ht => ?_
    rw [e1 t ht, hε, sub_zero]
  · have hflip : ∀ p : ℝ × ℝ, p ∈ bandRect → ((1 - p.1, p.2) : ℝ × ℝ) ∈ bandRect :=
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
    refine not_injOn_of_turned (h := fun p => h (1 - p.1, p.2)) (σ := ε₁)
      (hc.comp (by fun_prop) hflip) (fun p hp => hm (hflip p hp)) (fun p hp q hq hpq => ?_) hε₁
      (fun t ht => ?_) fun t ht => ?_
    · have := hi (hflip p hp) (hflip q hq) hpq
      rw [Prod.mk.injEq] at this
      exact Prod.ext (by linarith [this.1]) this.2
    · change h (1 - 0, t) = _
      rw [sub_zero, e1 t ht, sub_self]
    · change h (1 - 1, t) = _
      rw [sub_self, e0 t ht, hε, neg_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {N : Set W} {k n m n' m' : ℕ} {ξ : Fin k → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
  {a' : Fin m' → ℝ × ℝ → W}

/-! ### The pieces of a relative framed link -/

/-- The rectangles of a relative framed link are continuous. -/
private theorem IsRelLinkParam.continuousOn_arc (h : IsRelLinkParam I N ξ b a) (j : Fin m) :
    ContinuousOn (a j) bandRect :=
  (h.2.2.1 j).continuousOn

/-- The rectangles of a relative framed link are injective. -/
private theorem IsRelLinkParam.injOn_arc (h : IsRelLinkParam I N ξ b a) (j : Fin m) :
    InjOn (a j) bandRect := fun p hp q hq hpq =>
  (h.2.2.2.2.1 j j p hp q hq hpq).2

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- A point of a rectangle lies in the set swept out by the rectangles. -/
private theorem mem_arcSet_of_mem_bandRect (a : Fin m → ℝ × ℝ → W) (j : Fin m) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : a j p ∈ arcSet a :=
  ⟨j, p.1, p.2, hp.1.1, hp.1.2, abs_le.2 hp.2, rfl⟩

/-- The set swept out by the rectangles of a relative framed link is closed. -/
private theorem IsRelLinkParam.isClosed_arcSet (h : IsRelLinkParam I N ξ b a) :
    IsClosed (arcSet a) := by
  rw [← arcBandSet_eq_arcSet]
  exact isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.continuousOn_arc j)).isClosed

/-- The set swept out by the closed bands of a relative framed link is closed. -/
private theorem IsRelLinkParam.isClosed_bandSet (h : IsRelLinkParam I N ξ b a) :
    IsClosed (bandSet b) := by
  rw [bandSet_eq_iUnion]
  exact isClosed_iUnion_of_finite fun i => (h.1.isCompact_band i).isClosed

/-- The closed bands of a relative framed link miss its rectangles. -/
private theorem IsRelLinkParam.disjoint_bandSet_arcSet (h : IsRelLinkParam I N ξ b a) :
    Disjoint (bandSet b) (arcSet a) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', h0, h1, ht', he⟩
  exact h.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨h0, h1⟩, abs_le.1 ht'⟩ he.symm

/-- The centre of a framed point lies on a rectangle of a relative framed link. -/
private theorem IsRelLinkParam.center_mem_arcSet (h : IsRelLinkParam I N ξ b a) (i : Fin k) :
    ξ i 0 ∈ arcSet a := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨j, hj | hj⟩ := h.2.2.2.2.2.2.2.2 i
  · rw [← hj]
    exact mem_arcSet_of_mem_bandRect a j ⟨left_mem_Icc.2 zero_le_one, hz⟩
  · rw [← hj]
    exact mem_arcSet_of_mem_bandRect a j ⟨right_mem_Icc.2 zero_le_one, hz⟩

omit [IsManifold I ∞ W] [T2Space W] in
/-- A rectangle is connected. -/
private theorem isPreconnected_image_bandRect {f : ℝ × ℝ → W} (hf : ContinuousOn f bandRect) :
    IsPreconnected (f '' bandRect) :=
  (((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
    hf).isPreconnected

/-- A preconnected subset of a relative framed link which meets the rectangles lies in the
rectangles. -/
private theorem IsRelLinkParam.subset_arcSet_of_isPreconnected (h : IsRelLinkParam I N ξ b a)
    {D : Set W} (hD : IsPreconnected D) (hsub : D ⊆ bandSet b ∪ arcSet a)
    (hne : (D ∩ arcSet a).Nonempty) : D ⊆ arcSet a := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hD _ _ h.isClosed_bandSet
    h.isClosed_arcSet hsub (by rw [h.disjoint_bandSet_arcSet.inter_eq, inter_empty])
    with h1 | h1
  · obtain ⟨x, hx, hx'⟩ := hne
    exact absurd hx' (Set.disjoint_left.1 h.disjoint_bandSet_arcSet (h1 hx))
  · exact h1

/-- **A connected set through the centre of a framed point lies in one rectangle.**  A
preconnected subset of a relative framed link which contains the centre of a framed point lies
in one of the rectangles of the link. -/
theorem IsRelLinkParam.exists_subset_image_of_isPreconnected (h : IsRelLinkParam I N ξ b a)
    {D : Set W} (hD : IsPreconnected D) (hsub : D ⊆ bandSet b ∪ arcSet a) {i : Fin k}
    (hi : ξ i 0 ∈ D) : ∃ j, D ⊆ a j '' bandRect := by
  have hD' : D ⊆ ⋃ j, a j '' bandRect := by
    have := h.subset_arcSet_of_isPreconnected hD hsub ⟨_, hi, h.center_mem_arcSet i⟩
    rwa [← arcBandSet_eq_arcSet] at this
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hD' hi)
  refine ⟨j, FinitePieces.subset_of_inter_nonempty (fun j => ?_) ?_ hD hD' ⟨_, hi, hj⟩⟩
  · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (h.continuousOn_arc j)).isClosed
  · intro j j' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', hpp⟩
    exact hne (h.2.2.2.2.1 j' j p' hp' p hp hpp).1.symm

/-- **The rectangles of a link changed inside a ball which they miss.**  Two relative framed
links whose framed points have the same centres, and which agree outside a compact set, sweep out
the same rectangles, if the rectangles of the first one miss the compact set. -/
theorem IsRelLinkParam.arcSet_eq_of_diff_eq (h : IsRelLinkParam I N ξ b a) {ξ' : Fin k → ℝ → W}
    (hξ' : ∀ i, ξ' i 0 = ξ i 0) (h' : IsRelLinkParam I N ξ' b' a') {B : Set W} (hB : IsCompact B)
    (hdisj : Disjoint (arcSet a) B)
    (hout : (bandSet b ∪ arcSet a) \ B = (bandSet b' ∪ arcSet a') \ B) :
    arcSet a' = arcSet a := by
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨left_mem_Icc.2 zero_le_one, by norm_num, by norm_num⟩
  have hcl : IsClosed (B ∪ bandSet b) := hB.isClosed.union h.isClosed_bandSet
  have hd : Disjoint (B ∪ bandSet b) (arcSet a) :=
    Set.disjoint_union_left.2 ⟨hdisj.symm, h.disjoint_bandSet_arcSet⟩
  apply Subset.antisymm
  · rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hp : ((s, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
    have hsub : a' j '' bandRect ⊆ (B ∪ bandSet b) ∪ arcSet a := by
      rintro _ ⟨p, hp, rfl⟩
      by_cases hx : a' j p ∈ B
      · exact Or.inl (Or.inl hx)
      · have : a' j p ∈ (bandSet b ∪ arcSet a) \ B := by
          rw [hout]
          exact ⟨Or.inr (mem_arcSet_of_mem_bandRect a' j hp), hx⟩
        rcases this.1 with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
    obtain ⟨i, i', hi⟩ := h'.2.2.2.2.2.2.2.1 j
    have hi0 : a' j (0, 0) = ξ i 0 := by
      have := (hi 0 ⟨by norm_num, by norm_num⟩).1
      rwa [neg_zero, hξ'] at this
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_image_bandRect (h'.continuousOn_arc j)) _ _ hcl h.isClosed_arcSet hsub
      (by rw [hd.inter_eq, inter_empty]) with h1 | h1
    · have h2 := h1 (mem_image_of_mem _ hz)
      rw [hi0] at h2
      exact absurd (h.center_mem_arcSet i) (Set.disjoint_left.1 hd h2)
    · exact h1 (mem_image_of_mem _ hp)
  · rintro x ⟨j, s, t, hs0, hs1, ht, rfl⟩
    have hp : ((s, t) : ℝ × ℝ) ∈ bandRect := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
    have hsub : a j '' bandRect ⊆ bandSet b' ∪ arcSet a' := by
      rintro _ ⟨p, hp, rfl⟩
      have hx : a j p ∈ arcSet a := mem_arcSet_of_mem_bandRect a j hp
      have : a j p ∈ (bandSet b' ∪ arcSet a') \ B := by
        rw [← hout]
        exact ⟨Or.inr hx, Set.disjoint_left.1 hdisj hx⟩
      exact this.1
    obtain ⟨i, i', hi⟩ := h.2.2.2.2.2.2.2.1 j
    have hi0 : a j (0, 0) = ξ i 0 := by
      have := (hi 0 ⟨by norm_num, by norm_num⟩).1
      rwa [neg_zero] at this
    exact h'.subset_arcSet_of_isPreconnected
      (isPreconnected_image_bandRect (h.continuousOn_arc j)) hsub
      ⟨_, mem_image_of_mem _ hz, by rw [hi0, ← hξ']; exact h'.center_mem_arcSet i⟩
      (mem_image_of_mem _ hp)

/-! ### The part of a rectangle between a framed point and the ball -/

/-- **A leg of a rectangle.**  Let the rectangle `a j` of a relative framed link be in the set
`B`, which misses the boundary of the region, at the parameter `s₀`, and outside `B` at all
parameters beyond `s₀` in the direction of the sign of `w`.  Then the part of the rectangle from
its end in this direction to the parameter `s₀`, with the transverse coordinate multiplied by the
sign `e`, is an embedded rectangle `G`: it starts with a framed point, run through along its
direction or against it according to the signs of `w` and `e`, it ends with the transversal of
the parameter `s₀`, and it meets `B` only there. -/
theorem IsRelLinkParam.exists_leg (h : IsRelLinkParam I N ξ b a) {B : Set W}
    (hbd : Disjoint B (regionBoundary I N)) (j : Fin m) {s₀ w e : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hw : w ≠ 0) (he : |e| = 1) (hin : a j (s₀, 0) ∈ B)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, 0 < w * (s - s₀) → ∀ t ∈ Icc (-1 : ℝ) 1, a j (s, t) ∉ B) :
    ∃ (G : ℝ × ℝ → W) (i : Fin k), ContinuousOn G bandRect ∧ InjOn G bandRect ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, G (1, t) = a j (s₀, e * t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, G (0, t) = ξ i ((if 0 < w then 1 else -1) * e * t)) ∧
      (∀ q ∈ bandRect, G q ∈ B → q.1 = 1) ∧
      ∀ q ∈ bandRect, ∃ p ∈ bandRect, G q = a j p ∧ 0 ≤ w * (p.1 - s₀) := by
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmul : ∀ t ∈ Icc (-1 : ℝ) 1, e * t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 ht)
  have he0 : e ≠ 0 := fun h0 => by rw [h0, abs_zero] at he; exact zero_ne_one he
  -- the parameter `s₀` is not an end of the rectangle
  have hne : s₀ ≠ 0 ∧ s₀ ≠ 1 := by
    constructor <;> intro h0 <;>
      exact Set.disjoint_left.1 hbd hin (((h.2.2.2.2.2.2.1 j (s₀, 0) ⟨hs₀, hz⟩).2).2
        (by simp [h0]))
  -- the end `E` of the rectangle in the direction of `w`
  obtain ⟨E, hE, hEw, i, hi⟩ : ∃ E : ℝ, (E = 0 ∨ E = 1) ∧ 0 < w * (E - s₀) ∧ ∃ i : Fin k,
      ∀ t ∈ Icc (-1 : ℝ) 1, a j (E, e * t) = ξ i ((if 0 < w then 1 else -1) * e * t) := by
    obtain ⟨i, i', hii⟩ := h.2.2.2.2.2.2.2.1 j
    by_cases hpos : 0 < w
    · refine ⟨1, Or.inr rfl, mul_pos hpos (by
        have := lt_of_le_of_ne hs₀.2 hne.2
        linarith), i', fun t ht => ?_⟩
      rw [if_pos hpos, one_mul]
      exact (hii _ (hmul t ht)).2
    · have hneg : w < 0 := lt_of_le_of_ne (not_lt.1 hpos) hw
      refine ⟨0, Or.inl rfl, mul_pos_of_neg_of_neg hneg (by
        have := lt_of_le_of_ne hs₀.1 (Ne.symm hne.1)
        linarith), i, fun t ht => ?_⟩
      rw [if_neg hpos, (hii _ (hmul t ht)).1]
      congr 1
      ring
  have hE01 : E ∈ Icc (0 : ℝ) 1 := by
    rcases hE with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hEne : s₀ - E ≠ 0 := fun h0 => by
    have : E - s₀ = 0 := by linarith
    rw [this, mul_zero] at hEw
    exact lt_irrefl _ hEw
  -- the parameters of the leg
  have hmem : ∀ q ∈ bandRect, ((E + q.1 * (s₀ - E), e * q.2) : ℝ × ℝ) ∈ bandRect := by
    intro q hq
    refine ⟨⟨?_, ?_⟩, hmul q.2 hq.2⟩
    · have h1 : E + q.1 * (s₀ - E) = (1 - q.1) * E + q.1 * s₀ := by ring
      rw [h1]
      exact add_nonneg (mul_nonneg (by linarith [hq.1.2]) hE01.1) (mul_nonneg hq.1.1 hs₀.1)
    · have h1 : 1 - (E + q.1 * (s₀ - E)) = (1 - q.1) * (1 - E) + q.1 * (1 - s₀) := by ring
      have h2 : 0 ≤ (1 - q.1) * (1 - E) + q.1 * (1 - s₀) :=
        add_nonneg (mul_nonneg (by linarith [hq.1.2]) (by linarith [hE01.2]))
          (mul_nonneg hq.1.1 (by linarith [hs₀.2]))
      linarith
  have hside : ∀ q : ℝ × ℝ, w * (E + q.1 * (s₀ - E) - s₀) = w * (E - s₀) * (1 - q.1) := fun q => by
    ring
  refine ⟨fun q => a j (E + q.1 * (s₀ - E), e * q.2), i, ?_, ?_, fun t ht => ?_, fun t ht => ?_,
    fun q hq hqB => ?_, fun q hq => ⟨_, hmem q hq, rfl, ?_⟩⟩
  · exact (h.continuousOn_arc j).comp (by fun_prop) hmem
  · intro q hq q' hq' hqq
    have h1 := h.injOn_arc j (hmem q hq) (hmem q' hq') hqq
    rw [Prod.mk.injEq] at h1
    refine Prod.ext ?_ (mul_left_cancel₀ he0 h1.2)
    have h2 : q.1 * (s₀ - E) = q'.1 * (s₀ - E) := by linarith [h1.1]
    exact mul_right_cancel₀ hEne h2
  · change a j (E + 1 * (s₀ - E), e * t) = _
    congr 2
    ring
  · change a j (E + 0 * (s₀ - E), e * t) = _
    rw [zero_mul, add_zero]
    exact hi t ht
  · by_contra hq1
    have hlt : 0 < 1 - q.1 := by
      have := lt_of_le_of_ne hq.1.2 hq1
      linarith
    refine hP _ (hmem q hq).1 ?_ _ (hmem q hq).2 hqB
    rw [hside]
    exact mul_pos hEw hlt
  · change 0 ≤ w * (E + q.1 * (s₀ - E) - s₀)
    rw [hside]
    exact mul_nonneg hEw.le (by linarith [hq.1.2])

/-! ### A chain of a leg, a band of a smoothing and a leg -/

/-- **Two legs joined by a band of a smoothing.**  Let the upper and the lower band of the
standard crossing, seen through `φ`, be lengthwise pieces of the rectangles `a j₁` and `a j₂` of
a relative framed link, and let the band `smoothingArc α β` of a smoothing join an end of the
upper band beyond which `a j₁` stays outside the ball to an end of the lower band beyond which
`a j₂` stays outside the ball.  If a relative framed link with the same framed points contains
the image of this band and the part of the given link outside the ball, then `c₁ e₁ c₂ e₂ < 0`:
the part of `a j₁` beyond the upper band, the band of the smoothing and the part of `a j₂`
beyond the lower band form an embedded rectangle inside one rectangle of the second link, and
such a rectangle is not turned over between its two ends. -/
theorem IsRelLinkParam.mul_mul_mul_neg_of_chain (h : IsRelLinkParam I N ξ b a)
    (hξ : IsFramedPoints I N ξ) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (hbd : ∀ p ∈ standardBall, φ p ∉ regionBoundary I N)
    {j₁ j₂ : Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ Icc (0 : ℝ) 1 ∧ a j₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ Icc (0 : ℝ) 1 ∧ a j₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    {α β : ℝ} (hα : |α| = 1) (hβ : |β| = 1)
    (hP₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < α * c₁ * (s - (t₁ + c₁ * (3 * α))) →
      ∀ t ∈ Icc (-1 : ℝ) 1, a j₁ (s, t) ∉ φ '' standardBall)
    (hP₂ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < β * c₂ * (s - (t₂ + c₂ * (3 * β))) →
      ∀ t ∈ Icc (-1 : ℝ) 1, a j₂ (s, t) ∉ φ '' standardBall)
    (h' : IsRelLinkParam I N ξ b' a')
    (harc : φ '' smoothingArc α β ⊆ bandSet b' ∪ arcSet a')
    (hout : (bandSet b ∪ arcSet a) \ φ '' standardBall ⊆ bandSet b' ∪ arcSet a') :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  have hα2 := mul_self_eq_one_of_abs_eq_one hα
  have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
  have he₁2 := mul_self_eq_one_of_abs_eq_one he₁
  have he₂2 := mul_self_eq_one_of_abs_eq_one he₂
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  have h3 : ∀ {ε : ℝ}, |ε| = 1 → 3 * ε ∈ Icc (-3 : ℝ) 3 := fun hε => by
    have := abs_le.1 hε.le
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hBd : Disjoint (φ '' standardBall) (regionBoundary I N) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩
    exact hbd p hp
  have hrect : (bandRect : Set (ℝ × ℝ)) = Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := rfl
  -- the two anchors on the boundary of the ball
  have hin₁ : a j₁ (t₁ + c₁ * (3 * α), 0) = φ (overStrip (3 * α, 0)) := by
    have := (hover _ (h3 hα) 0 hz).2
    rwa [mul_zero] at this
  have hin₂ : a j₂ (t₂ + c₂ * (3 * β), 0) = φ (underStrip (3 * β, 0)) := by
    have := (hunder _ (h3 hβ) 0 hz).2
    rwa [mul_zero] at this
  have hmem₁ : a j₁ (t₁ + c₁ * (3 * α), 0) ∈ φ '' standardBall := by
    rw [hin₁]
    exact mem_image_of_mem _ (overStrip_mem_standardBall ⟨h3 hα, hz⟩)
  have hmem₂ : a j₂ (t₂ + c₂ * (3 * β), 0) ∈ φ '' standardBall := by
    rw [hin₂]
    exact mem_image_of_mem _ (underStrip_mem_standardBall ⟨h3 hβ, hz⟩)
  have hw₁ : α * c₁ ≠ 0 := mul_ne_zero (fun h0 => by rw [h0, abs_zero] at hα; exact zero_ne_one hα)
    hc₁
  have hw₂ : β * c₂ ≠ 0 := mul_ne_zero (fun h0 => by rw [h0, abs_zero] at hβ; exact zero_ne_one hβ)
    hc₂
  -- the two legs
  obtain ⟨G₁, iA, hG₁c, hG₁i, hG₁1, hG₁0, hG₁B, hG₁p⟩ := h.exists_leg hBd j₁
    (hover _ (h3 hα) 0 hz).1 hw₁ (e := e₁ * β) (by rw [abs_mul, he₁, hβ, one_mul]) hmem₁ hP₁
  obtain ⟨G₃, iB, hG₃c, hG₃i, hG₃1, hG₃0, hG₃B, hG₃p⟩ := h.exists_leg hBd j₂
    (hunder _ (h3 hβ) 0 hz).1 hw₂ (e := e₂ * α) (by rw [abs_mul, he₂, hα, one_mul]) hmem₂ hP₂
  -- the band of the smoothing
  obtain ⟨F₂, hF₂⟩ : ∃ F₂ : ℝ × ℝ → W, F₂ = fun q => φ (arcPiece α β q) := ⟨_, rfl⟩
  obtain ⟨F₃, hF₃⟩ : ∃ F₃ : ℝ × ℝ → W, F₃ = fun q => G₃ (1 - q.1, q.2) := ⟨_, rfl⟩
  have hflip : ∀ p : ℝ × ℝ, p ∈ bandRect → ((1 - p.1, p.2) : ℝ × ℝ) ∈ bandRect :=
    fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  have harcmem : ∀ q ∈ bandRect, arcPiece α β q ∈ smoothingArc α β := fun q hq => by
    rw [← image_arcPiece hα hβ]
    exact mem_image_of_mem _ hq
  have hF₂B : ∀ q ∈ bandRect, F₂ q ∈ φ '' standardBall := fun q hq => by
    rw [hF₂]
    exact mem_image_of_mem _ (smoothingArc_subset_standardBall _ _ (harcmem q hq))
  have hF₂c : ContinuousOn F₂ bandRect := by
    rw [hF₂]
    exact (hφ.comp (continuous_arcPiece α β)).continuousOn
  have hF₂i : InjOn F₂ bandRect := by
    rw [hF₂]
    intro q hq q' hq' hqq
    exact injOn_arcPiece hα hβ hq hq' (hinj (smoothingArc_subset_standardBall _ _ (harcmem q hq))
      (smoothingArc_subset_standardBall _ _ (harcmem q' hq')) hqq)
  have hF₃c : ContinuousOn F₃ bandRect := by
    rw [hF₃]
    exact hG₃c.comp (by fun_prop) hflip
  have hF₃i : InjOn F₃ bandRect := by
    rw [hF₃]
    intro q hq q' hq' hqq
    have := hG₃i (hflip q hq) (hflip q' hq') hqq
    rw [Prod.mk.injEq] at this
    exact Prod.ext (by linarith [this.1]) this.2
  -- the junctions
  have hj₁ : ∀ t ∈ Icc (-1 : ℝ) 1, G₁ (1, t) = F₂ (0, t) := by
    intro t ht
    rw [hG₁1 t ht, hF₂]
    change _ = φ (arcPiece α β (0, t))
    rw [arcPiece_zero hα hβ ht, ← (hover _ (h3 hα) _ (hmul hβ t ht)).2, mul_assoc]
  have hj₂ : ∀ t ∈ Icc (-1 : ℝ) 1, F₂ (1, t) = F₃ (0, t) := by
    intro t ht
    rw [hF₂, hF₃]
    change φ (arcPiece α β (1, t)) = G₃ (1 - 0, t)
    rw [sub_zero, hG₃1 t ht, arcPiece_one hα hβ ht, ← (hunder _ (h3 hβ) _ (hmul hα t ht)).2,
      mul_assoc]
  -- the two legs are disjoint
  have hlegs : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, G₁ q ≠ G₃ q' := by
    intro q hq q' hq' hqq
    obtain ⟨p, hp, hGp, hpw⟩ := hG₁p q hq
    obtain ⟨p', hp', hGp', hpw'⟩ := hG₃p q' hq'
    rw [hGp, hGp'] at hqq
    obtain ⟨rfl, rfl⟩ := h.2.2.2.2.1 j₁ j₂ p hp p' hp' hqq
    have hne : t₁ + c₁ * (3 * α) ≠ t₂ + c₂ * (3 * β) := by
      intro heq
      rw [heq, hin₂] at hin₁
      exact overStrip_ne_underStrip (p := (3 * α, 0)) (q := (3 * β, 0)) hz
        (hinj (overStrip_mem_standardBall ⟨h3 hα, hz⟩)
          (underStrip_mem_standardBall ⟨h3 hβ, hz⟩) hin₁.symm)
    have h1 : ¬ 0 < α * c₁ * (t₂ + c₂ * (3 * β) - (t₁ + c₁ * (3 * α))) := fun hpos =>
      hP₁ _ (hunder _ (h3 hβ) 0 hz).1 hpos 0 hz hmem₂
    have h2 : ¬ 0 < β * c₂ * (t₁ + c₁ * (3 * α) - (t₂ + c₂ * (3 * β))) := fun hpos =>
      hP₂ _ (hover _ (h3 hα) 0 hz).1 hpos 0 hz hmem₁
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hw1 : α * c₁ < 0 := by
        by_contra hcon
        have hpos : 0 < α * c₁ := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hw₁)
        exact h1 (mul_pos hpos (by linarith))
      have hw2 : 0 < β * c₂ := by
        by_contra hcon
        have hneg : β * c₂ < 0 := lt_of_le_of_ne (not_lt.1 hcon) hw₂
        exact h2 (mul_pos_of_neg_of_neg hneg (by linarith))
      have e1 : p.1 - (t₁ + c₁ * (3 * α)) ≤ 0 := by
        by_contra hcon
        have := mul_neg_of_neg_of_pos hw1 (not_le.1 hcon)
        linarith
      have e2 : 0 ≤ p.1 - (t₂ + c₂ * (3 * β)) := by
        by_contra hcon
        have := mul_neg_of_pos_of_neg hw2 (not_le.1 hcon)
        linarith
      linarith
    · have hw1 : 0 < α * c₁ := by
        by_contra hcon
        have hneg : α * c₁ < 0 := lt_of_le_of_ne (not_lt.1 hcon) hw₁
        exact h1 (mul_pos_of_neg_of_neg hneg (by linarith))
      have hw2 : β * c₂ < 0 := by
        by_contra hcon
        have hpos : 0 < β * c₂ := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hw₂)
        exact h2 (mul_pos hpos (by linarith))
      have e1 : 0 ≤ p.1 - (t₁ + c₁ * (3 * α)) := by
        by_contra hcon
        have := mul_neg_of_pos_of_neg hw1 (not_le.1 hcon)
        linarith
      have e2 : p.1 - (t₂ + c₂ * (3 * β)) ≤ 0 := by
        by_contra hcon
        have := mul_neg_of_neg_of_pos hw2 (not_le.1 hcon)
        linarith
      linarith
  -- the chain is an embedded rectangle
  have hF₁₂ : ∀ q ∈ bandRect, ∀ q' ∈ bandRect, G₁ q = F₂ q' →
      q.1 = 1 ∧ q'.1 = 0 ∧ q.2 = q'.2 := by
    intro q hq q' hq' hqq
    have hq1 : q.1 = 1 := hG₁B q hq (by rw [hqq]; exact hF₂B q' hq')
    have e : q = (1, q.2) := Prod.ext hq1 rfl
    rw [e, hj₁ q.2 hq.2] at hqq
    have := hF₂i (show ((0 : ℝ), q.2) ∈ bandRect from ⟨z0, hq.2⟩) hq' hqq
    exact ⟨hq1, by rw [← this], by rw [← this]⟩
  have hF₁₂₃ : ∀ q ∈ bandRect, ∀ q' ∈ bandRect,
      RibbonSurgery.stripConcat G₁ F₂ q = F₃ q' → q.1 = 1 ∧ q'.1 = 0 ∧ q.2 = q'.2 := by
    intro q hq q' hq' hqq
    rcases RibbonSurgery.stripConcat_cases G₁ F₂ hq with ⟨hm, he⟩ | ⟨hlt, hm, he⟩
    · rw [he, hF₃] at hqq
      exact absurd hqq (hlegs _ hm _ (hflip q' hq'))
    · rw [he] at hqq
      have hq1 : 1 - q'.1 = 1 := hG₃B _ (hflip q' hq') (by
        have := hF₂B _ hm
        rw [hqq, hF₃] at this
        exact this)
      have hq0 : q'.1 = 0 := by linarith
      have e : q' = (0, q'.2) := Prod.ext hq0 rfl
      rw [e, ← hj₂ q'.2 hq'.2] at hqq
      have := hF₂i hm (show ((1 : ℝ), q'.2) ∈ bandRect from ⟨z1, hq'.2⟩) hqq
      rw [Prod.mk.injEq] at this
      exact ⟨by linarith [this.1], hq0, this.2⟩
  have hj₁₂₃ : ∀ t ∈ Icc (-1 : ℝ) 1, RibbonSurgery.stripConcat G₁ F₂ (1, t) = F₃ (0, t) :=
    fun t ht => by rw [RibbonSurgery.stripConcat_one]; exact hj₂ t ht
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ → W,
      F = RibbonSurgery.stripConcat (RibbonSurgery.stripConcat G₁ F₂) F₃ := ⟨_, rfl⟩
  have hFc : ContinuousOn F bandRect := by
    rw [hF]
    exact RibbonSurgery.continuousOn_stripConcat
      (RibbonSurgery.continuousOn_stripConcat hG₁c hF₂c hj₁) hF₃c hj₁₂₃
  have hFi : InjOn F bandRect := by
    rw [hF]
    exact RibbonSurgery.injOn_stripConcat (RibbonSurgery.injOn_stripConcat hG₁i hF₂i hF₁₂) hF₃i
      hF₁₂₃
  have hF0 : ∀ t ∈ Icc (-1 : ℝ) 1, F (0, t) =
      ξ iA ((if 0 < α * c₁ then 1 else -1) * (e₁ * β) * t) := fun t ht => by
    rw [hF, RibbonSurgery.stripConcat_zero, RibbonSurgery.stripConcat_zero, hG₁0 t ht]
  have hF1 : ∀ t ∈ Icc (-1 : ℝ) 1, F (1, t) =
      ξ iB ((if 0 < β * c₂ then 1 else -1) * (e₂ * α) * t) := fun t ht => by
    rw [hF, RibbonSurgery.stripConcat_one, hF₃]
    change G₃ (1 - 1, t) = _
    rw [sub_self, hG₃0 t ht]
  -- the chain lies in the second link
  have hFsub : F '' bandRect ⊆ bandSet b' ∪ arcSet a' := by
    rw [hF, RibbonSurgery.image_stripConcat hj₁₂₃, RibbonSurgery.image_stripConcat hj₁]
    have hmid : ∀ q ∈ bandRect, F₂ q ∈ bandSet b' ∪ arcSet a' := fun q hq => by
      rw [hF₂]
      exact harc (mem_image_of_mem _ (harcmem q hq))
    have hleg : ∀ {G : ℝ × ℝ → W} {j : Fin m}, (∀ q ∈ bandRect, ∃ p ∈ bandRect, G q = a j p) →
        ∀ q ∈ bandRect, G q ∉ φ '' standardBall → G q ∈ bandSet b' ∪ arcSet a' := by
      intro G j hG q hq hqB
      obtain ⟨p, hp, hGp⟩ := hG q hq
      exact hout ⟨Or.inr (hGp ▸ mem_arcSet_of_mem_bandRect a j hp), hqB⟩
    rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · by_cases hqB : G₁ q ∈ φ '' standardBall
      · have hq1 := hG₁B q hq hqB
        have e : q = (1, q.2) := Prod.ext hq1 rfl
        rw [e, hj₁ q.2 hq.2]
        exact hmid _ ⟨z0, hq.2⟩
      · exact hleg (fun q hq => (hG₁p q hq).imp fun p hp => ⟨hp.1, hp.2.1⟩) q hq hqB
    · exact hmid q hq
    · rw [hF₃]
      change G₃ (1 - q.1, q.2) ∈ _
      by_cases hqB : G₃ (1 - q.1, q.2) ∈ φ '' standardBall
      · have hq1 := hG₃B _ (hflip q hq) hqB
        have e : ((1 - q.1, q.2) : ℝ × ℝ) = (1, q.2) := Prod.ext hq1 rfl
        have e' := hj₂ q.2 hq.2
        rw [hF₃] at e'
        have e'' : G₃ (1, q.2) = F₂ (1, q.2) := by
          rw [e']
          change _ = G₃ (1 - 0, q.2)
          rw [sub_zero]
        rw [e, e'']
        exact hmid _ ⟨z1, hq.2⟩
      · exact hleg (fun q hq => (hG₃p q hq).imp fun p hp => ⟨hp.1, hp.2.1⟩) _ (hflip q hq) hqB
  -- so it lies in one rectangle of the second link
  have hA0 : F (0, 0) = ξ iA 0 := by rw [hF0 0 hz, mul_zero]
  have hB0 : F (1, 0) = ξ iB 0 := by rw [hF1 0 hz, mul_zero]
  obtain ⟨j', hj'⟩ := h'.exists_subset_image_of_isPreconnected
    (isPreconnected_image_bandRect hFc) hFsub (i := iA)
    (hA0 ▸ mem_image_of_mem F ⟨z0, hz⟩)
  obtain ⟨i₀, i₁, hg⟩ := h'.2.2.2.2.2.2.2.1 j'
  -- the framed points at the ends of the chain are the two ends of this rectangle
  have hend : ∀ {i : Fin k} {q : ℝ × ℝ}, q ∈ bandRect → F q = ξ i 0 → i = i₀ ∨ i = i₁ := by
    intro i q hq hqi
    obtain ⟨p, hp, hpq⟩ := hj' (mem_image_of_mem F hq)
    rw [hqi] at hpq
    have hp01 := ((h'.2.2.2.2.2.2.1 j' p hp).2).1 (hpq ▸ hξ.2.2.2 i 0 hz)
    rcases hp01 with hp0 | hp1
    · have e : p = (0, p.2) := Prod.ext hp0 rfl
      rw [e, (hg p.2 hp.2).1] at hpq
      exact Or.inl (hξ.2.2.1 _ _ _ ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩ _ hz hpq).1.symm
    · have e : p = (1, p.2) := Prod.ext hp1 rfl
      rw [e, (hg p.2 hp.2).2] at hpq
      exact Or.inr (hξ.2.2.1 _ _ _ hp.2 _ hz hpq).1.symm
  have hAB : iA ≠ iB := by
    intro heq
    have := hFi (show ((0 : ℝ), (0 : ℝ)) ∈ bandRect from ⟨z0, hz⟩)
      (show ((1 : ℝ), (0 : ℝ)) ∈ bandRect from ⟨z1, hz⟩) (by rw [hA0, hB0, heq])
    rw [Prod.mk.injEq] at this
    exact zero_ne_one this.1
  -- the signs with which the chain runs through the two framed points
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = (if 0 < α * c₁ then 1 else -1) * (e₁ * β) := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = (if 0 < β * c₂ then 1 else -1) * (e₂ * α) := ⟨_, rfl⟩
  rw [← hκ₀] at hF0
  rw [← hκ₁] at hF1
  have habs₀ : |κ₀| = 1 := by
    rw [hκ₀, abs_mul, abs_mul, he₁, hβ]
    split_ifs <;> simp
  have habs₁ : |κ₁| = 1 := by
    rw [hκ₁, abs_mul, abs_mul, he₂, hα]
    split_ifs <;> simp
  have hneg : ∀ {ε : ℝ}, |ε| = 1 → |-ε| = 1 := fun hε => by rw [abs_neg, hε]
  have hκ : κ₀ + κ₁ = 0 := by
    rcases hend ⟨z0, hz⟩ hA0 with hA | hA <;> rcases hend ⟨z1, hz⟩ hB0 with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · have := eq_of_image_subset_of_ends hFc (h'.continuousOn_arc j') hFi (h'.injOn_arc j') hj'
        (η := 0) (ε₀ := -κ₀) (ε₁ := κ₁) (Or.inl rfl) (hneg habs₀) habs₁
        (fun t ht => by
          rw [hF0 t ht, (hg _ (hmul (hneg habs₀) t ht)).1, hA]
          congr 1
          ring)
        (fun t ht => by rw [hF1 t ht, sub_zero, (hg _ (hmul habs₁ t ht)).2, hB])
      linarith
    · have := eq_of_image_subset_of_ends hFc (h'.continuousOn_arc j') hFi (h'.injOn_arc j') hj'
        (η := 1) (ε₀ := κ₀) (ε₁ := -κ₁) (Or.inr rfl) habs₀ (hneg habs₁)
        (fun t ht => by rw [hF0 t ht, (hg _ (hmul habs₀ t ht)).2, hA])
        (fun t ht => by
          rw [hF1 t ht, sub_self, (hg _ (hmul (hneg habs₁) t ht)).1, hB]
          congr 1
          ring)
      linarith
    · exact absurd (hA.trans hB.symm) hAB
  -- the arithmetic of the signs
  obtain ⟨w₁, hw₁d, hw₁2, hw₁p⟩ : ∃ w₁ : ℝ, w₁ = (if 0 < α * c₁ then 1 else -1) ∧
      w₁ * w₁ = 1 ∧ 0 < w₁ * (α * c₁) := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> split_ifs with hpos
    · norm_num
    · norm_num
    · rwa [one_mul]
    · have := lt_of_le_of_ne (not_lt.1 hpos) hw₁
      linarith
  obtain ⟨w₂, hw₂d, hw₂2, hw₂p⟩ : ∃ w₂ : ℝ, w₂ = (if 0 < β * c₂ then 1 else -1) ∧
      w₂ * w₂ = 1 ∧ 0 < w₂ * (β * c₂) := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> split_ifs with hpos
    · norm_num
    · norm_num
    · rwa [one_mul]
    · have := lt_of_le_of_ne (not_lt.1 hpos) hw₂
      linarith
  rw [← hw₁d] at hκ₀
  rw [← hw₂d] at hκ₁
  rw [hκ₀, hκ₁] at hκ
  have h1 : (w₁ * (e₁ * β) + w₂ * (e₂ * α)) * (w₂ * e₁ * α) =
      w₁ * w₂ * α * β * (e₁ * e₁) + e₁ * e₂ * (w₂ * w₂ * (α * α)) := by ring
  rw [hκ, zero_mul, he₁2, hw₂2, hα2] at h1
  have h2 : c₁ * e₁ * (c₂ * e₂) = -(w₁ * (α * c₁) * (w₂ * (β * c₂))) := by
    linear_combination (-(c₁ * c₂)) * h1
  rw [h2]
  linarith [mul_pos hw₁p hw₂p]

/-! ### The choice of the band of the smoothing -/

/-- Two intervals `t₁ + c₁ [-3, 3]` and `t₂ + c₂ [-3, 3]` without common points, the first one
centred below the second one: the second interval lies above the lower end of the first one,
and the first interval lies below the upper end of the second one.  The ends are written as
`t₁ + c₁ (3 α)` and `t₂ + c₂ (3 β)` with signs `α`, `β`. -/
private theorem exists_signs_of_lt {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (ht : t₁ < t₂)
    (hne : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, t₁ + c₁ * x ≠ t₂ + c₂ * y) :
    ∃ α β : ℝ, |α| = 1 ∧ |β| = 1 ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, α * c₁ * (t₂ + c₂ * y - (t₁ + c₁ * (3 * α))) ≤ 0) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, β * c₂ * (t₁ + c₁ * x - (t₂ + c₂ * (3 * β))) ≤ 0 := by
  have hr₁ : 0 < |c₁| := abs_pos.2 hc₁
  have hr₂ : 0 < |c₂| := abs_pos.2 hc₂
  have hz : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hb : ∀ (c : ℝ), ∀ x ∈ Icc (-3 : ℝ) 3, |c * x| ≤ 3 * |c| := fun c x hx => by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hx) (abs_nonneg c)
  have hlo : t₁ - 3 * |c₁| ≤ t₂ - 3 * |c₂| := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    refine hne 0 hz ((t₁ - t₂) / c₂) ?_ ?_
    · refine abs_le.1 ?_
      rw [abs_div, div_le_iff₀ hr₂, abs_of_neg (by linarith)]
      linarith
    · have : c₂ * ((t₁ - t₂) / c₂) = t₁ - t₂ := by field_simp
      rw [this]
      ring
  have hhi : t₁ + 3 * |c₁| ≤ t₂ + 3 * |c₂| := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    refine hne ((t₂ - t₁) / c₁) ?_ 0 hz ?_
    · refine abs_le.1 ?_
      rw [abs_div, div_le_iff₀ hr₁, abs_of_pos (by linarith)]
      linarith
    · have : c₁ * ((t₂ - t₁) / c₁) = t₂ - t₁ := by field_simp
      rw [this]
      ring
  have e₁ : c₁ / |c₁| * c₁ = |c₁| := by
    rw [div_mul_eq_mul_div, ← abs_mul_abs_self c₁, mul_div_assoc, div_self hr₁.ne', mul_one]
  have e₂ : c₂ / |c₂| * c₂ = |c₂| := by
    rw [div_mul_eq_mul_div, ← abs_mul_abs_self c₂, mul_div_assoc, div_self hr₂.ne', mul_one]
  refine ⟨-(c₁ / |c₁|), c₂ / |c₂|, ?_, ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [abs_neg, abs_div, abs_abs, div_self hr₁.ne']
  · rw [abs_div, abs_abs, div_self hr₂.ne']
  · have e : -(c₁ / |c₁|) * c₁ * (t₂ + c₂ * y - (t₁ + c₁ * (3 * -(c₁ / |c₁|)))) =
        -(c₁ / |c₁| * c₁) * (t₂ + c₂ * y - t₁ + 3 * (c₁ / |c₁| * c₁)) := by ring
    rw [e, e₁]
    have h1 := abs_le.1 (hb c₂ y hy)
    have h2 : 0 ≤ t₂ + c₂ * y - t₁ + 3 * |c₁| := by linarith [h1.1]
    nlinarith
  · have e : c₂ / |c₂| * c₂ * (t₁ + c₁ * x - (t₂ + c₂ * (3 * (c₂ / |c₂|)))) =
        c₂ / |c₂| * c₂ * (t₁ + c₁ * x - t₂ - 3 * (c₂ / |c₂| * c₂)) := by ring
    rw [e, e₂]
    have h1 := abs_le.1 (hb c₁ x hx)
    have h2 : t₁ + c₁ * x - t₂ - 3 * |c₂| ≤ 0 := by linarith [h1.2]
    nlinarith

/-- Two intervals `t₁ + c₁ [-3, 3]` and `t₂ + c₂ [-3, 3]` without common points have outer ends
`t₁ + c₁ (3 α)` and `t₂ + c₂ (3 β)`, with signs `α` and `β`: the second interval lies on the
other side of the outer end of the first one, and conversely. -/
private theorem exists_signs_of_forall_ne {t₁ c₁ t₂ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hne : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3, t₁ + c₁ * x ≠ t₂ + c₂ * y) :
    ∃ α β : ℝ, |α| = 1 ∧ |β| = 1 ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, α * c₁ * (t₂ + c₂ * y - (t₁ + c₁ * (3 * α))) ≤ 0) ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, β * c₂ * (t₁ + c₁ * x - (t₂ + c₂ * (3 * β))) ≤ 0 := by
  have hz : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have ht : t₁ ≠ t₂ := fun h => hne 0 hz 0 hz (by rw [mul_zero, mul_zero, h])
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact exists_signs_of_lt hc₁ hc₂ hlt hne
  · obtain ⟨β, α, hβ, hα, h1, h2⟩ := exists_signs_of_lt hc₂ hc₁ hgt
      fun y hy x hx h => hne x hx y hy h.symm
    exact ⟨α, β, hα, hβ, h2, h1⟩

/-! ### The same side is up -/

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- A band of a standard picture which is a lengthwise piece of a closed band or of a rectangle
of a parametrisation is a lengthwise piece of a band of the parametrisation indexed by the
sum. -/
theorem exists_sumElim_of_isCrossStrip {φ : EuclideanSpace ℝ (Fin 3) → W}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) :
    ∃ (x₁ : Fin n ⊕ Fin m) (t₁ c₁ e₁ : ℝ), c₁ ≠ 0 ∧ |e₁| = 1 ∧
      ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
          Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (σ (x, s)) := by
  rcases h with ⟨i, t₀, c, e, hc, he, hi⟩ | ⟨j, t₀, c, e, hc, he, hj⟩
  · exact ⟨Sum.inl i, t₀, c, e, hc, he, fun x hx s hs => ⟨mem_univ _, hi x hx s hs⟩⟩
  · exact ⟨Sum.inr j, t₀, c, e, hc, he, fun x hx s hs =>
      ⟨⟨(hj x hx s hs).1, (hj x hx s hs).2.1⟩, (hj x hx s hs).2.2⟩⟩

/-- A point of a rectangle of a relative framed link which lies in the ball of a crossing of two
rectangles lies on one of the two bands of the crossing. -/
private theorem IsRelLinkParam.exists_eq_of_arc_mem_ball (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} {j₁ j₂ : Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ Icc (0 : ℝ) 1 ∧ a j₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ Icc (0 : ℝ) 1 ∧ a j₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {j : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect) (hpB : a j p ∈ φ '' standardBall) :
    (j = j₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, p.1 = t₁ + c₁ * x) ∨
      (j = j₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, p.1 = t₂ + c₂ * y) := by
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  have hmem : a j p ∈ φ '' (crossingTangle ∩ standardBall) := by
    rw [← hinter]
    exact ⟨Or.inr (mem_arcSet_of_mem_bandRect a j hp), hpB⟩
  rw [crossingTangle_inter_standardBall, image_union] at hmem
  rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hq2⟩ | ⟨_, ⟨q, hq, rfl⟩, hq2⟩
  · obtain ⟨h1, h2⟩ := hover q.1 hq.1 q.2 hq.2
    obtain ⟨rfl, rfl⟩ := h.2.2.2.2.1 j j₁ p hp _ ⟨h1, hmul he₁ _ hq.2⟩ (hq2.symm.trans h2.symm)
    exact Or.inl ⟨rfl, q.1, hq.1, rfl⟩
  · obtain ⟨h1, h2⟩ := hunder q.1 hq.1 q.2 hq.2
    obtain ⟨rfl, rfl⟩ := h.2.2.2.2.1 j j₂ p hp _ ⟨h1, hmul he₂ _ hq.2⟩ (hq2.symm.trans h2.symm)
    exact Or.inr ⟨rfl, q.1, hq.1, rfl⟩

/-- **The same side is up on a closed band which crosses itself.**  Let the two bands of a standard
crossing be lengthwise pieces of one closed band `b i` of a relative framed link.  If both
smoothings of the crossing are relative framed links, whose framed points have the same centres,
then `c₁ e₁ c₂ e₂ < 0`: the same side is up on both strands.  Otherwise one of the smoothings would
contain a Möbius band (`Skein.mul_mul_mul_neg_of_crossing_of_eq`). -/
theorem IsRelLinkParam.mul_mul_mul_neg_of_band (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1)
    (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {ξ₀ ξ₁ : Fin k → ℝ → W} (hξ₀ : ∀ i, ξ₀ i 0 = ξ i 0) (hξ₁ : ∀ i, ξ₁ i 0 = ξ i 0)
    {L0 Li : Set W} (h0 : Directed.IsRelLink I N ξ₀ L0) (hi : Directed.IsRelLink I N ξ₁ Li)
    (h0in : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hiin : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (h0out : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (hiout : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    c₁ * e₁ * (c₂ * e₂) < 0 := by
  obtain ⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩ := h0
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := hi
  have hφc : Continuous φ := hφ.continuous
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  have hdisj : Disjoint (arcSet a) (φ '' standardBall) := by
    rw [Set.disjoint_left]
    intro x hxa hxB
    have hmem : x ∈ φ '' (crossingTangle ∩ standardBall) := by
      rw [← hinter]
      exact ⟨Or.inr hxa, hxB⟩
    rw [crossingTangle_inter_standardBall, image_union] at hmem
    have hxb : x ∈ bandSet b := by
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      · rw [← hover q.1 hq.1 q.2 hq.2]
        exact ⟨i, _, _, abs_le.2 (hmul he₁ _ hq.2), rfl⟩
      · rw [← hunder q.1 hq.1 q.2 hq.2]
        exact ⟨i, _, _, abs_le.2 (hmul he₂ _ hq.2), rfl⟩
    exact Set.disjoint_left.1 h.disjoint_bandSet_arcSet hxb hxa
  have hB : IsCompact (φ '' standardBall) :=
    (show IsCompact standardBall from isCompact_centredCube (r := 3) (by norm_num)).image hφc
  have hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    rw [← hinter, union_inter_distrib_right, hdisj.inter_eq, union_empty]
  have key : ∀ {ξ' : Fin k → ℝ → W} {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W}
      {a' : Fin m' → ℝ × ℝ → W} {T : Set (EuclideanSpace ℝ (Fin 3))}, (∀ i, ξ' i 0 = ξ i 0) →
      IsRelLinkParam I N ξ' b' a' →
      (bandSet b' ∪ arcSet a') ∩ φ '' standardBall = φ '' T →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b' ∪ arcSet a') \ φ '' standardBall →
      bandSet b' ∩ φ '' standardBall = φ '' T ∧
        bandSet b \ φ '' standardBall = bandSet b' \ φ '' standardBall := by
    intro ξ' n' m' b' a' T hξ' hp' hin hout
    have harc := h.arcSet_eq_of_diff_eq hξ' hp' hB hdisj hout
    have hd' : Disjoint (bandSet b') (arcSet a) := by
      rw [← harc]
      exact hp'.disjoint_bandSet_arcSet
    rw [harc] at hin hout
    constructor
    · rw [← hin, union_inter_distrib_right, hdisj.inter_eq, union_empty]
    · ext x
      constructor
      · rintro ⟨hxb, hxB⟩
        have : x ∈ (bandSet b' ∪ arcSet a) \ φ '' standardBall := by
          rw [← hout]
          exact ⟨Or.inl hxb, hxB⟩
        rcases this.1 with h1 | h1
        · exact ⟨h1, hxB⟩
        · exact absurd h1 (Set.disjoint_left.1 h.disjoint_bandSet_arcSet hxb)
      · rintro ⟨hxb, hxB⟩
        have : x ∈ (bandSet b ∪ arcSet a) \ φ '' standardBall := by
          rw [hout]
          exact ⟨Or.inl hxb, hxB⟩
        rcases this.1 with h1 | h1
        · exact ⟨h1, hxB⟩
        · exact absurd h1 (Set.disjoint_left.1 hd' hxb)
  obtain ⟨h0', hout0'⟩ := key hξ₀ hp₀ h0in h0out
  obtain ⟨h1', hout1'⟩ := key hξ₁ hp₁ hiin hiout
  exact mul_mul_mul_neg_of_crossing_of_eq h.1 hφ hinj hc₁ hc₂ he₁ he₂ hover hunder hP hp₀.1
    hp₁.1 h0' h1' hout0' hout1'

/-- **The same side is up, for a relative framed link.**  Let a relative framed link, swept out
by the closed bands `b` and the rectangles `a`, meet a coordinate cube `φ '' standardBall` off
the boundary of the region in the image of the standard crossing, the upper and the lower band
of the crossing being lengthwise pieces of the components `x₁` and `x₂`, run through with speeds
`c₁`, `c₂` and transverse signs `e₁`, `e₂`.  If the two smoothings of the crossing are relative
framed links with the same framed points, and the two components are one component or two
rectangles, then `c₁ e₁ c₂ e₂ < 0`: the same side is up on both strands.

On one closed band, otherwise a smoothing contains a Möbius band
(`Skein.IsRelLinkParam.mul_mul_mul_neg_of_band`).  On rectangles, otherwise a smoothing contains a
rectangle which is turned over between two framed points, against their directions
(`Skein.IsRelLinkParam.mul_mul_mul_neg_of_chain`). -/
theorem IsRelLinkParam.mul_mul_mul_neg_of_crossing (h : IsRelLinkParam I N ξ b a)
    (hξ : IsFramedPoints I N ξ) {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hinj : InjOn φ standardBall)
    (hbd : ∀ p ∈ standardBall, φ p ∉ regionBoundary I N)
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {L0 Li : Set W} (h0 : Directed.IsRelLink I N ξ L0) (hi : Directed.IsRelLink I N ξ Li)
    (h0in : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hiin : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (h0out : (bandSet b ∪ arcSet a) \ φ '' standardBall = L0 \ φ '' standardBall)
    (hiout : (bandSet b ∪ arcSet a) \ φ '' standardBall = Li \ φ '' standardBall) :
    (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0 := by
  intro hx
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩ := h0
  obtain ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ := hi
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmul : ∀ {ε : ℝ}, |ε| = 1 → ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 :=
    fun hε t ht => abs_le.1 (by rw [abs_mul, hε, one_mul]; exact abs_le.2 ht)
  rcases x₁ with i₁ | j₁ <;> rcases x₂ with i₂ | j₂
  · -- one closed band
    obtain rfl : i₁ = i₂ := by
      rcases hx with hx | hx
      · exact Sum.inl.inj hx
      · simp at hx
    exact h.mul_mul_mul_neg_of_band hφ hinj hc₁ hc₂ he₁ he₂ (fun x hx s hs => (hover x hx s hs).2)
      (fun y hy s hs => (hunder y hy s hs).2) hinter (fun _ => rfl) (fun _ => rfl)
      ⟨n₀, m₀, b₀, a₀, hp₀, rfl⟩ ⟨n₁, m₁, b₁, a₁, hp₁, rfl⟩ h0in hiin h0out hiout
  · simp at hx
  · simp at hx
  · -- two rectangles, or one
    have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₁ + c₁ * x ∈ Icc (0 : ℝ) 1 ∧
        a j₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)) := fun x hx s hs => hover x hx s hs
    have hunder' : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₂ + c₂ * y ∈ Icc (0 : ℝ) 1 ∧
        a j₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)) := fun y hy s hs => hunder y hy s hs
    -- the band of a smoothing which joins the outer ends of the two bands of the crossing
    obtain ⟨α, β, hα, hβ, ha, hb⟩ : ∃ α β : ℝ, |α| = 1 ∧ |β| = 1 ∧
        (j₁ = j₂ → ∀ y ∈ Icc (-3 : ℝ) 3,
          α * c₁ * (t₂ + c₂ * y - (t₁ + c₁ * (3 * α))) ≤ 0) ∧
        (j₁ = j₂ → ∀ x ∈ Icc (-3 : ℝ) 3,
          β * c₂ * (t₁ + c₁ * x - (t₂ + c₂ * (3 * β))) ≤ 0) := by
      by_cases hj : j₁ = j₂
      · have hne : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-3 : ℝ) 3,
            t₁ + c₁ * x ≠ t₂ + c₂ * y := by
          intro x hx y hy heq
          have h1 := (hover' x hx 0 hz).2
          have h2 := (hunder' y hy 0 hz).2
          rw [mul_zero] at h1 h2
          rw [heq, hj, h2] at h1
          exact overStrip_ne_underStrip (p := (x, 0)) (q := (y, 0)) hz
            (hinj (overStrip_mem_standardBall ⟨hx, hz⟩)
              (underStrip_mem_standardBall ⟨hy, hz⟩) h1.symm)
        obtain ⟨α, β, hα, hβ, ha, hb⟩ := exists_signs_of_forall_ne hc₁ hc₂ hne
        exact ⟨α, β, hα, hβ, fun _ => ha, fun _ => hb⟩
      · exact ⟨1, 1, abs_one, abs_one, fun h => absurd h hj, fun h => absurd h hj⟩
    have hα2 := mul_self_eq_one_of_abs_eq_one hα
    have hβ2 := mul_self_eq_one_of_abs_eq_one hβ
    have hle : ∀ {ε : ℝ}, |ε| = 1 → ∀ x ∈ Icc (-3 : ℝ) 3, ε * x ≤ 3 := fun {ε} hε x hx =>
      (abs_le.1 (show |ε * x| ≤ 3 by rw [abs_mul, hε, one_mul]; exact abs_le.2 hx)).2
    have hP₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < α * c₁ * (s - (t₁ + c₁ * (3 * α))) →
        ∀ t ∈ Icc (-1 : ℝ) 1, a j₁ (s, t) ∉ φ '' standardBall := by
      intro s hs hpos t ht hB
      rcases h.exists_eq_of_arc_mem_ball he₁ he₂ hover' hunder' hinter (p := (s, t)) ⟨hs, ht⟩ hB
        with ⟨-, x, hx, hsx⟩ | ⟨hj, y, hy, hsy⟩
      · have hsx' : s = t₁ + c₁ * x := hsx
        have e : α * c₁ * (t₁ + c₁ * x - (t₁ + c₁ * (3 * α))) =
            c₁ * c₁ * (α * x - 3 * (α * α)) := by ring
        rw [hsx', e, hα2] at hpos
        nlinarith [mul_self_nonneg c₁, hle hα x hx]
      · have hsy' : s = t₂ + c₂ * y := hsy
        rw [hsy'] at hpos
        exact absurd hpos (not_lt.2 (ha hj y hy))
    have hP₂ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < β * c₂ * (s - (t₂ + c₂ * (3 * β))) →
        ∀ t ∈ Icc (-1 : ℝ) 1, a j₂ (s, t) ∉ φ '' standardBall := by
      intro s hs hpos t ht hB
      rcases h.exists_eq_of_arc_mem_ball he₁ he₂ hover' hunder' hinter (p := (s, t)) ⟨hs, ht⟩ hB
        with ⟨hj, x, hx, hsx⟩ | ⟨-, y, hy, hsy⟩
      · have hsx' : s = t₁ + c₁ * x := hsx
        rw [hsx'] at hpos
        exact absurd hpos (not_lt.2 (hb hj.symm x hx))
      · have hsy' : s = t₂ + c₂ * y := hsy
        have e : β * c₂ * (t₂ + c₂ * y - (t₂ + c₂ * (3 * β))) =
            c₂ * c₂ * (β * y - 3 * (β * β)) := by ring
        rw [hsy', e, hβ2] at hpos
        nlinarith [mul_self_nonneg c₂, hle hβ y hy]
    -- the smoothing which contains this band
    obtain ⟨n', m', b', a', hp', harc, hout⟩ : ∃ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W)
        (a' : Fin m' → ℝ × ℝ → W), IsRelLinkParam I N ξ b' a' ∧
        φ '' smoothingArc α β ⊆ bandSet b' ∪ arcSet a' ∧
        (bandSet b ∪ arcSet a) \ φ '' standardBall ⊆ bandSet b' ∪ arcSet a' := by
      have hz0 : φ '' smoothingArc (-1) 1 ∪ φ '' smoothingArc 1 (-1) ⊆
          bandSet b₀ ∪ arcSet a₀ := by
        rw [← image_union, ← zeroSmoothing_inter_standardBall, ← h0in]
        exact inter_subset_left
      have hz1 : φ '' smoothingArc 1 1 ∪ φ '' smoothingArc (-1) (-1) ⊆
          bandSet b₁ ∪ arcSet a₁ := by
        rw [← image_union, ← inftySmoothing_inter_standardBall, ← hiin]
        exact inter_subset_left
      have ho0 : (bandSet b ∪ arcSet a) \ φ '' standardBall ⊆ bandSet b₀ ∪ arcSet a₀ := by
        rw [h0out]
        exact sdiff_subset
      have ho1 : (bandSet b ∪ arcSet a) \ φ '' standardBall ⊆ bandSet b₁ ∪ arcSet a₁ := by
        rw [hiout]
        exact sdiff_subset
      rcases eq_or_eq_neg_of_abs_eq hα with rfl | rfl <;>
        rcases eq_or_eq_neg_of_abs_eq hβ with rfl | rfl
      · exact ⟨n₁, m₁, b₁, a₁, hp₁, subset_union_left.trans hz1, ho1⟩
      · exact ⟨n₀, m₀, b₀, a₀, hp₀, subset_union_right.trans hz0, ho0⟩
      · exact ⟨n₀, m₀, b₀, a₀, hp₀, subset_union_left.trans hz0, ho0⟩
      · exact ⟨n₁, m₁, b₁, a₁, hp₁, subset_union_right.trans hz1, ho1⟩
    exact h.mul_mul_mul_neg_of_chain hξ hφc hinj hbd hc₁ hc₂ he₁ he₂ hover' hunder' hα hβ hP₁ hP₂
      hp' harc hout

end Skein
