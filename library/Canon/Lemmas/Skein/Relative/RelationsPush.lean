/-
The pictures of the relative skein relations in the complement of a closed set.
-/
import Canon.Lemmas.Skein.Relative.AmbientThin
import Canon.Lemmas.Skein.Relative.IsoDiff

/-!
# The relative skein relations in the complement of a closed set

Let `N` be a region of a three-manifold and `C` a closed set.  A relative skein triple of `N`
whose coordinate ball, centre lines and framed points miss `C` is, up to an isotopy of bands of
each of its three links, a relative skein triple of the region `N \ C`: the bands of the first
link are made narrow off the ball by an ambient isotopy which fixes the ball
(`Skein.IsRelLinkParam.exists_diffeomorph_family_thin_region`), and the other two links, which
agree with the first off the ball, follow.  The same holds for the union of a relative framed
link with a trivial knot.

## Main results

* `Skein.IsRelSkeinTripleAt.forall_mem_ball_of_mem`: a cross-section of a band of the first link
  of a relative skein triple lies in the ball or off it.
* `Skein.IsRelSkeinTripleAt.diff`: a relative skein triple whose ball and links miss a closed set
  is one of the complement.
* `Skein.IsRelSkeinTripleAt.exists_isRelSkeinTriple_diff`,
  `Skein.IsRelLinkParam.exists_isRelTrivialUnion_diff`: the pictures of the two skein relations
  are pictures of the complement of `C`, up to isotopy of their links.
-/

open scoped Manifold ContDiff

open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N : Set W} {k n m : ℕ}
  {ξ : Fin k → ℝ → W} {φ : EuclideanSpace ℝ (Fin 3) → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {Lp L0 Li : Set W}

/-- **A cross-section through a strip of the ball lies in the ball.**  Let `σ` be a band of a
standard picture inside the standard ball which, seen through `φ`, is a piece cut across a band
of a parametrised relative framed link.  A cross-section of a band of the link which contains a
point of the piece lies in the image of the standard ball. -/
theorem IsRelLinkParam.crossSection_mem_of_strip (hp : IsRelLinkParam I N ξ b a)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall)
    (hstrip : IsCrossStrip b φ σ ∨ IsArcCrossStrip a φ σ) {x v : ℝ} (hx : x ∈ Icc (-3 : ℝ) 3)
    (hv : v ∈ Icc (-1 : ℝ) 1) (c : Fin n ⊕ Fin m) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (heq : φ (σ (x, v)) = Sum.elim b a c q) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) : Sum.elim b a c (q.1, t) ∈ φ '' standardBall := by
  have hee : ∀ {e : ℝ}, |e| = 1 → e * (e * t) = t := fun {e} he => by
    have h1 : e * e = 1 := by rw [← abs_mul_abs_self, he, one_mul]
    rw [← mul_assoc, h1, one_mul]
  have het : ∀ {e : ℝ}, |e| = 1 → ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → e * u ∈ Icc (-1 : ℝ) 1 :=
    fun {e} he {u} hu => by
      refine abs_le.1 ?_
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hu
  rcases hstrip with ⟨i, t₀, c₁, e, -, he, hs⟩ | ⟨j, t₀, c₁, e, -, he, hs⟩
  · have heq' : b i (t₀ + c₁ * x, e * v) = Sum.elim b a c q := (hs x hx v hv).trans heq
    rcases c with i' | j'
    · obtain ⟨rfl, -, z, hz⟩ := hp.1.2.2.2.1 i i' (t₀ + c₁ * x) (e * v) q.1 q.2
        (abs_le.2 (het he hv)) (abs_le.2 hq.2) heq'
      refine ⟨σ (x, e * t), hσ _ ⟨hx, het he ht⟩, ?_⟩
      rw [← hs x hx _ (het he ht), hee he]
      change b i (t₀ + c₁ * x, t) = b i (q.1, t)
      rw [hz, apply_add_int_of_periodic (hp.1.2.1 i) z]
    · exact absurd heq' (hp.2.2.2.2.2.1 i j' _ _ (abs_le.2 (het he hv)) q hq)
  · obtain ⟨h0, h1, hsx⟩ := hs x hx v hv
    have heq' : a j (t₀ + c₁ * x, e * v) = Sum.elim b a c q := hsx.trans heq
    rcases c with i' | j'
    · exact absurd heq'.symm (hp.2.2.2.2.2.1 i' j q.1 q.2 (abs_le.2 hq.2) _
        ⟨⟨h0, h1⟩, het he hv⟩)
    · obtain ⟨rfl, hpq⟩ := hp.2.2.2.2.1 j j' (t₀ + c₁ * x, e * v) ⟨⟨h0, h1⟩, het he hv⟩ q hq
        heq'
      refine ⟨σ (x, e * t), hσ _ ⟨hx, het he ht⟩, ?_⟩
      rw [← (hs x hx _ (het he ht)).2.2, hee he, ← hpq]
      rfl

/-- **A cross-section of a band of a relative skein triple lies in the ball or off it.**  If a
point of a cross-section of a band of the first link of a relative skein triple lies in the
image of the standard ball, the whole cross-section does. -/
theorem IsRelSkeinTripleAt.forall_mem_ball_of_mem
    (h : IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li) (c : Fin n ⊕ Fin m) {q : ℝ × ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hmem : Sum.elim b a c q ∈ φ '' standardBall)
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : Sum.elim b a c (q.1, t) ∈ φ '' standardBall := by
  obtain ⟨-, -, -, -, hp, hLp, ho, hu, h1, -⟩ := h
  have hL : Sum.elim b a c q ∈ Lp := by
    rw [hLp]
    rcases c with i | j
    · exact Or.inl ⟨i, q.1, q.2, abs_le.2 hq.2, rfl⟩
    · exact Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩
  have hin : Sum.elim b a c q ∈ Lp ∩ φ '' standardBall := ⟨hL, hmem⟩
  rw [h1, crossingTangle_inter_standardBall, image_union] at hin
  rcases hin with ⟨_, ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩, heq⟩ | ⟨_, ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩, heq⟩
  · exact hp.crossSection_mem_of_strip (fun p hp' => overStrip_mem_standardBall hp') ho hx hv c
      hq heq ht
  · exact hp.crossSection_mem_of_strip (fun p hp' => underStrip_mem_standardBall hp') hu hx hv c
      hq heq ht

/-- **A relative skein triple which misses a closed set.**  A relative skein triple of the
region `N` whose coordinate ball and three links miss the closed set `C` is a relative skein
triple of the region `N \ C`, with the same ball and bands. -/
theorem IsRelSkeinTripleAt.diff (h : IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li) {C : Set W}
    (hC : IsClosed C) (hball : Disjoint (φ '' standardBall) C) (hp : Disjoint Lp C)
    (h0 : Disjoint L0 C) (hi : Disjoint Li C) :
    IsRelSkeinTripleAt o (N \ C) ξ φ b a Lp L0 Li := by
  obtain ⟨hL0, hLi, hφ, hφN, hpar, hLp, ho, hu, h1, h2, h3, h4, h5⟩ := h
  refine ⟨(isRelLink_diff_iff hC).2 ⟨hL0, h0⟩, (isRelLink_diff_iff hC).2 ⟨hLi, hi⟩, hφ, ?_,
    (isRelLinkParam_diff_iff hC).2 ⟨hpar, hLp ▸ hp⟩, hLp, ho, hu, h1, h2, h3, h4, h5⟩
  rw [interior_sdiff_of_isClosed hC]
  exact fun x hx => ⟨hφN hx, fun hxC => Set.disjoint_left.1 hball hx hxC⟩

/-- **The Kauffman relation in the complement of a closed set.**  Let `Lp`, `L0`, `Li` be a
relative skein triple of the region `N` of a Hausdorff three-manifold, with the ball `φ` and the
bands `b`, `a` of `Lp`, and `C` a closed set which misses the ball, the centre lines of the
bands and the ends of the rectangles.  Then there is a relative skein triple of the region
`N \ C` each link of which is joined to the corresponding given link by an isotopy of bands of
`N`. -/
theorem IsRelSkeinTripleAt.exists_isRelSkeinTriple_diff (hE : Module.finrank ℝ E = 3)
    (h : IsRelSkeinTripleAt o N ξ φ b a Lp L0 Li) {C : Set W} (hC : IsClosed C)
    (hball : Disjoint (φ '' standardBall) C)
    (hcore : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, Sum.elim b a c (s, 0) ∉ C)
    (hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) ∉ C ∧ a j (1, t) ∉ C) :
    ∃ Xp X0 Xi, Directed.IsRelSkeinTriple o (N \ C) ξ Xp X0 Xi ∧
      Directed.RelBandIsotopic I N ξ Lp Xp ∧
      Directed.RelBandIsotopic I N ξ L0 X0 ∧ Directed.RelBandIsotopic I N ξ Li Xi := by
  obtain ⟨hL0, hLi, hφ, hφN, hp, hLp, ho, hu, h1, h2, h3, h4, h5⟩ := id h
  have hB : IsClosed (φ '' standardBall) :=
    ((isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous).isClosed
  obtain ⟨Θ, hΘ, hΘ0, hΘZ, hΘC⟩ := hp.exists_diffeomorph_family_thin_region hE hB hC hball
    (fun c q hq hmem t ht => h.forall_mem_ball_of_mem c hq hmem ht) hcore hends
  have hNZ : (interior N)ᶜ ⊆ (interior N)ᶜ ∪ I.boundary W ∪ φ '' standardBall :=
    fun x hx => Or.inl (Or.inl hx)
  have hbdZ : I.boundary W ⊆ (interior N)ᶜ ∪ I.boundary W ∪ φ '' standardBall :=
    fun x hx => Or.inl (Or.inr hx)
  have hfixB : ∀ x ∈ φ '' standardBall, Θ 1 x = x := fun x hx => hΘZ 1 x (Or.inr hx)
  have htr := h.image_of_fixing (Θ 1) (hΘZ 1) hNZ hbdZ hφ
    fun z hz => hfixB _ (mem_image_of_mem φ hz)
  have hdp : Disjoint (Θ 1 '' Lp) C := by
    rw [hLp]
    exact hΘC
  have hd : ∀ L : Set W, Lp \ φ '' standardBall = L \ φ '' standardBall →
      Disjoint (Θ 1 '' L) C := by
    intro L hL
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxC
    by_cases hxB : x ∈ φ '' standardBall
    · rw [hfixB x hxB] at hxC
      exact Set.disjoint_left.1 hball hxB hxC
    · have hxL : x ∈ Lp \ φ '' standardBall := by
        rw [hL]
        exact ⟨hx, hxB⟩
      exact Set.disjoint_left.1 hdp (mem_image_of_mem _ hxL.1) hxC
  exact ⟨Θ 1 '' Lp, Θ 1 '' L0, Θ 1 '' Li,
    isRelSkeinTriple_iff_exists.2 ⟨φ, n, m, _, _, htr.diff hC hball hdp (hd L0 h4) (hd Li h5)⟩,
    Directed.IsRelLink.relBandIsotopic_image_of_fixing ⟨n, m, b, a, hp, hLp⟩ Θ hΘ hΘ0 hΘZ hNZ hbdZ,
    hL0.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ hNZ hbdZ,
    hLi.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ hNZ hbdZ⟩

/-- **The trivial component relation in the complement of a closed set.**  Let `b`, `a` be the
bands of a relative framed link `L` of the region `N` of a Hausdorff three-manifold, `φ` an
oriented coordinate ball whose standard ball lies in the interior of `N` and misses `L`, such
that the union of `L` and the standard flat annulus of `φ` is a relative framed link of `N`,
and `C` a closed set which misses the ball, the centre lines of the bands and the ends of the
rectangles.  Then there are a relative framed link `X` of the region `N \ C` and its union `X'`
with a trivial knot in `N \ C`, joined to `L` and to the union by isotopies of bands of `N`. -/
theorem IsRelLinkParam.exists_isRelTrivialUnion_diff (hE : Module.finrank ℝ E = 3)
    (hp : IsRelLinkParam I N ξ b a) (hφ : IsOrientedBall o φ)
    (hφN : φ '' standardBall ⊆ interior N)
    (hd : Disjoint (φ '' standardBall) (bandSet b ∪ arcSet a))
    (hL' : Directed.IsRelLink I N ξ (bandSet b ∪ arcSet a ∪ φ '' standardAnnulus)) {C : Set W}
    (hC : IsClosed C) (hball : Disjoint (φ '' standardBall) C)
    (hcore : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, Sum.elim b a c (s, 0) ∉ C)
    (hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) ∉ C ∧ a j (1, t) ∉ C) :
    ∃ X X', Directed.IsRelTrivialUnion o (N \ C) ξ X X' ∧
      Directed.RelBandIsotopic I N ξ (bandSet b ∪ arcSet a) X ∧
      Directed.RelBandIsotopic I N ξ (bandSet b ∪ arcSet a ∪ φ '' standardAnnulus) X' := by
  have hB : IsClosed (φ '' standardBall) :=
    ((isCompact_centredCube (r := 3) (by norm_num)).image hφ.1.continuous).isClosed
  have hL : Directed.IsRelLink I N ξ (bandSet b ∪ arcSet a) := ⟨n, m, b, a, hp, rfl⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘZ, hΘC⟩ := hp.exists_diffeomorph_family_thin_region hE hB hC hball
    (fun c q hq hmem t ht => by
      refine absurd ?_ (Set.disjoint_left.1 hd hmem)
      rcases c with i | j
      · exact Or.inl ⟨i, q.1, q.2, abs_le.2 hq.2, rfl⟩
      · exact Or.inr ⟨j, q.1, q.2, hq.1.1, hq.1.2, abs_le.2 hq.2, rfl⟩) hcore hends
  have hNZ : (interior N)ᶜ ⊆ (interior N)ᶜ ∪ I.boundary W ∪ φ '' standardBall :=
    fun x hx => Or.inl (Or.inl hx)
  have hbdZ : I.boundary W ⊆ (interior N)ᶜ ∪ I.boundary W ∪ φ '' standardBall :=
    fun x hx => Or.inl (Or.inr hx)
  have hfixB : ∀ x ∈ φ '' standardBall, Θ 1 x = x := fun x hx => hΘZ 1 x (Or.inr hx)
  obtain ⟨-, hd', hunion⟩ := image_union_annulus_of_fixing hφN hd (Θ 1) (hΘZ 1) hNZ
    fun z hz => hfixB _ (mem_image_of_mem φ hz)
  have hdC : Disjoint (Θ 1 '' (bandSet b ∪ arcSet a ∪ φ '' standardAnnulus)) C := by
    rw [hunion, disjoint_union_left]
    exact ⟨hΘC, hball.mono_left (image_mono standardAnnulus_subset_standardBall)⟩
  refine ⟨Θ 1 '' (bandSet b ∪ arcSet a), Θ 1 '' (bandSet b ∪ arcSet a ∪ φ '' standardAnnulus),
    ⟨(isRelLink_diff_iff hC).2 ⟨hL.image_of_fixing (Θ 1) (hΘZ 1) hNZ hbdZ, hΘC⟩,
      (isRelLink_diff_iff hC).2 ⟨hL'.image_of_fixing (Θ 1) (hΘZ 1) hNZ hbdZ, hdC⟩, φ, hφ, ?_,
      hd', hunion⟩,
    hL.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ hNZ hbdZ,
    hL'.relBandIsotopic_image_of_fixing Θ hΘ hΘ0 hΘZ hNZ hbdZ⟩
  rw [interior_sdiff_of_isClosed hC]
  exact fun x hx => ⟨hφN hx, fun hxC => Set.disjoint_left.1 hball hx hxC⟩

end Skein
