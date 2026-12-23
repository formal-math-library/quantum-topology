/-
Which ends a system of bands joins, and how this changes when a crossing is smoothed.
-/
import Canon.Lemmas.Skein.BandSystemPieces
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.TangleComponents

/-!
# The ends joined by a system of bands

A system of bands consists of annuli and of rectangles with two ends (`Skein.IsBandSystem`).  Let
each end carry one marked point with a sign in `ℤ/2`.  The system *joins opposite signs* if it has
no annulus and the two ends of each rectangle have different signs.  This is a property of the set
of points of the system: every point is joined to a marked point, and two different marked points
which are joined have different signs.

The main result is the behaviour of this property under smoothing: a system which runs through a
ball in the standard crossing joins opposite signs exactly when one and only one of its two
smoothings does.  If the two strands of the crossing lie on two rectangles, the three systems join
their four ends in the three possible ways, and for signs `a`, `b`, `c`, `d` at the ends
`a ≠ b ∧ c ≠ d` holds exactly when one and only one of `a ≠ c ∧ b ≠ d` and `a ≠ d ∧ b ≠ c` does.

## Main definitions

* `JoinsOpposite Q σ X`: the set `X` joins opposite signs, for the marked points `Q` with the
  signs `σ`.
* `MarksEnds Q c a p`: the points `p e` of `Q` mark the ends of a system of bands;
  `IsMarkedSystem J Q X`: the set `X` is swept out by such a system.
* `IsStrand`, `IsSmoothing`, `ArcStrands`: the strands of a crossing as pieces of bands, and the
  smoothed sets.

## Main statements

* `MarksEnds.joinsOpposite_iff`: the property in terms of the bands.
* `ArcStrands.joinsOpposite_iff_of_ne`, `ArcStrands.joinsOpposite_iff_of_eq`,
  `ArcStrands.not_joinsOpposite_of_eq`, `ArcStrands.joinsOpposite_iff_of_band`: the smoothings of a
  crossing of two rectangles, of a rectangle with itself, and of an annulus with a rectangle.
* `joinsOpposite_iff_xor`: a crossing and its two smoothings.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Supplements.SkeinClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Joined points and closed sets -/

/-- A point joined inside `X` to a point of `K₁` lies in `K₁`, if `X` is covered by the disjoint
closed sets `K₁` and `K₂`. -/
theorem mem_of_joined {X K₁ K₂ : Set M} (h₁ : IsClosed K₁) (h₂ : IsClosed K₂)
    (hd : Disjoint K₁ K₂) (hX : X ⊆ K₁ ∪ K₂) {y y' : M} (hj : Skein.Joined X y y')
    (hy : y ∈ K₁) : y' ∈ K₁ := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_connectedComponentIn (F := X) (x := y)) K₁ K₂ h₁ h₂
    ((connectedComponentIn_subset X y).trans hX) (by rw [hd.inter_eq, inter_empty]) with h | h
  · exact h hj
  · exact absurd (h (mem_connectedComponentIn hj.mem_left)) (disjoint_left.1 hd hy)

/-- The set `X` *joins opposite signs*, for a set `Q` of marked points and signs `σ`: every point
of `X` is joined inside `X` to a marked point, and two different marked points joined inside `X`
have different signs. -/
def JoinsOpposite (Q : Set M) (σ : M → ZMod 2) (X : Set M) : Prop :=
  (∀ y ∈ X, ∃ x ∈ Q, Skein.Joined X y x) ∧
    ∀ x ∈ Q, ∀ x' ∈ Q, x ≠ x' → Skein.Joined X x x' → σ x ≠ σ x'

/-- A set with a point in the closed set `K₁`, which contains no marked point, does not join
opposite signs, if it is covered by `K₁` and a disjoint closed set. -/
theorem not_joinsOpposite {Q X K₁ K₂ : Set M} (σ : M → ZMod 2) (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) (hd : Disjoint K₁ K₂) (hX : X ⊆ K₁ ∪ K₂) (hQ : Disjoint K₁ Q)
    (hne : (X ∩ K₁).Nonempty) : ¬JoinsOpposite Q σ X := by
  rintro ⟨h, -⟩
  obtain ⟨y, hy, hyK⟩ := hne
  obtain ⟨x, hx, hj⟩ := h y hy
  exact disjoint_left.1 hQ (mem_of_joined h₁ h₂ hd hX hj hyK) hx

/-! ### The ends of a system of bands -/

section Marks

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} {Q : Set M}
  {p : Fin m × Bool → M} {σ : M → ZMod 2}

/-- Two points of a system of bands are joined inside it exactly when they lie on one band. -/
theorem joined_iff [T2Space M] (h : IsBandSystem J c a) {x x' : Fin n ⊕ Fin m} {y y' : M}
    (hy : y ∈ systemPiece c a x) (hy' : y' ∈ systemPiece c a x') :
    Skein.Joined (bandSystemSet c a) y y' ↔ x = x' := by
  have hsub : ∀ x, systemPiece c a x ⊆ bandSystemSet c a := fun x => by
    rw [← iUnion_systemPiece]
    exact subset_iUnion _ x
  constructor
  · intro hj
    by_contra hne
    have hmem := FinitePieces.subset_of_inter_nonempty
      (fun x => (h.isCompact_systemPiece x).isClosed) h.pairwise_disjoint_systemPiece
      (isPreconnected_connectedComponentIn (F := bandSystemSet c a) (x := y))
      (by rw [iUnion_systemPiece]; exact connectedComponentIn_subset _ _)
      ⟨y, mem_connectedComponentIn (hsub x hy), hy⟩ hj
    exact disjoint_left.1 (h.pairwise_disjoint_systemPiece hne) hmem hy'
  · rintro rfl
    exact Joined.of_isPreconnected (h.isConnected_systemPiece x).isPreconnected (hsub x) hy hy'

/-- The points `p e` *mark the ends* of the rectangles `a j`: each end `e` contains the point
`p e`, and these are all the points of the set `Q` on the system of bands. -/
def MarksEnds (Q : Set M) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M)
    (p : Fin m × Bool → M) : Prop :=
  (∀ e, p e ∈ endSegment a e) ∧ bandSystemSet c a ∩ Q = range p

omit [TopologicalSpace M] in
/-- The end `e` of a system of bands lies on the rectangle with the index `e.1`. -/
theorem MarksEnds.mem_systemPiece (hp : MarksEnds Q c a p) (e : Fin m × Bool) :
    p e ∈ systemPiece c a (.inr e.1) := by
  obtain ⟨s, hs, h⟩ := hp.1 e
  exact ⟨_, endParam_mem_bandRect e.2 hs, h⟩

/-- Different ends are marked by different points. -/
theorem MarksEnds.injective (h : IsBandSystem J c a) (hp : MarksEnds Q c a p) :
    Function.Injective p := by
  intro e e' he
  obtain ⟨s, hs, h1⟩ := hp.1 e
  obtain ⟨s', hs', h2⟩ := hp.1 e'
  obtain ⟨h3, h4⟩ := h.2.2.2.1 e.1 e'.1 _ (endParam_mem_bandRect e.2 hs) _
    (endParam_mem_bandRect e'.2 hs') (h1.trans (he.trans h2.symm))
  exact Prod.ext h3 (endParam_injective (congrArg Prod.fst h4))

/-- A marked point joined to the end `e` of a rectangle and different from it is the other end of
this rectangle. -/
theorem MarksEnds.eq_of_joined [T2Space M] (h : IsBandSystem J c a) (hp : MarksEnds Q c a p)
    {e : Fin m × Bool} {x : M} (hx : x ∈ Q) (hne : x ≠ p e)
    (hj : Skein.Joined (bandSystemSet c a) (p e) x) : x = p (e.1, !e.2) := by
  obtain ⟨e', rfl⟩ : x ∈ range p := hp.2 ▸ ⟨hj.mem_right, hx⟩
  have he := Sum.inr_injective ((joined_iff h (hp.mem_systemPiece e) (hp.mem_systemPiece e')).1 hj)
  have h2 : e'.2 ≠ e.2 := fun h2 => hne (congrArg p (Prod.ext he.symm h2))
  exact congrArg p (Prod.ext he.symm (Bool.eq_not.2 h2))

/-- A system of bands joins each marked point to at most one other marked point. -/
theorem MarksEnds.eq_of_joined_of_joined [T2Space M] (h : IsBandSystem J c a)
    (hp : MarksEnds Q c a p) {x y z : M} (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) (hyx : y ≠ x)
    (hzx : z ≠ x) (hj : Skein.Joined (bandSystemSet c a) x y)
    (hj' : Skein.Joined (bandSystemSet c a) x z) : y = z := by
  obtain ⟨e, rfl⟩ : x ∈ range p := hp.2 ▸ ⟨hj.mem_left, hx⟩
  rw [hp.eq_of_joined h hy hyx hj, hp.eq_of_joined h hz hzx hj']

/-- A system of bands joins opposite signs exactly when it has no annulus and the two ends of
every rectangle have different signs. -/
theorem MarksEnds.joinsOpposite_iff [T2Space M] (h : IsBandSystem J c a)
    (hp : MarksEnds Q c a p) : JoinsOpposite Q σ (bandSystemSet c a) ↔
      n = 0 ∧ ∀ j, σ (p (j, false)) ≠ σ (p (j, true)) := by
  have hQ : ∀ e, p e ∈ Q := fun e =>
    (show p e ∈ bandSystemSet c a ∩ Q from hp.2 ▸ mem_range_self e).2
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.eq_zero_of_not_pos fun hn => ?_, fun j => ?_⟩
    · have hy : c ⟨0, hn⟩ (0, 0) ∈ systemPiece c a (.inl ⟨0, hn⟩) :=
        ⟨(0, 0), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
      obtain ⟨x, hx, hj⟩ := h1 _ (by rw [← iUnion_systemPiece]; exact mem_iUnion.2 ⟨_, hy⟩)
      obtain ⟨e, rfl⟩ : x ∈ range p := hp.2 ▸ ⟨hj.mem_right, hx⟩
      exact Sum.inl_ne_inr ((joined_iff h hy (hp.mem_systemPiece e)).1 hj)
    · refine h2 _ (hQ _) _ (hQ _) (fun he => ?_)
        ((joined_iff h (hp.mem_systemPiece (j, false)) (hp.mem_systemPiece (j, true))).2 rfl)
      simpa using hp.injective h he
  · rintro ⟨rfl, h2⟩
    refine ⟨fun y hy => ?_, fun x hx x' hx' hne hj => ?_⟩
    · rw [← iUnion_systemPiece] at hy
      obtain ⟨x | j, hx⟩ := mem_iUnion.1 hy
      · exact x.elim0
      · exact ⟨p (j, false), hQ _, (joined_iff h hx (hp.mem_systemPiece (j, false))).2 rfl⟩
    · obtain ⟨⟨j, b⟩, rfl⟩ : x ∈ range p := hp.2 ▸ ⟨hj.mem_left, hx⟩
      rw [hp.eq_of_joined h hx' hne.symm hj]
      cases b
      · exact h2 j
      · exact (h2 j).symm

end Marks

/-! ### The strands of a crossing and the bands of its smoothings -/

section Strands

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {N : ℕ} {b : Fin N → ℝ × ℝ → M}

/-- The two bands of the standard crossing: the upper one for `true`, the lower one for `false`. -/
def crossStrand (u : Bool) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  bif u then overStrip else underStrip

/-- The end `t = 3 α` of a band of the standard crossing, for `α = ± 1`, seen through `φ`. -/
def gate (φ : EuclideanSpace ℝ (Fin 3) → M) (u : Bool) (α : ℝ) : Set M :=
  φ '' (crossStrand u '' ({3 * α} ×ˢ Icc (-1) 1))

/-- The band `u` of the standard crossing is, through `φ`, the piece of the band `b i` over the
interval `[lo, hi]`, entered at the end `t = 3 η` of the band of the crossing and left at the end
`t = -3 η`. -/
def IsStrand (φ : EuclideanSpace ℝ (Fin 3) → M) (u : Bool) (b : Fin N → ℝ × ℝ → M) (i : Fin N)
    (lo hi η : ℝ) : Prop :=
  lo < hi ∧ |η| = 1 ∧
    φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) = strip b i lo hi ∧
    crossSection b i lo ⊆ gate φ u η ∧ crossSection b i hi ⊆ gate φ u (-η)

omit [TopologicalSpace M] in
/-- A lengthwise piece of a band which is a band of the standard crossing is a strand. -/
theorem exists_isStrand {u : Bool} {i : Fin N} {t₀ r e : ℝ} (hr : r ≠ 0) (he : |e| = 1)
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₀ + r * t, e * s) = φ (crossStrand u (t, s))) :
    ∃ η, IsStrand φ u b i (t₀ - 3 * |r|) (t₀ + 3 * |r|) η := by
  have he' : e = 1 ∨ e = -1 := by
    rcases abs_choice e with h' | h'
    · exact Or.inl (h'.symm.trans he)
    · exact Or.inr (by linarith)
  have hes : ∀ s ∈ Icc (-1 : ℝ) 1, e * s ∈ Icc (-1 : ℝ) 1 ∧ e * (e * s) = s := by
    intro s hs
    rcases he' with rfl | rfl
    · exact ⟨by rwa [one_mul], by ring⟩
    · exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, by ring⟩
  have hpos := abs_pos.2 hr
  have hcross : ∀ η : ℝ, 3 * η ∈ Icc (-3 : ℝ) 3 → ∀ x, t₀ + r * (3 * η) = x →
      crossSection b i x ⊆ gate φ u η := by
    rintro η hη _ rfl _ ⟨⟨x, s⟩, ⟨rfl, hs⟩, rfl⟩
    refine ⟨_, ⟨(3 * η, e * s), ⟨rfl, (hes s hs).1⟩, rfl⟩, ?_⟩
    rw [← h _ hη _ (hes s hs).1, (hes s hs).2]
  rcases lt_or_gt_of_ne hr with hneg | hpos'
  · rw [abs_of_neg hneg]
    have h' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b i (t₀ + -r * t, e * s) = φ (crossStrand u (-t, s)) := fun t ht s hs => by
      rw [← h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs]
      congr 2
      ring
    refine ⟨1, by linarith, abs_one, ?_, hcross 1 ⟨by norm_num, by norm_num⟩ _ (by ring),
      hcross (-1) ⟨by norm_num, by norm_num⟩ _ (by ring)⟩
    rw [← image_image_eq_strip (τ := fun q => crossStrand u (-q.1, q.2)) (neg_pos.2 hneg) he' h']
    congr 1
    ext x
    constructor
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨(-t, s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩, by simp⟩
    · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      exact ⟨(-t, s), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hs⟩, rfl⟩
  · rw [abs_of_pos hpos']
    refine ⟨-1, by linarith, by simp, image_image_eq_strip hpos' he' h,
      hcross (-1) ⟨by norm_num, by norm_num⟩ _ (by ring), ?_⟩
    rw [neg_neg]
    exact hcross 1 ⟨by norm_num, by norm_num⟩ _ (by ring)

/-- The set `X'` arises from the set `X` by replacing, in the ball `φ`, the standard crossing by
the smoothing which joins the end `t = 3 α` of the upper band to the end `t = 3 δ α` of the lower
band: `δ = -1` for the `0`-smoothing and `δ = 1` for the `∞`-smoothing. -/
structure IsSmoothing (φ : EuclideanSpace ℝ (Fin 3) → M) (δ : ℝ) (X X' : Set M) : Prop where
  /-- Inside the ball the set `X'` consists of the two bands of the smoothing. -/
  inter_eq : X' ∩ φ '' standardBall = φ '' (smoothingArc 1 δ ∪ smoothingArc (-1) (-δ))
  /-- Outside the ball the two sets are equal. -/
  sdiff_eq : X \ φ '' standardBall = X' \ φ '' standardBall

variable {δ : ℝ} {X X' : Set M}

omit [TopologicalSpace M] in
/-- A band of the smoothing is contained in the smoothed set. -/
theorem IsSmoothing.image_smoothingArc_subset (h : IsSmoothing φ δ X X') {α : ℝ} (hα : |α| = 1) :
    φ '' smoothingArc α (δ * α) ⊆ X' := by
  refine Subset.trans (image_mono ?_) (h.inter_eq.symm.subset.trans inter_subset_left)
  rcases abs_choice α with h' | h'
  · obtain rfl : α = 1 := h'.symm.trans hα
    rw [mul_one]
    exact subset_union_left
  · obtain rfl : α = -1 := by linarith
    rw [mul_neg_one]
    exact subset_union_right

/-- An end of a strand is joined by the smoothing to the corresponding end of the other strand. -/
theorem IsSmoothing.joined_gate (h : IsSmoothing φ δ X X') (hφ : Continuous φ) (hδ : |δ| = 1)
    {u : Bool} {α : ℝ} (hα : |α| = 1) {y y' : M} (hy : y ∈ gate φ u α)
    (hy' : y' ∈ gate φ (!u) (δ * α)) : Skein.Joined X' y y' := by
  have hδα : |δ * α| = 1 := by rw [abs_mul, hδ, hα, one_mul]
  have hδδ : δ * (δ * α) = α := by
    rw [← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul]
  obtain ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩ := hy
  obtain ⟨_, ⟨⟨t', s'⟩, ⟨ht', hs'⟩, rfl⟩, rfl⟩ := hy'
  obtain rfl : t = 3 * α := ht
  obtain rfl : t' = 3 * (δ * α) := ht'
  cases u
  · exact Joined.of_isPreconnected
      ((isConnected_smoothingArc hδα hα).isPreconnected.image φ hφ.continuousOn)
      (by simpa only [hδδ] using h.image_smoothingArc_subset hδα)
      (mem_image_of_mem φ (underStrip_mem_smoothingArc hδα hα hs))
      (mem_image_of_mem φ (overStrip_mem_smoothingArc hδα hα hs'))
  · exact Joined.of_isPreconnected
      ((isConnected_smoothingArc hα hδα).isPreconnected.image φ hφ.continuousOn)
      (h.image_smoothingArc_subset hα)
      (mem_image_of_mem φ (overStrip_mem_smoothingArc hα hδα hs))
      (mem_image_of_mem φ (underStrip_mem_smoothingArc hα hδα hs'))

omit [TopologicalSpace M] in
/-- The two bands of the smoothing in the ball: the first contains the end `α` of the strand `u`
and the corresponding end of the other strand, the second contains the two other ends. -/
theorem IsSmoothing.exists_arcs (h : IsSmoothing φ δ X X') (hδ : |δ| = 1) (u : Bool) {α : ℝ}
    (hα : |α| = 1) : ∃ S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3)), IsCompact S₁ ∧ IsCompact S₂ ∧
      Disjoint S₁ S₂ ∧ S₁ ⊆ standardBall ∧ S₂ ⊆ standardBall ∧
      X' ∩ φ '' standardBall = φ '' S₁ ∪ φ '' S₂ ∧
      (gate φ u α ⊆ φ '' S₁ ∧ gate φ (!u) (δ * α) ⊆ φ '' S₁) ∧
      gate φ u (-α) ⊆ φ '' S₂ ∧ gate φ (!u) (-(δ * α)) ⊆ φ '' S₂ := by
  have key : ∀ α : ℝ, |α| = 1 → X' ∩ φ '' standardBall =
      φ '' smoothingArc α (δ * α) ∪ φ '' smoothingArc (-α) (-(δ * α)) := by
    intro α hα
    rw [h.inter_eq, image_union]
    rcases abs_choice α with h' | h'
    · obtain rfl : α = 1 := h'.symm.trans hα
      rw [mul_one]
    · obtain rfl : α = -1 := by linarith
      rw [union_comm, mul_neg_one, neg_neg, neg_neg]
  have hgt : ∀ α β : ℝ, |α| = 1 → |β| = 1 → gate φ true α ⊆ φ '' smoothingArc α β := by
    rintro α β hα hβ _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    obtain rfl : t = 3 * α := ht
    exact mem_image_of_mem φ (overStrip_mem_smoothingArc hα hβ hs)
  have hgf : ∀ α β : ℝ, |α| = 1 → |β| = 1 → gate φ false β ⊆ φ '' smoothingArc α β := by
    rintro α β hα hβ _ ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩
    obtain rfl : t = 3 * β := ht
    exact mem_image_of_mem φ (underStrip_mem_smoothingArc hα hβ hs)
  have hδα : |δ * α| = 1 := by rw [abs_mul, hδ, hα, one_mul]
  have hα' : |-α| = 1 := by rwa [abs_neg]
  have hδα' : |-(δ * α)| = 1 := by rwa [abs_neg]
  have hδδ : δ * (δ * α) = α := by
    rw [← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul]
  cases u
  · refine ⟨smoothingArc (δ * α) α, smoothingArc (-(δ * α)) (-α), isCompact_smoothingArc hδα hα,
      isCompact_smoothingArc hδα' hα', disjoint_smoothingArc _ _,
      smoothingArc_subset_standardBall _ _, smoothingArc_subset_standardBall _ _, ?_,
      ⟨hgf _ _ hδα hα, hgt _ _ hδα hα⟩, hgf _ _ hδα' hα', hgt _ _ hδα' hα'⟩
    simpa only [hδδ] using key (δ * α) hδα
  · exact ⟨smoothingArc α (δ * α), smoothingArc (-α) (-(δ * α)), isCompact_smoothingArc hα hδα,
      isCompact_smoothingArc hα' hδα', disjoint_smoothingArc _ _,
      smoothingArc_subset_standardBall _ _, smoothingArc_subset_standardBall _ _, key α hα,
      ⟨hgt _ _ hα hδα, hgf _ _ hα hδα⟩, hgt _ _ hα' hδα', hgf _ _ hα' hδα'⟩

/-- The point `x` is joined inside `X` to the end `t = 3 α` of the strand `u`. -/
def JoinedGate (φ : EuclideanSpace ℝ (Fin 3) → M) (X : Set M) (x : M) (u : Bool) (α : ℝ) : Prop :=
  ∃ y ∈ gate φ u α, Skein.Joined X x y

omit [TopologicalSpace M] in
/-- The ends of the strands are not empty. -/
theorem gate_nonempty (φ : EuclideanSpace ℝ (Fin 3) → M) (u : Bool) (α : ℝ) :
    (gate φ u α).Nonempty :=
  ⟨_, _, ⟨(3 * α, 0), ⟨rfl, by norm_num, by norm_num⟩, rfl⟩, rfl⟩

/-- The smoothing passes on from an end of a strand to the corresponding end of the other. -/
theorem IsSmoothing.joinedGate_not (h : IsSmoothing φ δ X X') (hφ : Continuous φ) (hδ : |δ| = 1)
    {x : M} {u : Bool} {α : ℝ} (hα : |α| = 1) (hx : JoinedGate φ X' x u α) :
    JoinedGate φ X' x (!u) (δ * α) := by
  obtain ⟨y, hy, hj⟩ := hx
  obtain ⟨y', hy'⟩ := gate_nonempty φ (!u) (δ * α)
  exact ⟨y', hy', hj.trans (h.joined_gate hφ hδ hα hy hy')⟩

/-- Two points joined to the same end of a strand are joined. -/
theorem IsSmoothing.joined_of_joinedGate (h : IsSmoothing φ δ X X') (hφ : Continuous φ)
    (hδ : |δ| = 1) {x x' : M} {u : Bool} {α : ℝ} (hα : |α| = 1) (hx : JoinedGate φ X' x u α)
    (hx' : JoinedGate φ X' x' u α) : Skein.Joined X' x x' := by
  obtain ⟨y, hy, hj⟩ := hx
  obtain ⟨y', hy', hj'⟩ := hx'
  obtain ⟨z, hz⟩ := gate_nonempty φ (!u) (δ * α)
  exact (hj.trans (h.joined_gate hφ hδ hα hy hz)).trans
    (hj'.trans (h.joined_gate hφ hδ hα hy' hz)).symm

/-- Every point of the smoothed set in the ball is joined to an end of each strand. -/
theorem IsSmoothing.exists_joinedGate (h : IsSmoothing φ δ X X') (hφ : Continuous φ)
    (hδ : |δ| = 1) (u : Bool) {y : M} (hy : y ∈ X') (hyb : y ∈ φ '' standardBall) :
    ∃ α, |α| = 1 ∧ JoinedGate φ X' y u α := by
  have key : ∀ α : ℝ, |α| = 1 → y ∈ φ '' smoothingArc α (δ * α) →
      ∃ α, |α| = 1 ∧ JoinedGate φ X' y u α := by
    intro α hα hyα
    have hδα : |δ * α| = 1 := by rw [abs_mul, hδ, hα, one_mul]
    have htrue : JoinedGate φ X' y true α := by
      obtain ⟨_, ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, rfl⟩⟩ := gate_nonempty φ true α
      obtain rfl : t = 3 * α := ht
      refine ⟨_, ⟨_, ⟨(3 * α, s), ⟨rfl, hs⟩, rfl⟩, rfl⟩, Joined.of_isPreconnected
        ((isConnected_smoothingArc hα hδα).isPreconnected.image φ hφ.continuousOn)
        (h.image_smoothingArc_subset hα) hyα
        (mem_image_of_mem φ (overStrip_mem_smoothingArc hα hδα hs))⟩
    cases u
    · exact ⟨_, hδα, h.joinedGate_not hφ hδ hα htrue⟩
    · exact ⟨α, hα, htrue⟩
  have hmem : y ∈ φ '' (smoothingArc 1 δ ∪ smoothingArc (-1) (-δ)) := h.inter_eq ▸ ⟨hy, hyb⟩
  rw [image_union] at hmem
  rcases hmem with h' | h'
  · exact key 1 abs_one (by rwa [mul_one])
  · exact key (-1) (by simp) (by rwa [mul_neg_one])

end Strands

/-! ### Smoothing a crossing of a system of bands -/

section Crossing

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {δ : ℝ} {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → M}
  {a : Fin m → ℝ × ℝ → M} {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M} {Q : Set M}
  {p : Fin m × Bool → M} {p' : Fin m' × Bool → M} {σ : M → ZMod 2}

/-- A union of bands of a system of bands is closed. -/
theorem isClosed_biUnion_systemPiece [T2Space M] (h : IsBandSystem J c a)
    (P : Set (Fin n ⊕ Fin m)) : IsClosed (⋃ x ∈ P, systemPiece c a x) :=
  P.toFinite.isClosed_biUnion fun x _ => (h.isCompact_systemPiece x).isClosed

/-- The set swept out by a system of bands is closed. -/
theorem isClosed_bandSystemSet [T2Space M] (h : IsBandSystem J c a) :
    IsClosed (bandSystemSet c a) := by
  rw [← iUnion_systemPiece]
  exact isClosed_iUnion_of_finite fun x => (h.isCompact_systemPiece x).isClosed

/-- If two ends of a strand are joined to marked points by the smoothed set, and the ball meets
every annulus of the system of bands, then every point of the smoothed set is joined to a marked
point. -/
theorem IsSmoothing.forall_exists_joined [T2Space M] (h : IsBandSystem J c a)
    (h' : IsBandSystem J c' a') (hp' : MarksEnds Q c' a' p')
    (hs : IsSmoothing φ δ (bandSystemSet c a) (bandSystemSet c' a')) (hφ : Continuous φ)
    (hδ : |δ| = 1) (htouch : ∀ i, ¬Disjoint (band c i) (φ '' standardBall)) {u : Bool} {η : ℝ}
    (hη : |η| = 1) {x x' : M} (hx : x ∈ Q) (hx' : x' ∈ Q)
    (hj : JoinedGate φ (bandSystemSet c' a') x u η)
    (hj' : JoinedGate φ (bandSystemSet c' a') x' u (-η)) :
    ∀ y ∈ bandSystemSet c' a', ∃ x ∈ Q, Skein.Joined (bandSystemSet c' a') y x := by
  have hK : IsClosed (φ '' standardBall) := (isCompact_standardBall.image hφ).isClosed
  intro y hy
  have hyX := hy
  rw [← iUnion_systemPiece] at hy
  obtain ⟨i | j, hi⟩ := mem_iUnion.1 hy
  · by_cases hd : Disjoint (band c' i) (φ '' standardBall)
    · -- an annulus of the smoothed set outside the ball is an annulus of the old system
      exfalso
      have hyold : y ∈ bandSystemSet c a :=
        (hs.sdiff_eq.symm.subset ⟨hyX, disjoint_left.1 hd hi⟩).1
      rw [← iUnion_systemPiece] at hyold
      obtain ⟨x, hx⟩ := mem_iUnion.1 hyold
      have hsub : systemPiece c a x ⊆ systemPiece c' a' (.inl i) := by
        intro z hz
        refine mem_of_joined (K₂ := φ '' standardBall ∪
          ⋃ x ∈ {x | x ≠ Sum.inl i}, systemPiece c' a' x) (h'.isCompact_systemPiece _).isClosed
          (hK.union (isClosed_biUnion_systemPiece h' _)) ?_ ?_ ((joined_iff h hx hz).2 rfl) hi
        · refine disjoint_union_right.2 ⟨hd, disjoint_iUnion₂_right.2 fun x hx => ?_⟩
          exact h'.pairwise_disjoint_systemPiece (Ne.symm hx)
        · intro w hw
          by_cases hwK : w ∈ φ '' standardBall
          · exact Or.inr (Or.inl hwK)
          · have hw' := (hs.sdiff_eq.subset ⟨hw, hwK⟩).1
            rw [← iUnion_systemPiece] at hw'
            obtain ⟨x', hx'⟩ := mem_iUnion.1 hw'
            by_cases hxi : x' = .inl i
            · exact Or.inl (hxi ▸ hx')
            · exact Or.inr (Or.inr (mem_biUnion (show x' ∈ {x | x ≠ Sum.inl i} from hxi) hx'))
      cases x with
      | inl i₀ => exact htouch i₀ (hd.mono_left hsub)
      | inr j₀ =>
        have hne := (h.nonempty_systemPiece_inter_boundary_iff (.inr j₀)).2 rfl
        exact absurd ((h'.nonempty_systemPiece_inter_boundary_iff (.inl i)).1
          (hne.mono (inter_subset_inter_left _ hsub))) (by simp)
    · obtain ⟨z, hz, hzK⟩ := not_disjoint_iff.1 hd
      have hzX : z ∈ bandSystemSet c' a' := by
        rw [← iUnion_systemPiece]
        exact mem_iUnion.2 ⟨.inl i, hz⟩
      have hyz : Skein.Joined (bandSystemSet c' a') y z :=
        (joined_iff h' (x := .inl i) hi hz).2 rfl
      obtain ⟨α, hα, hzα⟩ := hs.exists_joinedGate hφ hδ u hzX hzK
      rcases abs_eq_abs.1 (hα.trans hη.symm) with rfl | rfl
      · exact ⟨x, hx, hyz.trans (hs.joined_of_joinedGate hφ hδ hα hzα hj)⟩
      · exact ⟨x', hx', hyz.trans (hs.joined_of_joinedGate hφ hδ hα hzα hj')⟩
  · exact ⟨p' (j, false), (hp'.2.symm.subset (mem_range_self _)).2,
      (joined_iff h' hi (hp'.mem_systemPiece (j, false))).2 rfl⟩

/-- An annulus outside the ball of a crossing stays an annulus, so no smoothing joins opposite
signs. -/
theorem not_joinsOpposite_of_disjoint [T2Space M] (h : IsBandSystem J c a)
    (hp : MarksEnds Q c a p) (hφ : Continuous φ) {X' : Set M}
    (hs : bandSystemSet c a \ φ '' standardBall = X' \ φ '' standardBall) {i : Fin n}
    (hi : Disjoint (band c i) (φ '' standardBall)) : ¬JoinsOpposite Q σ X' := by
  have hK : IsClosed (φ '' standardBall) := (isCompact_standardBall.image hφ).isClosed
  have hsub : systemPiece c a (.inl i) ⊆ bandSystemSet c a := by
    rw [← iUnion_systemPiece]
    exact subset_iUnion _ (Sum.inl i)
  refine not_joinsOpposite σ (K₁ := systemPiece c a (.inl i)) (K₂ := φ '' standardBall ∪
    ⋃ x ∈ {x | x ≠ Sum.inl i}, systemPiece c a x) (h.isCompact_systemPiece _).isClosed
    (hK.union (isClosed_biUnion_systemPiece h _)) ?_ ?_ ?_ ?_
  · refine disjoint_union_right.2 ⟨hi, disjoint_iUnion₂_right.2 fun x hx => ?_⟩
    exact h.pairwise_disjoint_systemPiece (Ne.symm hx)
  · intro w hw
    by_cases hwK : w ∈ φ '' standardBall
    · exact Or.inr (Or.inl hwK)
    · have hw' := (hs.symm.subset ⟨hw, hwK⟩).1
      rw [← iUnion_systemPiece] at hw'
      obtain ⟨x', hx'⟩ := mem_iUnion.1 hw'
      by_cases hxi : x' = .inl i
      · exact Or.inl (hxi ▸ hx')
      · exact Or.inr (Or.inr (mem_biUnion (show x' ∈ {x | x ≠ Sum.inl i} from hxi) hx'))
  · rw [disjoint_left]
    intro y hy hyQ
    obtain ⟨e, rfl⟩ : y ∈ range p := hp.2 ▸ ⟨hsub hy, hyQ⟩
    exact disjoint_left.1 (h.pairwise_disjoint_systemPiece (Sum.inl_ne_inr (b := e.1))) hy
      (hp.mem_systemPiece e)
  · obtain ⟨y, hy⟩ := (h.isConnected_systemPiece (.inl i)).nonempty
    exact ⟨y, (hs.subset ⟨hsub hy, disjoint_left.1 hi hy⟩).1, hy⟩

/-- If the ball of a crossing meets no rectangle of the system of bands, the smoothed set does not
join opposite signs: its part in the ball is not joined to a marked point. -/
theorem not_joinsOpposite_of_disjoint_arcBandSet [T2Space M] (h : IsBandSystem J c a)
    (hp : MarksEnds Q c a p) (hφ : Continuous φ) {X' : Set M}
    (hs : bandSystemSet c a \ φ '' standardBall = X' \ φ '' standardBall)
    (hQ : Disjoint (φ '' standardBall) Q) (ha : Disjoint (arcBandSet a) (φ '' standardBall))
    (hne : (X' ∩ φ '' standardBall).Nonempty) : ¬JoinsOpposite Q σ X' := by
  have hK : IsClosed (φ '' standardBall) := (isCompact_standardBall.image hφ).isClosed
  have hl : bandSet c = ⋃ x ∈ range Sum.inl, systemPiece c a x := by
    rw [bandSet_eq_iUnion, biUnion_range]
    rfl
  have hr : arcBandSet a = ⋃ x ∈ range Sum.inr, systemPiece c a x := by
    rw [biUnion_range]
    rfl
  refine not_joinsOpposite σ (K₁ := φ '' standardBall ∪ bandSet c) (K₂ := arcBandSet a)
    (hK.union (hl ▸ isClosed_biUnion_systemPiece h _)) (hr ▸ isClosed_biUnion_systemPiece h _)
    (disjoint_union_left.2 ⟨ha.symm, h.2.2.2.2.2⟩) (fun w hw => ?_)
    (disjoint_union_left.2 ⟨hQ, ?_⟩) (hne.mono (inter_subset_inter_right _ subset_union_left))
  · by_cases hwK : w ∈ φ '' standardBall
    · exact Or.inl (Or.inl hwK)
    · rcases (hs.symm.subset ⟨hw, hwK⟩).1 with hw' | hw'
      · exact Or.inl (Or.inr hw')
      · exact Or.inr hw'
  · rw [disjoint_left]
    intro y hy hyQ
    obtain ⟨e, rfl⟩ : y ∈ range p := hp.2 ▸ ⟨Or.inl hy, hyQ⟩
    exact disjoint_left.1 h.2.2.2.2.2 hy (mem_iUnion.2 ⟨e.1, hp.mem_systemPiece e⟩)

/-- The ends of the strands lie in the smoothed set. -/
theorem IsSmoothing.gate_subset {X X' : Set M} (hs : IsSmoothing φ δ X X') (hφ : Continuous φ)
    (hδ : |δ| = 1) {u : Bool} {α : ℝ} (hα : |α| = 1) : gate φ u α ⊆ X' := by
  intro y hy
  obtain ⟨y', hy'⟩ := gate_nonempty φ (!u) (δ * α)
  exact (hs.joined_gate hφ hδ hα hy hy').mem_left

/-- The *strands on the rectangles* `a k` of a crossing in the ball `φ`: the strand `u i` is the
piece of the rectangle `a (j i)` over the interval `[lo i, hi i]`, and the rectangles meet the ball
in these strands only. -/
structure ArcStrands {ι : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M) (a : Fin m → ℝ × ℝ → M)
    (u : ι → Bool) (j : ι → Fin m) (lo hi η : ι → ℝ) : Prop where
  /-- The strand `u i` is a piece of the rectangle `a (j i)`. -/
  isStrand : ∀ i, IsStrand φ (u i) a (j i) (lo i) (hi i) (η i)
  /-- The intervals lie in the unit interval. -/
  bounds : ∀ i, 0 ≤ lo i ∧ hi i ≤ 1
  /-- In the ball the rectangles consist of the strands. -/
  inter_subset : arcBandSet a ∩ φ '' standardBall ⊆
    ⋃ i, φ '' (crossStrand (u i) '' (Icc (-3) 3 ×ˢ Icc (-1) 1))

section Arcs

variable {ι : Type*} {u : ι → Bool} {j : ι → Fin m} {lo hi η : ι → ℝ} {X' : Set M}

/-- A point `a k (t, v)` of a rectangle in the ball lies on a strand. -/
theorem ArcStrands.exists_mem_Icc (hA : ArcStrands φ a u j lo hi η) (h : IsBandSystem J c a)
    {k : Fin m} {q : ℝ × ℝ} (hq : q ∈ bandRect) (hK : a k q ∈ φ '' standardBall) :
    ∃ i, j i = k ∧ q.1 ∈ Icc (lo i) (hi i) := by
  obtain ⟨i, hi'⟩ := mem_iUnion.1 (hA.inter_subset ⟨mem_iUnion.2 ⟨k, q, hq, rfl⟩, hK⟩)
  rw [(hA.isStrand i).2.2.1] at hi'
  obtain ⟨q', hq', he⟩ := hi'
  obtain ⟨hjk, rfl⟩ := h.2.2.2.1 (j i) k _
    ⟨Icc_subset_Icc (hA.bounds i).1 (hA.bounds i).2 hq'.1, hq'.2⟩ _ hq he
  exact ⟨i, hjk, hq'.1⟩

/-- A lengthwise piece of a rectangle between the strands of the crossing on it belongs to the
smoothed set. -/
theorem ArcStrands.strip_subset (hA : ArcStrands φ a u j lo hi η) (h : IsBandSystem J c a)
    (hs : IsSmoothing φ δ (bandSystemSet c a) X') (hφ : Continuous φ) (hδ : |δ| = 1)
    {k : Fin m} {s t : ℝ} (hs0 : 0 ≤ s) (ht1 : t ≤ 1)
    (hfree : ∀ i, j i = k → Disjoint (Icc s t) (Ioo (lo i) (hi i))) : strip a k s t ⊆ X' := by
  rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
  have hr : (x, v) ∈ bandRect := ⟨Icc_subset_Icc hs0 ht1 hx, hv⟩
  by_cases hK : a k (x, v) ∈ φ '' standardBall
  · obtain ⟨i, rfl, hx'⟩ := hA.exists_mem_Icc h hr hK
    obtain ⟨-, hη, -, hglo, hghi⟩ := hA.isStrand i
    rcases hx'.1.eq_or_lt with h2 | h2
    · exact hs.gate_subset hφ hδ hη (hglo ⟨(x, v), ⟨h2.symm, hv⟩, rfl⟩)
    · rcases hx'.2.eq_or_lt with h3 | h3
      · exact hs.gate_subset hφ hδ (by rwa [abs_neg]) (hghi ⟨(x, v), ⟨h3, hv⟩, rfl⟩)
      · exact absurd ⟨h2, h3⟩ (disjoint_left.1 (hfree i rfl) hx)
  · exact (hs.sdiff_eq.subset ⟨Or.inr (mem_iUnion.2 ⟨k, _, hr, rfl⟩), hK⟩).1

end Arcs

/-- A lengthwise piece of a rectangle of a system of bands is preconnected. -/
theorem isPreconnected_strip (h : IsBandSystem J c a) (k : Fin m) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) : IsPreconnected (strip a k s t) :=
  (isPreconnected_Icc.prod isPreconnected_Icc).image _
    ((h.2.1 k).continuousOn.mono (prod_mono (Icc_subset_Icc hs ht) subset_rfl))

section Arcs

variable {ι : Type*} {u : ι → Bool} {j : ι → Fin m} {lo hi η : ι → ℝ} {X' : Set M}

/-- The first end of a rectangle is joined, outside the ball, to the first strand on it. -/
theorem ArcStrands.joinedGate_false (hA : ArcStrands φ a u j lo hi η) (h : IsBandSystem J c a)
    (hs : IsSmoothing φ δ (bandSystemSet c a) X') (hφ : Continuous φ) (hδ : |δ| = 1)
    (hp : MarksEnds Q c a p) (i : ι) (hfirst : ∀ i', j i' = j i → lo i ≤ lo i') :
    JoinedGate φ X' (p (j i, false)) (u i) (η i) := by
  have hb := hA.bounds i
  have hlt := (hA.isStrand i).1
  obtain ⟨s, hs', he⟩ := hp.1 (j i, false)
  refine ⟨a (j i) (lo i, 0), (hA.isStrand i).2.2.2.1 ⟨(lo i, 0), ⟨rfl, by norm_num⟩, rfl⟩,
    Joined.of_isPreconnected (isPreconnected_strip h (j i) le_rfl (hlt.le.trans hb.2))
    (hA.strip_subset h hs hφ hδ le_rfl (hlt.le.trans hb.2) fun i' hi' => ?_)
    ⟨(0, s), ⟨⟨le_rfl, hb.1⟩, hs'⟩, he⟩ ⟨(lo i, 0), ⟨⟨hb.1, le_rfl⟩, by norm_num⟩, rfl⟩⟩
  exact disjoint_left.2 fun x hx hx' => ((hx.2.trans (hfirst i' hi')).trans_lt hx'.1).false

/-- The second end of a rectangle is joined, outside the ball, to the last strand on it. -/
theorem ArcStrands.joinedGate_true (hA : ArcStrands φ a u j lo hi η) (h : IsBandSystem J c a)
    (hs : IsSmoothing φ δ (bandSystemSet c a) X') (hφ : Continuous φ) (hδ : |δ| = 1)
    (hp : MarksEnds Q c a p) (i : ι) (hlast : ∀ i', j i' = j i → hi i' ≤ hi i) :
    JoinedGate φ X' (p (j i, true)) (u i) (-η i) := by
  have hb := hA.bounds i
  have hlt := (hA.isStrand i).1
  obtain ⟨s, hs', he⟩ := hp.1 (j i, true)
  refine ⟨a (j i) (hi i, 0), (hA.isStrand i).2.2.2.2 ⟨(hi i, 0), ⟨rfl, by norm_num⟩, rfl⟩,
    Joined.of_isPreconnected (isPreconnected_strip h (j i) (hb.1.trans hlt.le) le_rfl)
    (hA.strip_subset h hs hφ hδ (hb.1.trans hlt.le) le_rfl fun i' hi' => ?_)
    ⟨(1, s), ⟨⟨hb.2, le_rfl⟩, hs'⟩, he⟩ ⟨(hi i, 0), ⟨⟨le_rfl, hb.2⟩, by norm_num⟩, rfl⟩⟩
  exact disjoint_left.2 fun x hx hx' => ((hlast i' hi').trans hx.1).not_gt hx'.2

/-- The two ends of a rectangle without a strand of the crossing are joined. -/
theorem ArcStrands.joined_of_ne (hA : ArcStrands φ a u j lo hi η) (h : IsBandSystem J c a)
    (hs : IsSmoothing φ δ (bandSystemSet c a) X') (hφ : Continuous φ) (hδ : |δ| = 1)
    (hp : MarksEnds Q c a p) {k : Fin m} (hk : ∀ i, j i ≠ k) :
    Skein.Joined X' (p (k, false)) (p (k, true)) := by
  obtain ⟨s, hs', he⟩ := hp.1 (k, false)
  obtain ⟨t, ht', he'⟩ := hp.1 (k, true)
  exact Joined.of_isPreconnected (isPreconnected_strip h k le_rfl le_rfl)
    (hA.strip_subset h hs hφ hδ le_rfl le_rfl fun i' hi' => absurd hi' (hk i'))
    ⟨(0, s), ⟨⟨le_rfl, zero_le_one⟩, hs'⟩, he⟩ ⟨(1, t), ⟨⟨zero_le_one, le_rfl⟩, ht'⟩, he'⟩

end Arcs

/-! ### The four ways in which a crossing lies on the bands -/

section Cases

/-- If the smoothed set joins every point to a marked point and the two ends of every rectangle of
the system of bands with each other, then it joins opposite signs exactly when the two ends of
every rectangle have different signs. -/
theorem joinsOpposite_iff_of_joined [T2Space M] (h : IsBandSystem J c a) (hp : MarksEnds Q c a p)
    (h' : IsBandSystem J c' a') (hp' : MarksEnds Q c' a' p')
    (hQ : bandSystemSet c' a' ∩ Q = range p)
    (hjoin : ∀ y ∈ bandSystemSet c' a', ∃ x ∈ Q, Skein.Joined (bandSystemSet c' a') y x)
    (hends : ∀ k, Skein.Joined (bandSystemSet c' a') (p (k, false)) (p (k, true))) :
    JoinsOpposite Q σ (bandSystemSet c' a') ↔ ∀ k, σ (p (k, false)) ≠ σ (p (k, true)) := by
  have hpQ : ∀ e, p e ∈ Q := fun e => (hQ.symm.subset (mem_range_self e)).2
  have hne : ∀ k, p (k, false) ≠ p (k, true) := fun k => (hp.injective h).ne (by simp)
  refine ⟨fun h3 k => h3.2 _ (hpQ _) _ (hpQ _) (hne k) (hends k),
    fun h3 => ⟨hjoin, fun x hx x' hx' hxx' hj => ?_⟩⟩
  obtain ⟨⟨k, b⟩, rfl⟩ : x ∈ range p := hQ ▸ ⟨hj.mem_left, hx⟩
  cases b
  · rw [hp'.eq_of_joined_of_joined h' hx hx' (hpQ _) hxx'.symm (hne k).symm hj (hends k)]
    exact h3 k
  · rw [hp'.eq_of_joined_of_joined h' hx hx' (hpQ _) hxx'.symm (hne k) hj (hends k).symm]
    exact (h3 k).symm

/-- A strand on an annulus which does not carry the other strand: the smoothed set joins its two
ends along the rest of the annulus. -/
theorem IsSmoothing.joinedGate_neg (h : IsBandSystem J c a)
    (hs : IsSmoothing φ δ (bandSystemSet c a) (bandSystemSet c' a')) (hφ : Continuous φ)
    (hδ : |δ| = 1) {u : Bool} {i : Fin n} {lo hi η : ℝ} (hstr : IsStrand φ u c i lo hi η)
    (hlen : hi ≤ lo + 1)
    (hcross : band c i ∩ φ '' standardBall ⊆ φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)))
    {x : M} {α : ℝ} (hα : |α| = 1) (hx : JoinedGate φ (bandSystemSet c' a') x u α) :
    JoinedGate φ (bandSystemSet c' a') x u (-α) := by
  obtain ⟨hlt, hη, himg, hglo, hghi⟩ := hstr
  have hlo1 : crossSection c i (lo + 1) ⊆ gate φ u η := by
    have := h.1.crossSection_add_int i lo 1
    rw [Int.cast_one] at this
    rwa [this]
  have hη' : |-η| = 1 := by rwa [abs_neg]
  have hsub : strip c i hi (lo + 1) ⊆ bandSystemSet c' a' := by
    intro y hy
    have hyb : y ∈ band c i := strip_subset_band c i _ _ hy
    have hyX : y ∈ bandSystemSet c a := Or.inl (by
      rw [bandSet_eq_iUnion]
      exact mem_iUnion.2 ⟨i, hyb⟩)
    by_cases hK : y ∈ φ '' standardBall
    · have hy' := himg ▸ hcross ⟨hyb, hK⟩
      rcases h.1.strip_inter_strip_subset i (m := 0) (by simp) (by simp) ⟨hy, hy'⟩ with hc | hc
      · exact hs.gate_subset hφ hδ hη' (hghi hc)
      · exact hs.gate_subset hφ hδ hη (hlo1 hc)
    · exact (hs.sdiff_eq.subset ⟨hyX, hK⟩).1
  have hjoin : ∃ y ∈ gate φ u (-η), ∃ y' ∈ gate φ u η, Skein.Joined (bandSystemSet c' a') y y' := by
    obtain ⟨y, hy⟩ := crossSection_nonempty c i hi
    obtain ⟨y', hy'⟩ := crossSection_nonempty c i (lo + 1)
    exact ⟨y, hghi hy, y', hlo1 hy', Joined.of_isPreconnected
      (h.1.isConnected_strip i hlen).isPreconnected hsub
      (crossSection_subset_strip_left c i hlen hy) (crossSection_subset_strip_right c i hlen hy')⟩
  obtain ⟨y, hy, y', hy', hj⟩ := hjoin
  rcases abs_eq_abs.1 (hα.trans hη.symm) with rfl | rfl
  · exact ⟨y, hy, hs.joined_of_joinedGate hφ hδ hα hx ⟨y', hy', hj⟩⟩
  · rw [neg_neg]
    exact ⟨y', hy', hs.joined_of_joinedGate hφ hδ hα hx ⟨y, hy, hj.symm⟩⟩

/-- **The strands on two different rectangles.**  The smoothed set joins every end of the one
rectangle to an end of the other, in one of the two possible ways, `β` saying whether the first
ends are joined to the second ends. -/
theorem ArcStrands.joinsOpposite_iff_of_ne [T2Space M] {j : Bool → Fin m} {lo hi η : Bool → ℝ}
    (hA : ArcStrands φ a id j lo hi η) (hj : j true ≠ j false) (h : IsBandSystem J c a)
    (hp : MarksEnds Q c a p) (h' : IsBandSystem J c' a') (hp' : MarksEnds Q c' a' p')
    (hQ : bandSystemSet c' a' ∩ Q = range p)
    (hs : IsSmoothing φ δ (bandSystemSet c a) (bandSystemSet c' a')) (hφ : Continuous φ)
    (hδ : |δ| = 1) (htouch : ∀ i, ¬Disjoint (band c i) (φ '' standardBall)) {β : Bool}
    (hβ : δ * η true = bif β then -η false else η false) :
    JoinsOpposite Q σ (bandSystemSet c' a') ↔
      (∀ k, k ≠ j true → k ≠ j false → σ (p (k, false)) ≠ σ (p (k, true))) ∧
        σ (p (j true, false)) ≠ σ (p (j false, β)) ∧
          σ (p (j true, true)) ≠ σ (p (j false, !β)) := by
  have hpQ : ∀ e, p e ∈ Q := fun e => (hQ.symm.subset (mem_range_self e)).2
  have hη := (hA.isStrand true).2.1
  have hη' : |-η true| = 1 := by rwa [abs_neg]
  have hηf := (hA.isStrand false).2.1
  have hηf' : |-η false| = 1 := by rwa [abs_neg]
  have hone : ∀ i i', j i' = j i → i' = i := by
    rintro (_ | _) (_ | _) h
    exacts [rfl, absurd h hj, absurd h.symm hj, rfl]
  have F : ∀ i, JoinedGate φ (bandSystemSet c' a') (p (j i, false)) i (η i) := fun i =>
    hA.joinedGate_false h hs hφ hδ hp i fun i' hi' => (congrArg lo (hone i i' hi')).ge
  have G : ∀ i, JoinedGate φ (bandSystemSet c' a') (p (j i, true)) i (-η i) := fun i =>
    hA.joinedGate_true h hs hφ hδ hp i fun i' hi' => (congrArg hi (hone i i' hi')).le
  have F' := hs.joinedGate_not hφ hδ hη (F true)
  have G' := hs.joinedGate_not hφ hδ hη' (G true)
  rw [mul_neg, hβ] at G'
  rw [hβ] at F'
  have h1 : Skein.Joined (bandSystemSet c' a') (p (j true, false)) (p (j false, β)) := by
    cases β
    · exact hs.joined_of_joinedGate hφ hδ hηf F' (F false)
    · exact hs.joined_of_joinedGate hφ hδ hηf' F' (G false)
  have h2 : Skein.Joined (bandSystemSet c' a') (p (j true, true)) (p (j false, !β)) := by
    cases β
    · exact hs.joined_of_joinedGate hφ hδ hηf' G' (G false)
    · exact hs.joined_of_joinedGate hφ hδ hηf (by simpa using G') (F false)
  have hjoin := hs.forall_exists_joined h h' hp' hφ hδ htouch hη (hpQ _) (hpQ _) (F true) (G true)
  have hne : ∀ {e e'}, e ≠ e' → p e ≠ p e' := fun he => (hp.injective h).ne he
  have hne1 : ∀ b b', p (j true, b) ≠ p (j false, b') := fun b b' =>
    hne fun he => hj (congrArg Prod.fst he)
  constructor
  · rintro ⟨-, h3⟩
    refine ⟨fun k hk hk' => h3 _ (hpQ _) _ (hpQ _) (hne (by simp)) ?_,
      h3 _ (hpQ _) _ (hpQ _) (hne1 _ _) h1, h3 _ (hpQ _) _ (hpQ _) (hne1 _ _) h2⟩
    refine hA.joined_of_ne h hs hφ hδ hp ?_
    rintro (_ | _) h4
    exacts [hk' h4.symm, hk h4.symm]
  · rintro ⟨h3, h4, h5⟩
    refine ⟨hjoin, fun x hx x' hx' hxx' hjx => ?_⟩
    -- the partner of an end is determined
    have key : ∀ e, Skein.Joined (bandSystemSet c' a') x (p e) → p e ≠ x → x' = p e :=
      fun e he hex => hp'.eq_of_joined_of_joined h' hx hx' (hpQ e) hxx'.symm hex hjx he
    obtain ⟨⟨k, b⟩, rfl⟩ : x ∈ range p := hQ ▸ ⟨hjx.mem_left, hx⟩
    by_cases hk : k = j true
    · subst hk
      cases b
      · rw [key _ h1 (hne1 _ _).symm]
        exact h4
      · rw [key _ h2 (hne1 _ _).symm]
        exact h5
    by_cases hk' : k = j false
    · subst hk'
      by_cases hb : b = β
      · subst hb
        rw [key _ h1.symm (hne1 _ _)]
        exact h4.symm
      · obtain rfl : b = !β := Bool.eq_not.2 hb
        rw [key _ h2.symm (hne1 _ _)]
        exact h5.symm
    have h6 : Skein.Joined (bandSystemSet c' a') (p (k, false)) (p (k, true)) := by
      refine hA.joined_of_ne h hs hφ hδ hp ?_
      rintro (_ | _) h4
      exacts [hk' h4.symm, hk h4.symm]
    cases b
    · rw [key _ h6 (hne (by simp))]
      exact h3 k hk hk'
    · rw [key _ h6.symm (hne (by simp))]
      exact (h3 k hk hk').symm

/-- **The strands on one rectangle, with a smoothing that turns the piece between them.**  The
smoothed set still joins the two ends of every rectangle. -/
theorem ArcStrands.joinsOpposite_iff_of_eq [T2Space M] {j : Bool → Fin m} {lo hi η : Bool → ℝ}
    (hA : ArcStrands φ a id j lo hi η) {u : Bool} (hj : j (!u) = j u) (hu : hi u < lo (!u))
    (h : IsBandSystem J c a) (hp : MarksEnds Q c a p) (h' : IsBandSystem J c' a')
    (hp' : MarksEnds Q c' a' p') (hQ : bandSystemSet c' a' ∩ Q = range p)
    (hs : IsSmoothing φ δ (bandSystemSet c a) (bandSystemSet c' a')) (hφ : Continuous φ)
    (hδ : |δ| = 1) (htouch : ∀ i, ¬Disjoint (band c i) (φ '' standardBall))
    (hη : δ * η u = η (!u)) :
    JoinsOpposite Q σ (bandSystemSet c' a') ↔ ∀ k, σ (p (k, false)) ≠ σ (p (k, true)) := by
  have hpQ : ∀ e, p e ∈ Q := fun e => (hQ.symm.subset (mem_range_self e)).2
  have hηu := (hA.isStrand u).2.1
  have hηu' : |-η u| = 1 := by rwa [abs_neg]
  have hηn' : |-η (!u)| = 1 := by rw [abs_neg]; exact (hA.isStrand !u).2.1
  have hlt := (hA.isStrand u).1
  have hltn := (hA.isStrand !u).1
  have hall : ∀ {P : Bool → Prop}, P u → P (!u) → ∀ i, P i := by
    intro P h1 h2 i
    by_cases hi : i = u
    · rwa [hi]
    · rwa [Bool.eq_not.2 hi]
  have F : JoinedGate φ (bandSystemSet c' a') (p (j u, false)) u (η u) :=
    hA.joinedGate_false h hs hφ hδ hp u (hall (fun _ => le_rfl) fun _ => (hlt.trans hu).le)
  have G : JoinedGate φ (bandSystemSet c' a') (p (j u, true)) (!u) (-η (!u)) := by
    rw [← hj]
    exact hA.joinedGate_true h hs hφ hδ hp (!u) (hall (fun _ => (hu.trans hltn).le)
      fun _ => le_rfl)
  have hsub : strip a (j u) (hi u) (lo (!u)) ⊆ bandSystemSet c' a' :=
    hA.strip_subset h hs hφ hδ ((hA.bounds u).1.trans hlt.le) (hltn.le.trans (hA.bounds !u).2)
      (hall (fun _ => disjoint_left.2 fun x hx hx' => hx.1.not_gt hx'.2)
        fun _ => disjoint_left.2 fun x hx hx' => hx.2.not_gt hx'.1)
  have F1 : JoinedGate φ (bandSystemSet c' a') (p (j u, false)) u (-η u) := by
    have F2 := hs.joinedGate_not hφ hδ hηu F
    rw [hη] at F2
    refine ⟨a (j u) (hi u, 0), (hA.isStrand u).2.2.2.2 ⟨(hi u, 0), ⟨rfl, by norm_num⟩, rfl⟩,
      hs.joined_of_joinedGate hφ hδ (hA.isStrand !u).2.1 F2 ⟨a (j u) (lo (!u), 0), ?_,
        Joined.of_isPreconnected (isPreconnected_strip h (j u) ((hA.bounds u).1.trans hlt.le)
          (hltn.le.trans (hA.bounds !u).2)) hsub
        ⟨(hi u, 0), ⟨⟨le_rfl, hu.le⟩, by norm_num⟩, rfl⟩
        ⟨(lo (!u), 0), ⟨⟨hu.le, le_rfl⟩, by norm_num⟩, rfl⟩⟩⟩
    rw [← hj]
    exact (hA.isStrand !u).2.2.2.1 ⟨(lo (!u), 0), ⟨rfl, by norm_num⟩, rfl⟩
  have hends : Skein.Joined (bandSystemSet c' a') (p (j u, false)) (p (j u, true)) := by
    have F3 := hs.joinedGate_not hφ hδ hηu' F1
    rw [mul_neg, hη] at F3
    exact hs.joined_of_joinedGate hφ hδ hηn' F3 G
  refine joinsOpposite_iff_of_joined h hp h' hp' hQ
    (hs.forall_exists_joined h h' hp' hφ hδ htouch hηu (hpQ _) (hpQ _) F F1) fun k => ?_
  by_cases hk : k = j u
  · rwa [hk]
  · exact hA.joined_of_ne h hs hφ hδ hp (hall (fun h => hk h.symm) fun h => hk (h.symm.trans hj))

/-- **The strands on one rectangle, with a smoothing that cuts off the piece between them.**  The
piece becomes a component without ends. -/
theorem ArcStrands.not_joinsOpposite_of_eq [T2Space M] {j : Bool → Fin m} {lo hi η : Bool → ℝ}
    (hA : ArcStrands φ a id j lo hi η) {u : Bool} (hj : j (!u) = j u) (hu : hi u < lo (!u))
    (h : IsBandSystem J c a) (hp : MarksEnds Q c a p) {X' : Set M}
    (hs : IsSmoothing φ δ (bandSystemSet c a) X') (hφ : Continuous φ)
    (hinj : InjOn φ standardBall) (hQ : Disjoint (φ '' standardBall) Q)
    (hc : Disjoint (bandSet c) (φ '' standardBall)) (hδ : |δ| = 1) (hη : δ * η u = -η (!u)) :
    ¬JoinsOpposite Q σ X' := by
  have hall : ∀ {P : Bool → Prop}, P u → P (!u) → ∀ i, P i := by
    intro P h1 h2 i
    by_cases hi : i = u
    · rwa [hi]
    · rwa [Bool.eq_not.2 hi]
  obtain ⟨hlt, hηu, himg, hglo, hghi⟩ := hA.isStrand u
  obtain ⟨hltn, -, himgn, hglon, hghin⟩ := hA.isStrand !u
  have hb := hA.bounds u
  have hbn := hA.bounds !u
  obtain ⟨S₁, S₂, hS₁, hS₂, hS, hS₁b, hS₂b, hX', ⟨h1, h1'⟩, h2, h2'⟩ :=
    hs.exists_arcs hδ u (α := -η u) (by rwa [abs_neg])
  rw [mul_neg, hη, neg_neg] at h1' h2'
  rw [neg_neg] at h2
  have hSS : Disjoint (φ '' S₁) (φ '' S₂) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact disjoint_left.1 hS hx (hinj (hS₂b hx') (hS₁b hx) he ▸ hx')
  set k := j u with hk
  -- the two parts of the old system outside the ball
  set A := strip a k (hi u) (lo (!u)) with hAdef
  set B := strip a k 0 (lo u) ∪ strip a k (hi (!u)) 1 ∪
    ⋃ x ∈ {x | x ≠ Sum.inr k}, systemPiece c a x with hBdef
  have hclosed : ∀ {s t : ℝ}, 0 ≤ s → t ≤ 1 → IsClosed (strip a k s t) := fun hs0 ht1 =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((h.2.1 k).continuousOn.mono
      (prod_mono (Icc_subset_Icc hs0 ht1) subset_rfl))).isClosed
  have hAS : A ∩ φ '' standardBall ⊆ φ '' S₁ := by
    rintro _ ⟨⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩, hK⟩
    obtain ⟨i, -, hi'⟩ := hA.exists_mem_Icc h (q := (t, v))
      ⟨⟨hb.1.trans (hlt.le.trans ht.1), ht.2.trans (hltn.le.trans hbn.2)⟩, hv⟩ hK
    revert i
    refine hall (fun hi' => h1 (hghi ⟨(t, v), ⟨le_antisymm hi'.2 ht.1, hv⟩, rfl⟩)) fun hi' => ?_
    refine h1' (hglon ⟨(t, v), ⟨le_antisymm ht.2 hi'.1, hv⟩, ?_⟩)
    rw [hj]
  have hBS : B ∩ φ '' standardBall ⊆ φ '' S₂ := by
    rintro _ ⟨(⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ | ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩) | hx, hK⟩
    · obtain ⟨i, -, hi'⟩ := hA.exists_mem_Icc h (q := (t, v))
        ⟨⟨ht.1, ht.2.trans (hlt.le.trans hb.2)⟩, hv⟩ hK
      revert i
      exact hall (fun hi' => h2 (hglo ⟨(t, v), ⟨le_antisymm ht.2 hi'.1, hv⟩, rfl⟩))
        fun hi' => absurd ((hi'.1.trans ht.2).trans_lt (hlt.trans hu)) (lt_irrefl _)
    · obtain ⟨i, -, hi'⟩ := hA.exists_mem_Icc h (q := (t, v))
        ⟨⟨(hbn.1.trans hltn.le).trans ht.1, ht.2⟩, hv⟩ hK
      revert i
      refine hall (fun hi' => absurd ((ht.1.trans hi'.2).trans_lt (hu.trans hltn)) (lt_irrefl _))
        fun hi' => h2' (hghin ⟨(t, v), ⟨le_antisymm hi'.2 ht.1, hv⟩, ?_⟩)
      rw [hj]
    · obtain ⟨x, hxk, hx⟩ := mem_iUnion₂.1 hx
      cases x with
      | inl i =>
        exact absurd hK (disjoint_left.1 hc (by rw [bandSet_eq_iUnion]; exact mem_iUnion.2 ⟨i, hx⟩))
      | inr k' =>
        obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨i, hi', -⟩ := hA.exists_mem_Icc h hq hK
        exact absurd (congrArg Sum.inr (hi'.symm.trans (hall (P := fun i => j i = k) rfl hj i))) hxk
  have hAk : A ⊆ systemPiece c a (.inr k) :=
    image_mono (prod_mono (Icc_subset_Icc (hb.1.trans hlt.le) (hltn.le.trans hbn.2)) subset_rfl)
  have hAB : Disjoint A B := by
    have hsep : ∀ {s t : ℝ}, 0 ≤ s → t ≤ 1 → (t < hi u ∨ lo (!u) < s) →
        Disjoint A (strip a k s t) := by
      intro s t hs0 ht1 hst
      rw [disjoint_left]
      rintro _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ ⟨⟨x', v'⟩, ⟨hx', hv'⟩, he⟩
      obtain ⟨-, hq⟩ := h.2.2.2.1 k k _ ⟨Icc_subset_Icc hs0 ht1 hx', hv'⟩ (x, v)
        ⟨⟨hb.1.trans (hlt.le.trans hx.1), hx.2.trans (hltn.le.trans hbn.2)⟩, hv⟩ he
      obtain ⟨rfl, -⟩ := Prod.mk.inj hq
      rcases hst with h' | h'
      · exact absurd (hx.1.trans hx'.2) h'.not_ge
      · exact absurd (hx'.1.trans hx.2) h'.not_ge
    refine disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨hsep le_rfl (hlt.le.trans hb.2) (Or.inl hlt),
        hsep (hbn.1.trans hltn.le) le_rfl (Or.inr hltn)⟩, disjoint_iUnion₂_right.2 fun x hx => ?_⟩
    exact (h.pairwise_disjoint_systemPiece (Ne.symm hx)).mono_left hAk
  refine not_joinsOpposite σ (K₁ := A ∪ φ '' S₁) (K₂ := B ∪ φ '' S₂)
    ((hclosed (hb.1.trans hlt.le) (hltn.le.trans hbn.2)).union (hS₁.image hφ).isClosed)
    ((((hclosed le_rfl (hlt.le.trans hb.2)).union (hclosed (hbn.1.trans hltn.le) le_rfl)).union
      (isClosed_biUnion_systemPiece h _)).union (hS₂.image hφ).isClosed) ?_ ?_ ?_ ?_
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hAB, ?_⟩,
      disjoint_union_right.2 ⟨?_, hSS⟩⟩
    · exact disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 hSS (hAS ⟨hz, image_mono hS₂b hz'⟩) hz'
    · exact disjoint_left.2 fun z hz hz' =>
        disjoint_left.1 hSS hz (hBS ⟨hz', image_mono hS₁b hz⟩)
  · intro z hz
    by_cases hK : z ∈ φ '' standardBall
    · exact (hX'.subset ⟨hz, hK⟩).imp Or.inr Or.inr
    · have hzX := (hs.sdiff_eq.symm.subset ⟨hz, hK⟩).1
      rw [← iUnion_systemPiece] at hzX
      obtain ⟨x, hx⟩ := mem_iUnion.1 hzX
      by_cases hxk : x = .inr k
      · subst hxk
        obtain ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ := hx
        have hstrand : ∀ w, crossStrand w '' (Icc (-3) 3 ×ˢ Icc (-1) 1) ⊆ standardBall := by
          rintro (_ | _) _ ⟨q, hq, rfl⟩
          exacts [underStrip_mem_standardBall hq, overStrip_mem_standardBall hq]
        have n1 : ¬(hi u ≥ t ∧ t ≥ lo u) := fun h' => hK (image_mono (hstrand u)
          (himg.symm.subset ⟨(t, v), ⟨⟨h'.2, h'.1⟩, hv⟩, rfl⟩))
        have n2 : ¬(hi (!u) ≥ t ∧ t ≥ lo (!u)) := fun h' => hK (image_mono (hstrand !u)
          (himgn.symm.subset ⟨(t, v), ⟨⟨h'.2, h'.1⟩, hv⟩, by rw [hj]⟩))
        rcases le_or_gt t (lo u) with h3 | h3
        · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨(t, v), ⟨⟨ht.1, h3⟩, hv⟩, rfl⟩)))
        have h4 : hi u < t := by
          by_contra h4
          exact n1 ⟨not_lt.1 h4, h3.le⟩
        rcases le_or_gt t (lo (!u)) with h5 | h5
        · exact Or.inl (Or.inl ⟨(t, v), ⟨⟨h4.le, h5⟩, hv⟩, rfl⟩)
        have h6 : hi (!u) < t := by
          by_contra h6
          exact n2 ⟨not_lt.1 h6, h5.le⟩
        exact Or.inr (Or.inl (Or.inl (Or.inr ⟨(t, v), ⟨⟨h6.le, ht.2⟩, hv⟩, rfl⟩)))
      · exact Or.inr (Or.inl (Or.inr (mem_biUnion (show x ∈ {x | x ≠ Sum.inr k} from hxk) hx)))
  · refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, hQ.mono_left (image_mono hS₁b)⟩
    rintro _ ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩ hzQ
    have hr : (t, v) ∈ bandRect :=
      ⟨⟨hb.1.trans (hlt.le.trans ht.1), ht.2.trans (hltn.le.trans hbn.2)⟩, hv⟩
    obtain ⟨e, he⟩ : a k (t, v) ∈ range p :=
      hp.2 ▸ ⟨Or.inr (mem_iUnion.2 ⟨k, _, hr, rfl⟩), hzQ⟩
    obtain ⟨s, hs', he'⟩ := hp.1 e
    obtain ⟨-, hq⟩ := h.2.2.2.1 e.1 k _ (endParam_mem_bandRect e.2 hs') _ hr (he'.trans he)
    have h3 : endParam e.2 = t := congrArg Prod.fst hq
    have h4 : t = 0 ∨ t = 1 := h3 ▸ endParam_mem e.2
    rcases h4 with rfl | rfl
    · exact absurd (hb.1.trans_lt (hlt.trans_le ht.1)) (lt_irrefl _)
    · exact absurd ((ht.2.trans_lt hltn).trans_le hbn.2) (lt_irrefl _)
  · obtain ⟨y, hy⟩ := gate_nonempty φ u (-η u)
    exact ⟨y, hs.gate_subset hφ hδ (by rwa [abs_neg]) hy, Or.inr (h1 hy)⟩

/-- **One strand on an annulus, the other on a rectangle.**  Each of the two smoothings merges the
annulus into the rectangle. -/
theorem ArcStrands.joinsOpposite_iff_of_band [T2Space M] {u : Bool} {j : Fin m}
    {lo' hi' η' : ℝ} (hA : ArcStrands φ a (fun _ : Unit => !u) (fun _ => j) (fun _ => lo')
      (fun _ => hi') fun _ => η') {i : Fin n} {lo hi η : ℝ} (hstr : IsStrand φ u c i lo hi η)
    (hlen : hi ≤ lo + 1)
    (hcross : band c i ∩ φ '' standardBall ⊆ φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)))
    (h : IsBandSystem J c a) (hp : MarksEnds Q c a p) (h' : IsBandSystem J c' a')
    (hp' : MarksEnds Q c' a' p') (hQ : bandSystemSet c' a' ∩ Q = range p)
    (hs : IsSmoothing φ δ (bandSystemSet c a) (bandSystemSet c' a')) (hφ : Continuous φ)
    (hδ : |δ| = 1) (htouch : ∀ i, ¬Disjoint (band c i) (φ '' standardBall)) :
    JoinsOpposite Q σ (bandSystemSet c' a') ↔ ∀ k, σ (p (k, false)) ≠ σ (p (k, true)) := by
  have hpQ : ∀ e, p e ∈ Q := fun e => (hQ.symm.subset (mem_range_self e)).2
  have hη := (hA.isStrand ()).2.1
  have hδη : |δ * η'| = 1 := by rw [abs_mul, hδ, hη, one_mul]
  have F := hA.joinedGate_false h hs hφ hδ hp () fun _ _ => le_rfl
  have G := hA.joinedGate_true h hs hφ hδ hp () fun _ _ => le_rfl
  have F3 : JoinedGate φ (bandSystemSet c' a') (p (j, false)) (!u) (-η') := by
    have F1 := hs.joinedGate_not hφ hδ hη F
    rw [Bool.not_not] at F1
    have F2 := hs.joinedGate_not hφ hδ (by rwa [abs_neg])
      (hs.joinedGate_neg h hφ hδ hstr hlen hcross hδη F1)
    rwa [mul_neg, ← mul_assoc, ← abs_mul_abs_self, hδ, one_mul, one_mul] at F2
  refine joinsOpposite_iff_of_joined h hp h' hp' hQ
    (hs.forall_exists_joined h h' hp' hφ hδ htouch hη (hpQ _) (hpQ _) F F3) fun k => ?_
  by_cases hk : k = j
  · rw [hk]
    exact hs.joined_of_joinedGate hφ hδ (by rwa [abs_neg]) F3 G
  · exact hA.joined_of_ne h hs hφ hδ hp fun _ h => hk h.symm

end Cases

/-- A strand on an annulus is shorter than a full turn. -/
theorem exists_isStrand_band (h : IsBandFamily J c) (hinj : InjOn φ standardBall) {u : Bool}
    (hstr : IsCrossStrip c φ (crossStrand u)) :
    ∃ i lo hi η, IsStrand φ u c i lo hi η ∧ hi ≤ lo + 1 := by
  obtain ⟨i, t₀, r, e, hr, he, h'⟩ := hstr
  obtain ⟨η, hη⟩ := exists_isStrand hr he h'
  refine ⟨i, _, _, η, hη, ?_⟩
  have hτ : Function.Injective (crossStrand u) := by
    cases u
    exacts [underStrip_injective, overStrip_injective]
  have hτC : ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, crossStrand u q ∈ standardBall := by
    cases u
    exacts [fun _ => underStrip_mem_standardBall, fun _ => overStrip_mem_standardBall]
  have h6 : 6 * |r| < 1 := by
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · rw [abs_of_neg hneg]
      refine h.six_mul_lt_one hinj (τ := fun q => crossStrand u (-q.1, q.2)) (i := i) (t₀ := t₀)
        (e := e) (fun q q' hqq => ?_) (fun q hq => hτC _ ⟨⟨by linarith [hq.1.2],
          by linarith [hq.1.1]⟩, hq.2⟩) (neg_pos.2 hneg) fun t ht s hs => ?_
      · have := hτ hqq
        simp only [Prod.mk.injEq, neg_inj] at this
        exact Prod.ext this.1 this.2
      · rw [← h' (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ s hs]
        congr 2
        ring
    · rw [abs_of_pos hpos]
      exact h.six_mul_lt_one hinj hτ hτC hpos h'
  linarith

/-- The set `X` is swept out by a system of bands each end of which contains exactly one point of
the set `Q`, and contains no other point of `Q`. -/
def IsMarkedSystem (J : ModelWithCorners ℝ E H) (Q X : Set M) : Prop :=
  ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) (p : Fin m × Bool → M),
    IsBandSystem J c a ∧ MarksEnds Q c a p ∧ X = bandSystemSet c a

/-- **Opposite signs at the ends, and smoothing.**  Let a system of bands, whose ends are marked,
run through the ball `φ` in the standard crossing, and let `X₀` and `X₁` be its two smoothings.
Then the system joins opposite signs exactly when one and only one of its smoothings does. -/
theorem joinsOpposite_iff_xor [T2Space M] (h : IsBandSystem J c a) (hp : MarksEnds Q c a p)
    (hφ : Continuous φ) (hinj : InjOn φ standardBall) (hQ : Disjoint (φ '' standardBall) Q)
    (hstr : ∀ u, IsCrossStrip c φ (crossStrand u) ∨ IsArcCrossStrip a φ (crossStrand u))
    (hX : bandSystemSet c a ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {X₀ X₁ : Set M} (h₀ : IsSmoothing φ (-1) (bandSystemSet c a) X₀)
    (h₁ : IsSmoothing φ 1 (bandSystemSet c a) X₁) (hX₀ : IsMarkedSystem J Q X₀)
    (hX₁ : IsMarkedSystem J Q X₁) :
    JoinsOpposite Q σ (bandSystemSet c a) ↔
      Xor (JoinsOpposite Q σ X₀) (JoinsOpposite Q σ X₁) := by
  have d₀ : |(-1 : ℝ)| = 1 := by simp
  have hfalse : ¬JoinsOpposite Q σ (bandSystemSet c a) → ¬JoinsOpposite Q σ X₀ →
      ¬JoinsOpposite Q σ X₁ → (JoinsOpposite Q σ (bandSystemSet c a) ↔
        Xor (JoinsOpposite Q σ X₀) (JoinsOpposite Q σ X₁)) := by
    intro a b c
    simp [Xor, a, b, c]
  by_cases htouch : ∃ i, Disjoint (band c i) (φ '' standardBall)
  · obtain ⟨i, hi⟩ := htouch
    exact hfalse (not_joinsOpposite_of_disjoint h hp hφ rfl hi)
      (not_joinsOpposite_of_disjoint h hp hφ h₀.sdiff_eq hi)
      (not_joinsOpposite_of_disjoint h hp hφ h₁.sdiff_eq hi)
  rw [not_exists] at htouch
  have hcross : bandSystemSet c a ∩ φ '' standardBall =
      ⋃ u, φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) := by
    rw [hX, crossingTangle_inter_standardBall, image_union, union_eq_iUnion]
    exact iUnion_congr (by rintro (_ | _) <;> rfl)
  have hmark : ∀ {δ : ℝ} {X' : Set M}, IsSmoothing φ δ (bandSystemSet c a) X' →
      X' ∩ Q = range p := by
    intro δ X' hs
    have key : ∀ Y : Set M, Y ∩ Q = (Y \ φ '' standardBall) ∩ Q := fun Y => Subset.antisymm
      (fun z hz => ⟨⟨hz.1, fun hK => disjoint_left.1 hQ hK hz.2⟩, hz.2⟩) fun z hz => ⟨hz.1.1, hz.2⟩
    rw [key, ← hs.sdiff_eq, ← key, hp.2]
  have hband : ∀ u, IsCrossStrip c φ (crossStrand u) →
      φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) ⊆ bandSet c := by
    intro u hu
    obtain ⟨i, lo, hi, η, hs, -⟩ := exists_isStrand_band h.1 hinj hu
    rw [hs.2.2.1, bandSet_eq_iUnion]
    exact (strip_subset_band c i lo hi).trans (subset_iUnion _ i)
  have harc : ∀ u, IsArcCrossStrip a φ (crossStrand u) → ∃ j lo hi η,
      IsStrand φ u a j lo hi η ∧ 0 ≤ lo ∧ hi ≤ 1 := by
    rintro u ⟨j, t₀, r, e, hr, he, h'⟩
    obtain ⟨η, hη⟩ := exists_isStrand hr he fun t ht s hs => (h' t ht s hs).2.2
    refine ⟨j, _, _, η, hη, ?_, ?_⟩
    all_goals
      have h1 := h' 3 ⟨by norm_num, le_rfl⟩ 0 ⟨by norm_num, zero_le_one⟩
      have h2 := h' (-3) ⟨le_rfl, by norm_num⟩ 0 ⟨by norm_num, zero_le_one⟩
      rcases abs_cases r with h3 | h3 <;> rw [h3.1] <;> linarith [h1.1, h1.2.1, h2.1, h2.2.1]
  have harcset : ∀ u, IsArcCrossStrip a φ (crossStrand u) →
      φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) ⊆ arcBandSet a := by
    intro u hu
    obtain ⟨j, lo, hi, η, hs, h0, h1⟩ := harc u hu
    rw [hs.2.2.1]
    exact (image_mono (prod_mono (Icc_subset_Icc h0 h1) subset_rfl)).trans
      (subset_iUnion (fun j => a j '' bandRect) j)
  have hdis := disjoint_left.1 h.2.2.2.2.2
  obtain ⟨n₀, m₀, c₀, a₀, p₀, g₀, q₀, rfl⟩ := hX₀
  obtain ⟨n₁, m₁, c₁, a₁, p₁, g₁, q₁, rfl⟩ := hX₁
  -- one strand on an annulus, the other on a rectangle
  have hmixed : ∀ u, IsCrossStrip c φ (crossStrand u) → IsArcCrossStrip a φ (crossStrand !u) →
      (JoinsOpposite Q σ (bandSystemSet c a) ↔ Xor (JoinsOpposite Q σ (bandSystemSet c₀ a₀))
        (JoinsOpposite Q σ (bandSystemSet c₁ a₁))) := by
    intro u hu hn
    obtain ⟨i, lo, hi, η, hs, hlen⟩ := exists_isStrand_band h.1 hinj hu
    obtain ⟨j, lo', hi', η', hs', h0, h1⟩ := harc (!u) hn
    have hA : ArcStrands φ a (fun _ : Unit => !u) (fun _ => j) (fun _ => lo') (fun _ => hi')
        fun _ => η' := by
      refine ⟨fun _ => hs', fun _ => ⟨h0, h1⟩, fun z hz => ?_⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 (hcross.subset ⟨Or.inr hz.1, hz.2⟩)
      by_cases hwu : w = u
      · exact absurd hz.1 (hdis (hband u hu (hwu ▸ hw)))
      · exact mem_iUnion.2 ⟨(), Bool.eq_not.2 hwu ▸ hw⟩
    have hc : band c i ∩ φ '' standardBall ⊆
        φ '' (crossStrand u '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) := by
      intro z hz
      have hzc : z ∈ bandSet c := by
        rw [bandSet_eq_iUnion]
        exact mem_iUnion.2 ⟨i, hz.1⟩
      obtain ⟨w, hw⟩ := mem_iUnion.1 (hcross.subset ⟨Or.inl hzc, hz.2⟩)
      by_cases hwu : w = u
      · exact hwu ▸ hw
      · exact absurd (harcset _ hn (Bool.eq_not.2 hwu ▸ hw)) (hdis hzc)
    have hn0 : n ≠ 0 := i.pos.ne'
    rw [hp.joinsOpposite_iff h,
      hA.joinsOpposite_iff_of_band hs hlen hc h hp g₀ q₀ (hmark h₀) h₀ hφ d₀ htouch,
      hA.joinsOpposite_iff_of_band hs hlen hc h hp g₁ q₁ (hmark h₁) h₁ hφ abs_one htouch]
    simp [hn0]
  have hclosed : (∀ u, IsCrossStrip c φ (crossStrand u)) →
      (JoinsOpposite Q σ (bandSystemSet c a) ↔ Xor (JoinsOpposite Q σ (bandSystemSet c₀ a₀))
        (JoinsOpposite Q σ (bandSystemSet c₁ a₁))) := by
    intro hu
    have ha : Disjoint (arcBandSet a) (φ '' standardBall) := disjoint_left.2 fun z hz hK => by
      obtain ⟨w, hw⟩ := mem_iUnion.1 (hcross.subset ⟨Or.inr hz, hK⟩)
      exact hdis (hband w (hu w) hw) hz
    obtain ⟨y, hy⟩ := gate_nonempty φ true 1
    have hyS : y ∈ φ '' (crossStrand true '' (Icc (-3) 3 ×ˢ Icc (-1) 1)) :=
      image_mono (image_mono (prod_mono (by simp) subset_rfl)) hy
    have hyX := hcross.symm.subset (mem_iUnion.2 ⟨true, hyS⟩)
    exact hfalse (not_joinsOpposite_of_disjoint_arcBandSet h hp hφ rfl hQ ha ⟨y, hyX⟩)
      (not_joinsOpposite_of_disjoint_arcBandSet h hp hφ h₀.sdiff_eq hQ ha
        ⟨y, h₀.gate_subset hφ d₀ abs_one hy, hyX.2⟩)
      (not_joinsOpposite_of_disjoint_arcBandSet h hp hφ h₁.sdiff_eq hQ ha
        ⟨y, h₁.gate_subset hφ abs_one abs_one hy, hyX.2⟩)
  have harcs : (∀ u, IsArcCrossStrip a φ (crossStrand u)) →
      (JoinsOpposite Q σ (bandSystemSet c a) ↔ Xor (JoinsOpposite Q σ (bandSystemSet c₀ a₀))
        (JoinsOpposite Q σ (bandSystemSet c₁ a₁))) := by
    intro hu
    choose j lo hi η hs h0 h1 using fun u => harc u (hu u)
    have hA : ArcStrands φ a id j lo hi η :=
      ⟨hs, fun u => ⟨h0 u, h1 u⟩, fun z hz => hcross.subset ⟨Or.inr hz.1, hz.2⟩⟩
    have hc : Disjoint (bandSet c) (φ '' standardBall) := disjoint_left.2 fun z hz hK => by
      obtain ⟨w, hw⟩ := mem_iUnion.1 (hcross.subset ⟨Or.inl hz, hK⟩)
      exact hdis hz (harcset w (hu w) hw)
    have hn0 : n = 0 := by
      by_contra hn
      refine htouch ⟨0, Nat.pos_of_ne_zero hn⟩ (hc.mono_left ?_)
      rw [bandSet_eq_iUnion]
      exact subset_iUnion (band c) _
    have hP : JoinsOpposite Q σ (bandSystemSet c a) ↔
        ∀ k, σ (p (k, false)) ≠ σ (p (k, true)) := by
      rw [hp.joinsOpposite_iff h]
      simp [hn0]
    have hsign : η true = η false ∨ η true = -η false :=
      abs_eq_abs.1 ((hs true).2.1.trans (hs false).2.1.symm)
    by_cases hj : j true = j false
    · obtain ⟨u, hju, hlt⟩ : ∃ u, j (!u) = j u ∧ hi u < lo (!u) := by
        by_contra hcon
        simp only [not_exists, not_and, not_lt] at hcon
        have g1 : a (j true) (max (lo true) (lo false), 0) ∈ strip a (j true) (lo true) (hi true) :=
          ⟨(_, 0), ⟨⟨le_max_left _ _, max_le (hs true).1.le (hcon true hj.symm)⟩, by norm_num⟩, rfl⟩
        have g2 : a (j true) (max (lo true) (lo false), 0) ∈
            strip a (j false) (lo false) (hi false) :=
          ⟨(max (lo true) (lo false), 0), ⟨⟨le_max_right _ _,
            max_le (hcon false hj) (hs false).1.le⟩, by norm_num⟩, by rw [hj]⟩
        rw [← (hs true).2.2.1] at g1
        rw [← (hs false).2.2.1] at g2
        obtain ⟨_, ⟨q, hq, rfl⟩, e1⟩ := g1
        obtain ⟨_, ⟨q', hq', rfl⟩, e2⟩ := g2
        exact overStrip_ne_underStrip hq.2 (hinj (overStrip_mem_standardBall hq)
          (underStrip_mem_standardBall hq') (e1.trans e2.symm))
      have hsign' : η (!u) = η u ∨ η (!u) = -η u :=
        abs_eq_abs.1 ((hs (!u)).2.1.trans (hs u).2.1.symm)
      rcases hsign' with h2 | h2
      · have n₀ := hA.not_joinsOpposite_of_eq (σ := σ) hju hlt h hp h₀ hφ hinj hQ hc d₀
          (by rw [h2]; ring)
        rw [hP, hA.joinsOpposite_iff_of_eq hju hlt h hp g₁ q₁ (hmark h₁) h₁ hφ abs_one htouch
          (by rw [h2]; ring)]
        simp [Xor, n₀]
      · have n₁ := hA.not_joinsOpposite_of_eq (σ := σ) hju hlt h hp h₁ hφ hinj hQ hc abs_one
          (by rw [h2]; ring)
        rw [hP, hA.joinsOpposite_iff_of_eq hju hlt h hp g₀ q₀ (hmark h₀) h₀ hφ d₀ htouch
          (by rw [h2]; ring)]
        simp [Xor, n₁]
    · -- the three ways of joining four ends in pairs
      have key : ∀ a b c d : ZMod 2, ((a ≠ b ∧ c ≠ d) ↔ Xor (a ≠ c ∧ b ≠ d) (a ≠ d ∧ b ≠ c)) := by
        decide
      have hR : (∀ k, σ (p (k, false)) ≠ σ (p (k, true))) ↔
          (∀ k, k ≠ j true → k ≠ j false → σ (p (k, false)) ≠ σ (p (k, true))) ∧
            σ (p (j true, false)) ≠ σ (p (j true, true)) ∧
              σ (p (j false, false)) ≠ σ (p (j false, true)) := by
        refine ⟨fun h => ⟨fun k _ _ => h k, h _, h _⟩, fun h k => ?_⟩
        by_cases hk : k = j true
        · exact hk ▸ h.2.1
        by_cases hk' : k = j false
        · exact hk' ▸ h.2.2
        exact h.1 k hk hk'
      have hF := fun β hβ => hA.joinsOpposite_iff_of_ne (σ := σ) hj h hp g₀ q₀ (hmark h₀) h₀ hφ d₀
        htouch (β := β) hβ
      have hT := fun β hβ => hA.joinsOpposite_iff_of_ne (σ := σ) hj h hp g₁ q₁ (hmark h₁) h₁ hφ
        abs_one htouch (β := β) hβ
      have hand : ∀ R A B : Prop, (R ∧ Xor A B) ↔ Xor (R ∧ A) (R ∧ B) := by
        intro R A B
        by_cases h : R <;> simp [h, Xor]
      rw [hP, hR, key, hand]
      rcases hsign with h2 | h2
      · rw [hF true (by rw [h2]; simp), hT false (by rw [h2]; simp)]
        exact Iff.of_eq (xor_comm _ _)
      · rw [hF false (by rw [h2]; simp), hT true (by rw [h2]; simp)]
        exact Iff.rfl
  rcases hstr true with ht | ht <;> rcases hstr false with hf | hf
  · exact hclosed (by rintro (_ | _) <;> assumption)
  · exact hmixed true ht hf
  · exact hmixed false hf ht
  · exact harcs (by rintro (_ | _) <;> assumption)

end Crossing

end Supplements.SkeinClasses
