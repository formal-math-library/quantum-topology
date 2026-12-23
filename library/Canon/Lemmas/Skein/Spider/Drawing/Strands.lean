/-
The strands of a diagram drawn in the lower half plane.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Rows

/-!
# The strands and edges of a diagram

Some pieces of a diagram in the lower half plane are vertices with any number of upper ends, and the
others are cups and caps. The strands at the levels between the pieces are joined beside the pieces,
at the cups and at the caps. The edges, which are the components of the drawing without the
vertices, are thus given by colours of the strands that go on.

## Main definitions

* `Skein.WebDrawing.Numbers.IsGraph`: the pieces of a set are vertices, the others cups and caps.
* `Skein.WebDrawing.Numbers.strandSet`: the points of a strand.
* `Skein.WebDrawing.Numbers.GoesOn`: colours of the strands which go on.
* `Skein.WebDrawing.Numbers.component`: the edge of a strand.

## Main results

* `Skein.WebDrawing.Numbers.GoesOn.eq_of_component_eq`,
  `Skein.WebDrawing.Numbers.goesOn_component`: colours and edges.
-/

open Set Topology

namespace Skein.WebDrawing.Numbers

variable {C : Type*} {W : Numbers} {V : Set ℕ}

/-! ### Strands -/

variable (W) in
/-- The strand number `i` at the level number `L`. -/
def strandSet (L i : ℕ) : Set ℂ :=
  {z | z.im ≤ 0} ∩ (W.region L i ∩ W.region L (i + 1))

/-- The points of a strand. -/
theorem re_eq_of_mem_strandSet {L i : ℕ} {z : ℂ} (hi : i < W.width L) (h : z ∈ W.strandSet L i) :
    -1 ≤ z.im - W.height L ∧ z.im - W.height L ≤ 1 ∧ z.re = W.strand L i (z.im - W.height L) := by
  obtain ⟨-, h₁, h₂⟩ := h
  refine ⟨h₁.1.resolve_left ?_, h₁.2.1, (h₁.2.2.2 i hi le_rfl).antisymm (h₂.2.2.1 i i.lt_succ_self)⟩
  rintro rfl
  simp [W.width_zero] at hi

/-- A point in terms of its height above a level. -/
theorem mem_strandSet_iff {L i : ℕ} (hi : i < W.width L) {z : ℂ} : z ∈ W.strandSet L i ↔
    z.im ≤ 0 ∧ -1 ≤ z.im - W.height L ∧ z.im - W.height L ≤ 1 ∧
      z.re = W.strand L i (z.im - W.height L) :=
  ⟨fun h => ⟨h.1, re_eq_of_mem_strandSet hi h⟩,
    fun h => ⟨h.1, mem_region_of_strand h.2.1 h.2.2.1 h.2.2.2⟩⟩

/-- Strands at one level meet only at the pieces. -/
theorem strand_eq_strand {L i i' : ℕ} {y : ℝ} (hii : i < i') (h₀ : -1 ≤ y) (h₁ : y ≤ 1)
    (h : W.strand L i y = W.strand L i' y) :
    y = 1 ∧ W.low L i = W.low L i' ∨ y = -1 ∧ W.up (L - 1) i = W.up (L - 1) i' := by
  have hp : (i : ℝ) < i' := by exact_mod_cast hii
  rcases le_total 0 y with h0 | h0
  · rw [strand, strand_of_nonneg h0, strand_of_nonneg h0] at h
    have hu := mul_le_mul_of_nonneg_left (W.low_mono L hii.le) h0
    obtain rfl : y = 1 := h₁.antisymm (by by_contra! hlt; nlinarith)
    exact .inl ⟨rfl, by linarith⟩
  · rw [strand, strand_of_nonpos h0, strand_of_nonpos h0] at h
    have hu := mul_le_mul_of_nonneg_left (W.up_mono (L - 1) hii.le) (neg_nonneg.2 h0)
    obtain rfl : y = -1 := le_antisymm (by by_contra! hlt; nlinarith) h₀
    exact .inr ⟨rfl, by linarith⟩

/-- Ends that come together. -/
theorem merge_eq_merge {a m i i' : ℕ} (h : i < i') (e : merge a m i = merge a m i') :
    a ≤ i ∧ i' < a + m := by
  unfold merge at e
  omega

variable (W) in
/-- The points of the strands with a property. -/
def strands (P : ℕ → ℕ → Prop) : Set ℂ :=
  ⋃ L ∈ Iic W.length, ⋃ i ∈ {i | i < W.width L ∧ P L i}, W.strandSet L i

/-- The strands are closed. -/
theorem isClosed_strandSet (L i : ℕ) : IsClosed (W.strandSet L i) :=
  (isClosed_le Complex.continuous_im continuous_const).inter
    ((isClosed_region L i).inter (isClosed_region L (i + 1)))

/-- Unions of strands are closed. -/
theorem isClosed_strands (P : ℕ → ℕ → Prop) : IsClosed (W.strands P) :=
  (finite_Iic _).isClosed_biUnion fun L _ =>
    ((finite_Iio (W.width L)).subset fun _ h => h.1).isClosed_biUnion fun i _ =>
      isClosed_strandSet L i

/-- The points of a union of strands. -/
theorem mem_strands_iff {P : ℕ → ℕ → Prop} {z : ℂ} : z ∈ W.strands P ↔
    ∃ L ≤ W.length, ∃ i < W.width L, P L i ∧ z ∈ W.strandSet L i := by
  simp only [strands, mem_iUnion, mem_Iic, mem_ofPred_eq, exists_prop, and_assoc]

variable (W) in
/-- The point of a strand at the height of its level. -/
noncomputable def mid (x : ℕ × ℕ) : ℂ := ⟨x.2, W.height x.1⟩

variable (W) in
/-- The strands. -/
def strandIndex : Set (ℕ × ℕ) := {x | x.1 ≤ W.length ∧ x.2 < W.width x.1}

/-- There are finitely many strands. -/
theorem finite_strandIndex : W.strandIndex.Finite :=
  ((finite_Iic W.length).biUnion fun L _ => (finite_Iio (W.width L)).image fun i => (L, i)).subset
    fun x hx => mem_biUnion (mem_Iic.2 hx.1) ⟨x.2, hx.2, rfl⟩

/-- The middle of a strand lies on it. -/
theorem mid_mem_strandSet {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) : W.mid x ∈ W.strandSet x.1 x.2 := by
  rw [mem_strandSet_iff hx.2]
  simp only [mid, sub_self, neg_nonpos, zero_le_one, strand, strand_of_nonneg le_rfl, sub_zero,
    one_mul, zero_mul, add_zero, and_true]
  rw [← height_length (W := W)]
  exact height_le_height.2 hx.1

/-- Strands are part of the drawing. -/
theorem strandSet_subset_drawing {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) :
    W.strandSet x.1 x.2 ⊆ W.drawing := fun z hz => by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := (mem_strandSet_iff hx.2).1 hz
  exact mem_drawing_of_strand hx.1 hx.2 (.inr h₁) h₂ h₀ h₃

/-- The pieces lie in the half plane. -/
theorem height_add_one_nonpos {j : ℕ} (hj : j < W.length) : W.height j + 1 ≤ 0 := by
  have h : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
  rw [height_succ, height_length] at h
  linarith

/-- Where the strands below a piece arrive. -/
theorem mem_strandSet_of_low {j i : ℕ} (hj : j < W.length) (hi : i < W.width j) :
    (⟨W.low j i, W.height j + 1⟩ : ℂ) ∈ W.strandSet j i := by
  have h := height_add_one_nonpos hj
  rw [mem_strandSet_iff hi]
  simp [h, strand, strand_of_nonneg]

/-- Where the strands above a piece arrive. -/
theorem mem_strandSet_of_up {j i : ℕ} (hj : j < W.length) (hi : i < W.width (j + 1)) :
    (⟨W.up j i, W.height j + 1⟩ : ℂ) ∈ W.strandSet (j + 1) i := by
  have h := height_add_one_nonpos hj
  have h' : W.height j + 1 - W.height (j + 1) = -1 := by rw [height_succ]; ring
  rw [mem_strandSet_iff hi]
  simp [h, h', strand, strand_of_nonpos]

/-! ### Vertices -/

variable (W) in
/-- The pieces with the numbers in `V` are vertices without lower ends, and the other pieces are
cups and caps. -/
def IsGraph (V : Set ℕ) : Prop :=
  ∀ j < W.length, j ∈ V ∧ W.lower j = 0 ∨
    j ∉ V ∧ (W.lower j = 0 ∧ W.upper j = 2 ∨ W.lower j = 2 ∧ W.upper j = 0)

variable (W) in
/-- The points of the vertices. -/
def nodes (V : Set ℕ) : Set ℂ := {z | ∃ j < W.length, j ∈ V ∧ z = W.point j}

variable (W) in
/-- Colours of the strands at all levels which go on beside the pieces, at the cups and at the
caps. -/
def GoesOn (V : Set ℕ) (g : ℕ → ℕ → C) : Prop :=
  ∀ j < W.length, (∀ i < W.left j, g (j + 1) i = g j i) ∧
    (∀ i, W.left j ≤ i → g (j + 1) (i + W.upper j) = g j (i + W.lower j)) ∧
    (j ∉ V → (W.upper j = 2 → g (j + 1) (W.left j + 1) = g (j + 1) (W.left j)) ∧
      (W.lower j = 2 → g j (W.left j + 1) = g j (W.left j)))

/-- A function of the colours. -/
theorem GoesOn.comp {C' : Type*} {g : ℕ → ℕ → C} (hg : W.GoesOn V g) (f : C → C') :
    W.GoesOn V fun L i => f (g L i) := fun j hj => by
  obtain ⟨h₁, h₂, h₃⟩ := hg j hj
  exact ⟨fun i hi => congrArg f (h₁ i hi), fun i hi => congrArg f (h₂ i hi),
    fun hV => ⟨fun hu => congrArg f ((h₃ hV).1 hu), fun hl => congrArg f ((h₃ hV).2 hl)⟩⟩

/-- At the height of a piece the only vertex is the point of the piece. -/
theorem eq_of_mem_nodes {j : ℕ} {z : ℂ} (hz : z ∈ W.nodes V) (h : z.im = W.height j + 1) :
    j ∈ V ∧ z = W.point j := by
  obtain ⟨j', hj', hu, rfl⟩ := hz
  obtain rfl : j' = j := by
    have := add_right_cancel (show W.height j' + 1 = W.height j + 1 from h)
    exact le_antisymm (height_le_height.1 this.le) (height_le_height.1 this.ge)
  exact ⟨hu, rfl⟩

/-- A point of the drawing which is no vertex has one colour. -/
theorem GoesOn.eq_of_mem {g : ℕ → ℕ → C} (hW : W.IsGraph V) (hg : W.GoesOn V g) {L L' i i' : ℕ}
    {z : ℂ} (hL : L ≤ W.length) (hL' : L' ≤ W.length) (hi : i < W.width L) (hi' : i' < W.width L')
    (hz : z ∉ W.nodes V) (h : z ∈ W.strandSet L i) (h' : z ∈ W.strandSet L' i') :
    g L i = g L' i' := by
  wlog hLL : L ≤ L' generalizing L L' i i'
  · exact (this hL' hL hi' hi h' h (le_of_not_ge hLL)).symm
  obtain ⟨h₀, h₁, h₂⟩ := re_eq_of_mem_strandSet hi h
  obtain ⟨h₀', h₁', h₂'⟩ := re_eq_of_mem_strandSet hi' h'
  rcases hLL.eq_or_lt with rfl | hlt
  · wlog hii : i ≤ i' generalizing i i'
    · exact (this hi' h' h₂' hi h h₂ (le_of_not_ge hii)).symm
    rcases hii.eq_or_lt with rfl | hii
    · rfl
    obtain ⟨e, e'⟩ | ⟨e, e'⟩ := strand_eq_strand hii h₀ h₁ (h₂.symm.trans h₂')
    · have hL : L < W.length := by
        rw [← height_lt_height (W := W), height_length]
        have := h.1
        rw [mem_ofPred_eq] at this
        linarith
      obtain ⟨h₃, h₄⟩ := merge_eq_merge hii ((place_strictMono L).injective e')
      obtain h | ⟨hV, h⟩ := hW L hL
      · omega
      obtain ⟨rfl, rfl⟩ : i = W.left L ∧ i' = W.left L + 1 := by omega
      exact (((hg L hL).2.2 hV).2 (by omega)).symm
    · obtain - | L := L
      · simp [W.width_zero] at hi
      rw [Nat.add_sub_cancel] at e'
      obtain ⟨h₃, h₄⟩ := merge_eq_merge hii ((place_strictMono L).injective e')
      obtain ⟨hV, -⟩ | ⟨hV, h⟩ := hW L hL
      · refine absurd ⟨L, hL, hV, Complex.ext ?_ ?_⟩ hz
        · rw [h₂, strand, e, strand_of_nonpos (by norm_num), Nat.add_sub_cancel, up,
            merge_of_le h₃ (by omega)]
          simp [point]
        · simp only [point]
          rw [height_succ] at e
          linarith
      obtain ⟨rfl, rfl⟩ : i = W.left L ∧ i' = W.left L + 1 := by omega
      exact (((hg L hL).2.2 hV).1 (by omega)).symm
  · obtain rfl : L' = L + 1 := by
      have : W.height L' ≤ W.height (L + 1) := by rw [height_succ]; linarith
      rw [height_le_height] at this
      omega
    have e : z.im - W.height L = 1 := by rw [height_succ] at h₀'; linarith
    have e' : z.im - W.height (L + 1) = -1 := by rw [height_succ]; linarith
    rw [e, strand, strand_of_nonneg zero_le_one, sub_self, zero_mul, zero_add, one_mul] at h₂
    rw [e', strand, strand_of_nonpos (by norm_num), add_neg_cancel, zero_mul, zero_sub,
      neg_one_mul, neg_neg, Nat.add_sub_cancel] at h₂'
    have hm := (place_strictMono L).injective (h₂.symm.trans h₂')
    have hw := W.width_eq L hL'
    have hw' := W.width_succ L hL'
    obtain ⟨h₃, h₄, -⟩ := hg L hL'
    rcases lt_or_ge i (W.left L) with hlt | hge
    · obtain rfl : i = i' := by unfold merge at hm; rcases hW L hL' with h | h <;> omega
      exact (h₃ i hlt).symm
    · obtain ⟨r, hr, rfl, rfl⟩ : ∃ r, W.left L ≤ r ∧ i = r + W.lower L ∧ i' = r + W.upper L :=
        ⟨i - W.lower L, by unfold merge at hm; rcases hW L hL' with h | h <;> omega⟩
      exact (h₄ r hr).symm

/-- Apart from the vertices the drawing consists of the strands. -/
theorem IsGraph.exists_strandSet (hW : W.IsGraph V) {z : ℂ} (hz : z ∈ W.drawing \ W.nodes V) :
    ∃ x ∈ W.strandIndex, z ∈ W.strandSet x.1 x.2 := by
  obtain ⟨⟨j, hj, h⟩, hV⟩ := hz
  have h₀ : W.height (j + 1) ≤ 0 := height_length (W := W) ▸ height_le_height.2 hj
  have e := W.height_succ j
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  obtain rfl | ⟨h₁, h₂, i, hi, h⟩ | ⟨h₁, h₂, i, hi, h⟩ := h
  · obtain ⟨hV', -⟩ | ⟨-, ⟨hl, hu⟩ | ⟨hl, hu⟩⟩ := hW j hj
    · exact absurd ⟨j, hj, hV', rfl⟩ hV
    · refine ⟨(j + 1, W.left j), ⟨hj, by simp only [hw']; omega⟩, ?_⟩
      have := mem_strandSet_of_up hj (i := W.left j) (by omega)
      rwa [up, merge_of_le le_rfl (by omega)] at this
    · refine ⟨(j, W.left j), ⟨hj.le, by simp only [hw]; omega⟩, ?_⟩
      have := mem_strandSet_of_low hj (i := W.left j) (by omega)
      rwa [low, merge_of_le le_rfl (by omega)] at this
  · exact ⟨(j, i), ⟨hj.le, hi⟩, (mem_strandSet_iff hi).2 ⟨by linarith, by linarith, by linarith,
      by rw [strand, strand_of_nonneg (by linarith), h]⟩⟩
  · exact ⟨(j + 1, i), ⟨hj, hi⟩, (mem_strandSet_iff hi).2 ⟨by linarith, by linarith, by linarith,
      by rw [strand, strand_of_nonpos (by linarith), h, Nat.add_sub_cancel]⟩⟩

/-- A connected set of points of the drawing without vertices has one colour. -/
theorem GoesOn.eq_of_isPreconnected {g : ℕ → ℕ → C} (hW : W.IsGraph V) (hg : W.GoesOn V g)
    {F : Set ℂ} (hF : IsPreconnected F) (hsub : F ⊆ W.drawing \ W.nodes V) {x y : ℕ × ℕ} {z z' : ℂ}
    (hx : x ∈ W.strandIndex) (hy : y ∈ W.strandIndex) (hz : z ∈ F) (hz' : z' ∈ F)
    (h : z ∈ W.strandSet x.1 x.2) (h' : z' ∈ W.strandSet y.1 y.2) : g x.1 x.2 = g y.1 y.2 := by
  by_contra hne
  obtain ⟨w, hw, h₁, h₂⟩ := isPreconnected_closed_iff.1 hF (W.strands fun l r => g l r = g x.1 x.2)
    (W.strands fun l r => g l r ≠ g x.1 x.2) (isClosed_strands _) (isClosed_strands _)
    (fun w hw => by
      obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, hw⟩ := hW.exists_strandSet (hsub hw)
      by_cases e : g l r = g x.1 x.2
      exacts [.inl (mem_strands_iff.2 ⟨l, hl, r, hr, e, hw⟩),
        .inr (mem_strands_iff.2 ⟨l, hl, r, hr, e, hw⟩)])
    ⟨z, hz, mem_strands_iff.2 ⟨_, hx.1, _, hx.2, rfl, h⟩⟩
    ⟨z', hz', mem_strands_iff.2 ⟨_, hy.1, _, hy.2, Ne.symm hne, h'⟩⟩
  obtain ⟨l, hl, r, hr, e, h₁⟩ := mem_strands_iff.1 h₁
  obtain ⟨l', hl', r', hr', e', h₂⟩ := mem_strands_iff.1 h₂
  exact e' ((hg.eq_of_mem hW hl hl' hr hr' (hsub hw).2 h₁ h₂).symm.trans e)

/-- Without the vertices, a strand is connected. -/
theorem IsGraph.isPreconnected_strandSet_diff (hW : W.IsGraph V) {L i : ℕ} (hi : i < W.width L) :
    IsPreconnected (W.strandSet L i \ W.nodes V) := by
  let γ (y : ℝ) : ℂ := ⟨W.strand L i y, W.height L + y⟩
  have hγ : Continuous γ := by
    have : γ = fun y => (W.strand L i y : ℂ) + (W.height L + y : ℝ) * Complex.I :=
      funext fun y => Complex.ext (by simp [γ]) (by simp [γ])
    rw [this]
    have := continuous_strand (u := W.low L) (v := W.up (L - 1)) (i := i)
    unfold strand
    fun_prop
  have e : W.strandSet L i \ W.nodes V =
      γ '' {y | W.height L + y ≤ 0 ∧ -1 ≤ y ∧ y ≤ 1 ∧ γ y ∉ W.nodes V} := by
    ext z
    constructor
    · rintro ⟨hz, hv⟩
      obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_strandSet_iff hi).1 hz
      have hz : γ (z.im - W.height L) = z := Complex.ext h₄.symm (by simp [γ])
      exact ⟨_, ⟨by linarith, h₂, h₃, by rwa [hz]⟩, hz⟩
    · rintro ⟨y, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
      exact ⟨(mem_strandSet_iff hi).2 (by simpa [γ] using ⟨h₁, h₂, h₃⟩), h₄⟩
  rw [e]
  refine (isPreconnected_iff_ordConnected.2 ⟨?_⟩).image _ hγ.continuousOn
  rintro y ⟨h₁, h₂, h₃, h₄⟩ y' ⟨h₁', h₂', h₃', h₄'⟩ x ⟨hx, hx'⟩
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rintro ⟨j, hj, hV, h⟩
  obtain rfl | hlt : x = -1 ∨ -1 < x := (h₂.trans hx).eq_or_lt.imp_left Eq.symm
  · obtain rfl : y = -1 := hx.antisymm h₂
    exact h₄ ⟨j, hj, hV, h⟩
  have him : W.height L + x = W.height j + 1 := congrArg Complex.im h
  have hre : W.strand L i x = W.place j (W.left j) := congrArg Complex.re h
  have e₁ : W.height L < W.height (j + 1) := by rw [height_succ]; linarith
  have e₂ : W.height j ≤ W.height L := by linarith
  rw [height_lt_height] at e₁
  rw [height_le_height] at e₂
  obtain rfl : j = L := by omega
  obtain rfl : x = 1 := by linarith
  rw [strand, strand_of_nonneg zero_le_one, sub_self, zero_mul, zero_add, one_mul] at hre
  have hm := (place_strictMono j).injective hre
  unfold merge at hm
  obtain h | h := hW j hj
  · omega
  · exact h.1 hV

/-! ### Edges -/

variable (W) in
/-- The edge of a strand: its component in the drawing without the vertices. -/
def component (V : Set ℕ) (x : ℕ × ℕ) : Set ℂ :=
  connectedComponentIn (W.drawing \ W.nodes V) (W.mid x)

/-- The middle of a strand is no vertex. -/
theorem mid_mem_diff {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) : W.mid x ∈ W.drawing \ W.nodes V := by
  refine ⟨strandSet_subset_drawing hx (mid_mem_strandSet hx), ?_⟩
  rintro ⟨j, -, -, h⟩
  have him : W.height x.1 = W.height j + 1 := congrArg Complex.im h
  have h₁ : W.height j < W.height x.1 := by linarith
  have h₂ : W.height x.1 < W.height (j + 1) := by rw [height_succ]; linarith
  rw [height_lt_height] at h₁ h₂
  omega

/-- The points of a strand which are no vertices lie on its edge. -/
theorem IsGraph.mem_component (hW : W.IsGraph V) {x : ℕ × ℕ} (hx : x ∈ W.strandIndex) {z : ℂ}
    (hz : z ∈ W.strandSet x.1 x.2) (hv : z ∉ W.nodes V) : z ∈ W.component V x :=
  (hW.isPreconnected_strandSet_diff hx.2).subset_connectedComponentIn
    ⟨mid_mem_strandSet hx, (mid_mem_diff hx).2⟩
    (sdiff_subset_sdiff_left (strandSet_subset_drawing hx)) ⟨hz, hv⟩

/-- Strands that meet in a point which is no vertex are on one edge. -/
theorem IsGraph.component_eq (hW : W.IsGraph V) {x y : ℕ × ℕ} (hx : x ∈ W.strandIndex)
    (hy : y ∈ W.strandIndex) {z : ℂ} (hz : z ∈ W.strandSet x.1 x.2) (hz' : z ∈ W.strandSet y.1 y.2)
    (hv : z ∉ W.nodes V) : W.component V x = W.component V y :=
  (connectedComponentIn_eq (hW.mem_component hx hz hv)).trans
    (connectedComponentIn_eq (hW.mem_component hy hz' hv)).symm

/-- Strands of one edge have one colour. -/
theorem GoesOn.eq_of_component_eq (hW : W.IsGraph V) {g : ℕ → ℕ → C} (hg : W.GoesOn V g)
    {x y : ℕ × ℕ} (hx : x ∈ W.strandIndex) (hy : y ∈ W.strandIndex)
    (h : W.component V x = W.component V y) : g x.1 x.2 = g y.1 y.2 :=
  hg.eq_of_isPreconnected hW isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    hx hy (mem_connectedComponentIn (mid_mem_diff hx))
    (h.symm.subset (mem_connectedComponentIn (mid_mem_diff hy))) (mid_mem_strandSet hx)
    (mid_mem_strandSet hy)

/-- There is no edge on the right of all strands. -/
theorem component_eq_empty {x : ℕ × ℕ} (h : W.width x.1 ≤ x.2) : W.component V x = ∅ := by
  refine connectedComponentIn_eq_empty fun hm => ?_
  have h0 : (W.mid x).im - W.height x.1 = 0 := sub_self _
  obtain ⟨i, hi, e⟩ := exists_strand (L := x.1) hm.1 (.inr (by rw [h0]; norm_num))
    (by rw [h0]; norm_num)
  rw [h0, strand, strand_of_nonneg le_rfl, sub_zero, one_mul, zero_mul, add_zero] at e
  have : x.2 = i := by exact_mod_cast (show (x.2 : ℝ) = i from e)
  omega

/-- The edges of the strands go on. -/
theorem goesOn_component (hW : W.IsGraph V) : W.GoesOn V fun L i => W.component V (L, i) := by
  intro j hj
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  have key {i i' : ℕ} (hi : i < W.width j) (hi' : i' < W.width (j + 1))
      (h : merge (W.left j) (W.lower j) i = merge (W.left j) (W.upper j) i')
      (h' : merge (W.left j) (W.lower j) i ≠ W.left j) :
      W.component V (j + 1, i') = W.component V (j, i) := by
    have e : W.low j i = W.up j i' := congrArg (W.place j) h
    refine hW.component_eq (x := (j + 1, i')) (y := (j, i)) ⟨hj, hi'⟩ ⟨hj.le, hi⟩
      (e ▸ mem_strandSet_of_up hj hi') (mem_strandSet_of_low hj hi) fun hv => h' ?_
    exact (place_strictMono j).injective (congrArg Complex.re (eq_of_mem_nodes hv rfl).2)
  refine ⟨fun i hi => key (by omega) (by omega) (by unfold merge; omega) (by unfold merge; omega),
    fun i hi => ?_, fun hV => ⟨fun hu => ?_, fun hl => ?_⟩⟩
  · rcases lt_or_ge i (W.left j + W.right j) with h | h
    · exact key (by omega) (by omega) (by unfold merge; omega) (by unfold merge; omega)
    · beta_reduce
      rw [component_eq_empty (by simp only [hw']; omega),
        component_eq_empty (by simp only [hw]; omega)]
  · have e {i : ℕ} (h : W.left j ≤ i) (h' : i < W.left j + 2) :
        W.up j i = W.place j (W.left j) := by rw [up, hu, merge_of_le h h']
    have hlt : W.left j + 1 < W.width (j + 1) := by omega
    refine hW.component_eq (x := (j + 1, W.left j + 1)) (y := (j + 1, W.left j)) ⟨hj, hlt⟩
      ⟨hj, (Nat.lt_succ_self _).trans hlt⟩ (mem_strandSet_of_up hj hlt) ?_
      fun hv => hV (eq_of_mem_nodes hv rfl).1
    rw [e (by omega) (by omega), ← e le_rfl (by omega)]
    exact mem_strandSet_of_up hj (by omega)
  · have e {i : ℕ} (h : W.left j ≤ i) (h' : i < W.left j + 2) :
        W.low j i = W.place j (W.left j) := by rw [low, hl, merge_of_le h h']
    have hlt : W.left j + 1 < W.width j := by omega
    refine hW.component_eq (x := (j, W.left j + 1)) (y := (j, W.left j)) ⟨hj.le, hlt⟩
      ⟨hj.le, (Nat.lt_succ_self _).trans hlt⟩ (mem_strandSet_of_low hj hlt) ?_
      fun hv => hV (eq_of_mem_nodes hv rfl).1
    rw [e (by omega) (by omega), ← e le_rfl (by omega)]
    exact mem_strandSet_of_low hj ((Nat.lt_succ_self _).trans hlt)

end Skein.WebDrawing.Numbers
