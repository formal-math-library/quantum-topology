/-
The surface of a clasper after an edge is cut.
-/
import Canon.Lemmas.FurtherTheory.ClasperFusion.FusedCharts
import Canon.Lemmas.FurtherTheory.ClasperFusion.SurfaceStars
import Canon.Lemmas.Published5.WindowLeaf

/-!
# The surface after the cut

In a surface with star charts an edge is replaced by two, whose new ends carry two new leaves, drawn
into the box around the band of the edge from its two ends.  The charts fit together again.

## Main definitions and results

* `Published5.cutEnds`: the edges after the cut.
* `Published5.isSurfaceAtlas_cutChart`: the charts of the new surface.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders FurtherTheory.ClasperFusion
open scoped Manifold ContDiff

noncomputable section

namespace Published5

variable {L N F : Type*}

/-! ### The edges -/

/-- A place for an end of an edge that was there before the cut. -/
def keptPlace : L ⊕ N × Fin 3 → (L ⊕ Bool) ⊕ N × Fin 3 := Sum.map .inl id

/-- The place of an end of an edge after the cut: the edge `e` is replaced by two edges, which lead
from its two ends to two new leaves. -/
def cutPlace (ends : L ⊕ N × Fin 3 ≃ F × Bool) (e : F) :
    ({f // f ≠ e} ⊕ Bool) × Bool → (L ⊕ Bool) ⊕ N × Fin 3
  | (.inl f, b) => keptPlace (ends.symm (f, b))
  | (.inr b, false) => keptPlace (ends.symm (e, b))
  | (.inr b, true) => .inl (.inr b)

theorem bijective_cutPlace (ends : L ⊕ N × Fin 3 ≃ F × Bool) (e : F) :
    Function.Bijective (cutPlace ends e) := by
  classical
  let g : F × Bool → ({f // f ≠ e} ⊕ Bool) × Bool := fun z =>
    if h : z.1 = e then (.inr z.2, false) else (.inl ⟨z.1, h⟩, z.2)
  let G : (L ⊕ Bool) ⊕ N × Fin 3 → ({f // f ≠ e} ⊕ Bool) × Bool :=
    Sum.elim (Sum.elim (fun l => g (ends (.inl l))) fun b => (.inr b, true)) fun x =>
      g (ends (.inr x))
  have hG : ∀ y, G (keptPlace y) = g (ends y) := by
    rintro (l | x) <;> rfl
  have hg : ∀ y, cutPlace ends e (g (ends y)) = keptPlace y := fun y => by
    by_cases h : (ends y).1 = e
    · have h1 : g (ends y) = (.inr (ends y).2, false) := dif_pos h
      rw [h1]
      exact congrArg keptPlace (ends.symm_apply_eq.2 (Prod.ext h.symm rfl))
    · have h1 : g (ends y) = (.inl ⟨(ends y).1, h⟩, (ends y).2) := dif_neg h
      rw [h1]
      exact congrArg keptPlace (ends.symm_apply_apply y)
  refine Function.bijective_iff_has_inverse.2 ⟨G, ?_, ?_⟩
  · rintro ⟨f | b, s⟩
    · refine (hG _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact dif_neg f.2
    · cases s
      · refine (hG _).trans ?_
        rw [Equiv.apply_symm_apply]
        exact dif_pos rfl
      · rfl
  · rintro ((l | b) | x)
    · exact hg (.inl l)
    · rfl
    · exact hg (.inr x)

/-- The edges after the cut. -/
def cutEnds (ends : L ⊕ N × Fin 3 ≃ F × Bool) (e : F) :
    (L ⊕ Bool) ⊕ N × Fin 3 ≃ ({f // f ≠ e} ⊕ Bool) × Bool :=
  (Equiv.ofBijective _ (bijective_cutPlace ends e)).symm

theorem cutEnds_cutPlace (ends : L ⊕ N × Fin 3 ≃ F × Bool) (e : F)
    (z : ({f // f ≠ e} ⊕ Bool) × Bool) : cutEnds ends e (cutPlace ends e z) = z :=
  (Equiv.ofBijective _ (bijective_cutPlace ends e)).symm_apply_apply z

/-! ### The box around the band of an edge -/

variable {M : Type*}

/-- The box around the band of an edge, seen from the end `z`. -/
def boxChart (ends : L ⊕ N × Fin 3 ≃ F × Bool) (χ : L ⊕ N → ℝ × ℂ → M) (z : F × Bool) :
    ℝ × ℂ → M :=
  χ (placeStar (ends.symm z)) ∘ slotRot (placeSlot (ends.symm z))

/-! ### The charts after the cut -/

variable {ends : L ⊕ N × Fin 3 ≃ F × Bool} {χ : L ⊕ N → ℝ × ℂ → M} {Λ : ℝ × ℂ → ℝ × ℂ} {e : F}

/-- The bands of the edges after the cut, seen from their ends. -/
def cutBand (ends : L ⊕ N × Fin 3 ≃ F × Bool) (χ : L ⊕ N → ℝ × ℂ → M) (Λ : ℝ × ℂ → ℝ × ℂ) (e : F) :
    ({f // f ≠ e} ⊕ Bool) × Bool → ℝ × ℂ → M
  | (.inl f, b) => boxChart ends χ (f, b)
  | (.inr b, false) => boxChart ends χ (e, b) ∘ Λ ∘ stdFlip false
  | (.inr b, true) => boxChart ends χ (e, b) ∘ Λ

/-- The new bands at the slots of an old leaf: its band leaves at the slot `0`, and the chart stays as
it is at the others. -/
def leafBand (ends : L ⊕ N × Fin 3 ≃ F × Bool) (χ : L ⊕ N → ℝ × ℂ → M) (Λ : ℝ × ℂ → ℝ × ℂ) (e : F)
    (l : L) (k : Fin 3) : ℝ × ℂ → M :=
  if k = 0 then cutBand ends χ Λ e (cutEnds ends e (.inl (.inl l))) else χ (.inl l) ∘ slotRot k

/-- The charts of the leaves and nodes after the cut: the new leaves are drawn into the box of the
edge, and the old charts end in the new bands. -/
def cutChart (ends : L ⊕ N × Fin 3 ≃ F × Bool) (χ : L ⊕ N → ℝ × ℂ → M) (Λ : ℝ × ℂ → ℝ × ℂ)
    (e : F) : (L ⊕ Bool) ⊕ N → ℝ × ℂ → M
  | .inl (.inl l) => spliceNode (χ (.inl l)) (leafBand ends χ Λ e l)
  | .inl (.inr b) => boxChart ends χ (e, b) ∘ Λ
  | .inr v => spliceNode (χ (.inr v)) fun k => cutBand ends χ Λ e (cutEnds ends e (.inr (v, k)))

theorem cutChart_keptPlace {y : L ⊕ N × Fin 3} {q : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (h : q.2.re < 41 / 20 → cutBand ends χ Λ e (cutEnds ends e (keptPlace y)) q =
      χ (placeStar y) (slotRot (placeSlot y) q)) :
    cutChart ends χ Λ e (placeStar (keptPlace y)) (slotRot (placeSlot (keptPlace y)) q) =
      cutBand ends χ Λ e (cutEnds ends e (keptPlace y)) q := by
  rcases y with l | ⟨v, k⟩
  · exact spliceNode_slotRot (N := χ (.inl l)) (k := 0) (β := leafBand ends χ Λ e l) h hq
  · exact spliceNode_slotRot (N := χ (.inr v)) (k := k)
      (β := fun k => cutBand ends χ Λ e (cutEnds ends e (.inr (v, k)))) h hq

/-- The charts on the bands. -/
theorem cutChart_slotRot (hΛ : IsEndLeaf Λ) (z : ({f // f ≠ e} ⊕ Bool) × Bool) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) (hq' : |q.2.im| ≤ 43 / 20) :
    cutChart ends χ Λ e (placeStar (cutPlace ends e z))
      (slotRot (placeSlot (cutPlace ends e z)) q) = cutBand ends χ Λ e z q := by
  rcases z with ⟨f | b, s⟩
  · have hz := cutEnds_cutPlace ends e (.inl f, s)
    refine (cutChart_keptPlace hq fun _ => ?_).trans (congrArg (cutBand ends χ Λ e · q) hz)
    exact congrArg (cutBand ends χ Λ e · q) hz
  · cases s
    · have hz := cutEnds_cutPlace ends e (.inr b, false)
      refine (cutChart_keptPlace hq fun h => ?_).trans (congrArg (cutBand ends χ Λ e · q) hz)
      refine (congrArg (cutBand ends χ Λ e · q) hz).trans (congrArg (boxChart ends χ (e, b)) ?_)
      show Λ (stdFlip false q) = q
      rw [hΛ.eq_stdFlip, stdFlip_stdFlip]
      · rw [stdFlip_re]
        linarith
      · simpa [stdFlip] using hq'
    · exact congrArg (boxChart ends χ (e, b) ∘ Λ) (slotRot_zero q)

/-- The charts on the old leaves and nodes. -/
theorem cutChart_of_le (c : L ⊕ N) {p : ℝ × ℂ} (hp : ∀ k, (slotRotInv k p).2.re ≤ 81 / 40) :
    cutChart ends χ Λ e (c.map .inl id) p = χ c p := by
  rcases c with l | v
  · exact spliceNode_of_le (N := χ (.inl l)) (β := leafBand ends χ Λ e l) hp
  · exact spliceNode_of_le (N := χ (.inr v))
      (β := fun k => cutBand ends χ Λ e (cutEnds ends e (.inr (v, k)))) hp

/-- The cut of another edge leaves the chart of a leaf as it is. -/
theorem cutChart_leaf_of_ne (l : L) (h : (ends (.inl l)).1 ≠ e) :
    cutChart ends χ Λ e (.inl (.inl l)) = χ (.inl l) := by
  have h1 : cutEnds ends e (.inl (.inl l)) = (.inl ⟨_, h⟩, (ends (.inl l)).2) := by
    rw [← cutEnds_cutPlace ends e (.inl ⟨_, h⟩, _)]
    simp [cutPlace, keptPlace]
  have h2 : ∀ k, leafBand ends χ Λ e l k = χ (.inl l) ∘ slotRot k := fun k => by
    rw [leafBand]
    split_ifs with hk
    · rw [h1, hk, cutBand, boxChart, Prod.mk.eta, Equiv.symm_apply_apply]
      rfl
    · rfl
  funext p
  rw [cutChart, spliceNode]
  split_ifs with hp
  · rw [h2, Function.comp_apply, slotRot_slotRotInv]
  · rfl

/-- The band of a new edge seen from either end. -/
theorem cutBand_inr (b s : Bool) (q : ℝ × ℂ) : cutBand ends χ Λ e (.inr b, s) q =
    boxChart ends χ (e, b) (Λ (if s then q else stdFlip false q)) := by
  cases s <;> rfl

theorem ite_stdFlip_mem (s : Bool) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    (if s then q else stdFlip false q) ∈ stdBand := by
  cases s
  · exact stdFlip_mem_stdBand false hq
  · exact hq

/-! ### The charts fit together -/

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

theorem isOpen_starDomain (c : L ⊕ N) : IsOpen (starDomain c) := by
  rcases c with l | v
  · exact isOpen_leafDomain
  · exact isOpen_nodeDomain

theorem posAt_of_isStarAtlas {twist : F → Bool} (h : IsStarAtlas o ends twist χ) {c : L ⊕ N}
    {p : ℝ × ℂ} (hp : p ∈ starDomain c) : PosAt o (χ c) p :=
  posAt_of_mem (isOpen_starDomain c) (h.contMDiffOn c) (fun q hq => (h.mem_preservesAt c q hq).2) hp

theorem posAt_boxChart {twist : F → Bool} (h : IsStarAtlas o ends twist χ) (z : F × Bool)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) : PosAt o (boxChart ends χ z) q :=
  (posAt_of_isStarAtlas h (slotRot_mem_starDomain _ hq)).comp (smoothPosAt_slotRot _ _)

/-- The two views of a band. -/
theorem boxChart_stdFlip (h : IsStarAtlas o ends (fun _ => false) χ) (f : F) (b : Bool)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    boxChart ends χ (f, !b) (stdFlip false q) = boxChart ends χ (f, b) q := by
  refine ((h.eq_iff _ _ _ _ (slotRot_mem_starDomain _ hq) (slotRot_mem_starDomain _
    (stdOverlap_stdFlip_mem false hq))).2 (.inr ⟨ends.symm (f, b), ends.symm (f, !b), fun e => ?_,
      by simp, rfl, rfl, q, hq, rfl, rfl⟩)).symm
  have := congrArg Prod.snd (ends.symm.injective e)
  simp at this

/-- The box meets a chart only in itself, seen from one of its ends. -/
theorem eq_or_of_boxChart_eq (h : IsStarAtlas o ends (fun _ => false) χ) {z : F × Bool} {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) {c : L ⊕ N} {p : ℝ × ℂ} (hp : p ∈ starDomain c)
    (e : boxChart ends χ z q = χ c p) :
    (c = placeStar (ends.symm z) ∧ p = slotRot (placeSlot (ends.symm z)) q) ∨
      c = placeStar (ends.symm (z.1, !z.2)) ∧
        p = slotRot (placeSlot (ends.symm (z.1, !z.2))) (stdFlip false q) := by
  rcases (h.eq_iff _ _ _ _ (slotRot_mem_starDomain _ hq) hp).1 e with
    ⟨hc, hpp⟩ | ⟨x, y, hne, hedge, hcx, rfl, r, hr, e1, rfl⟩
  · exact .inl ⟨hc.symm, hpp.symm⟩
  · obtain rfl : x = ends.symm z := place_eq_of_mem hcx hr (by
      rw [← e1, slotRotInv_slotRot]
      linarith [hq.2.1])
    obtain rfl : q = r := slotRot_injective _ e1
    have hy := eq_otherPlace hne hedge
    rw [otherPlace, Equiv.apply_symm_apply] at hy
    exact .inr ⟨by rw [hy], by rw [hy]⟩

/-- Two boxes meet only when they belong to the same edge. -/
theorem eq_or_of_boxChart_eq_boxChart (h : IsStarAtlas o ends (fun _ => false) χ) {z w : F × Bool}
    {q r : ℝ × ℂ} (hq : q ∈ stdOverlap) (hr : r ∈ stdOverlap)
    (e : boxChart ends χ z q = boxChart ends χ w r) :
    (w = z ∧ r = q) ∨ w = (z.1, !z.2) ∧ r = stdFlip false q := by
  have key : ∀ {z' : F × Bool} {q' : ℝ × ℂ}, q' ∈ stdOverlap →
      placeStar (ends.symm w) = placeStar (ends.symm z') →
      slotRot (placeSlot (ends.symm w)) r = slotRot (placeSlot (ends.symm z')) q' →
      w = z' ∧ r = q' := fun {z' q'} hq' h1 h2 => by
    have h3 := place_eq_of_mem h1 hr (by
      rw [h2, slotRotInv_slotRot]
      linarith [hq'.2.1])
    obtain rfl := ends.symm.injective h3
    exact ⟨rfl, slotRot_injective _ h2⟩
  exact (eq_or_of_boxChart_eq h hq (slotRot_mem_starDomain _ hr) e).imp (fun h => key hq h.1 h.2)
    fun h => key (stdOverlap_stdFlip_mem false hq) h.1 h.2

theorem posAt_newLeaf (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ) (b : Bool)
    {p : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand) :
    ∀ᶠ q in 𝓝 p, PosAt o (boxChart ends χ (e, b) ∘ Λ) q := by
  filter_upwards [(hΛ.smoothPosAt p).continuousAt.eventually
    (isOpen_stdOverlap.mem_nhds (hΛ.mem p hp))] with q hq
  exact (posAt_boxChart h _ hq).comp (hΛ.smoothPosAt q)

theorem posAt_cutBand (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ)
    (z : ({f // f ≠ e} ⊕ Bool) × Bool) {q : ℝ × ℂ} (hq : q ∈ stdBand) :
    ∀ᶠ p in 𝓝 q, PosAt o (cutBand ends χ Λ e z) p := by
  rcases z with ⟨f | b, s⟩
  · filter_upwards [isOpen_stdOverlap.mem_nhds (stdBand_subset_stdOverlap hq)] with p hp
    exact posAt_boxChart h _ hp
  · cases s
    · filter_upwards [(smoothPosAt_stdFlip q).continuousAt.eventually
        (posAt_newLeaf h hΛ b (.inr (stdFlip_mem_stdBand false hq)))] with p hp
      exact hp.comp (smoothPosAt_stdFlip p)
    · exact posAt_newLeaf h hΛ b (.inr hq)

/-- The bands after the cut belong to different edges or are disjoint. -/
theorem fst_eq_of_cutBand_eq (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ)
    {z w : ({f // f ≠ e} ⊕ Bool) × Bool} {p q : ℝ × ℂ} (hp : p ∈ stdBand) (hq : q ∈ stdBand)
    (E : cutBand ends χ Λ e z p = cutBand ends χ Λ e w q) : z.1 = w.1 := by
  have hsub := stdBand_subset_stdOverlap
  have hmix : ∀ (f : {f // f ≠ e}) b s b', ∀ p ∈ stdBand, ∀ q ∈ stdBand,
      cutBand ends χ Λ e (.inl f, b) p ≠ cutBand ends χ Λ e (.inr b', s) q := by
    intro f b s b' p hp q hq E
    rw [cutBand_inr] at E
    rcases eq_or_of_boxChart_eq_boxChart h (hsub hp) (hΛ.mem _ (.inr (ite_stdFlip_mem s hq))) E with
      ⟨h1, -⟩ | ⟨h1, -⟩
    · exact f.2 (congrArg Prod.fst h1).symm
    · exact f.2 (congrArg Prod.fst h1).symm
  rcases z with ⟨f | b, s⟩ <;> rcases w with ⟨f' | b', s'⟩
  · refine congrArg Sum.inl (Subtype.ext ?_)
    rcases eq_or_of_boxChart_eq_boxChart h (hsub hp) (hsub hq) E with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (congrArg Prod.fst h1).symm
    · exact (congrArg Prod.fst h1).symm
  · exact absurd E (hmix f s s' b' p hp q hq)
  · exact absurd E.symm (hmix f' s' s b q hq p hp)
  · rw [cutBand_inr, cutBand_inr] at E
    have hp' := ite_stdFlip_mem s hp
    have hq' := ite_stdFlip_mem s' hq
    rcases eq_or_of_boxChart_eq_boxChart h (hΛ.mem _ (.inr hp')) (hΛ.mem _ (.inr hq')) E with
      ⟨h1, -⟩ | ⟨-, h1⟩
    · exact congrArg Sum.inr (congrArg Prod.snd h1).symm
    · exact absurd h1 (hΛ.ne_stdFlip _ (.inr hp') _ (.inr hq'))

/-- The two views of a band after the cut. -/
theorem cutBand_stdFlip (h : IsStarAtlas o ends (fun _ => false) χ)
    (g : {f // f ≠ e} ⊕ Bool) (b : Bool) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    cutBand ends χ Λ e (g, !b) (stdFlip false q) = cutBand ends χ Λ e (g, b) q := by
  rcases g with f | c
  · exact boxChart_stdFlip h _ _ hq
  · rw [cutBand_inr, cutBand_inr]
    cases b <;> simp [stdFlip_stdFlip]

/-- A new leaf with its band meets an old leaf or node in the end of the band only. -/
theorem eq_of_newLeaf_eq (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ) {c : L ⊕ N}
    {p : ℝ × ℂ} (hp : p ∈ starPiece c) {b : Bool} {q : ℝ × ℂ} (hq : q ∈ stdAnnulus ∪ stdBand)
    (E : χ c p = boxChart ends χ (e, b) (Λ q)) : c = placeStar (ends.symm (e, b)) ∧
      q ∈ stdBand ∧ p = slotRot (placeSlot (ends.symm (e, b))) (stdFlip false q) := by
  have hd : p ∈ starDomain c := by
    rcases c with l | v
    · exact stdAnnulus_subset_leafDomain hp
    · exact stdDisc_subset_nodeDomain hp
  rcases eq_or_of_boxChart_eq h (hΛ.mem q hq) hd E.symm with ⟨h1, h2⟩ | ⟨-, h2⟩
  · have h3 := re_slotRotInv_le_two hp (placeSlot (ends.symm (e, b)))
    rw [h2, slotRotInv_slotRot] at h3
    obtain ⟨h4, h5⟩ := hΛ.band_end q hq h3
    refine ⟨h1, h4, h2.trans (congrArg _ (hΛ.eq_stdFlip q ?_ ?_))⟩
    · rw [h5]
      norm_num
    · exact h4.2.2.2.trans (by norm_num)
  · have h3 := re_slotRotInv_le_two hp (placeSlot (ends.symm (e, !b)))
    rw [h2, slotRotInv_slotRot, stdFlip_re] at h3
    linarith [hΛ.re_lt q hq]

/-- The new leaves are disjoint and embedded. -/
theorem eq_of_newLeaf_eq_newLeaf (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ)
    {b b' : Bool} {p q : ℝ × ℂ} (hp : p ∈ stdAnnulus ∪ stdBand) (hq : q ∈ stdAnnulus ∪ stdBand)
    (E : boxChart ends χ (e, b) (Λ p) = boxChart ends χ (e, b') (Λ q)) : b = b' ∧ p = q := by
  rcases eq_or_of_boxChart_eq_boxChart h (hΛ.mem _ hp) (hΛ.mem _ hq) E with ⟨h1, h2⟩ | ⟨-, h1⟩
  · exact ⟨(congrArg Prod.snd h1).symm, (hΛ.injective h2).symm⟩
  · exact absurd h1 (hΛ.ne_stdFlip _ hp _ hq)

/-- **The charts of the leaves and nodes after the cut fit together.** -/
theorem isSurfaceAtlas_cutChart (h : IsStarAtlas o ends (fun _ => false) χ) (hΛ : IsEndLeaf Λ)
    (e : F) : IsSurfaceAtlas o (cutEnds ends e) (cutChart ends χ Λ e) := by
  have hsub := stdBand_subset_stdOverlap
  have hsurj : ∀ x, ∃ z, cutPlace ends e z = x := (bijective_cutPlace ends e).2
  have hE := cutEnds_cutPlace ends e
  have hband : ∀ z, ∀ q ∈ stdBand, ∀ᶠ p in 𝓝 q, cutChart ends χ Λ e (placeStar (cutPlace ends e z))
      (slotRot (placeSlot (cutPlace ends e z)) p) = cutBand ends χ Λ e z p := fun z q hq => by
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 q, |p.2.im| < 43 / 20 :=
      ((Complex.continuous_im.comp continuous_snd).abs.continuousAt).eventually_lt_const
        (hq.2.2.2.trans_lt (by norm_num))
    filter_upwards [h1, isOpen_stdOverlap.mem_nhds (hsub hq)] with p hp hp'
    exact cutChart_slotRot hΛ z hp' hp.le
  have hband' := fun z q hq => (hband z q hq).self_of_nhds
  have hold : ∀ (c : L ⊕ N), ∀ p ∈ starPiece c, ∀ᶠ q in 𝓝 p,
      cutChart ends χ Λ e (c.map .inl id) q = χ c q := fun c p hp => by
    have hk : ∀ᶠ q in 𝓝 p, ∀ k, (slotRotInv k q).2.re < 81 / 40 := by
      rw [eventually_all]
      intro k
      exact ((Complex.continuous_re.comp continuous_snd).continuousAt.comp
        (smoothPosAt_slotRotInv k p).continuousAt).eventually_lt_const
        ((re_slotRotInv_le_two hp k).trans_lt (by norm_num))
    filter_upwards [hk] with q hq
    exact cutChart_of_le c fun k => (hq k).le
  have hold' := fun c p hp => (hold c p hp).self_of_nhds
  have hcases : ∀ (c : (L ⊕ Bool) ⊕ N) (p : ℝ × ℂ), p ∈ starPiece c →
      (∃ c₀ : L ⊕ N, c = c₀.map .inl id ∧ p ∈ starPiece c₀) ∨
        ∃ b, c = .inl (.inr b) ∧ p ∈ stdAnnulus := by
    rintro ((l | b) | v) p hp
    · exact .inl ⟨.inl l, rfl, hp⟩
    · exact .inr ⟨b, rfl, hp⟩
    · exact .inl ⟨.inr v, rfl, hp⟩
  have hdom : ∀ (c : L ⊕ N), starPiece c ⊆ starDomain c := by
    rintro (l | v)
    · exact stdAnnulus_subset_leafDomain
    · exact stdDisc_subset_nodeDomain
  refine .of_pieces ?_ (fun x y hne hxy q hq => ?_) (fun c c' p p' hp hp' E => ?_)
    (fun x p hp q hq E => ?_) (fun x y p hp q hq E => ?_) fun c x p hp q hq E => ?_
  · -- the charts are positive near the pieces and bands
    rintro c p (hp | hp)
    · rcases hcases c p hp with ⟨c, rfl, hc⟩ | ⟨b, rfl, hb⟩
      · filter_upwards [(hold c p hc).eventually_nhds,
          (isOpen_starDomain c).mem_nhds (hdom c hc)] with q h1 h2
        exact (posAt_of_isStarAtlas h h2).congr (h1.mono fun _ => Eq.symm)
      · exact posAt_newLeaf h hΛ b (.inl hb)
    · obtain ⟨x, rfl, q, hq, rfl⟩ := mem_iUnion₂.1 hp
      obtain ⟨z, rfl⟩ := hsurj x
      have ht : Tendsto (slotRotInv (placeSlot (cutPlace ends e z)))
          (𝓝 (slotRot (placeSlot (cutPlace ends e z)) q)) (𝓝 q) := by
        have := (smoothPosAt_slotRotInv (placeSlot (cutPlace ends e z))
          (slotRot (placeSlot (cutPlace ends e z)) q)).continuousAt.tendsto
        rwa [slotRotInv_slotRot] at this
      filter_upwards [ht.eventually (posAt_cutBand h hΛ z hq),
        (ht.eventually (hband z q hq)).eventually_nhds] with w h1 h2
      refine (h1.comp (smoothPosAt_slotRotInv _ w)).congr (h2.mono fun v hv => ?_)
      rw [slotRot_slotRotInv] at hv
      exact hv.symm
  · -- the bands agree
    obtain ⟨⟨g, b⟩, rfl⟩ := hsurj x
    obtain ⟨⟨g', b'⟩, rfl⟩ := hsurj y
    rw [hE, hE] at hxy
    obtain rfl : g = g' := hxy
    obtain rfl : b' = !b := by
      have h1 : b ≠ b' := fun h1 => hne (by rw [h1])
      revert h1
      cases b <;> cases b' <;> simp
    filter_upwards [hband (g, b) q hq, isOpen_stdOverlap.mem_nhds (hsub hq),
      (smoothPosAt_stdFlip q).continuousAt.eventually
        (hband (g, !b) _ (stdFlip_mem_stdBand false hq))] with p h1 h2 h3
    rw [h1, h3, cutBand_stdFlip h g b h2]
  · -- the pieces are disjoint and embedded
    have hmix : ∀ (c : L ⊕ N), ∀ p ∈ starPiece c, ∀ b, ∀ q ∈ stdAnnulus,
        χ c p ≠ boxChart ends χ (e, b) (Λ q) := fun c p hp b q hq E => by
      have h1 := re_slotRotInv_le_two hp (placeSlot (ends.symm (e, b)))
      rw [(eq_of_newLeaf_eq h hΛ hp (.inl hq) E).2.2, slotRotInv_slotRot, stdFlip_re] at h1
      have h2 : q.2.re ≤ 2 := by simpa [slotDir] using hq.1.2.2 0
      linarith
    rcases hcases c p hp with ⟨c, rfl, hc⟩ | ⟨b, rfl, hb⟩ <;>
      rcases hcases c' p' hp' with ⟨c', rfl, hc'⟩ | ⟨b', rfl, hb'⟩
    · rw [hold' c p hc, hold' c' p' hc'] at E
      rcases (h.eq_iff _ _ _ _ (hdom c hc) (hdom c' hc')).1 E with
        ⟨rfl, rfl⟩ | ⟨x, y, -, -, -, -, r, hr, rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · have h1 := re_slotRotInv_le_two hc (placeSlot x)
        have h2 := re_slotRotInv_le_two hc' (placeSlot y)
        rw [slotRotInv_slotRot] at h1 h2
        rw [stdFlip_re] at h2
        linarith
    · rw [hold' c p hc] at E
      exact absurd E (hmix c p hc b' p' hb')
    · rw [hold' c' p' hc'] at E
      exact absurd E.symm (hmix c' p' hc' b p hb)
    · obtain ⟨rfl, rfl⟩ := eq_of_newLeaf_eq_newLeaf h hΛ (.inl hb) (.inl hb') E
      exact ⟨rfl, rfl⟩
  · -- the bands are embedded
    obtain ⟨z, rfl⟩ := hsurj x
    simp only [hband' z p hp, hband' z q hq] at E
    rcases z with ⟨f | b, s⟩
    · rcases eq_or_of_boxChart_eq_boxChart h (hsub hp) (hsub hq) E with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1.symm
      · simp at h1
    · rw [cutBand_inr, cutBand_inr] at E
      have h1 := (eq_of_newLeaf_eq_newLeaf h hΛ (.inr (ite_stdFlip_mem s hp))
        (.inr (ite_stdFlip_mem s hq)) E).2
      cases s
      · rw [← stdFlip_stdFlip false p, ← stdFlip_stdFlip false q]
        exact congrArg (stdFlip false) h1
      · exact h1
  · -- the bands are disjoint
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨w, rfl⟩ := hsurj y
    rw [hband' z p hp, hband' w q hq] at E
    rw [hE, hE]
    exact fst_eq_of_cutBand_eq h hΛ hp hq E
  · -- a band meets the pieces at its ends only
    obtain ⟨z, rfl⟩ := hsurj x
    rw [hband' z q hq] at E
    have hplace : ∀ (w : ({f // f ≠ e} ⊕ Bool) × Bool) (y : L ⊕ N × Fin 3), cutPlace ends e w =
        keptPlace y → w.1 = z.1 → ∀ r ∈ stdBand, p = slotRot (placeSlot y) r →
        c = (placeStar y).map .inl id → ∃ y, (cutEnds ends e y).1 =
          (cutEnds ends e (cutPlace ends e z)).1 ∧ placeStar y = c ∧
            ∃ r ∈ stdBand, p = slotRot (placeSlot y) r := by
      rintro w y hw hwz r hr rfl rfl
      refine ⟨keptPlace y, by rw [← hw, hE, hE, hwz], ?_, r, hr, ?_⟩
      · rcases y with l | y <;> rfl
      · rcases y with l | y <;> rfl
    rcases hcases c p hp with ⟨c, rfl, hc⟩ | ⟨b, rfl, hb⟩
    · rw [hold' c p hc] at E
      rcases z with ⟨f | b, s⟩
      · rcases eq_or_of_boxChart_eq h (hsub hq) (hdom c hc) E.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hplace (.inl f, s) _ rfl rfl q hq h2 (by rw [h1])
        · exact hplace (.inl f, !s) _ rfl rfl _ (stdFlip_mem_stdBand false hq) h2 (by rw [h1])
      · rw [cutBand_inr] at E
        have hq' := ite_stdFlip_mem s hq
        obtain ⟨h1, -, h2⟩ := eq_of_newLeaf_eq h hΛ hc (.inr hq') E
        exact hplace (.inr b, false) _ rfl rfl _ (stdFlip_mem_stdBand false hq') h2 (by rw [h1])
    · rcases z with ⟨f | b', s⟩
      · rcases eq_or_of_boxChart_eq_boxChart h (hΛ.mem _ (.inl hb)) (hsub hq) E with
          ⟨h1, -⟩ | ⟨h1, -⟩
        · exact absurd (congrArg Prod.fst h1) f.2
        · exact absurd (congrArg Prod.fst h1) f.2
      · have E' := E.trans (cutBand_inr b' s q)
        have hq' := ite_stdFlip_mem s hq
        obtain ⟨rfl, h1⟩ := eq_of_newLeaf_eq_newLeaf h hΛ (.inl hb) (.inr hq') E'
        exact ⟨.inl (.inr b), by rw [hE]; exact (congrArg Prod.fst (hE (.inr b, true)) :), rfl, _,
          hq', h1.trans (slotRot_zero _).symm⟩

end Published5

end
