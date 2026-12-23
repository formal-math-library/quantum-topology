/-
Rectangles whose complementary blocks are glued to themselves span their union.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Collar
import Canon.Lemmas.SkeinStructure.Guts.Arcs.SelfGlued

/-!
# Spanning families of rectangles

Of the rectangles of a union of blocks some are kept.  If the ends of their arcs are marked and
each block has exactly one pair of arcs that is not kept, both on that block, then removing the
collar of the kept rectangles shrinks each disc radially off the caps beside kept arcs and leaves
one solid torus interval bundle piece for each block: the kept rectangles span the union.  Spanning
families of finitely many disjoint closed sets span their union.

## Main results

* `SkeinStructure.Guts.Blocks.spans_of_residual`: the kept rectangles span when what is left of
  each block is a prism or a solid torus.
* `SkeinStructure.Guts.Blocks.spans_image_rectangle`: the kept rectangles span the blocks.
* `SkeinStructure.Guts.spans_biUnion`: spanning families of disjoint pieces together.
-/

open Set Topology Metric Filter Manifold3
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- A component of a set covered by finitely many disjoint closed sets stays in one of them. -/
theorem connectedComponentIn_eq_inter {X ι : Type*} [TopologicalSpace X] [Finite ι] {R : Set X}
    {W : ι → Set X} (hd : Pairwise fun i j => Disjoint (W i) (W j)) (hc : ∀ i, IsClosed (W i))
    (hR : R ⊆ ⋃ i, W i) {i : ι} {y : X} (hy : y ∈ R) (hyi : y ∈ W i) :
    connectedComponentIn R y = connectedComponentIn (R ∩ W i) y := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono y inter_subset_left)
  have hsub : connectedComponentIn R y ⊆ W i := by
    intro x hx
    by_contra hxi
    obtain ⟨j, hxj⟩ := mem_iUnion.1 (hR (connectedComponentIn_subset R y hx))
    have hclosed : IsClosed (⋃ l : {l // l ≠ i}, W l) := isClosed_iUnion_of_finite fun l => hc l
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      (W i) (⋃ l : {l // l ≠ i}, W l) (hc i) hclosed
      (fun z hz => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hR (connectedComponentIn_subset R y hz))
        by_cases h : l = i
        · exact Or.inl (h ▸ hl)
        · exact Or.inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩))
      ⟨y, mem_connectedComponentIn hy, hyi⟩
      ⟨x, hx, mem_iUnion.2 ⟨⟨j, fun h => hxi (h ▸ hxj)⟩, hxj⟩⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
    exact disjoint_left.1 (hd l.2) hl hz
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy)
    (subset_inter (connectedComponentIn_subset R y) hsub)

/-- The distance in angle is that of the direction. -/
theorem angleDist_eq_of_smul {m c : ℝ} (hc : 0 < c) {w z : closedBall (0 : ℂ) 1}
    (h : (w : ℂ) = c • (z : ℂ)) : angleDist m w = angleDist m z := by
  unfold angleDist
  rw [h, smul_mul_assoc, Complex.smul_re, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_eq_mul,
    mul_div_mul_left _ _ hc.ne']

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The height in a direction of the disc above the cap of depth one beside an arc. -/
def capFactor (j : Fin k × Bool) (δ : ℝ) (z : closedBall (0 : ℂ) 1) : ℝ :=
  1 - 1 / 4 * max 0
    (1 - (angleDist ((B.first j + B.last j) / 2) z / (|B.last j - B.first j| / 2 + δ)) ^ 2)

/-- The height in a direction of what the caps of the kept arcs leave of a disc. -/
def shrinkFactor (keep : Finset (Fin k)) (δ : ℝ) (r : Fin b) (z : closedBall (0 : ℂ) 1) : ℝ :=
  (Finset.univ : Finset (Option {j : Fin k × Bool // j.1 ∈ keep ∧ B.owner j = r})).inf'
    Finset.univ_nonempty fun o => o.elim 1 fun j => B.capFactor j δ z

/-- The factor of a cap lies between three quarters and one. -/
theorem capFactor_mem (j : Fin k × Bool) (δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    B.capFactor j δ z ∈ Icc (3 / 4 : ℝ) 1 := by
  have h0 := le_max_left (0 : ℝ)
    (1 - (angleDist ((B.first j + B.last j) / 2) z / (|B.last j - B.first j| / 2 + δ)) ^ 2)
  have h1 : max (0 : ℝ) (1 - (angleDist ((B.first j + B.last j) / 2) z /
      (|B.last j - B.first j| / 2 + δ)) ^ 2) ≤ 1 :=
    max_le zero_le_one (sub_le_self 1 (sq_nonneg _))
  constructor <;> unfold capFactor <;> linarith

/-- The points outside the cap of depth one are those below its factor. -/
theorem notMem_cap_iff (j : Fin k × Bool) (δ : ℝ) (z : closedBall (0 : ℂ) 1) :
    z ∉ B.cap j δ 1 ↔ ‖(z : ℂ)‖ ≤ B.capFactor j δ z := by
  have h := mem_closedBall_zero_iff.1 z.2
  have hf := B.capFactor_mem j δ z
  simp only [cap, arcCap, mem_ofPred_eq, one_mul, not_and, not_lt, capFactor] at hf ⊢
  constructor
  · intro himp
    rcases le_or_gt ‖(z : ℂ)‖ (1 / 2) with hz | hz
    · linarith [hf.1]
    · have := himp hz
      rcases le_total (0 : ℝ) (1 - (angleDist ((B.first j + B.last j) / 2) z /
          (|B.last j - B.first j| / 2 + δ)) ^ 2) with hq | hq
      · rw [max_eq_right hq]
        linarith
      · rw [max_eq_left hq]
        linarith
  · intro hle _
    have := le_max_right (0 : ℝ) (1 - (angleDist ((B.first j + B.last j) / 2) z /
      (|B.last j - B.first j| / 2 + δ)) ^ 2)
    linarith

variable {keep : Finset (Fin k)} {δ : ℝ} {r : Fin b}

/-- The height lies between three quarters and one. -/
theorem shrinkFactor_mem (z : closedBall (0 : ℂ) 1) :
    B.shrinkFactor keep δ r z ∈ Icc (3 / 4 : ℝ) 1 := by
  refine ⟨Finset.le_inf' _ _ fun o _ => ?_, Finset.inf'_le _ (Finset.mem_univ none)⟩
  cases o with
  | none => norm_num
  | some j => exact (B.capFactor_mem _ δ z).1

/-- The height is positive. -/
theorem shrinkFactor_pos (z : closedBall (0 : ℂ) 1) : 0 < B.shrinkFactor keep δ r z :=
  lt_of_lt_of_le (by norm_num) (B.shrinkFactor_mem z).1

/-- The points below the height are those outside the caps of depth one of the kept arcs. -/
theorem le_shrinkFactor_iff (z : closedBall (0 : ℂ) 1) :
    ‖(z : ℂ)‖ ≤ B.shrinkFactor keep δ r z ↔
      ∀ j : Fin k × Bool, j.1 ∈ keep → B.owner j = r → z ∉ B.cap j δ 1 := by
  rw [shrinkFactor, Finset.le_inf'_iff]
  constructor
  · exact fun h j hj hjr => (B.notMem_cap_iff j δ z).2 (h (some ⟨j, hj, hjr⟩) (Finset.mem_univ _))
  · intro h o _
    cases o with
    | none => exact mem_closedBall_zero_iff.1 z.2
    | some j => exact (B.notMem_cap_iff j δ z).1 (h j j.2.1 j.2.2)

/-- The height depends only on the direction. -/
theorem shrinkFactor_eq_of_smul {c : ℝ} (hc : 0 < c) {w z : closedBall (0 : ℂ) 1}
    (h : (w : ℂ) = c • (z : ℂ)) : B.shrinkFactor keep δ r w = B.shrinkFactor keep δ r z := by
  simp only [shrinkFactor, capFactor, angleDist_eq_of_smul hc h]

variable (keep δ r) in
/-- The disc shrunk radially off the caps of depth one of the kept arcs. -/
def shrink (z : closedBall (0 : ℂ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨B.shrinkFactor keep δ r z • (z : ℂ), by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (B.shrinkFactor_pos z)]
    exact mul_le_one₀ (B.shrinkFactor_mem z).2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)⟩

/-- Shrinking is continuous. -/
theorem continuous_shrink : Continuous (B.shrink keep δ r) := by
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
  by_cases hz : (z : ℂ) = 0
  · rw [ContinuousAt, hz, smul_zero]
    refine squeeze_zero_norm (fun w => ?_) (by
      simpa [hz] using (continuous_subtype_val (p := (· ∈ closedBall (0 : ℂ) 1))).norm.tendsto z)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (B.shrinkFactor_pos w)]
    exact mul_le_of_le_one_left (norm_nonneg _) (B.shrinkFactor_mem w).2
  · refine ContinuousAt.smul (f := fun w => B.shrinkFactor keep δ r w) (g := fun w => (w : ℂ))
      ?_ continuous_subtype_val.continuousAt
    unfold shrinkFactor capFactor
    refine ContinuousAt.finset_inf'_apply _ fun o _ => ?_
    cases o with
    | none => exact continuousAt_const
    | some j =>
      exact continuousAt_const.sub (continuousAt_const.mul ((continuous_const.max continuous_id
        ).continuousAt.comp (continuousAt_const.sub
          (((continuousAt_angleDist hz).div_const _).pow 2))))

/-- Shrinking is injective. -/
theorem injective_shrink : Function.Injective (B.shrink keep δ r) := by
  intro z z' h
  have h' : B.shrinkFactor keep δ r z • (z : ℂ) = B.shrinkFactor keep δ r z' • (z' : ℂ) :=
    congrArg Subtype.val h
  have hz' : (z' : ℂ) =
      ((B.shrinkFactor keep δ r z')⁻¹ * B.shrinkFactor keep δ r z) • (z : ℂ) := by
    rw [mul_smul, h', inv_smul_smul₀ (B.shrinkFactor_pos z').ne']
  have he := B.shrinkFactor_eq_of_smul (keep := keep) (δ := δ) (r := r)
    (mul_pos (inv_pos.2 (B.shrinkFactor_pos z')) (B.shrinkFactor_pos z)) hz'
  rw [he] at h'
  exact Subtype.ext (smul_right_injective ℂ (B.shrinkFactor_pos z).ne' h')

/-- A point outside the caps of depth one is shrunk from another. -/
theorem exists_shrink_eq {w : closedBall (0 : ℂ) 1}
    (hw : ∀ j : Fin k × Bool, j.1 ∈ keep → B.owner j = r → w ∉ B.cap j δ 1) :
    ∃ z, B.shrink keep δ r z = w := by
  have hle := (B.le_shrinkFactor_iff w).2 hw
  have hpos : 0 < B.shrinkFactor keep δ r w := B.shrinkFactor_pos w
  refine ⟨⟨(B.shrinkFactor keep δ r w)⁻¹ • (w : ℂ), ?_⟩, Subtype.ext ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos),
      inv_mul_le_one₀ hpos]
    exact hle
  · show B.shrinkFactor keep δ r _ • ((B.shrinkFactor keep δ r w)⁻¹ • (w : ℂ)) = w
    rw [B.shrinkFactor_eq_of_smul (inv_pos.2 hpos) (z := w) rfl, smul_inv_smul₀ hpos.ne']

/-- Shrunk points are outside the caps of depth one. -/
theorem shrink_notMem_cap (z : closedBall (0 : ℂ) 1) {j : Fin k × Bool} (hj : j.1 ∈ keep)
    (hjr : B.owner j = r) : B.shrink keep δ r z ∉ B.cap j δ 1 := by
  refine (B.le_shrinkFactor_iff _).1 ?_ j hj hjr
  rw [B.shrinkFactor_eq_of_smul (B.shrinkFactor_pos z) (z := z) rfl]
  show ‖B.shrinkFactor keep δ r z • (z : ℂ)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (B.shrinkFactor_pos z)]
  exact mul_le_of_le_one_right (B.shrinkFactor_pos z).le (mem_closedBall_zero_iff.1 z.2)

/-- Shrinking moves no point of an arc that is not kept. -/
theorem shrink_arc (h : B.CollarWidth keep δ) {j : Fin k × Bool} (hj : j.1 ∉ keep)
    (hjr : B.owner j = r) (t : I) : B.shrink keep δ r (B.arc j t) = B.arc j t := by
  have h1 : B.shrinkFactor keep δ r (B.arc j t) = 1 := by
    refine le_antisymm (B.shrinkFactor_mem _).2 ?_
    rw [← B.norm_arc j t]
    exact (B.le_shrinkFactor_iff _).2 fun i hi hir hmem => hj <|
      (h.eq_of_arc_mem_cap hi (hjr.trans hir.symm) one_pos one_le_two hmem).symm ▸ hi
  exact Subtype.ext (by simp [shrink, h1])

/-- What the collar leaves of the block `r`. -/
def residualMap (keep : Finset (Fin k)) (δ : ℝ) (r : Fin b) (p : closedBall (0 : ℂ) 1 × I) : X :=
  B.block r (B.shrink keep δ r p.1, p.2)

/-- What the collar leaves of a block depends continuously on its coordinates. -/
theorem continuous_residualMap : Continuous (B.residualMap keep δ r) :=
  (B.block r).continuous.comp ((B.continuous_shrink.comp continuous_fst).prodMk continuous_snd)

/-- An arc over which a point of a residual map is glued is not kept. -/
theorem notMem_of_shrink_eq_arc (h : B.CollarWidth keep δ) {z : closedBall (0 : ℂ) 1}
    {j : Fin k × Bool} {t : I} (hjr : B.owner j = r) (he : B.shrink keep δ r z = B.arc j t) :
    j.1 ∉ keep :=
  fun hj => B.shrink_notMem_cap z hj hjr (he ▸ h.arc_mem_cap hj one_pos one_le_two t)

/-- A block whose only pair outside `keep` is on it alone is left glued to itself. -/
theorem selfGlued_residualMap (h : B.CollarWidth keep δ) {i : Fin k} (hi : i ∉ keep)
    (hr : ∀ o, B.owner (i, o) = r)
    (huniq : ∀ j : Fin k × Bool, j.1 ∉ keep → B.owner j = r → j.1 = i) :
    SelfGlued (B.residualMap keep δ r) (fun o => B.first (i, o)) (fun o => B.last (i, o))
      (B.flip i) where
  continuous := B.continuous_residualMap
  ne o := B.first_ne_last _
  lt o := B.abs_sub_lt _
  disjoint := B.disjoint_arcs (fun e => Bool.false_ne_true (congrArg Prod.snd e))
    ((hr false).trans (hr true).symm)
  orient := B.orient i
  eq_iff p p' := by
    constructor
    · intro he
      rcases B.eq_of_block_eq _ _ _ _ he with ⟨-, hp⟩ | ⟨⟨e, o⟩, t, hj, hp, hj', hp', hs⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
        exact Or.inl (Prod.ext (B.injective_shrink h1) h2)
      · have hnk : e ∉ keep := B.notMem_of_shrink_eq_arc h (j := (e, o)) hj.symm hp
        obtain rfl : e = i := huniq (e, o) hnk hj.symm
        refine Or.inr ⟨o, t, B.injective_shrink (hp.trans ?_), B.injective_shrink (hp'.trans ?_),
          hs⟩
        · exact (B.shrink_arc h (j := (e, o)) hnk hj.symm t).symm
        · exact (B.shrink_arc h (j := (e, !o)) hnk hj'.symm t).symm
    · rintro (rfl | ⟨o, t, h1, h2, h3⟩)
      · rfl
      · have e1 : B.shrink keep δ r p.1 = B.arc (i, o) t := by
          rw [h1]
          exact B.shrink_arc h (j := (i, o)) hi (hr o) t
        have e2 : B.shrink keep δ r p'.1 = B.arc (i, !o) t := by
          rw [h2]
          exact B.shrink_arc h (j := (i, !o)) hi (hr !o) t
        have e3 := B.block_arc (i, o) t p.2
        simp only [otherArc, hr] at e3
        rw [residualMap, residualMap, e1, e2, h3]
        exact e3

/-- **Spanning from what is left of the blocks.**  Ends of kept arcs being marked and the other
pairs glued inside blocks, the kept rectangles span the union when what the collar leaves of each
block is a prism or a solid torus interval bundle piece. -/
theorem spans_of_residual [T2Space X] [DecidableEq (Set X)] (B : Blocks P W b k)
    (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    (hess : ∀ e ∈ keep, IsEssentialProductDisc P (B.rectangle e))
    (hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true))
    (hpiece : ∀ δ, B.CollarWidth keep δ → ∀ r, IsPrism P (range (B.residualMap keep δ r)) ∨
      (IsIntervalBundlePiece P (range (B.residualMap keep δ r)) ∧
        Nonempty (range (B.residualMap keep δ r) ≃ₜ closedBall (0 : ℂ) 1 × Circle))) :
    Spans P W (keep.image B.rectangle) := by
  refine ⟨fun Q hQ => ?_, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hQ
    exact ⟨hess e he, B.rectangle_subset e⟩
  · intro Q hQ Q' hQ' hne
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hQ')
    exact B.rectangle_disjoint fun h => hne (congrArg _ h)
  obtain ⟨δ, hδ, c, hc, hcW, hc0, hcP, hcap⟩ := B.exists_collar hend
    (U := ⋃ Q ∈ keep.image B.rectangle, Q) Finset.set_biUnion_finset_image
  refine ⟨c, hc, hcW, hc0, hcP, ?_⟩
  have hboth : ∀ j : Fin k × Bool, j.1 ∉ keep → B.owner j = B.owner (j.1, false) := by
    rintro ⟨e, o⟩ he
    cases o
    · rfl
    · exact (hself e he).symm
  have hown : ∀ j : Fin k × Bool, j.1 ∉ keep → B.owner (otherArc j) = B.owner j := fun j hj =>
    (hboth (otherArc j) hj).trans (hboth j hj).symm
  have hrest : W \ c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1} = ⋃ r, range (B.residualMap keep δ r) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      rw [← B.iUnion_range] at hx
      obtain ⟨r, ⟨z, s⟩, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨w, rfl⟩ := B.exists_shrink_eq (keep := keep) (δ := δ) (r := r) (w := z)
        fun j hj hjr hz => hxc ((hcap r z s).2 ⟨j, hj, hjr, hz⟩)
      exact mem_iUnion.2 ⟨r, (w, s), rfl⟩
    · intro hx
      obtain ⟨r, ⟨z, s⟩, rfl⟩ := mem_iUnion.1 hx
      refine ⟨B.block_mem _ _, fun hm => ?_⟩
      obtain ⟨j, hj, hjr, hz⟩ := (hcap r _ s).1 hm
      exact B.shrink_notMem_cap z hj hjr hz
  have hclosed : ∀ r, IsClosed (range (B.residualMap keep δ r)) := fun r =>
    (isCompact_range B.continuous_residualMap).isClosed
  have hdisj : Pairwise fun r r' => Disjoint (range (B.residualMap keep δ r))
      (range (B.residualMap keep δ r')) := by
    intro r r' hne
    refine disjoint_left.2 ?_
    rintro x ⟨p, rfl⟩ ⟨p', hp'⟩
    rcases B.eq_of_block_eq _ _ _ _ hp' with ⟨hr, -⟩ | ⟨j, t, hj, hp, hj', -, -⟩
    · exact hne hr.symm
    · have hnk := B.notMem_of_shrink_eq_arc hδ hj.symm hp
      exact hne ((hj'.trans (hown j hnk)).trans hj.symm)
  intro y hy
  rw [hrest] at hy ⊢
  obtain ⟨r, hr⟩ := mem_iUnion.1 hy
  have hconn : IsPreconnected (range (B.residualMap keep δ r)) := by
    have : ConnectedSpace (closedBall (0 : ℂ) 1) := Subtype.connectedSpace
      ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact (isConnected_range B.continuous_residualMap).isPreconnected
  have hcomp : connectedComponentIn (⋃ r, range (B.residualMap keep δ r)) y =
      range (B.residualMap keep δ r) := by
    rw [connectedComponentIn_eq_inter hdisj hclosed Subset.rfl hy hr,
      inter_eq_right.2 (subset_iUnion (fun r => range (B.residualMap keep δ r)) r)]
    exact hconn.connectedComponentIn hr
  rw [hcomp]
  exact hpiece δ hδ r

/-- **Kept rectangles span.**  Ends of kept arcs being marked and each block having exactly one
pair that is not kept, both arcs on it, the kept rectangles span the union of the blocks. -/
theorem spans_image_rectangle [T2Space X] [DecidableEq (Set X)] (B : Blocks P W b k)
    (keep : Finset (Fin k))
    (hend : ∀ e ∈ keep, ∀ o, ∀ t : I, (t = 0 ∨ t = 1) →
      B.arc (e, o) t ∈ B.marked (B.owner (e, o)))
    (hess : ∀ e ∈ keep, IsEssentialProductDisc P (B.rectangle e))
    (hself : ∀ i ∉ keep, B.owner (i, false) = B.owner (i, true))
    (hone : ∀ r, ∃! i, i ∉ keep ∧ B.owner (i, false) = r) :
    Spans P W (keep.image B.rectangle) := by
  refine B.spans_of_residual keep hend hess hself fun δ hδ r => Or.inr ?_
  obtain ⟨i, ⟨hi, hir⟩, huniq⟩ := hone r
  have hboth : ∀ j : Fin k × Bool, j.1 ∉ keep → B.owner j = B.owner (j.1, false) := by
    rintro ⟨e, o⟩ he
    cases o
    · rfl
    · exact (hself e he).symm
  have h := B.selfGlued_residualMap hδ hi (fun o => (hboth (i, o) hi).trans hir)
    fun j hj hjr => huniq j.1 ⟨hj, (hboth j hj).symm.trans hjr⟩
  exact ⟨h.isIntervalBundlePiece fun q => B.mem_iff _ _, h.nonempty_homeomorph_solidTorus⟩

end Blocks

/-- **Spanning families of disjoint closed pieces span their union.** -/
theorem spans_biUnion {X : Type*} [TopologicalSpace X] {P : Set X} {ι : Type*} [Fintype ι]
    (W : ι → Set X) (E : ι → Finset (Set X)) (hd : Pairwise fun i j => Disjoint (W i) (W j))
    (hc : ∀ i, IsClosed (W i)) (h : ∀ i, Spans P (W i) (E i)) [DecidableEq (Set X)] :
    Spans P (⋃ i, W i) (Finset.univ.biUnion E) := by
  choose hE hdisc c hc_emb hcW hc0 hcP hcomp using h
  have hQW : ∀ i, (⋃ Q ∈ E i, Q) ⊆ W i := fun i => iUnion₂_subset fun Q hQ => (hE i Q hQ).2
  set U : Set X := ⋃ Q ∈ Finset.univ.biUnion E, Q with hU
  have hUi : ∀ i, (⋃ Q ∈ E i, Q) ⊆ U := fun i => iUnion₂_subset fun Q hQ =>
    subset_iUnion₂_of_subset Q (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hQ⟩) subset_rfl
  have hmem : ∀ (x : ↥U) (i : ι), (x : X) ∈ W i → (x : X) ∈ ⋃ Q ∈ E i, Q := by
    intro x i hi
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 x.2
    obtain ⟨j, -, hQj⟩ := Finset.mem_biUnion.1 hQ
    by_cases hij : j = i
    · exact mem_iUnion₂_of_mem (hij ▸ hQj) hxQ
    · exact absurd ((hE j Q hQj).2 hxQ) (disjoint_right.1 (hd hij) hi)
  have hex : ∀ x : ↥U, ∃ i, (x : X) ∈ W i := by
    intro x
    obtain ⟨Q, hQ, hxQ⟩ := mem_iUnion₂.1 x.2
    obtain ⟨j, -, hQj⟩ := Finset.mem_biUnion.1 hQ
    exact ⟨j, (hE j Q hQj).2 hxQ⟩
  choose idx hidx using hex
  have hidx_eq : ∀ (x : ↥U) i, (x : X) ∈ W i → idx x = i := fun x i hi => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (hidx x) hi
  let C : ↥U × ℝ → X := fun q => c (idx q.1) (⟨q.1, hmem q.1 _ (hidx q.1)⟩, q.2)
  let incl : ∀ i, ↥(⋃ Q ∈ E i, Q) × ℝ → ↥U × ℝ := fun i q => (⟨q.1, hUi i q.1.2⟩, q.2)
  have hCincl : ∀ i q, C (incl i q) = c i q := by
    intro i q
    have key : ∀ j, j = i → ∀ h' : (q.1 : X) ∈ ⋃ Q ∈ E j, Q, c j (⟨q.1, h'⟩, q.2) = c i q := by
      rintro j rfl h'
      rfl
    exact key _ (hidx_eq ⟨q.1, hUi i q.1.2⟩ i (hQW i q.1.2)) _
  have hlift : ∀ q : ↥U × ℝ, ∃ i q', incl i q' = q ∧ c i q' = C q := fun q =>
    ⟨idx q.1, (⟨q.1, hmem q.1 _ (hidx q.1)⟩, q.2), rfl, rfl⟩
  have hCW : ∀ q, C q ∈ W (idx q.1) := fun q => hcW _ (mem_range_self _)
  have himage : ∀ s : Set (↥U × ℝ), C '' s = ⋃ i, c i '' (incl i ⁻¹' s) := by
    intro s
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, q', rfl, he⟩ := hlift q
      exact mem_iUnion.2 ⟨i, q', hq, he⟩
    · intro hx
      obtain ⟨i, q', hq, rfl⟩ := mem_iUnion.1 hx
      exact ⟨_, hq, hCincl i q'⟩
  refine ⟨fun Q hQ => ?_, ?_, C, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨i, -, hQi⟩ := Finset.mem_biUnion.1 hQ
    exact ⟨(hE i Q hQi).1, (hE i Q hQi).2.trans (subset_iUnion W i)⟩
  · intro Q hQ Q' hQ' hne
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hQ)
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hQ')
    rcases eq_or_ne i j with rfl | hij
    · exact hdisc i (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hne
    · exact (hd hij).mono (hE i Q hi).2 (hE j Q' hj).2
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · let T : ι → Set (↥U × ℝ) := fun i => {q | (q.1 : X) ∈ W i}
      have hT : ∀ i, IsOpen (T i) := by
        intro i
        have : T i = ⋂ j ∈ ({i}ᶜ : Set ι), {q : ↥U × ℝ | (q.1 : X) ∈ W j}ᶜ := by
          ext q
          simp only [T, mem_iInter, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]
          refine ⟨fun hq j hj hqj => hj ((hidx_eq _ _ hqj).symm.trans (hidx_eq _ _ hq)),
            fun hq => ?_⟩
          by_contra hne
          exact hq (idx q.1) (fun e => hne (e ▸ hidx q.1)) (hidx q.1)
        rw [this]
        exact (Set.toFinite _).isOpen_biInter fun j _ =>
          ((hc j).preimage (continuous_subtype_val.comp continuous_fst)).isOpen_compl
      refine continuous_iff_continuousAt.2 fun q => ?_
      refine (ContinuousOn.continuousAt ?_ ((hT (idx q.1)).mem_nhds (hidx q.1)))
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((hc_emb (idx q.1)).continuous.comp (f := fun w : ↥(T (idx q.1)) =>
        ((⟨w.1.1, hmem _ _ w.2⟩, w.1.2) : ↥(⋃ Q ∈ E (idx q.1), Q) × ℝ))
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
          _).prodMk (continuous_snd.comp continuous_subtype_val))).congr fun w => ?_
      exact (hCincl (idx q.1) _).symm
    · intro q q' hqq
      have hi : idx q.1 = idx q'.1 := by
        by_contra hne
        exact disjoint_left.1 (hd hne) (hCW q) (hqq ▸ hCW q')
      obtain ⟨i, u, rfl, hu⟩ := hlift q
      obtain ⟨j, u', rfl, hu'⟩ := hlift q'
      have hij : i = j := (hidx_eq ⟨u.1, hUi i u.1.2⟩ i (hQW i u.1.2)).symm.trans
        (hi.trans (hidx_eq ⟨u'.1, hUi j u'.1.2⟩ j (hQW j u'.1.2)))
      subst hij
      rw [(hc_emb i).injective (hu.trans (hqq.trans hu'.symm))]
    · intro O hO
      rw [himage]
      exact isOpen_iUnion fun i => (hc_emb i).isOpenMap _ (hO.preimage
        (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd))
  · rintro _ ⟨q, rfl⟩
    exact mem_iUnion.2 ⟨_, hCW q⟩
  · intro x
    exact hc0 _ _
  · intro x t
    exact hcP _ _ _
  intro y hy
  set R := (⋃ i, W i) \ C '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} with hR
  obtain ⟨i, hyi⟩ := mem_iUnion.1 hy.1
  have hRi : R ∩ W i = W i \ c i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    ext x
    simp only [hR, himage, mem_inter_iff, Set.mem_sdiff, mem_iUnion, not_exists]
    constructor
    · rintro ⟨⟨-, hx⟩, hxi⟩
      exact ⟨hxi, hx i⟩
    · rintro ⟨hxi, hx⟩
      refine ⟨⟨⟨i, hxi⟩, fun j hj => ?_⟩, hxi⟩
      by_cases hji : j = i
      · subst hji
        exact hx hj
      · obtain ⟨u, -, rfl⟩ := hj
        exact disjoint_left.1 (hd hji) (hcW j (mem_range_self u)) hxi
  rw [connectedComponentIn_eq_inter hd hc sdiff_subset hy hyi, hRi]
  exact hcomp i y (hRi ▸ ⟨hy, hyi⟩)

end SkeinStructure.Guts

end
