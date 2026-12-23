/-
Deforming a diagram so that a window shows another ordered row picture of the same shape.
-/
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.Pushdown.RowOrder
import Canon.Lemmas.RibbonGraph.Surface.BoxSqueeze

/-!
# Moving row pictures along segments

Let a window of a diagram show a row picture, and let a second picture of the same shape be
ordered over the same heights.  The pictures on the segment between the two are ordered too, so
the diagram is carried along the segment: every level of space slides along the second
coordinate, which moves the ribbons, and the squares of the coupons are interpolated.  The legs
slide along their bases, so this is a deformation through ribbon diagrams and not an isotopy of
space.

## Main definitions

* `RibbonGraphB.slideLevel`: the slide of the levels of space along a displacement.
* `RibbonGraphB.Diagram.RowMove`: the data of such a movement.

## Main results

* `RibbonGraphB.Diagram.exists_moved_rowWindow`: a deformation after which the window shows the
  second picture, over a smaller interval of heights.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Slides of the levels of space -/

/-- The map of space that moves the point `(x, y, h)` to `(x, y + t * ξ (y, h), h)`. -/
def slideLevel (ξ : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + t * ξ p.2, p.2.2)

variable {ξ : ℝ × ℝ → ℝ}

/-- The derivative of a slide. -/
theorem hasFDerivAt_slideLevel (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ S : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (slideLevel ξ t) S p ∧
      ∀ v, S v = (v.1, v.2.1 + t * fderiv ℝ ξ p.2 v.2, v.2.2) := by
  have h : HasFDerivAt (slideLevel ξ t) _ p :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.fst.add
      (((hξ.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd).const_mul t)).prodMk
      hasFDerivAt_snd.snd)
  exact ⟨_, h, fun v => rfl⟩

/-- The derivative of a slide on a vector. -/
theorem fderiv_slideLevel (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (slideLevel ξ t) p v = (v.1, v.2.1 + t * fderiv ℝ ξ p.2 v.2, v.2.2) := by
  obtain ⟨S, hS, hv⟩ := hasFDerivAt_slideLevel hξ t p
  rw [hS.fderiv, hv]

/-- The velocity of a slid curve. -/
theorem deriv_slideLevel_comp (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => slideLevel ξ t (γ s)) s = fderiv ℝ (slideLevel ξ t) (γ s) (deriv γ s) := by
  obtain ⟨S, hS, -⟩ := hasFDerivAt_slideLevel hξ t (γ s)
  exact (hS.fderiv ▸ hS.comp_hasDerivAt s hγ.hasDerivAt).deriv

/-- Where the displacement vanishes nearby a slide does nothing to vectors. -/
theorem fderiv_slideLevel_of_eventually (hξ : ContDiff ℝ ∞ ξ) (t : ℝ) {p : ℝ × ℝ × ℝ}
    (h : ξ =ᶠ[𝓝 p.2] fun _ => 0) (v : ℝ × ℝ × ℝ) : fderiv ℝ (slideLevel ξ t) p v = v := by
  rw [fderiv_slideLevel hξ, h.fderiv_eq]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {m : ℕ}
  {L : Fin m → CouponBlock C}

namespace RowPicture

/-- The derivative of the square of a coupon of a row picture. -/
theorem fderiv_square (P : RowPicture L) (bot top : ℝ) (k : Fin m) (q v : ℝ × ℝ) :
    fderiv ℝ (P.square bot top k) q v =
      (0, (P.right k - P.left k) * v.1, (top - bot) * v.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
  have h : HasFDerivAt (P.square bot top k) _ q :=
    (hasFDerivAt_const ((1 : ℝ) / 2) q).prodMk
      (((h1.const_mul (P.right k - P.left k)).const_add (P.left k)).prodMk
        ((h2.const_mul (top - bot)).const_add bot))
  rw [h.fderiv]
  rfl

/-- A point of a square of a row picture. -/
theorem square_mem_Icc (P : RowPicture L) {bot top : ℝ} (hbt : bot ≤ top) (k : Fin m)
    (hk : P.left k ≤ P.right k) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (P.square bot top k q).2.1 ∈ Icc (P.left k) (P.right k) ∧
      (P.square bot top k q).2.2 ∈ Icc bot top := by
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := hq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [square] <;> nlinarith

/-- The squares of an ordered picture have different corners. -/
theorem IsOrdered.eq_of_left_eq {P : RowPicture L} {lo bot top hi : ℝ}
    (hP : P.IsOrdered lo bot top hi) {k k' : Fin m} (e : P.left k = P.left k') : k = k' := by
  have h := hP.eq_of_position_eq (σ := .edge k false) (τ := .edge k' false)
    (h := bot) ⟨le_rfl, hP.bot_lt.le⟩ ⟨le_rfl, hP.bot_lt.le⟩ e
  cases h
  rfl

/-- A slot is present over a part of the heights exactly when it is present over all of them at a
height of that part. -/
theorem Slot.mem_heights_iff {σ : Slot L} {lo lo' bot top hi' hi h : ℝ} (h₁ : lo ≤ lo')
    (h₂ : lo' < bot) (h₀ : bot ≤ top) (h₃ : top < hi') (h₄ : hi' ≤ hi) :
    h ∈ σ.heights lo bot top hi ∧ h ∈ Icc lo' hi' ↔ h ∈ σ.heights lo' bot top hi' := by
  cases σ <;> simp only [Slot.heights, mem_Icc] <;> constructor <;> intro H <;>
    refine ?_ <;> (try constructor) <;> (try constructor) <;>
    first | linarith [H.1.1, H.1.2, H.2.1, H.2.2] | linarith [H.1, H.2]

/-- The heights at which a slot with a ribbon is present form a nondegenerate interval. -/
theorem Slot.uniqueDiffOn_heights {σ : Slot L} {a : C × Bool} (hσ : σ.label = some a)
    {lo bot top hi : ℝ} (h₁ : lo < bot) (h₂ : bot ≤ top) (h₃ : top < hi) :
    UniqueDiffOn ℝ (σ.heights lo bot top hi) := by
  cases σ with
  | edge => simp [Slot.label] at hσ
  | through => exact uniqueDiffOn_Icc (by linarith)
  | below => exact uniqueDiffOn_Icc h₁
  | above => exact uniqueDiffOn_Icc h₃

/-- **A displacement between two ordered pictures.** A smooth displacement of the levels, zero
outside the heights of the pictures, that carries every ribbon of the first picture along the
segment to the second, all the way at the heights from `lo'` to `hi'`. -/
theorem exists_displacement {P P' : RowPicture L} {lo lo' bot top hi' hi : ℝ}
    (hP : P.IsOrdered lo bot top hi) (hP' : P'.IsOrdered lo bot top hi) (hlo : lo < lo')
    (hhi : hi' < hi) :
    ∃ (ξ : ℝ × ℝ → ℝ) (w : ℝ → ℝ), ContDiff ℝ ∞ ξ ∧ (∀ z, z.2 ∉ Ioo lo hi → ξ z = 0) ∧
      (∀ h, w h ∈ Icc (0 : ℝ) 1) ∧ (∀ h ∈ Icc lo' hi', w h = 1) ∧
      ∀ σ : Slot L, ∀ a, σ.label = some a → ∀ h ∈ σ.heights lo bot top hi,
        ξ (P.position σ h, h) = w h * (P'.position σ h - P.position σ h) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ((Σ k, Fin (L k).through.length) ⊕ (Σ k, Fin (L k).below.length)) ⊕
      (Σ k, Fin (L k).above.length) → Slot L,
      e = Sum.elim (Sum.elim (fun x => .through x.1 x.2) fun x => .below x.1 x.2)
        fun x => .above x.1 x.2 := ⟨_, rfl⟩
  have heinj : Function.Injective e := by
    rw [he]
    rintro ((⟨k, i⟩ | ⟨k, i⟩) | ⟨k, i⟩) ((⟨k', i'⟩ | ⟨k', i'⟩) | ⟨k', i'⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Slot.through.injEq, Slot.below.injEq,
        Slot.above.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, h⟩ := h <;> cases h <;> rfl
  have hcov : ∀ σ : Slot L, ∀ a, σ.label = some a → ∃ i, e i = σ := by
    rw [he]
    rintro (⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, b⟩) a ha
    exacts [⟨.inl (.inl ⟨k, i⟩), rfl⟩, ⟨.inl (.inr ⟨k, i⟩), rfl⟩, ⟨.inr ⟨k, i⟩, rfl⟩,
      absurd ha (by simp [Slot.label])]
  obtain ⟨φ, hφ, -, hφ1, -, hφ0, -⟩ := exists_contDiff_cutoffs
    (K := fun i => (fun h => (P.position (e i) h, h)) '' (e i).heights lo bot top hi) (F := ∅)
    (fun i => by
      refine IsCompact.image ?_ ((hP.contDiff (e i)).continuous.prodMk continuous_id)
      cases e i <;> exact isCompact_Icc)
    isClosed_empty
    (fun i j hij => disjoint_left.2 fun z hz hz' => by
      obtain ⟨h, hh, rfl⟩ := hz
      obtain ⟨h', hh', hz'⟩ := hz'
      obtain ⟨hy, rfl⟩ := Prod.mk.inj hz'
      exact hij (heinj (hP.eq_of_position_eq hh hh' hy.symm)))
    fun i => disjoint_empty _
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r ≤ lo' - lo ∧ r ≤ hi - hi' :=
    ⟨min (lo' - lo) (hi - hi'), lt_min (by linarith) (by linarith), min_le_left _ _,
      min_le_right _ _⟩
  refine ⟨fun z => plateau r lo' hi' z.2 *
      ∑ i, φ i z * (P'.position (e i) z.2 - P.position (e i) z.2), plateau r lo' hi', ?_, ?_,
    fun h => ⟨plateau_nonneg _ _ _ _, plateau_le_one _ _ _ _⟩,
    fun h hh => plateau_eq_one hr hh.1 hh.2, ?_⟩
  · exact ((contDiff_plateau _ _ _).comp contDiff_snd).mul (ContDiff.sum fun i _ =>
      (hφ i).mul (((hP'.contDiff _).comp contDiff_snd).sub ((hP.contDiff _).comp contDiff_snd)))
  · intro z hz
    simp only
    rw [plateau_eq_zero hr ?_, zero_mul]
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with hz | hz
    · left; linarith
    · right; linarith
  · intro σ a ha h hh
    obtain ⟨i, rfl⟩ := hcov σ a ha
    simp only
    congr 1
    rw [Finset.sum_eq_single i]
    · rw [(hφ1 i).self_of_nhdsSet _ ⟨h, hh, rfl⟩, one_mul]
    · intro j _ hj
      rw [(hφ0 j i hj).self_of_nhdsSet _ ⟨h, hh, rfl⟩, zero_mul]
    · simp

end RowPicture

namespace Diagram

open RowPicture

variable {A B : Boundary C}

/-- The data that carry the window of a diagram from a row picture to another: the displacement
of the levels and the block of every coupon. -/
structure RowMove (T : Diagram A B) (P P' : RowPicture L) (lo lo' bot top hi' hi : ℝ) where
  lo_pos : 0 < lo
  hi_lt_one : hi < 1
  lo_lt : lo < lo'
  lt_bot : lo' < bot
  top_lt : top < hi'
  hi_lt : hi' < hi
  ordered : P.IsOrdered lo bot top hi
  ordered' : P'.IsOrdered lo bot top hi
  window : T.IsRowWindow P lo bot top hi
  /-- The displacement of the levels. -/
  shift : ℝ × ℝ → ℝ
  /-- The parameter of the segment reached at each height. -/
  weight : ℝ → ℝ
  contDiff_shift : ContDiff ℝ ∞ shift
  shift_eq_zero : ∀ z, z.2 ∉ Ioo lo hi → shift z = 0
  weight_mem : ∀ h, weight h ∈ Icc (0 : ℝ) 1
  weight_eq_one : ∀ h ∈ Icc lo' hi', weight h = 1
  shift_position : ∀ σ : Slot L, ∀ a, σ.label = some a → ∀ h ∈ σ.heights lo bot top hi,
    shift (P.position σ h, h) = weight h * (P'.position σ h - P.position σ h)
  /-- The block of a coupon. -/
  block : Fin T.graph.coupons → Fin m
  square_eq : ∀ c, EqOn (T.plaque c) (P.square bot top (block c)) unitSquare
  block_surjective : Function.Surjective block
  colour_eq : ∀ c, Arrow.mk (T.colouring.coupon c) = Arrow.mk (L (block c)).coupon

namespace RowMove

variable {T : Diagram A B} {P P' : RowPicture L} {lo lo' bot top hi' hi : ℝ}
  (M : RowMove T P P' lo lo' bot top hi' hi) {t : ℝ}

include M in
/-- In the window every point of a ribbon is the point of a slot, run along its planar curve and
faced by the first coordinate direction. -/
theorem exists_slot (r : Fin T.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hh : (T.strand r s).2.2 ∈ Icc lo hi) :
    ∃ (σ : Slot L) (a : C × Bool) (h : ℝ), σ.label = some a ∧ h ∈ σ.heights lo bot top hi ∧
      T.strand r s = (1 / 2, P.position σ h, h) ∧
      (∃ d : ℝ, d ≠ 0 ∧ deriv (T.strand r) s = d • (0, deriv (P.position σ) h, 1)) ∧
      ∃ b > (0 : ℝ), ∃ e : ℝ,
        T.framing r s = b • (1, 0, 0) + e • (0, deriv (P.position σ) h, 1) := by
  have hz : (T.strand r s, ((1 : ℝ) * outward (T.graph.dir r)) • deriv (T.strand r) s,
      (1 : ℝ) • T.framing r s + (0 : ℝ) • deriv (T.strand r) s, T.colouring.ribbon r) ∈
      (P.figure lo bot top hi).1 :=
    (M.window.1 _).1 ⟨⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, hh⟩
  obtain ⟨σ, a, hσ, h, hhσ, x, hx, y, hy, e, hze⟩ := (mem_figure_fst_iff P).1 hz
  simp only [Prod.mk.injEq, one_mul, one_smul, zero_smul, add_zero] at hze
  obtain ⟨h1, h2, h3, -⟩ := hze
  have hd : deriv (fun h => (((1 : ℝ) / 2, P.position σ h, h) : ℝ × ℝ × ℝ)) h =
      (0, deriv (P.position σ) h, 1) :=
    ((hasDerivAt_const h _).prodMk
      (((M.ordered.contDiff σ).differentiable (by simp) h).hasDerivAt.prodMk
        (hasDerivAt_id h))).deriv
  rw [hd] at h2 h3
  refine ⟨σ, a, h, hσ, hhσ, h1, ⟨outward (T.graph.dir r) * (x * outward a.2), ?_, ?_⟩,
    y, hy, e, h3⟩
  · cases T.graph.dir r <;> cases a.2 <;> simp [outward, hx.ne']
  · rw [mul_smul, ← h2, smul_smul]
    cases T.graph.dir r <;> simp [outward]

/-- The position of a slot after sliding by the share `t` of the displacement. -/
theorem position_add_shift {σ : Slot L} {a : C × Bool} (hσ : σ.label = some a) {h : ℝ}
    (hh : h ∈ σ.heights lo bot top hi) (t : ℝ) :
    P.position σ h + t * M.shift (P.position σ h, h) =
      (P.interp P' (t * M.weight h)).position σ h := by
  rw [M.shift_position σ a hσ h hh, position_interp]
  ring

include M in
/-- The pictures reached by sliding are ordered. -/
theorem isOrdered_interp (ht : t ∈ Icc (0 : ℝ) 1) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (P.interp P' (t * u)).IsOrdered lo bot top hi :=
  M.ordered.interp M.ordered' ⟨mul_nonneg ht.1 hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩

include M in
/-- The heights of the coupons lie in the smaller window. -/
theorem mem_Icc_of_mem {h : ℝ} (hh : h ∈ Icc bot top) : h ∈ Icc lo' hi' ∧ h ∈ Icc lo hi :=
  ⟨⟨M.lt_bot.le.trans hh.1, hh.2.trans M.top_lt.le⟩,
    ⟨(M.lo_lt.trans M.lt_bot).le.trans hh.1, hh.2.trans (M.top_lt.trans M.hi_lt).le⟩⟩

/-- The moved square of a coupon. -/
def plaque (c : Fin T.graph.coupons) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  T.plaque c z.2 +
    z.1 • (P'.square bot top (M.block c) z.2 - P.square bot top (M.block c) z.2)

/-- On the unit square the moved square is that of the picture on the segment. -/
theorem plaque_eqOn (c : Fin T.graph.coupons) (t : ℝ) :
    EqOn (fun q => M.plaque c (t, q)) ((P.interp P' t).square bot top (M.block c))
      unitSquare := by
  intro q hq
  show T.plaque c q + _ = _
  rw [M.square_eq c hq]
  simp only [square, interp, Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- A point of a moved square. -/
theorem plaque_eq (c : Fin T.graph.coupons) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    M.plaque c (t, q) = (P.interp P' t).square bot top (M.block c) q :=
  M.plaque_eqOn c t hq

/-- The moved squares are smooth. -/
theorem contDiff_plaque (c : Fin T.graph.coupons) : ContDiff ℝ ∞ (M.plaque c) := by
  have hsq : ∀ (R : RowPicture L), ContDiff ℝ ∞ (R.square bot top (M.block c)) := fun R =>
    contDiff_const.prodMk ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  exact ((T.plaque_contDiff c).comp contDiff_snd).add
    (contDiff_fst.smul (((hsq P').sub (hsq P)).comp contDiff_snd))

/-- The derivative of a moved square on the unit square. -/
theorem fderiv_plaque (c : Fin T.graph.coupons) (t : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun q => M.plaque c (t, q)) q v =
      (0, ((P.interp P' t).right (M.block c) - (P.interp P' t).left (M.block c)) * v.1,
        (top - bot) * v.2) := by
  rw [← fderiv_square (P.interp P' t) bot top (M.block c) q v]
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have h1 : DifferentiableAt ℝ (fun q => M.plaque c (t, q)) q :=
    (((M.contDiff_plaque c).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp)) q
  have h2 : DifferentiableAt ℝ ((P.interp P' t).square bot top (M.block c)) q := by
    unfold RowPicture.square
    fun_prop
  rw [← h1.fderivWithin hU, ← h2.fderivWithin hU,
    fderivWithin_congr (M.plaque_eqOn c t) (M.plaque_eqOn c t hq)]

include M in
/-- A point over the interval of a coupon is in its square. -/
theorem exists_square_eq (c : Fin T.graph.coupons) {y h : ℝ} (hy₁ : P.left (M.block c) ≤ y)
    (hy₂ : y ≤ P.right (M.block c)) (hh : h ∈ Icc bot top) :
    ∃ q ∈ unitSquare, q.2 = (h - bot) / (top - bot) ∧ T.plaque c q = (1 / 2, y, h) := by
  have hW : 0 < P.right (M.block c) - P.left (M.block c) :=
    sub_pos.2 (M.ordered.left_lt_right _)
  have hH : 0 < top - bot := sub_pos.2 M.ordered.bot_lt
  have hq : ((y - P.left (M.block c)) / (P.right (M.block c) - P.left (M.block c)),
      (h - bot) / (top - bot)) ∈ unitSquare :=
    ⟨⟨div_nonneg (by linarith) hW.le, (div_le_one hW).2 (by linarith)⟩,
      div_nonneg (by linarith [hh.1]) hH.le, (div_le_one hH).2 (by linarith [hh.2])⟩
  refine ⟨_, hq, rfl, ?_⟩
  rw [M.square_eq c hq]
  simp only [square]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> field_simp <;> ring

/-- Where the slid ribbons stand still. -/
theorem slideLevel_of_not_mem {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∉ Icc lo hi) :
    slideLevel M.shift t p = p ∧ ∀ v, fderiv ℝ (slideLevel M.shift t) p v = v := by
  have he : M.shift =ᶠ[𝓝 p.2] fun _ => 0 := by
    filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hp] with z hz
    exact M.shift_eq_zero z fun h => hz (Ioo_subset_Icc_self h)
  refine ⟨?_, fderiv_slideLevel_of_eventually M.contDiff_shift t he⟩
  simp [slideLevel, he.self_of_nhds]

/-- A slid point of a slot. -/
theorem slideLevel_slot {σ : Slot L} {a : C × Bool} (hσ : σ.label = some a) {h : ℝ}
    (hh : h ∈ σ.heights lo bot top hi) (t : ℝ) :
    slideLevel M.shift t (1 / 2, P.position σ h, h) =
      (1 / 2, (P.interp P' (t * M.weight h)).position σ h, h) := by
  simp only [slideLevel, M.position_add_shift hσ hh t]

include M in
/-- **The diagram at a time of the movement.** -/
theorem exists_diagram (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ S : Diagram A B, S.shape = ⟨T.graph, T.colouring,
      fun r s => slideLevel M.shift t (T.strand r s),
      fun r s => fderiv ℝ (slideLevel M.shift t) (T.strand r s) (T.framing r s),
      fun c q => M.plaque c (t, q)⟩ := by
  have hQ : (P.interp P' t).IsOrdered lo bot top hi := M.ordered.interp M.ordered' ht
  have hbt := M.ordered.bot_lt
  -- at the heights of the coupons a slot has reached the picture at the time
  have hreach : ∀ {σ : Slot L} {a : C × Bool}, σ.label = some a → ∀ {h : ℝ},
      h ∈ σ.heights lo bot top hi → h ∈ Icc bot top →
        slideLevel M.shift t (1 / 2, P.position σ h, h) =
          (1 / 2, (P.interp P' t).position σ h, h) :=
    fun hσ h hh hb => by
      rw [M.slideLevel_slot hσ hh, M.weight_eq_one h (M.mem_Icc_of_mem hb).1, mul_one]
  have hvel : ∀ r s, deriv (fun s => slideLevel M.shift t (T.strand r s)) s =
      fderiv ℝ (slideLevel M.shift t) (T.strand r s) (deriv (T.strand r) s) := fun r s =>
    deriv_slideLevel_comp M.contDiff_shift t ((T.strand_contDiff r).differentiable (by simp) s)
  have hfree : ∀ {b : Fin T.graph.ribbons × Bool}, T.graph.IsFree b →
      ∀ᶠ s in 𝓝 (level b.2), slideLevel M.shift t (T.strand b.1 s) = T.strand b.1 s ∧
        fderiv ℝ (slideLevel M.shift t) (T.strand b.1 s) (T.framing b.1 s) = T.framing b.1 s := by
    intro b hb
    obtain ⟨top', a, -, -, -, h3, -, -⟩ := T.free_end b hb
    have hout : (T.strand b.1 (level b.2)).2.2 ∉ Icc lo hi := by
      rw [h3]
      cases top' <;> simp only [level, if_true, Bool.false_eq_true, if_false] <;>
        intro hm <;> linarith [hm.1, hm.2, M.lo_pos, M.hi_lt_one]
    filter_upwards [((T.strand_contDiff b.1).continuous.snd.snd.isOpen_preimage _
      isClosed_Icc.isOpen_compl).mem_nhds hout] with s hs
    exact ⟨(M.slideLevel_of_not_mem hs).1, (M.slideLevel_of_not_mem hs).2 _⟩
  refine ⟨
    { graph := T.graph
      colouring := T.colouring
      strand := fun r s => slideLevel M.shift t (T.strand r s)
      framing := fun r s => fderiv ℝ (slideLevel M.shift t) (T.strand r s) (T.framing r s)
      plaque := fun c q => M.plaque c (t, q)
      boundary_covered := fun top' a ha => ?_
      plaque_upward := fun c q hq => ?_
      strand_contDiff := fun r => ?_
      framing_contDiff := fun r => ?_
      plaque_contDiff := fun c => (M.contDiff_plaque c).comp (contDiff_const.prodMk contDiff_id)
      framing_independent := fun r s hs => ?_
      plaque_immersion := fun c q hq => ?_
      annular_periodic := fun r hr => ?_
      strand_injective := fun r r' s s' hs hs' h => ?_
      plaque_injective := fun c c' q q' hq hq' h => ?_
      strand_plaque := fun r c s q hs hq h => ?_
      legs_attached := fun c top' => ?_
      strand_mem_openCube := fun r s hs h => ?_
      plaque_mem_openCube := fun c q hq => ?_
      free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, hb'⟩ := T.boundary_covered top' a ha
    exact ⟨b, hb, (hfree hb).self_of_nhds.1.trans hb'⟩
  · rw [M.fderiv_plaque c t hq]
    simpa using hbt
  · exact (contDiff_fst.prodMk ((contDiff_snd.fst.add
      (contDiff_const.mul (M.contDiff_shift.comp contDiff_snd))).prodMk
      contDiff_snd.snd)).comp (T.strand_contDiff r)
  · simp only [fderiv_slideLevel M.contDiff_shift]
    exact (T.framing_contDiff r).fst.prodMk (((T.framing_contDiff r).snd.fst.add
      (contDiff_const.mul ((((M.contDiff_shift.fderiv_right (m := ∞) (by simp)).comp
        (T.strand_contDiff r).snd).clm_apply (T.framing_contDiff r).snd)))).prodMk
      (T.framing_contDiff r).snd.snd)
  · rw [hvel]
    by_cases hh : (T.strand r s).2.2 ∈ Icc lo hi
    · obtain ⟨σ, a, h, hσ, hhσ, -, ⟨d, hd, hvd⟩, b, hb, e, hfr⟩ := M.exists_slot r hs hh
      rw [hvd, hfr, LinearIndependent.pair_iff]
      intro p q hpq
      simp only [fderiv_slideLevel M.contDiff_shift, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
        Prod.mk_eq_zero] at hpq
      obtain ⟨e1, -, e3⟩ := hpq
      have hq0 : q = 0 := by
        rcases mul_eq_zero.1 (show q * b = 0 by linarith) with h | h
        exacts [h, absurd h hb.ne']
      subst hq0
      refine ⟨?_, rfl⟩
      rcases mul_eq_zero.1 (show p * d = 0 by linarith) with h | h
      exacts [h, absurd h hd]
    · rw [(M.slideLevel_of_not_mem hh).2, (M.slideLevel_of_not_mem hh).2]
      exact T.framing_independent r s hs
  · have hQlr := hQ.left_lt_right (M.block c)
    intro v v' hv
    rw [M.fderiv_plaque c t hq, M.fderiv_plaque c t hq] at hv
    simp only [Prod.mk.injEq, true_and] at hv
    exact Prod.ext (mul_left_cancel₀ (sub_pos.2 hQlr).ne' hv.1)
      (mul_left_cancel₀ (sub_pos.2 hbt).ne' hv.2)
  · obtain ⟨h1, h2⟩ := T.annular_periodic r hr
    exact ⟨fun s => by simp only [h1 s], fun s => by simp only [h1 s, h2 s]⟩
  · have e3 : (T.strand r s).2.2 = (T.strand r' s').2.2 := by
      simpa [slideLevel] using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    refine T.strand_injective r r' s s' hs hs' ?_
    by_cases hh : (T.strand r s).2.2 ∈ Icc lo hi
    · obtain ⟨σ, a, z, hσ, hzσ, hp, -, -⟩ := M.exists_slot r hs hh
      obtain ⟨τ, a', z', hτ, hzτ, hp', -, -⟩ := M.exists_slot r' hs' (e3 ▸ hh)
      rw [hp, hp', M.slideLevel_slot hσ hzσ, M.slideLevel_slot hτ hzτ] at h
      simp only [Prod.mk.injEq, true_and] at h
      obtain ⟨hy, rfl⟩ := h
      obtain rfl := (M.isOrdered_interp ht (M.weight_mem z)).eq_of_position_eq hzσ hzτ hy
      rw [hp, hp']
    · rwa [(M.slideLevel_of_not_mem hh).1, (M.slideLevel_of_not_mem (e3 ▸ hh)).1] at h
  · rw [M.plaque_eq c t hq, M.plaque_eq c' t hq'] at h
    obtain ⟨hc1, hc2⟩ := square_mem_Icc (P.interp P' t) hbt.le _ (hQ.left_lt_right _).le hq
    obtain ⟨hc1', -⟩ := square_mem_Icc (P.interp P' t) hbt.le _ (hQ.left_lt_right _).le hq'
    rw [← h] at hc1'
    -- overlapping intervals overlap in the first picture too
    have key : ∀ k k' : Fin m, (P.interp P' t).left k ≤ (P.interp P' t).right k' →
        P.left k ≤ P.right k' := fun k k' hle => not_lt.1 fun hlt => hle.not_gt
      ((M.ordered.position_lt_iff hQ (σ := .edge k' true) (τ := .edge k false) (h := bot)
        ⟨le_rfl, hbt.le⟩ ⟨le_rfl, hbt.le⟩).1 hlt)
    obtain ⟨z, hz, hz2, hze⟩ := M.exists_square_eq c
      (y := max (P.left (M.block c)) (P.left (M.block c'))) (h := bot) (le_max_left _ _)
      (max_le (M.ordered.left_lt_right _).le (key _ _ (hc1'.1.trans hc1.2))) ⟨le_rfl, hbt.le⟩
    obtain ⟨z', hz', -, hze'⟩ := M.exists_square_eq c'
      (y := max (P.left (M.block c)) (P.left (M.block c'))) (h := bot) (le_max_right _ _)
      (max_le (key _ _ (hc1.1.trans hc1'.2)) (M.ordered.left_lt_right _).le) ⟨le_rfl, hbt.le⟩
    obtain ⟨rfl, -⟩ := T.plaque_injective c c' z z' hz hz' (hze.trans hze'.symm)
    refine ⟨rfl, ?_⟩
    simp only [square, Prod.mk.injEq, true_and, add_right_inj] at h
    exact Prod.ext (mul_left_cancel₀ (sub_pos.2 (hQ.left_lt_right _)).ne' h.1)
      (mul_left_cancel₀ (sub_pos.2 hbt).ne' h.2)
  · rw [M.plaque_eq c t hq] at h
    obtain ⟨hq1, hq2⟩ := square_mem_Icc (P.interp P' t) hbt.le _ (hQ.left_lt_right _).le hq
    rw [← h] at hq1 hq2
    have hh : (T.strand r s).2.2 ∈ Icc bot top := hq2
    obtain ⟨σ, a, z, hσ, hzσ, hp, -, -⟩ := M.exists_slot r hs (M.mem_Icc_of_mem hh).2
    rw [hp] at hh h hq1
    rw [hreach hσ hzσ hh] at h hq1
    have hl : P.left (M.block c) ≤ P.position σ z := not_lt.1 fun hlt => hq1.1.not_gt
      ((M.ordered.position_lt_iff hQ hzσ (τ := .edge (M.block c) false) hh).1 hlt)
    have hr : P.position σ z ≤ P.right (M.block c) := not_lt.1 fun hlt => hq1.2.not_gt
      ((M.ordered.position_lt_iff hQ (σ := .edge (M.block c) true) hh hzσ).1 hlt)
    obtain ⟨q₀, hq₀, hq₀2, hq₀e⟩ := M.exists_square_eq c hl hr hh
    obtain ⟨e, top', hmem, hse, hlev⟩ := T.strand_plaque r c s q₀ hs hq₀ (hp.trans hq₀e.symm)
    refine ⟨e, top', hmem, hse, ?_⟩
    have hz : z = bot + (top - bot) * q.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    rw [← hlev, hq₀2, hz, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hbt).ne']
  · -- the legs slide along the bases
    obtain ⟨xs, hsort, hmem, hlegs⟩ := T.legs_attached c top'
    set k := M.block c with hk
    set hb := bot + (top - bot) * level top' with hhb
    have hl : level top' ∈ Icc (0 : ℝ) 1 := by cases top' <;> simp [level]
    have hhb' : hb ∈ Icc bot top :=
      ⟨by rw [hhb]; nlinarith [hl.1], by rw [hhb]; nlinarith [hl.2]⟩
    have hWQ : 0 < (P.interp P' t).right k - (P.interp P' t).left k :=
      sub_pos.2 (hQ.left_lt_right k)
    have hWP : 0 < P.right k - P.left k := sub_pos.2 (M.ordered.left_lt_right k)
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => (P.left k + (P.right k - P.left k) * x +
        t * M.shift (P.left k + (P.right k - P.left k) * x, hb) - (P.interp P' t).left k) /
          ((P.interp P' t).right k - (P.interp P' t).left k) := ⟨_, rfl⟩
    obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hlegs
    have hslot : ∀ {b : Fin T.graph.ribbons × Bool} {x : ℝ},
        IsLegAt (T.strand b.1) (T.framing b.1) (T.plaque c) b.2 top' x → x ∈ Ioo (0 : ℝ) 1 →
        ∃ σ : Slot L, hb ∈ σ.heights lo bot top hi ∧
          P.position σ hb = P.left k + (P.right k - P.left k) * x ∧
          (P.interp P' t).position σ hb = P.left k + (P.right k - P.left k) * x +
            t * M.shift (P.left k + (P.right k - P.left k) * x, hb) ∧
          T.strand b.1 (level b.2) = (1 / 2, P.position σ hb, hb) ∧
          slideLevel M.shift t (T.strand b.1 (level b.2)) =
            (1 / 2, (P.interp P' t).position σ hb, hb) := by
      intro b x hx hx01
      have hq : (x, level top') ∈ unitSquare := ⟨Ioo_subset_Icc_self hx01, hl⟩
      have hp : T.strand b.1 (level b.2) =
          (1 / 2, P.left k + (P.right k - P.left k) * x, hb) := by
        rw [hx.1, M.square_eq c hq]
        rfl
      have hin : (T.strand b.1 (level b.2)).2.2 ∈ Icc lo hi := by
        rw [hp]
        exact (M.mem_Icc_of_mem hhb').2
      obtain ⟨σ, a, z, hσ, hzσ, hp', -, -⟩ :=
        M.exists_slot b.1 (by cases b.2 <;> simp [level]) hin
      obtain ⟨-, hy, rfl⟩ : (1 : ℝ) / 2 = 1 / 2 ∧
          P.left k + (P.right k - P.left k) * x = P.position σ z ∧ hb = z := by
        simpa using hp.symm.trans hp'
      have hsh := hreach hσ hzσ hhb'
      refine ⟨σ, hzσ, hy.symm, ?_, hp', by rw [hp', hsh]⟩
      rw [hy]
      exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hsh).symm
    have hex : ∀ x ∈ xs, ∃ b : Fin T.graph.ribbons × Bool,
        IsLegAt (T.strand b.1) (T.framing b.1) (T.plaque c) b.2 top' x := fun x hx => by
      obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
      exact ⟨_, (List.forall₂_iff_get.1 hlegs).2 i (hlen ▸ hi') hi'⟩
    refine ⟨xs.map g, ?_, ?_, ?_⟩
    · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
      refine (List.sortedLT_iff_pairwise.1 hsort).imp_of_mem fun {x y} hx hy hxy => ?_
      obtain ⟨b, hb'⟩ := hex x hx
      obtain ⟨b', hb''⟩ := hex y hy
      obtain ⟨σ, hσh, hσP, hσQ, -, -⟩ := hslot hb' (hmem x hx)
      obtain ⟨τ, hτh, hτP, hτQ, -, -⟩ := hslot hb'' (hmem y hy)
      rw [hg]
      simp only [← hσQ, ← hτQ]
      refine (div_lt_div_iff_of_pos_right hWQ).2 (sub_lt_sub_right ?_ _)
      refine (M.ordered.position_lt_iff hQ hσh hτh).1 ?_
      rw [hσP, hτP]
      nlinarith
    · intro x' hx'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
      obtain ⟨b, hb'⟩ := hex x hx
      obtain ⟨σ, hσh, hσP, hσQ, -, -⟩ := hslot hb' (hmem x hx)
      have h1 : (P.interp P' t).position (.edge k false) hb < (P.interp P' t).position σ hb :=
        (M.ordered.position_lt_iff hQ (σ := .edge k false) hhb' hσh).1 (by
          rw [hσP]
          simp only [position, Bool.false_eq_true, if_false]
          nlinarith [(hmem x hx).1])
      have h2 : (P.interp P' t).position σ hb < (P.interp P' t).position (.edge k true) hb :=
        (M.ordered.position_lt_iff hQ hσh (τ := .edge k true) hhb').1 (by
          rw [hσP]
          simp only [position, if_true]
          nlinarith [(hmem x hx).2])
      change (P.interp P' t).left k < _ at h1
      change _ < (P.interp P' t).right k at h2
      rw [hg]
      simp only [← hσQ]
      exact ⟨div_pos (sub_pos.2 h1) hWQ, (div_lt_one hWQ).2 (by linarith)⟩
    · rw [List.forall₂_map_right_iff]
      refine List.forall₂_iff_zip.2 ⟨hlen, fun {b x} hbx => ?_⟩
      have hx01 := hmem x (List.of_mem_zip hbx).2
      have hold := hzip hbx
      obtain ⟨σ, hσh, hσP, hσQ, hp, hp'⟩ := hslot hold hx01
      obtain ⟨-, ⟨a, β, hβ, hv⟩, hdet⟩ := hold
      have hq : (x, level top') ∈ unitSquare := ⟨Ioo_subset_Icc_self hx01, hl⟩
      have hgx : (g x, level top') ∈ unitSquare := by
        have h1 : (P.interp P' t).left k ≤ (P.interp P' t).position σ hb := not_lt.1 fun hlt => by
          have := (M.ordered.position_lt_iff hQ hσh (τ := .edge k false) hhb').2 hlt
          rw [hσP] at this
          simp only [position, Bool.false_eq_true, if_false] at this
          nlinarith [hx01.1]
        have h2 : (P.interp P' t).position σ hb ≤ (P.interp P' t).right k := not_lt.1 fun hlt => by
          have := (M.ordered.position_lt_iff hQ (σ := .edge k true) hhb' hσh).2 hlt
          rw [hσP] at this
          simp only [position, if_true] at this
          nlinarith [hx01.2]
        rw [hg]
        simp only [← hσQ]
        exact ⟨⟨div_nonneg (sub_nonneg.2 h1) hWQ.le, (div_le_one hWQ).2 (by linarith)⟩, hl⟩
      have hK : ∀ v, fderiv ℝ (T.plaque c) (x, level top') v =
          (0, (P.right k - P.left k) * v.1, (top - bot) * v.2) := fun v => by
        have hU : UniqueDiffWithinAt ℝ unitSquare (x, level top') :=
          (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
        have h2 : DifferentiableAt ℝ (P.square bot top k) (x, level top') := by
          unfold RowPicture.square
          fun_prop
        rw [← fderiv_square P bot top k (x, level top') v,
          ← ((T.plaque_contDiff c).differentiable (by simp) _).fderivWithin hU,
          ← h2.fderivWithin hU, fderivWithin_congr (M.square_eq c) (M.square_eq c hq)]
      refine ⟨?_, ?_⟩
      · show slideLevel M.shift t _ = M.plaque c (t, _)
        rw [hp', M.plaque_eq c t hgx, hσQ, hg]
        simp only [square, ← hk, ← hhb]
        rw [mul_div_cancel₀ _ hWQ.ne', add_sub_cancel]
      · simp only [M.fderiv_plaque c t hgx, ← hk, mul_one, mul_zero]
        rw [hvel, ← map_smul, hv, hK, hK]
        simp only [mul_one, mul_zero, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, zero_add,
          add_zero, fderiv_slideLevel M.contDiff_shift]
        refine ⟨⟨_ / ((P.interp P' t).right k - (P.interp P' t).left k), β, hβ, Prod.ext rfl
          (Prod.ext (div_mul_cancel₀ _ hWQ.ne').symm rfl)⟩, ?_⟩
        simp only [hK, det3, mul_one, mul_zero, zero_mul, sub_zero, zero_sub, add_zero] at hdet
        simp only [det3, zero_mul, sub_zero, zero_sub, add_zero, mul_zero]
        have hb0 : 0 < (T.framing b.1 (level b.2)).1 := by
          by_contra hneg
          nlinarith [mul_pos hWP (sub_pos.2 hbt), not_lt.1 hneg]
        nlinarith [mul_pos (mul_pos hWQ (sub_pos.2 hbt)) hb0]
  · by_cases hh : (T.strand r s).2.2 ∈ Icc lo hi
    · obtain ⟨σ, a, z, hσ, hzσ, hp, -, -⟩ := M.exists_slot r hs hh
      rw [hp] at hh
      rw [hp, M.slideLevel_slot hσ hzσ]
      exact ⟨⟨⟨by norm_num, by norm_num⟩,
          (M.isOrdered_interp ht (M.weight_mem z)).position_mem hzσ⟩,
        M.lo_pos.trans_le hh.1, hh.2.trans_lt M.hi_lt_one⟩
    · rw [(M.slideLevel_of_not_mem hh).1]
      exact T.strand_mem_openCube r s hs h
  · rw [M.plaque_eq c t hq]
    obtain ⟨h1, h2⟩ := square_mem_Icc (P.interp P' t) hbt.le _ (hQ.left_lt_right _).le hq
    have hl := hQ.position_mem (σ := .edge (M.block c) false) (h := bot) ⟨le_rfl, hbt.le⟩
    have hr := hQ.position_mem (σ := .edge (M.block c) true) (h := bot) ⟨le_rfl, hbt.le⟩
    exact ⟨⟨⟨by norm_num [square], by norm_num [square]⟩,
        hl.1.trans_le h1.1, h1.2.trans_lt hr.2⟩,
      M.lo_pos.trans_le (M.mem_Icc_of_mem h2).2.1,
      (M.mem_Icc_of_mem h2).2.2.trans_lt M.hi_lt_one⟩
  · obtain ⟨top', a, ha, h1, h2, h3, h4, h5⟩ := T.free_end b hb
    have he := hfree hb
    refine ⟨top', a, ha, h1, h2, he.self_of_nhds.1.trans h3, he.self_of_nhds.2.trans h4, ?_⟩
    filter_upwards [h5, nhdsWithin_le_nhds he] with s hs hs'
    rw [hs'.1, hs'.2, he.self_of_nhds.2]
    exact hs

end RowMove

/-- **Moving the picture of a row window.** A diagram with a row window is deformed so that the
window shows any other ordered picture of the same shape, over a smaller interval of heights. -/
theorem exists_moved_rowWindow (T : Diagram A B) {P P' : RowPicture L}
    {lo lo' bot top hi' hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1) (hlo' : lo < lo')
    (hlo'' : lo' < bot) (hhi'' : top < hi') (hhi' : hi' < hi) (hP : P.IsOrdered lo bot top hi)
    (hP' : P'.IsOrdered lo bot top hi) (hw : T.IsRowWindow P lo bot top hi) :
    ∃ T' : Diagram A B, T.IsDeformableTo T' ∧ T'.IsRowWindow P' lo' bot top hi' := by
  obtain ⟨ξ, w, hξ, hξ0, hw01, hw1, hξσ⟩ := exists_displacement hP hP' hlo' hhi'
  have hsq : ∀ c, ∃ k, EqOn (T.plaque c) (P.square bot top k) unitSquare ∧
      Arrow.mk (T.colouring.coupon c) = Arrow.mk (L k).coupon := by
    intro c
    obtain ⟨k, hk⟩ := hw.2.subset ⟨c, rfl⟩
    obtain ⟨hk1, hk2⟩ := Prod.mk.inj hk
    exact ⟨k, fun q hq => (congrFun hk1 ⟨q, hq⟩).symm, hk2.symm⟩
  choose block hblock hcol using hsq
  have hsurj : Function.Surjective block := by
    intro k
    obtain ⟨c, hc⟩ := hw.2.superset ⟨k, rfl⟩
    refine ⟨c, hP.eq_of_left_eq ?_⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by constructor <;> simp
    have h1 : T.plaque c (0, 0) = P.square bot top k (0, 0) :=
      congrFun (Prod.mk.inj hc).1 ⟨_, h00⟩
    have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ((hblock c h00).symm.trans h1)
    simpa [RowPicture.square] using h2
  obtain ⟨M, hM⟩ : ∃ M : RowMove T P P' lo lo' bot top hi' hi, M.shift = ξ :=
    ⟨⟨hlo, hhi, hlo', hlo'', hhi'', hhi', hP, hP', hw, ξ, w, hξ, hξ0, hw01, hw1, hξσ,
      block, hblock, hsurj, hcol⟩, rfl⟩
  have hpair : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => slideLevel M.shift z.1 z.2 :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
      (contDiff_fst.mul (M.contDiff_shift.comp contDiff_snd.snd))).prodMk contDiff_snd.snd.snd)
  let F : Family A B (Icc (0 : ℝ) 1) :=
    { graph := T.graph
      colouring := T.colouring
      strand := fun r z => slideLevel M.shift z.1 (T.strand r z.2)
      framing := fun r z => fderiv ℝ (slideLevel M.shift z.1) (T.strand r z.2) (T.framing r z.2)
      plaque := M.plaque
      strand_contDiffOn := fun r =>
        (hpair.comp (contDiff_fst.prodMk ((T.strand_contDiff r).comp contDiff_snd))).contDiffOn
      framing_contDiffOn := fun r => by
        have hγ : ContDiff ℝ ∞ fun z : ℝ × ℝ => T.strand r z.2 :=
          (T.strand_contDiff r).comp contDiff_snd
        have hν : ContDiff ℝ ∞ fun z : ℝ × ℝ => T.framing r z.2 :=
          (T.framing_contDiff r).comp contDiff_snd
        simp only [fderiv_slideLevel M.contDiff_shift]
        exact (hν.fst.prodMk ((hν.snd.fst.add (contDiff_fst.mul
          (((M.contDiff_shift.fderiv_right (m := ∞) (by simp)).comp hγ.snd).clm_apply
            hν.snd))).prodMk hν.snd.snd)).contDiffOn
      plaque_contDiffOn := fun c => (M.contDiff_plaque c).contDiffOn
      exists_diagram := fun _ ht => M.exists_diagram ht }
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0 : T = F.diagram 0 (left_mem_Icc.2 zero_le_one) := by
    refine F.eq_diagram _ ?_
    have e1 : ∀ p, slideLevel M.shift 0 p = p := fun p => by simp [slideLevel]
    have e2 : ∀ p v, fderiv ℝ (slideLevel M.shift 0) p v = v := fun p v => by
      simp [fderiv_slideLevel M.contDiff_shift]
    show T.shape = ⟨T.graph, T.colouring, fun r s => slideLevel M.shift 0 (T.strand r s),
      fun r s => fderiv ℝ (slideLevel M.shift 0) (T.strand r s) (T.framing r s),
      fun c q => M.plaque c (0, q)⟩
    simp only [e1, e2, RowMove.plaque, zero_smul, add_zero]
    rfl
  refine ⟨F.diagram 1 h1, by
    have h := F.isDeformableTo
    rwa [← h0] at h, ?_, ?_⟩
  · -- the ribbons of the end are the images of those of `T`
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C →
        (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, Φ = fun z => (slideLevel M.shift 1 z.1,
          fderiv ℝ (slideLevel M.shift 1) z.1 z.2.1, fderiv ℝ (slideLevel M.shift 1) z.1 z.2.2.1,
          z.2.2.2) := ⟨_, rfl⟩
    have hfig : (F.diagram 1 h1).figure.1 = Φ '' T.figure.1 := by
      have hvel : ∀ r s, deriv (fun s => slideLevel M.shift 1 (T.strand r s)) s =
          fderiv ℝ (slideLevel M.shift 1) (T.strand r s) (deriv (T.strand r) s) := fun r s =>
        deriv_slideLevel_comp M.contDiff_shift 1 ((T.strand_contDiff r).differentiable (by simp) s)
      ext z
      constructor
      · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
        refine ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, ?_⟩
        rw [hΦ]
        simp only [map_add, map_smul]
        show _ = (slideLevel M.shift 1 (T.strand r s),
          (a * outward (T.graph.dir r)) • deriv (fun s => slideLevel M.shift 1 (T.strand r s)) s,
          b • fderiv ℝ (slideLevel M.shift 1) (T.strand r s) (T.framing r s) +
            e • deriv (fun s => slideLevel M.shift 1 (T.strand r s)) s, T.colouring.ribbon r)
        rw [hvel r s]
      · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
        refine ⟨r, s, hs, a, ha, b, hb, e, ?_⟩
        rw [hΦ]
        simp only [map_add, map_smul]
        show _ = (slideLevel M.shift 1 (T.strand r s),
          (a * outward (T.graph.dir r)) • deriv (fun s => slideLevel M.shift 1 (T.strand r s)) s,
          b • fderiv ℝ (slideLevel M.shift 1) (T.strand r s) (T.framing r s) +
            e • deriv (fun s => slideLevel M.shift 1 (T.strand r s)) s, T.colouring.ribbon r)
        rw [hvel r s]
    -- and slots of the first picture go to those of the second
    have hmove : ∀ (σ : Slot L) (a : C × Bool), σ.label = some a → ∀ h ∈
        σ.heights lo' bot top hi', ∀ (x y e : ℝ),
        Φ ((1 / 2, P.position σ h, h), x • deriv (fun h => ((1 / 2 : ℝ), P.position σ h, h)) h,
            y • (1, 0, 0) + e • deriv (fun h => ((1 / 2 : ℝ), P.position σ h, h)) h, a.1) =
          ((1 / 2, P'.position σ h, h), x • deriv (fun h => ((1 / 2 : ℝ), P'.position σ h, h)) h,
            y • (1, 0, 0) + e • deriv (fun h => ((1 / 2 : ℝ), P'.position σ h, h)) h, a.1) := by
      intro σ a hσ h hh x y e
      have hback : ∀ z ∈ σ.heights lo' bot top hi',
          slideLevel M.shift 1 (1 / 2, P.position σ z, z) = (1 / 2, P'.position σ z, z) := by
        intro z hz
        obtain ⟨hz1, hz2⟩ :=
          (Slot.mem_heights_iff hlo'.le hlo'' hP.bot_lt.le hhi'' hhi'.le).2 hz
        rw [M.slideLevel_slot hσ hz1, M.weight_eq_one z hz2, mul_one, position_interp]
        simp
      have hcurve : ∀ R : RowPicture L, R.IsOrdered lo bot top hi →
          DifferentiableAt ℝ (fun h => ((1 / 2 : ℝ), R.position σ h, h)) h := fun R hR =>
        (differentiableAt_const _).prodMk
          (((hR.contDiff σ).differentiable (by simp) h).prodMk differentiableAt_id)
      have hd : fderiv ℝ (slideLevel M.shift 1) (1 / 2, P.position σ h, h)
          (deriv (fun h => ((1 / 2 : ℝ), P.position σ h, h)) h) =
          deriv (fun h => ((1 / 2 : ℝ), P'.position σ h, h)) h := by
        rw [← deriv_slideLevel_comp M.contDiff_shift 1 (hcurve P hP)]
        have hU : UniqueDiffWithinAt ℝ (σ.heights lo' bot top hi') h :=
          Slot.uniqueDiffOn_heights hσ hlo'' hP.bot_lt.le hhi'' h hh
        obtain ⟨S, hS, -⟩ := hasFDerivAt_slideLevel M.contDiff_shift 1 (1 / 2, P.position σ h, h)
        have h1 := (hS.comp_hasDerivAt h (hcurve P hP).hasDerivAt).hasDerivWithinAt
          (s := σ.heights lo' bot top hi')
        have h2 : HasDerivWithinAt (fun h => ((1 / 2 : ℝ), P'.position σ h, h)) _
            (σ.heights lo' bot top hi') h := h1.congr (fun z hz => (hback z hz).symm)
              (hback h hh).symm
        exact (hS.comp_hasDerivAt h (hcurve P hP).hasDerivAt).deriv.trans
          (hU.eq_deriv _ h2 (hcurve P' hP').hasDerivAt.hasDerivWithinAt)
      have he1 : fderiv ℝ (slideLevel M.shift 1) (1 / 2, P.position σ h, h) (1, 0, 0) =
          (1, 0, 0) := by
        rw [fderiv_slideLevel M.contDiff_shift]
        simp [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
      rw [hΦ]
      simp only [map_add, map_smul, hd, he1, hback h hh]
    intro z
    rw [hfig, mem_figure_fst_iff]
    constructor
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hh⟩
      have hh' : z₀.1.2.2 ∈ Icc lo' hi' := by
        rw [hΦ] at hh
        exact hh
      obtain ⟨σ, a, hσ, h, hhσ, x, hx, y, hy, e, rfl⟩ := (mem_figure_fst_iff P).1
        ((hw.1 z₀).1 ⟨hz₀, Icc_subset_Icc hlo'.le hhi'.le hh'⟩)
      have hh'' : h ∈ σ.heights lo' bot top hi' :=
        (Slot.mem_heights_iff hlo'.le hlo'' hP.bot_lt.le hhi'' hhi'.le).1 ⟨hhσ, hh'⟩
      exact ⟨σ, a, hσ, h, hh'', x, hx, y, hy, e, hmove σ a hσ h hh'' _ _ _⟩
    · rintro ⟨σ, a, hσ, h, hhσ, x, hx, y, hy, e, rfl⟩
      obtain ⟨hh1, hh2⟩ := (Slot.mem_heights_iff hlo'.le hlo'' hP.bot_lt.le hhi'' hhi'.le).2 hhσ
      exact ⟨⟨_, ((hw.1 _).2 ((mem_figure_fst_iff P).2 ⟨σ, a, hσ, h, hh1, x, hx, y, hy, e,
        rfl⟩)).1, hmove σ a hσ h hhσ _ _ _⟩, hh2⟩
  · have hrow : ∀ c, (unitSquare.domRestrict ((F.diagram 1 h1).plaque c),
        Arrow.mk ((F.diagram 1 h1).colouring.coupon c)) =
        (unitSquare.domRestrict (P'.square bot top (M.block c)),
          Arrow.mk (L (M.block c)).coupon) := by
      intro c
      refine Prod.ext (funext fun q => ?_) (M.colour_eq c)
      show M.plaque c (1, q.1) = _
      rw [M.plaque_eq c 1 q.2]
      simp [RowPicture.square, RowPicture.interp]
    show range _ = range _
    simp only [hrow]
    exact Function.Surjective.range_comp M.block_surjective
      (fun k => (unitSquare.domRestrict (P'.square bot top k), Arrow.mk (L k).coupon))

end Diagram

end RibbonGraphB

end
