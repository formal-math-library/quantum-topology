import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.EdgeCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerPush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.WallChart

/-!
# The copies of the sheet in a cornered cut

On either side each copy of the sheet in a cornered cut is the sheet: above the small height a
graph over it along the band, below it the wall over the seam, whose lines go to the lines of the
collar over the rim. A seam point goes into the component of the sheet of its point of the rim.
A component of the sheet stays connected without the edge, in whose closure it lies.

Original definition: the copies in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.Piece.cornerCopy`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_copyGraph`
* `Canon.Sutured.CutCollar.Bounds.IsThin.isPreconnected_component_diff_edge`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The copy of the sheet in a cornered cut on the side of the sheet where the imaginary part has
the sign of `e`. -/
def Piece.cornerCopy {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (P : Piece N) (φ : N → ℂ) (c ε : ℝ) (e : Bool) : Set N :=
  {y ∈ Sutured.sheet (P.cornerCut φ c ε) | 0 ≤ (bif e then 1 else -1) * (φ y).im}

/-- The rim is in the sheet. -/
theorem Piece.rim_subset_sheet {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (P : Piece N) {φ : N → ℂ} :
    P.rim φ ⊆ P.sheet φ := fun _ h => ⟨h.1.ge, h.2⟩

namespace CutCollar

open Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The lines of the collar over the rim are in the sheet. -/
theorem collar_window_zero_mem_sheet (m : P.rim φ) {t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    C.collar (C.window (m, ⟨0, by norm_num⟩), t) ∈ P.sheet φ := by
  refine ⟨C.height_nonneg _ ht, ?_⟩
  rw [C.apply_collar m _ t ht, C.window_zero]
  exact m.2.2

/-- Low in the piece the sheet is on the lines of the collar over the rim. -/
theorem exists_eq_collar_window_zero {x : N} (hx : x ∈ P.sheet φ) (hd : P.height x < C.depth) :
    ∃ m t, 0 ≤ t.1 ∧ C.collar (C.window (m, ⟨0, by norm_num⟩), t) = x := by
  obtain ⟨⟨p, t⟩, rfl⟩ := C.mem_range_collar x hx.1 hd
  have ht : 0 ≤ t.1 := nonneg_of_mul_nonneg_right ((C.height_collar p t) ▸ hx.1) C.depth_pos
  have hg : cutGauge φ (C.collar (p, t)) = 0 := by simp [cutGauge, hx.2]
  obtain ⟨⟨m, s⟩, rfl⟩ : p ∈ range C.window := by_contra fun hp =>
    (half_pos (pow_pos C.width_pos 2)).not_ge (hg ▸ C.gauge_collar p t hp ht)
  refine ⟨m, t, ht, congrArg (fun u => C.collar (C.window (m, u), t)) (Subtype.ext ?_)⟩
  have him := C.im_window m s
  rw [← C.apply_collar m s t ht, hx.2, Complex.one_im] at him
  exact ((mul_eq_zero.1 him.symm).resolve_left C.width_pos.ne').symm

namespace Bounds.IsThin

variable {C} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

/-- Each copy of the sheet is the sheet, and a seam point goes into the component of the sheet of
its point of the rim. -/
theorem exists_copyGraph [T2Space N] [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ) (e : Bool) :
    ∃ H : P.cornerCopy φ c ε e ≃ₜ P.sheet φ,
      (∀ y, y.1 ∈ P.edge ↔ (H y).1 ∈ P.edge) ∧
      ∀ y l s, (C.window (l, s)).1 = y.1 → (H y).1 ∈ connectedComponentIn (P.sheet φ) l.1 := by
  have hc := hB.height_pos
  have hd := C.depth_pos
  have hcd := hB.height_lt_depth
  have hd8 := hB.eight_mul_lt_depth
  obtain ⟨hW0, hW8⟩ := C.wall_pos_lt (div_pos hB.width_pos hc) hB.div_le_width
  set σ : ℝ := bif e then 1 else -1 with hσ
  obtain ⟨E, hE⟩ := hB.exists_sheetGraph hφ e (a := c) (by linarith) (by linarith)
  have hσσ : σ * σ = 1 := by cases e <;> simp [σ]
  have habs : ∀ u, |σ * u| = |u| := fun u => by
    rw [abs_mul, show |σ| = 1 by cases e <;> simp [σ], one_mul]
  set W := C.wall (ε / c)
  set τ := c / C.depth
  have hτ0 : 0 ≤ τ := (div_pos hc hd).le
  have hτ1 : τ < 1 := (div_lt_one hd).2 (by linarith)
  have hτ : ∀ {u}, (C.depth * u ≤ c ↔ u ≤ τ) ∧ (C.depth * u = c ↔ u = τ) := fun {u} =>
    ⟨(le_div_iff₀' hd).symm, by rw [eq_div_iff hd.ne', mul_comm]⟩
  set sheetq := Sutured.sheet (P.cornerCut φ c ε)
  have hsheetq : ∀ {y}, y ∈ sheetq ↔
      0 ≤ P.height y ∧ cutGauge φ y * max (P.height y) c = ε := fun {y} => by
    rw [show sheetq = _ from cornerCut_inter_side]
    exact Iff.rfl
  let lev : Icc (0 : ℝ) τ → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
  let sW : Ioo (-1 : ℝ) 1 := ⟨σ * W, abs_lt.1 (by rw [habs, abs_of_pos hW0]; linarith)⟩
  let top : Icc (0 : ℝ) τ := ⟨τ, hτ0, le_rfl⟩
  let Lw : P.rim φ × Icc (0 : ℝ) τ → N := fun p => C.collar (C.window (p.1, sW), lev p.2)
  let Ls : P.rim φ × Icc (0 : ℝ) τ → N := fun p =>
    C.collar (C.window (p.1, ⟨0, by norm_num⟩), lev p.2)
  have hLwc : Continuous Lw := C.isOpenEmbedding_collar.continuous.comp
    ((C.isOpenEmbedding_window.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hLsc : Continuous Ls := C.isOpenEmbedding_collar.continuous.comp
    ((C.isOpenEmbedding_window.continuous.comp (continuous_fst.prodMk continuous_const)).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hinj : ∀ (u : Ioo (-1 : ℝ) 1) (p p' : P.rim φ × Icc (0 : ℝ) τ),
      C.collar (C.window (p.1, u), lev p.2) = C.collar (C.window (p'.1, u), lev p'.2) → p = p' :=
    fun u p p' h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_collar.injective h)
      exact Prod.ext (Prod.ext_iff.1 (C.isOpenEmbedding_window.injective h1)).1
        (Subtype.ext (congrArg (fun v : Ioo (-1 : ℝ) 1 => v.1) h2))
  have hLh : ∀ (u : Ioo (-1 : ℝ) 1) (p : P.rim φ × Icc (0 : ℝ) τ),
      P.height (C.collar (C.window (p.1, u), lev p.2)) = C.depth * p.2 :=
    fun u p => C.height_collar _ _
  -- the low part of the copy
  have hLw : ∀ p, Lw p ∈ sheetq ∧ 0 ≤ σ * (φ (Lw p)).im := fun p => by
    refine ⟨(hB.mem_sheet_window_iff hφ p.1 (t := lev p.2) p.2.2.1).2 ?_, ?_⟩
    · rw [C.wallAt_eq (hτ.1.2 p.2.2.2), habs, abs_of_pos hW0]
    · rw [C.apply_collar p.1 sW (lev p.2) p.2.2.1, C.im_window, mul_left_comm, ← mul_assoc σ σ,
        hσσ, one_mul]
      exact (mul_pos C.width_pos hW0).le
  have hlow : ∀ y, y ∈ sheetq → 0 ≤ σ * (φ y).im → P.height y ≤ c → ∃ p, Lw p = y :=
    fun y hy hσy hle => by
      obtain ⟨l, s, t, ht, hs, rfl⟩ := hB.exists_eq_wall hφ hy (by linarith)
      rw [C.height_collar] at hle
      rw [C.wallAt_eq hle] at hs
      rw [C.apply_collar l s t ht, C.im_window, mul_left_comm] at hσy
      have hs' : σ * s.1 = W := by
        rw [show W = |s.1| from hs.symm, ← habs s.1,
          abs_of_nonneg (nonneg_of_mul_nonneg_right hσy C.width_pos)]
      refine ⟨(l, ⟨t.1, ht, hτ.1.1 hle⟩), congrArg (fun u => C.collar (C.window (l, u), t)) ?_⟩
      exact Subtype.ext (by rw [show sW.1 = σ * W from rfl, ← hs', ← mul_assoc, hσσ, one_mul])
  -- the part above the small height
  have hEh : ∀ z, P.height z.1 = c ↔ P.height (E z).1 = c := fun z => by
    obtain ⟨⟨l, s⟩, hp, hpl⟩ := hE z
    rw [← hp, ← show l.1 = (E z).1 from hpl]
    rcases lt_or_ge (P.height l.1) C.depth with h | h
    · rw [C.height_sheetBand_eq l s h]
    · have := C.depth_le_height_sheetBand l s h
      exact iff_of_false (by intro h'; linarith) (by intro h'; linarith)
  let topw : P.rim φ →
      {z // P.cutHeight φ ε z = 0 ∧ c ≤ P.height z ∧ 0 ≤ σ * (φ z).im} := fun l =>
    ⟨Lw (l, top), sub_eq_zero.2 (by
      have h := (hsheetq.1 (hLw (l, top)).1).2
      rwa [max_eq_left ((hLh _ (l, top)).trans (hτ.2.2 rfl)).ge] at h),
      ((hLh _ (l, top)).trans (hτ.2.2 rfl)).ge, (hLw _).2⟩
  have hμ : ∀ l, ∃ m, Ls (m, top) = (E (topw l)).1 := fun l => by
    have h1 : P.height (E (topw l)).1 = c :=
      (hEh _).1 ((hLh _ (l, top)).trans (hτ.2.2 rfl))
    obtain ⟨m, t, ht, hm⟩ := C.exists_eq_collar_window_zero (E (topw l)).2.1 (by linarith)
    refine ⟨m, (congrArg (fun u => C.collar (C.window (m, ⟨0, _⟩), u)) ?_).trans hm⟩
    rw [← hm, C.height_collar, hτ.2] at h1
    exact Subtype.ext h1.symm
  choose μ hμ using hμ
  have : CompactSpace (P.rim φ) := isCompact_iff_compactSpace.1 hφ.isCompact_rim
  have hJe : IsEmbedding fun m => Ls (m, top) :=
    ((hLsc.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding fun m m' h =>
      congrArg Prod.fst (hinj _ (m, top) (m', top) h)).isEmbedding
  have hμc : Continuous μ := by
    refine hJe.continuous_iff.2 ?_
    simp only [Function.comp_def, hμ]
    exact continuous_subtype_val.comp (E.continuous.comp
      ((hLwc.comp (continuous_id.prodMk continuous_const)).subtype_mk _))
  have hμs : Surjective μ := fun m => by
    have h1 : P.height (Ls (m, top)) = c := (hLh _ (m, top)).trans (hτ.2.2 rfl)
    let x : {z // z ∈ P.sheet φ ∧ c ≤ P.height z} :=
      ⟨Ls (m, top), C.collar_window_zero_mem_sheet m hτ0, h1.ge⟩
    have hz : P.height (E.symm x).1 = c := (hEh _).2 (by rw [E.apply_symm_apply]; exact h1)
    obtain ⟨⟨l, t⟩, hl⟩ := hlow _ (hsheetq.2 ⟨hc.le.trans (E.symm x).2.2.1, by
      rw [max_eq_left (E.symm x).2.2.1]; exact sub_eq_zero.1 (E.symm x).2.1⟩)
      (E.symm x).2.2.2 hz.le
    obtain rfl : t = top := Subtype.ext (hτ.2.1 (by rw [← hLh sW (l, t), ← hz, ← hl]))
    refine ⟨l, hJe.injective ?_⟩
    show Ls (μ l, top) = Ls (m, top)
    rw [hμ, show topw l = E.symm x from Subtype.ext hl, E.apply_symm_apply]
  have hμi : Injective μ := fun l l' h => by
    have h' : E (topw l) = E (topw l') := Subtype.ext (by rw [← hμ, ← hμ, h])
    exact congrArg Prod.fst (hinj sW (l, top) (l', top) (congrArg Subtype.val (E.injective h')))
  -- copy and sheet are one quotient of the two parts
  let A := {z // P.cutHeight φ ε z = 0 ∧ c ≤ P.height z ∧ 0 ≤ σ * (φ z).im}
  set T := P.cornerCopy φ c ε e
  let q₁ : A ⊕ (P.rim φ × Icc (0 : ℝ) τ) → T := Sum.elim
    (fun z => ⟨z.1, hsheetq.2 ⟨hc.le.trans z.2.2.1, by
      rw [max_eq_left z.2.2.1]; exact sub_eq_zero.1 z.2.1⟩, z.2.2.2⟩)
    fun p => ⟨Lw p, hLw p⟩
  let q₂ : A ⊕ (P.rim φ × Icc (0 : ℝ) τ) → P.sheet φ := Sum.elim
    (fun z => ⟨(E z).1, (E z).2.1⟩)
    fun p => ⟨Ls (μ p.1, p.2), C.collar_window_zero_mem_sheet _ p.2.2.1⟩
  have hq₁c : Continuous q₁ := continuous_sum_dom.2
    ⟨continuous_subtype_val.subtype_mk _, hLwc.subtype_mk _⟩
  have hq₂c : Continuous q₂ := continuous_sum_dom.2
    ⟨(continuous_subtype_val.comp E.continuous).subtype_mk _,
      (hLsc.comp ((hμc.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩
  have hq₁s : Surjective q₁ := fun y => by
    rcases le_total c (P.height y.1) with h | h
    · refine ⟨Sum.inl ⟨y.1, sub_eq_zero.2 ?_, h, y.2.2⟩, rfl⟩
      have := (hsheetq.1 y.2.1).2
      rwa [max_eq_left h] at this
    · obtain ⟨p, hp⟩ := hlow y.1 y.2.1 y.2.2 h
      exact ⟨Sum.inr p, Subtype.ext hp⟩
  have hq₂s : Surjective q₂ := fun x => by
    rcases le_total c (P.height x.1) with h | h
    · exact ⟨Sum.inl (E.symm ⟨x.1, x.2, h⟩), Subtype.ext (by simp [q₂])⟩
    · obtain ⟨m, t, ht, hm⟩ := C.exists_eq_collar_window_zero x.2 (by linarith)
      obtain ⟨l, rfl⟩ := hμs m
      rw [← hm, C.height_collar] at h
      exact ⟨Sum.inr (l, ⟨t.1, ht, hτ.1.1 h⟩), Subtype.ext hm⟩
  have hmix : ∀ (z : A) p, z.1 = Lw p ↔ (E z).1 = Ls (μ p.1, p.2) := fun z ⟨l, t⟩ => by
    constructor
    · intro h
      have h' : c ≤ P.height z.1 := z.2.2.1
      rw [h, show P.height (Lw (l, t)) = C.depth * t from hLh sW (l, t)] at h'
      obtain rfl : t = top := Subtype.ext (hτ.2.1 (le_antisymm (hτ.1.2 t.2.2) h'))
      rw [hμ, show topw l = z from Subtype.ext h.symm]
    · intro h
      have h' : c ≤ P.height (E z).1 := (E z).2.2
      rw [h, show P.height (Ls (μ l, t)) = C.depth * t from hLh _ (μ l, t)] at h'
      obtain rfl : t = top := Subtype.ext (hτ.2.1 (le_antisymm (hτ.1.2 t.2.2) h'))
      rw [hμ] at h
      exact congrArg Subtype.val (E.injective (Subtype.ext h))
  have hfib : ∀ a b, q₁ a = q₁ b ↔ q₂ a = q₂ b := by
    rintro (z | p) (z' | p') <;> refine Subtype.ext_iff.trans (Iff.trans ?_ Subtype.ext_iff.symm)
      <;> simp only [q₁, q₂, Sum.elim_inl, Sum.elim_inr]
    · exact ⟨fun h => congrArg (fun v => (E v).1) (Subtype.ext h),
        fun h => congrArg Subtype.val (E.injective (Subtype.ext h))⟩
    · exact hmix z p'
    · exact eq_comm.trans ((hmix z' p).trans eq_comm)
    · refine ⟨fun h => by rw [hinj sW p p' h], fun h => ?_⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj _ (μ p.1, p.2) (μ p'.1, p'.2) h)
      exact congrArg Lw (Prod.ext (hμi h1) h2)
  have : CompactSpace A := by
    have hclosed : IsClosed {z | P.cutHeight φ ε z = 0 ∧ c ≤ P.height z ∧ 0 ≤ σ * (φ z).im} :=
      (isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const).inter
        ((isClosed_le continuous_const P.continuous_height).inter (isClosed_le continuous_const
          (continuous_const.mul (Complex.continuous_im.comp hφ.contMDiff.continuous))))
    exact isCompact_iff_compactSpace.1 (P.isCompact_side.of_isClosed_subset hclosed
      fun z hz => (hc.le.trans hz.2.1 : (0 : ℝ) ≤ P.height z))
  have : CompactSpace T := ⟨by
    rw [← hq₁s.range_eq]
    exact isCompact_range hq₁c⟩
  let f : T → P.sheet φ := fun y => q₂ (surjInv hq₁s y)
  have hf : ∀ a, f (q₁ a) = q₂ a := fun a => (hfib _ _).1 (surjInv_eq hq₁s _)
  have hfc : Continuous f :=
    (hq₁c.isClosedMap.isQuotientMap hq₁c hq₁s).continuous_iff.2 (hq₂c.congr fun a => (hf a).symm)
  have hfb : Bijective f := by
    refine ⟨fun y y' h => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := hq₁s y
      obtain ⟨b, rfl⟩ := hq₁s y'
      exact (hfib a b).2 (by rwa [hf, hf] at h)
    · obtain ⟨a, rfl⟩ := hq₂s x
      exact ⟨q₁ a, hf a⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc,
    fun y => ?_, fun y l s hl => ?_⟩
  · obtain ⟨a, rfl⟩ := hq₁s y
    show _ ↔ (f (q₁ a)).1 ∈ P.edge
    rw [hf]
    cases a with
    | inl z =>
      refine iff_of_false (fun h => ?_) fun h => ?_
      · linarith [z.2.2.1, (show P.height z.1 = 0 from h)]
      · linarith [(E z).2.2, (show P.height (E z).1 = 0 from h)]
    | inr p =>
      show P.height (Lw p) = 0 ↔ P.height (Ls (μ p.1, p.2)) = 0
      rw [show P.height (Lw p) = _ from hLh sW p,
        show P.height (Ls (μ p.1, p.2)) = _ from hLh _ (μ p.1, p.2)]
  -- a seam point goes into the component of its point of the rim
  show (f y).1 ∈ _
  obtain ⟨a, rfl⟩ := hq₁s y
  rw [hf]
  have hy0 : P.height (q₁ a).1 = 0 := hl ▸ (C.window (l, s)).2
  cases a with
  | inl z => linarith [z.2.2.1, (show P.height z.1 = 0 from hy0)]
  | inr p =>
    obtain ⟨l', t⟩ := p
    rw [show (q₁ (Sum.inr (l', t))).1 = Lw (l', t) from rfl, hLh, mul_eq_zero,
      or_iff_right hd.ne'] at hy0
    obtain rfl : t = ⟨0, le_rfl, hτ0⟩ := Subtype.ext hy0
    have hl' : C.window (l, s) = C.window (l', sW) :=
      Subtype.ext (hl.trans (C.collar_zero _))
    obtain rfl : l = l' := (Prod.ext_iff.1 (C.isOpenEmbedding_window.injective hl')).1
    have hline : ∀ m, Ls (m, top) ∈ connectedComponentIn (P.sheet φ) m.1 := fun m => by
      have : PreconnectedSpace (Icc (0 : ℝ) τ) :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
      exact (isPreconnected_range (hLsc.comp (continuous_const.prodMk continuous_id)
        : Continuous fun t => Ls (m, t))).subset_connectedComponentIn
        ⟨⟨0, le_rfl, hτ0⟩, (C.collar_zero _).trans (C.window_zero m)⟩
        (range_subset_iff.2 fun t => C.collar_window_zero_mem_sheet m t.2.1) (mem_range_self top)
    show Ls (μ l, ⟨0, le_rfl, hτ0⟩) ∈ _
    rw [show Ls (μ l, ⟨0, le_rfl, hτ0⟩) = (μ l).1 from (C.collar_zero _).trans (C.window_zero _)]
    -- the foot moves from the rim to the top of the wall
    let z : Icc (0 : ℝ) 1 → N := fun u => C.collar (C.window (l, ⟨u.1 * (σ * W), abs_lt.1 (by
      rw [abs_mul, habs, abs_of_pos hW0, abs_of_nonneg u.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left hW0.le u.2.2) (by linarith))⟩), lev top)
    have hzc : Continuous z := C.isOpenEmbedding_collar.continuous.comp
      ((C.isOpenEmbedding_window.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.mul continuous_const).subtype_mk _))).prodMk continuous_const)
    have hzh : ∀ u, P.height (z u) = c := fun u => (C.height_collar _ _).trans (hτ.2.2 rfl)
    have hzp : ∀ u, ∃ p, C.sheetBand p = z u := fun u => by
      refine C.mem_range_sheetBand _ (by rw [hzh]; exact hc) ?_ ?_ <;>
        rw [show z u = C.collar _ from rfl, C.apply_collar l _ _ hτ0]
      · rw [C.im_window, abs_mul, abs_of_pos C.width_pos]
        refine mul_lt_of_lt_one_right C.width_pos (abs_lt.2 ?_)
        exact (Subtype.mem _ : _ ∈ Ioo (-1 : ℝ) 1)
      · exact C.re_window_pos _ _
    choose p hp using hzp
    have hpc : Continuous p := C.isOpenEmbedding_sheetBand.isEmbedding.continuous_iff.2
      (hzc.congr fun u => (hp u).symm)
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
    have hpath := (isPreconnected_range
      (continuous_subtype_val.comp hpc.fst : Continuous fun u => (p u).1.1))
    have hz0 : z ⟨0, le_rfl, zero_le_one⟩ = Ls (l, top) :=
      congrArg (fun u => C.collar (C.window (l, u), lev top)) (Subtype.ext (zero_mul _))
    have hz1 : z ⟨1, zero_le_one, le_rfl⟩ = Lw (l, top) :=
      congrArg (fun u => C.collar (C.window (l, u), lev top)) (Subtype.ext (one_mul _))
    have h0 : (p ⟨0, le_rfl, zero_le_one⟩).1.1 = Ls (l, top) := by
      let x : {l // l ∈ P.sheet φ ∧ 0 < P.height l} := ⟨Ls (l, top),
        C.collar_window_zero_mem_sheet l hτ0, by
          rw [show P.height (Ls (l, top)) = c from (hLh _ (l, top)).trans (hτ.2.2 rfl)]
          exact hc⟩
      exact congrArg (fun v => v.1.1) (C.isOpenEmbedding_sheetBand.injective
        ((hp _).trans (hz0.trans (C.sheetBand_zero x).symm)))
    have h1 : (p ⟨1, zero_le_one, le_rfl⟩).1.1 = Ls (μ l, top) := by
      obtain ⟨p', hp', hpl⟩ := hE (topw l)
      rw [hμ, ← hpl]
      exact congrArg (fun v => v.1.1) (C.isOpenEmbedding_sheetBand.injective
        ((hp _).trans (hz1.trans hp'.symm)))
    have hchain : Ls (μ l, top) ∈ connectedComponentIn (P.sheet φ) (Ls (l, top)) :=
      hpath.subset_connectedComponentIn ⟨_, h0⟩
        (range_subset_iff.2 fun u => (p u).1.2.1) ⟨_, h1⟩
    rw [connectedComponentIn_eq (hline l), connectedComponentIn_eq hchain,
      ← connectedComponentIn_eq (hline (μ l))]
    exact mem_connectedComponentIn ⟨(μ l).2.1.ge, (μ l).2.2⟩

/-- Without the edge a component of the sheet is connected, and it lies in the closure of that. -/
theorem isPreconnected_component_diff_edge (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.sheet φ) :
    IsPreconnected (connectedComponentIn (P.sheet φ) x \ P.edge) ∧
      connectedComponentIn (P.sheet φ) x ⊆
        closure (connectedComponentIn (P.sheet φ) x \ P.edge) := by
  obtain ⟨D, hD, hDp⟩ := hB.exists_raise hφ
  set K := connectedComponentIn (P.sheet φ) x
  have hside : ∀ {y}, y ∈ P.sheet φ → y ∈ (P.cornerCut φ c ε true).side := fun {y} hy =>
    ⟨hy.1, by simp [cutGauge, hy.2, hB.width_pos.le]⟩
  have h01 : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {y}, y ∈ K → D (t, y) ∈ K ∧
      (P.height (D (t, y)) = 0 → D (t, y) = y) := fun {t} ht {y} hy => by
    have hys := connectedComponentIn_subset _ _ hy
    refine ⟨?_, (hDp t ht y (hside hys)).2.2.2.1⟩
    rw [show K = connectedComponentIn (P.sheet φ) y from connectedComponentIn_eq hy]
    refine (isPreconnected_Icc.image (fun t => D (t, y))
      (hD.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, hside hys⟩)
      ).subset_connectedComponentIn ⟨0, by norm_num, (hDp 0 (by norm_num) y (hside hys)).2.2.2.2.1⟩
      ?_ ⟨t, ht, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(hDp s hs y (hside hys)).1, (hDp s hs y (hside hys)).2.1.trans hys.2⟩
  have htop : ∀ {y}, y ∈ K → D (1, y) ∉ P.edge := fun {y} hy h => by
    linarith [(hDp 1 (by norm_num) y (hside (connectedComponentIn_subset _ _ hy))).2.2.2.2.2.1,
      hB.height_pos, (show P.height (D (1, y)) = 0 from h)]
  refine ⟨isPreconnected_of_forall (D (1, x)) fun y hy => ?_, fun y hy => ?_⟩
  · refine ⟨(fun t => D (t, y)) '' Icc 0 1 ∪ (fun v => D (1, v)) '' K, union_subset ?_ ?_,
      Or.inr ⟨x, mem_connectedComponentIn hx, rfl⟩,
      Or.inl ⟨0, by norm_num, (hDp 0 (by norm_num) y
        (hside (connectedComponentIn_subset _ _ hy.1))).2.2.2.2.1⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨(h01 ht hy.1).1, fun h => hy.2 ((h01 ht hy.1).2 h ▸ h)⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨(h01 (by norm_num) hv).1, htop hv⟩
    · exact IsPreconnected.union (D (1, y)) ⟨1, by norm_num, rfl⟩ ⟨y, hy.1, rfl⟩
        (isPreconnected_Icc.image _ (hD.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hs, hside (connectedComponentIn_subset _ _ hy.1)⟩))
        (isPreconnected_connectedComponentIn.image _
          (hD.comp (continuousOn_const.prodMk continuousOn_id)
            fun v hv => ⟨by norm_num, hside (connectedComponentIn_subset _ _ hv)⟩))
  · by_contra hcl
    obtain ⟨_, ⟨t, ht, rfl⟩, h1, h2⟩ := isPreconnected_Icc.image (fun t => D (t, y))
      (hD.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs => ⟨hs, hside (connectedComponentIn_subset _ _ hy)⟩)
      (closure (K \ P.edge))ᶜ {v | P.height v ≠ 0} isClosed_closure.isOpen_compl
      (isOpen_ne_fun P.continuous_height continuous_const)
      (by
        rintro _ ⟨t, ht, rfl⟩
        by_cases h : P.height (D (t, y)) = 0
        · refine Or.inl ?_
          show D (t, y) ∈ _
          rw [(h01 ht hy).2 h]
          exact hcl
        · exact Or.inr h)
      ⟨y, ⟨0, by norm_num, (hDp 0 (by norm_num) y
        (hside (connectedComponentIn_subset _ _ hy))).2.2.2.2.1⟩, hcl⟩
      ⟨D (1, y), ⟨1, by norm_num, rfl⟩, fun h => htop hy h⟩
    exact h1 (subset_closure ⟨(h01 ht hy).1, h2⟩)

end Bounds.IsThin

end CutCollar

end Canon.Sutured

end
