/-
The cut manifold and its sides, seen in the piece.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.KnotFloer.Proofs.Fibred.SheetTube
import Canon.Lemmas.Links5.Proofs.SuturedCut.Picture
import Canon.Sutured.DecomposingSurface

/-!
# The cut manifold in the piece

A product neighbourhood of the sheet is given in terms of the sheet map and the height.  Its
complement is the cut with corners, and the two copies of the sheet are the parts of its edge on
which the imaginary part of the sheet map is negative and positive.

## Main results

* `Links5.SuturedCut.diff_eq_upper`
* `Links5.SuturedCut.image_cut`, `Links5.SuturedCut.image_side`
-/

open scoped Manifold ContDiff
open Set Function Sutured Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- **The part of the edge above the new sutures.**  What is left of `R₊`, together with the side of
the sheet where `u` is negative, outside the old annuli and the band about the corners. -/
theorem diff_eq_upper {N : Type*} {h s u g : N → ℝ} {m : ℝ → ℝ} {ε δ : ℝ} (hm : StrictMono m)
    (hm0 : 0 < m 0) (hε : 0 < ε) (hδ : 0 < δ)
    (hu : ∀ x ∈ cornerEdge h g m ε, m 0 * g x ≤ 4 * ε → u x ≠ 0) :
    ({x | h x = 0 ∧ δ ≤ s x} ∩ cornerCut h g m ε ∪
          {x | 0 ≤ h x ∧ u x < 0 ∧ g x * m (h x) = ε}) \
        ({x | h x = 0 ∧ |s x| ≤ δ} ∩ cornerCut h g m ε ∪ cornerBand h s u g m ε δ) =
      upper s u g (m 0) ε δ ∩ cornerEdge h g m ε := by
  have key : ∀ x ∈ cornerEdge h g m ε, (x ∈ ({x | h x = 0 ∧ δ ≤ s x} ∩ cornerCut h g m ε ∪
          {x | 0 ≤ h x ∧ u x < 0 ∧ g x * m (h x) = ε}) \
        ({x | h x = 0 ∧ |s x| ≤ δ} ∩ cornerCut h g m ε ∪ cornerBand h s u g m ε δ) ↔
      x ∈ upper s u g (m 0) ε δ) := by
    intro x hx
    have hux := hu x hx
    have hcut := hx.1
    simp only [mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq, cornerBand, upper, hx, hcut,
      and_true, true_and, abs_le]
    rcases eq_or_lt_of_le hcut.1 with h0 | h0
    · have hg : ε ≤ m 0 * g x := by simpa only [← h0, mul_comm] using hcut.2
      have hg' : g x * m (h x) = m 0 * g x := by rw [← h0, mul_comm]
      rw [hg', ← h0]
      constructor
      · rintro ⟨h1, h2⟩
        refine Or.inl ⟨?_, fun h3 => h2 (Or.inr ⟨by linarith, h3.2, Or.inr ⟨h3.1, ?_⟩⟩)⟩
        · by_contra hs
          have hs' : s x < -δ := not_le.1 fun h => h2 (Or.inl ⟨rfl, h, not_lt.1 hs⟩)
          rcases h1 with h1 | h1
          · linarith [h1.2]
          · exact h2 (Or.inr ⟨by linarith, by linarith [h1.2.2], Or.inl ⟨h1.2.1, hs'.le⟩⟩)
        · rcases h1 with h1 | h1
          exacts [h1.2, absurd h1.2.1 h3.1.not_gt]
      · rintro (⟨h1, h2⟩ | ⟨-, h, -⟩)
        · refine ⟨Or.inl ⟨rfl, h1.le⟩, ?_⟩
          rintro (h | ⟨-, h, h' | h'⟩)
          · linarith [h.2.2]
          · linarith [h'.2]
          · exact h2 ⟨h'.1, h⟩
        · exact absurd hg (not_le.2 h)
    · have hg : g x * m (h x) = ε := hx.2.resolve_left h0.ne'
      have hmh : m 0 < m (h x) := hm h0
      have hgp : 0 < g x := pos_of_mul_pos_left (hg ▸ hε) (hm0.trans hmh).le
      have hlt : m 0 * g x < ε := by
        rw [← hg, mul_comm (g x)]
        exact mul_lt_mul_of_pos_right hmh hgp
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1.1 h0.ne'
        · refine Or.inr ⟨h1.2.1, hlt, ?_⟩
          by_contra! h3
          exact h2 (Or.inr ⟨h3.2, by linarith, Or.inl ⟨h1.2.1, h3.1⟩⟩)
      · intro h
        have hun : u x < 0 := h.elim (fun h => lt_of_le_of_ne
          (not_lt.1 fun h' => h.2 ⟨h', by linarith⟩) (hux (by linarith))) fun h => h.1
        refine ⟨Or.inr ⟨h0.le, hun, hg⟩, ?_⟩
        rintro (h' | ⟨h1, -, h' | h'⟩)
        · exact h0.ne' h'.1
        · rcases h with h | ⟨-, -, h | h⟩ <;> linarith [h'.2]
        · exact absurd hun h'.1.not_gt
  ext x
  constructor
  · intro hx
    have hxe : x ∈ cornerEdge h g m ε := by
      rcases hx.1 with h' | h'
      · exact ⟨h'.2, Or.inl h'.1.1⟩
      · exact ⟨⟨h'.1, h'.2.2.ge⟩, Or.inr h'.2.2⟩
    exact ⟨(key x hxe).1 hx, hxe⟩
  · exact fun hx => (key x hx.2).2 hx.1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {P : Piece N} {φ : N → ℂ} {S : DecomposingSurface γ} {e : M → N}
  {m : ℝ → ℝ} {ε : ℝ}

/-- The product neighbourhood of the surface is `|u| * k ≤ √ε` for the imaginary part `u` of the
sheet map and `k ^ 2 = 2 * m height / (1 + re φ)`. -/
def IsSheetTube (S : DecomposingSurface γ) (P : Piece N) (φ : N → ℂ) (e : M → N) (m : ℝ → ℝ)
    (ε : ℝ) : Prop :=
  ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x, x ∈ S.tube '' {p | p.2 = t} ↔
    0 < (φ (e x)).re ∧ |(φ (e x)).im| ≤ 1 / 2 ∧
      (φ (e x)).im * √(2 * m (P.height (e x)) / (1 + (φ (e x)).re)) = √ε * t

section Gauge

omit [IsManifold (𝓡 3) ∞ N]

/-- Over the piece the gauge is given by the real part. -/
theorem cutGauge_eq (hφ : P.IsSheet φ) {y : N} (hy : 0 ≤ P.height y) :
    Piece.cutGauge φ y = 2 - 2 * (φ y).re ∧ (φ y).re ^ 2 + (φ y).im ^ 2 = 1 := by
  have h1 : (φ y).re ^ 2 + (φ y).im ^ 2 = 1 := by
    have := Complex.sq_norm (φ y)
    rw [hφ.norm_eq_one y hy, Complex.normSq_apply] at this
    linarith
  refine ⟨?_, h1⟩
  simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linarith

/-- The square of the coordinate across the sheet. -/
theorem sq_sheetCoordinate (hφ : P.IsSheet φ) {y : N} (hy : 0 ≤ P.height y) (hm : StrictMono m)
    (hm0 : 0 < m 0) (hre : 0 < (φ y).re) :
    ((φ y).im * √(2 * m (P.height y) / (1 + (φ y).re))) ^ 2 =
      Piece.cutGauge φ y * m (P.height y) := by
  obtain ⟨hg, h1⟩ := cutGauge_eq hφ hy
  have hmh : 0 < m (P.height y) := hm0.trans_le (hm.monotone hy)
  rw [mul_pow, Real.sq_sqrt (by positivity), hg,
    show (φ y).im ^ 2 = (1 - (φ y).re) * (1 + (φ y).re) by linarith]
  field_simp

/-- Near the sheet the value of the sheet map is near one. -/
theorem near_one (hφ : P.IsSheet φ) {y : N} (hy : 0 ≤ P.height y) (hm : StrictMono m)
    (hε : 0 < ε) (hεm : 4 * ε < m 0) (h : Piece.cutGauge φ y * m (P.height y) ≤ ε) :
    0 < (φ y).re ∧ |(φ y).im| ≤ 1 / 2 := by
  obtain ⟨hg, h1⟩ := cutGauge_eq hφ hy
  have hmh : 4 * ε < m (P.height y) := hεm.trans_le (hm.monotone hy)
  have hg4 : Piece.cutGauge φ y < 1 / 4 := by
    by_contra hlt
    nlinarith [not_lt.1 hlt]
  have hle : (φ y).re ≤ 1 := by nlinarith [sq_nonneg (φ y).im]
  refine ⟨by linarith, abs_le_of_sq_le_sq ?_ (by norm_num)⟩
  nlinarith

end Gauge

/-- **The cut manifold** is the cut with corners. -/
theorem image_cut (hφ : P.IsSheet φ) (he : γ.IsSideCopy oN P.height P.sign e)
    (hS : IsSheetTube S P φ e m ε) (hm : StrictMono m) (hε : 0 < ε) (hεm : 4 * ε < m 0) :
    e '' S.cut = cornerCut P.height (Piece.cutGauge φ) m ε := by
  have hm0 : 0 < m 0 := by linarith
  have hmem : ∀ x, x ∈ S.cut ↔ ε ≤ Piece.cutGauge φ (e x) * m (P.height (e x)) := by
    intro x
    have hx : 0 ≤ P.height (e x) := he.range_eq.subset (mem_range_self x)
    rw [DecomposingSurface.cut, mem_compl_iff, not_iff_comm, not_le]
    constructor
    · intro h
      obtain ⟨hre, him⟩ := near_one hφ hx hm hε hεm h.le
      have hsq := sq_sheetCoordinate hφ hx hm hm0 hre
      set a := (φ (e x)).im * √(2 * m (P.height (e x)) / (1 + (φ (e x)).re)) with ha
      have hs : 0 < √ε := Real.sqrt_pos.2 hε
      have habs : |a| < √ε := abs_lt_of_sq_lt_sq (by rw [hsq, Real.sq_sqrt hε.le]; exact h) hs.le
      have ht : a / √ε ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, ← abs_lt, abs_div, abs_of_pos hs]
        exact (div_lt_one hs).2 habs
      obtain ⟨p, hp, hpx⟩ := (hS _ (Ioo_subset_Icc_self ht) x).2
        ⟨hre, him, by rw [← ha, mul_div_cancel₀ _ hs.ne']⟩
      exact ⟨p, by rwa [mem_ofPred_eq, show p.2 = _ from hp], hpx⟩
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨hre, -, h⟩ := (hS p.2 (Ioo_subset_Icc_self hp) x).1 ⟨p, rfl, hpx⟩
      rw [← sq_sheetCoordinate hφ hx hm hm0 hre, h, mul_pow, Real.sq_sqrt hε.le]
      have : p.2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2 hp)
      nlinarith
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨he.range_eq.subset (mem_range_self x), (hmem x).1 hx⟩
  · intro hy
    obtain ⟨x, rfl⟩ := he.range_eq.superset hy.1
    exact mem_image_of_mem e ((hmem x).2 hy.2)

/-- **The copies of the sheet.** -/
theorem image_side (hφ : P.IsSheet φ) (he : γ.IsSideCopy oN P.height P.sign e)
    (hS : IsSheetTube S P φ e m ε) (hm : StrictMono m) (hε : 0 < ε) (hεm : 4 * ε < m 0) :
    e '' S.side 1 = {x | 0 ≤ P.height x ∧ (φ x).im < 0 ∧
        Piece.cutGauge φ x * m (P.height x) = ε} ∧
      e '' S.side (-1) = {x | 0 ≤ P.height x ∧ 0 < (φ x).im ∧
        Piece.cutGauge φ x * m (P.height x) = ε} := by
  have hm0 : 0 < m 0 := by linarith
  have hs : 0 < √ε := Real.sqrt_pos.2 hε
  have hmem : ∀ t : ℝ, t ^ 2 = 1 → ∀ x, x ∈ S.tube '' {p | p.2 = t} ↔
      0 < (φ (e x)).im * t ∧ Piece.cutGauge φ (e x) * m (P.height (e x)) = ε := by
    intro t ht x
    have hx : 0 ≤ P.height (e x) := he.range_eq.subset (mem_range_self x)
    rw [hS t (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht.le)) x]
    constructor
    · rintro ⟨hre, -, h⟩
      refine ⟨?_, by rw [← sq_sheetCoordinate hφ hx hm hm0 hre, h, mul_pow, Real.sq_sqrt hε.le, ht,
        mul_one]⟩
      refine pos_of_mul_pos_left (b := √(2 * m (P.height (e x)) / (1 + (φ (e x)).re))) ?_
        (Real.sqrt_nonneg _)
      rw [mul_right_comm, h, mul_assoc, ← sq, ht, mul_one]
      exact hs
    · rintro ⟨hpos, h⟩
      obtain ⟨hre, him⟩ := near_one hφ hx hm hε hεm h.le
      refine ⟨hre, him, ?_⟩
      have hsq := sq_sheetCoordinate hφ hx hm hm0 hre
      set k := √(2 * m (P.height (e x)) / (1 + (φ (e x)).re))
      have hk : 0 ≤ (φ (e x)).im * k * t := by
        rw [mul_right_comm]
        exact mul_nonneg hpos.le (Real.sqrt_nonneg _)
      have h1 : (φ (e x)).im * k * t = √ε := by
        rw [← Real.sqrt_sq hk, mul_pow, hsq, h, ht, mul_one]
      rw [← h1, mul_assoc _ t t, ← sq, ht, mul_one]
  have himg : ∀ (A : Set M) (B : N → Prop), (∀ x, x ∈ A ↔ B (e x)) →
      e '' A = {y | 0 ≤ P.height y ∧ B y} := fun A B h => by
    rw [show A = e ⁻¹' {y | B y} from ext h, image_preimage_eq_inter_range, he.range_eq, inter_comm]
    rfl
  constructor
  · refine himg _ (fun y => (φ y).im < 0 ∧ _ = ε) fun x => ?_
    rw [DecomposingSurface.side, Units.val_one, Int.cast_one, hmem (-1) (by norm_num)]
    simp
  · refine himg _ (fun y => 0 < (φ y).im ∧ _ = ε) fun x => ?_
    rw [DecomposingSurface.side, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_neg,
      hmem 1 (by norm_num), mul_one]

end Links5.SuturedCut

end
