/-
A copy of `R(γ)` that is properly embedded.
-/
import Canon.Lemmas.Sutured.Taut.Squeeze
import Canon.Lemmas.Sutured.Taut.SurfaceR
import Canon.Lemmas.TopManifold.ProdSlice
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# The surface `R(γ)` pushed into the manifold

The surface `R(γ)` lies in the boundary of a sutured manifold.  Pushed into the manifold, with its
boundary fixed, it is properly embedded.  In a collar of the boundary, with the depth `s ≥ 0`, let
`q` be the function on the boundary which is `2 - |t|` at the position `t` of an annulus with
`|t| ≤ 2`, zero in the rest of `R(γ)`, and large on the tori.  Then `R(γ)` is the part `q ≤ 1` of
the boundary and the pushed surface is the level `s + q = 1`.  The levels near it are parallel to
it.

## Main results

* `Sutured.SuturedManifold.exists_pushed_surfaceR`
-/

open scoped Manifold ContDiff
open Filter Function Set TopManifold Topology unitInterval

noncomputable section

namespace Sutured

/-- The motion of the line that scales the distance to `±2` by `l` near the edges `±1`. -/
def gapMotion (l t : ℝ) : ℝ := t + (1 - l) * (max (-1) (min 1 (2 * t)) * max 0 (2 - |t|))

theorem continuous_gapMotion : Continuous (uncurry gapMotion) := by
  unfold gapMotion uncurry
  fun_prop

theorem gapMotion_of_le {l t : ℝ} (h : 2 ≤ |t|) : gapMotion l t = t := by
  rw [gapMotion, max_eq_left (b := 2 - |t|) (by linarith), mul_zero, mul_zero, add_zero]

theorem gapMotion_neg (l t : ℝ) : gapMotion l (-t) = -gapMotion l t := by
  have h : max (-1) (min 1 (2 * -t)) = -max (-1) (min 1 (2 * t)) := by
    simp only [max_def, min_def]
    split_ifs <;> linarith
  rw [gapMotion, gapMotion, abs_neg, h]
  ring

theorem gapMotion_of_half_le (l : ℝ) {t : ℝ} (h : 1 / 2 ≤ t) :
    gapMotion l t = t + (1 - l) * max 0 (2 - t) := by
  rw [gapMotion, min_eq_left (by linarith), max_eq_right (by norm_num), one_mul,
    abs_of_nonneg (by linarith)]

/-- The motion scales the distance to `±2`, and the inverse scale gives the inverse motion. -/
theorem gapMotion_spec {l t : ℝ} (hl : 0 < l) (ht : max 0 (2 - |t|) ≤ 3 / 2)
    (hlt : l * max 0 (2 - |t|) ≤ 3 / 2) :
    max 0 (2 - |gapMotion l t|) = l * max 0 (2 - |t|) ∧ gapMotion l⁻¹ (gapMotion l t) = t := by
  have key : ∀ t : ℝ, 0 ≤ t → max 0 (2 - t) ≤ 3 / 2 → l * max 0 (2 - t) ≤ 3 / 2 →
      1 / 2 ≤ gapMotion l t ∧ max 0 (2 - gapMotion l t) = l * max 0 (2 - t) ∧
        gapMotion l⁻¹ (gapMotion l t) = t := fun t h0 ht hlt => by
    have h1 : 1 / 2 ≤ t := by linarith [(le_max_right 0 (2 - t)).trans ht]
    rcases le_total 2 t with h2 | h2
    · rw [gapMotion_of_le (h2.trans (le_abs_self t)), gapMotion_of_le (h2.trans (le_abs_self t)),
        max_eq_left (by linarith), mul_zero]
      exact ⟨h1, rfl, rfl⟩
    · rw [max_eq_right (b := 2 - t) (by linarith)] at hlt ⊢
      have h3 : gapMotion l t = 2 - l * (2 - t) := by
        rw [gapMotion_of_half_le l h1, max_eq_right (by linarith)]
        ring
      have h4 : 0 ≤ l * (2 - t) := mul_nonneg hl.le (by linarith)
      have h5 : 1 / 2 ≤ gapMotion l t := by linarith
      refine ⟨h5, ?_, ?_⟩
      · rw [h3, sub_sub_cancel, max_eq_right h4]
      · rw [gapMotion_of_half_le _ h5, h3, sub_sub_cancel, max_eq_right h4]
        field_simp
        ring
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht hlt ⊢
    obtain ⟨h1, h2, h3⟩ := key t h ht hlt
    rw [abs_of_nonneg (by linarith)]
    exact ⟨h2, h3⟩
  · rw [abs_of_nonpos h] at ht hlt ⊢
    obtain ⟨h1, h2, h3⟩ := key (-t) (by linarith) ht hlt
    rw [gapMotion_neg] at h1 h2 h3
    rw [abs_of_nonpos (by linarith)]
    rw [gapMotion_neg] at h3
    exact ⟨h2, neg_injective h3⟩

namespace SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  (γ : SuturedManifold o)

/-- The tori are open and closed in the boundary. -/
theorem isClopen_tori : IsClopen (Subtype.val ⁻¹' γ.tori : Set ((𝓡∂ 3).boundary M)) := by
  refine ⟨γ.isClosed_tori.preimage continuous_subtype_val, ?_⟩
  have h : (Subtype.val ⁻¹' γ.tori : Set ((𝓡∂ 3).boundary M)) =
      (Subtype.val ⁻¹' (γ.surfaceR ∪ γ.annuli))ᶜ := by
    ext y
    constructor
    · rintro hy (h | h)
      · exact disjoint_left.1 γ.disjoint_tori hy h
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (γ.disjoint_tori_collar i) hy ⟨p, hp⟩
    · intro hy
      obtain (h | h) | h := γ.boundary_eq.subset y.2
      · exact absurd (.inl h) hy
      · exact h
      · obtain ⟨i, p, hp, h⟩ := mem_iUnion.1 h
        exact absurd (.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, h⟩)) hy
  rw [h]
  exact ((γ.isClosed_surfaceR.union γ.isClosed_annuli).preimage
    continuous_subtype_val).isOpen_compl

/-- The function on the boundary that is `2 - |t|` at the positions `|t| ≤ 2` of the annuli, `2` on
the tori and zero elsewhere. -/
def edgeGap (y : (𝓡∂ 3).boundary M) : ℝ :=
  γ.collarValue (fun t => max 0 (2 - |t|)) 0 y + 2 * LocallyConstant.charFn ℝ γ.isClopen_tori y

theorem continuous_edgeGap : Continuous γ.edgeGap :=
  (γ.continuous_collarValue (by fun_prop) (K := 2) fun t ht => max_eq_left (by linarith)).add
    (continuous_const.mul (LocallyConstant.continuous _))

theorem edgeGap_apply (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.edgeGap (γ.collarToBoundary i (z, t)) = max 0 (2 - |t|) := by
  rw [edgeGap, collarValue_apply, LocallyConstant.coe_charFn, indicator_of_notMem, mul_zero,
    add_zero]
  exact fun h => disjoint_left.1 (γ.disjoint_tori_collar i) h ⟨(z, t), rfl⟩

theorem edgeGap_of_mem_tori {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.tori) : γ.edgeGap y = 2 := by
  rw [edgeGap, collarValue_of_notMem, LocallyConstant.coe_charFn,
    indicator_of_mem (show y ∈ Subtype.val ⁻¹' γ.tori from hy)]
  · simp
  · exact fun i ⟨p, hp⟩ =>
      disjoint_left.1 (γ.disjoint_tori_collar i) hy ⟨p, congrArg Subtype.val hp⟩

theorem edgeGap_of_notMem {y : (𝓡∂ 3).boundary M} (hy : ∀ i, y ∉ range (γ.collarToBoundary i))
    (ht : (y : M) ∉ γ.tori) : γ.edgeGap y = 0 := by
  rw [edgeGap, γ.collarValue_of_notMem _ _ hy, LocallyConstant.coe_charFn,
    indicator_of_notMem (show y ∉ Subtype.val ⁻¹' γ.tori from ht), mul_zero, add_zero]

/-- `R(γ)` is the part of the boundary where the function is at most one. -/
theorem mem_surfaceR_iff (y : (𝓡∂ 3).boundary M) : (y : M) ∈ γ.surfaceR ↔ γ.edgeGap y ≤ 1 := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [edgeGap_apply]
    have h : (γ.collarToBoundary i (z, t) : M) ∈ γ.surfaceR ↔ 1 ≤ t ∨ t ≤ -1 :=
      or_congr (γ.mem_rPlus_iff i _) (γ.mem_rMinus_iff i _)
    rw [h, ← le_neg, ← le_abs, max_le_iff]
    constructor
    · exact fun h => ⟨zero_le_one, by linarith⟩
    · exact fun h => by linarith [h.2]
  · push Not at hy
    by_cases ht : (y : M) ∈ γ.tori
    · rw [γ.edgeGap_of_mem_tori ht]
      exact ⟨fun h => absurd h (disjoint_left.1 γ.disjoint_tori ht), fun h => by norm_num at h⟩
    · rw [γ.edgeGap_of_notMem hy ht]
      refine ⟨fun _ => zero_le_one, fun _ => ?_⟩
      obtain (h | h) | h := γ.boundary_eq.subset y.2
      · exact h
      · exact absurd h ht
      · obtain ⟨i, p, -, h⟩ := mem_iUnion.1 h
        exact absurd ⟨p, Subtype.ext h⟩ (hy i)

/-- The motion along the annuli scales the function. -/
theorem edgeGap_collarLift {l : ℝ} (hl : 0 < l) {y : (𝓡∂ 3).boundary M} (hy : γ.edgeGap y ≤ 3 / 2)
    (hly : l * γ.edgeGap y ≤ 3 / 2) : γ.edgeGap (γ.collarLift (gapMotion l) y) = l * γ.edgeGap y ∧
      γ.collarLift (gapMotion l⁻¹) (γ.collarLift (gapMotion l) y) = y := by
  by_cases hy' : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy'
    rw [edgeGap_apply] at hy hly
    obtain ⟨h1, h2⟩ := gapMotion_spec hl hy hly
    rw [collarLift_apply, collarLift_apply, edgeGap_apply, edgeGap_apply, h1, h2]
    exact ⟨rfl, rfl⟩
  · push Not at hy'
    have ht : (y : M) ∉ γ.tori := fun h => by
      rw [γ.edgeGap_of_mem_tori h] at hy
      norm_num at hy
    rw [γ.collarLift_of_notMem _ hy', γ.collarLift_of_notMem _ hy', γ.edgeGap_of_notMem hy' ht,
      mul_zero]
    exact ⟨rfl, rfl⟩

theorem edgeGap_nonneg (y : (𝓡∂ 3).boundary M) : 0 ≤ γ.edgeGap y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [edgeGap_apply]
    exact le_max_left _ _
  · push Not at hy
    by_cases ht : (y : M) ∈ γ.tori
    · rw [γ.edgeGap_of_mem_tori ht]
      norm_num
    · rw [γ.edgeGap_of_notMem hy ht]

/-- The part of the collar of the boundary near the pushed surface. -/
def pushedBand : Set ((𝓡∂ 3).boundary M × I) :=
  {p | 2 * (p.2 : ℝ) + γ.edgeGap p.1 ∈ Ioo (1 / 2 : ℝ) (3 / 2)}

/-- The points of `R(γ)` as points of the boundary. -/
def toBoundary (x : γ.surfaceR) : (𝓡∂ 3).boundary M :=
  ⟨x, Checks.CurveSides.surfaceR_subset_boundary x.2⟩

theorem edgeGap_toBoundary_le (x : γ.surfaceR) : γ.edgeGap (γ.toBoundary x) ≤ 1 :=
  (γ.mem_surfaceR_iff _).1 x.2

theorem pushed_spec (x : γ.surfaceR) {l : ℝ} (hl : l ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    γ.edgeGap (γ.collarLift (gapMotion l) (γ.toBoundary x)) = l * γ.edgeGap (γ.toBoundary x) ∧
      γ.collarLift (gapMotion l⁻¹) (γ.collarLift (gapMotion l) (γ.toBoundary x)) =
        γ.toBoundary x := by
  have h1 := γ.edgeGap_toBoundary_le x
  refine γ.edgeGap_collarLift (by linarith [hl.1]) (h1.trans (by norm_num)) ?_
  exact (mul_le_of_le_one_right (by linarith [hl.1]) h1).trans hl.2.le

theorem pushed_inv_spec {y : (𝓡∂ 3).boundary M} {l : ℝ} (hl : l ∈ Ioo (1 / 2 : ℝ) (3 / 2))
    (hy : γ.edgeGap y ≤ l) :
    γ.edgeGap (γ.collarLift (gapMotion l⁻¹) y) = l⁻¹ * γ.edgeGap y ∧
      γ.collarLift (gapMotion l) (γ.collarLift (gapMotion l⁻¹) y) = y := by
  have h0 : 0 < l := by linarith [hl.1]
  have h1 : l⁻¹ * γ.edgeGap y ≤ 1 := by
    rw [inv_mul_le_iff₀ h0, mul_one]
    exact hy
  have h := γ.edgeGap_collarLift (inv_pos.2 h0) (hy.trans hl.2.le) (h1.trans (by norm_num))
  rwa [inv_inv] at h

/-- The product structure near the pushed surface. -/
def pushedProduct : γ.surfaceR × Ioo (1 / 2 : ℝ) (3 / 2) ≃ₜ γ.pushedBand where
  toFun q := ⟨(γ.collarLift (gapMotion q.2) (γ.toBoundary q.1),
    ⟨q.2 * (1 - γ.edgeGap (γ.toBoundary q.1)) / 2, by
      have h1 := γ.edgeGap_toBoundary_le q.1
      have h2 := γ.edgeGap_nonneg (γ.toBoundary q.1)
      have h3 := q.2.2
      constructor
      · have := mul_nonneg (show (0 : ℝ) ≤ q.2 by linarith [h3.1]) (sub_nonneg.2 h1)
        linarith
      · have := mul_le_of_le_one_right (show (0 : ℝ) ≤ q.2 by linarith [h3.1])
          (show 1 - γ.edgeGap (γ.toBoundary q.1) ≤ 1 by linarith)
        linarith [h3.2]⟩), by
      show 2 * (q.2 * (1 - γ.edgeGap (γ.toBoundary q.1)) / 2) +
        γ.edgeGap (γ.collarLift (gapMotion q.2) (γ.toBoundary q.1)) ∈ Ioo (1 / 2 : ℝ) (3 / 2)
      rw [(γ.pushed_spec q.1 q.2.2).1]
      convert q.2.2 using 1
      ring⟩
  invFun p := (⟨γ.collarLift (gapMotion (2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1)⁻¹) p.1.1, by
    have h := γ.pushed_inv_spec (y := p.1.1) p.2 (by linarith [p.1.2.2.1])
    rw [mem_surfaceR_iff, h.1, inv_mul_le_iff₀ (lt_trans (by norm_num) p.2.1)]
    linarith [p.1.2.2.1]⟩, ⟨2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1, p.2⟩)
  left_inv q := by
    obtain ⟨h1, h2⟩ := γ.pushed_spec q.1 q.2.2
    have h3 : 2 * (q.2 * (1 - γ.edgeGap (γ.toBoundary q.1)) / 2) +
        γ.edgeGap (γ.collarLift (gapMotion q.2) (γ.toBoundary q.1)) = q.2 := by
      rw [h1]
      ring
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h3)
    show ((γ.collarLift (gapMotion (2 * (q.2 * (1 - γ.edgeGap (γ.toBoundary q.1)) / 2) +
        γ.edgeGap (γ.collarLift (gapMotion q.2) (γ.toBoundary q.1)))⁻¹)
      (γ.collarLift (gapMotion q.2) (γ.toBoundary q.1)) : (𝓡∂ 3).boundary M) : M) = q.1
    rw [h3, h2]
    rfl
  right_inv p := by
    obtain ⟨h1, h2⟩ := γ.pushed_inv_spec (y := p.1.1) p.2 (by linarith [p.1.2.2.1])
    refine Subtype.ext (Prod.ext h2 (Subtype.ext ?_))
    show (2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1) *
      (1 - γ.edgeGap (γ.collarLift (gapMotion (2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1)⁻¹) p.1.1)) / 2 =
        p.1.2
    have h0 : 2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1 ≠ 0 := (lt_trans (by norm_num) p.2.1).ne'
    rw [h1]
    field_simp
    ring
  continuous_toFun := by
    have h : Continuous fun q : γ.surfaceR × Ioo (1 / 2 : ℝ) (3 / 2) => γ.toBoundary q.1 :=
      (continuous_subtype_val.comp continuous_fst).subtype_mk _
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)) _
    · exact (γ.continuous_collarLift continuous_gapMotion fun _ _ => gapMotion_of_le).comp
        ((continuous_subtype_val.comp continuous_snd).prodMk h)
    · exact ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.sub
        (γ.continuous_edgeGap.comp h))).div_const 2
  continuous_invFun := by
    have h1 : Continuous fun p : γ.pushedBand => p.1.1 :=
      continuous_fst.comp continuous_subtype_val
    have h : Continuous fun p : γ.pushedBand => 2 * (p.1.2 : ℝ) + γ.edgeGap p.1.1 :=
      (continuous_const.mul (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val))).add (γ.continuous_edgeGap.comp h1)
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk h _)
    exact continuous_subtype_val.comp
      ((γ.continuous_collarLift continuous_gapMotion fun _ _ => gapMotion_of_le).comp
        ((h.inv₀ fun p => (lt_trans (by norm_num) p.2.1).ne').prodMk h1))

theorem isOpen_pushedBand : IsOpen γ.pushedBand :=
  isOpen_Ioo.preimage ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
    (γ.continuous_edgeGap.comp continuous_fst))

theorem gapMotion_one (t : ℝ) : gapMotion 1 t = t := by simp [gapMotion]

/-- On the edges of the annuli the function is one. -/
theorem edgeGap_toBoundary_of_mem_annuli {x : γ.surfaceR} (hx : (x : M) ∈ γ.annuli) :
    γ.edgeGap (γ.toBoundary x) = 1 := by
  refine le_antisymm (γ.edgeGap_toBoundary_le x) ?_
  obtain ⟨i, ⟨z, t⟩, ht, hxt⟩ := mem_iUnion.1 hx
  have h : γ.toBoundary x = γ.collarToBoundary i (z, t) := Subtype.ext hxt.symm
  rw [h, edgeGap_apply]
  exact (by linarith [abs_le.2 ht] : (1 : ℝ) ≤ 2 - |t|).trans (le_max_right _ _)

/-- **The surface `R(γ)` pushed into the manifold.**  There are a properly embedded surface `T` and
a homotopy from the inclusion of `R(γ)` to a homeomorphism onto `T` which keeps the boundary of
`R(γ)` in the annuli. -/
theorem exists_pushed_surfaceR :
    ∃ (T : Set M) (e : γ.surfaceR ≃ₜ T) (H : C(γ.surfaceR × I, M)), IsProperSubmanifold 3 2 T ∧
      (∀ x, H (x, 0) = x) ∧ (∀ x, H (x, 1) = e x) ∧
        ∀ x ∈ boundary 2 γ.surfaceR, ∀ t, H (x, t) ∈ γ.annuli := by
  have hRc : CompactSpace γ.surfaceR := isCompact_iff_compactSpace.1 γ.isClosed_surfaceR.isCompact
  obtain ⟨k, hk, hk0, -, hop⟩ := exists_collar_boundary (M := M)
  -- the product neighbourhood
  let c : γ.surfaceR × Ioo (1 / 2 : ℝ) (3 / 2) → M := fun q => k (γ.pushedProduct q).1
  have hc : IsOpenEmbedding c := by
    refine ⟨hk.isEmbedding.comp (IsEmbedding.subtypeVal.comp γ.pushedProduct.isEmbedding), ?_⟩
    have h1 : range c = k '' γ.pushedBand := by
      rw [show c = (fun p : γ.pushedBand => k p.1) ∘ γ.pushedProduct from rfl,
        γ.pushedProduct.surjective.range_comp]
      ext x
      simp
    obtain ⟨V, hV, hVW⟩ := hk.isInducing.isOpen_iff.1 γ.isOpen_pushedBand
    have h2 : k '' γ.pushedBand = V ∩ k '' {p | (p.2 : ℝ) < 1} := by
      rw [← hVW]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        have h3 : p ∈ γ.pushedBand := hVW ▸ hp
        have h4 : (p.2 : ℝ) < 1 := by linarith [h3.2, γ.edgeGap_nonneg p.1, p.2.2.1]
        exact ⟨hp, p, h4, rfl⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact ⟨p, hx, rfl⟩
    rw [h1, h2]
    exact hV.inter hop
  let u : Ioo (1 / 2 : ℝ) (3 / 2) := ⟨1, by norm_num⟩
  have : Nonempty (Ioo (1 / 2 : ℝ) (3 / 2)) := ⟨u⟩
  have hu : IsOpenEmbedding (Subtype.val : Ioo (1 / 2 : ℝ) (3 / 2) → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal
  have hcu : IsEmbedding fun x => c (x, u) := hc.isEmbedding.comp (isEmbedding_prodMkLeft u)
  have hslice : IsProperSubmanifold 3 2
      (univ ×ˢ {u} : Set (γ.surfaceR × Ioo (1 / 2 : ℝ) (3 / 2))) :=
    isProperSubmanifold_prod_singleton_of_halfSpace (k := 2) (m := 1)
      γ.isTopologicalManifold_surfaceR.exists_halfSpace_chart
      ⟨(hu.toOpenPartialHomeomorph _).trans ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
        (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, by simp⟩
  have hpre : c ⁻¹' range (fun x => c (x, u)) = univ ×ˢ {u} := by
    ext q
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨trivial, (congrArg Prod.snd (hc.injective hx)).symm⟩
    · rintro ⟨-, hq⟩
      exact ⟨q.1, congrArg c (Prod.ext rfl (mem_singleton_iff.1 hq).symm)⟩
  have hHmem : ∀ p : γ.surfaceR × I,
      (p.2 : ℝ) * (1 - γ.edgeGap (γ.toBoundary p.1)) / 2 ∈ I := fun p => by
    have h1 := γ.edgeGap_toBoundary_le p.1
    have h2 := γ.edgeGap_nonneg (γ.toBoundary p.1)
    have h3 := mul_nonneg p.2.2.1 (sub_nonneg.2 h1)
    have h4 := mul_le_one₀ p.2.2.2 (sub_nonneg.2 h1) (by linarith)
    constructor <;> linarith
  have hbd : Continuous fun p : γ.surfaceR × I => γ.toBoundary p.1 :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  let H : C(γ.surfaceR × I, M) := ⟨fun p => k (γ.toBoundary p.1, ⟨_, hHmem p⟩),
    k.continuous.comp (hbd.prodMk ((((continuous_subtype_val.comp continuous_snd).mul
      (continuous_const.sub (γ.continuous_edgeGap.comp hbd))).div_const 2).subtype_mk _))⟩
  refine ⟨range fun x => c (x, u), hcu.toHomeomorph, H, ⟨by norm_num, ?_, ?_⟩, fun x => ?_,
    fun x => ?_, fun x hx t => ?_⟩
  · exact (isCompact_range hcu.continuous).isClosed
  · rintro _ ⟨x, rfl⟩
    have hq := hslice.2.2 (x, u) ⟨trivial, rfl⟩
    rw [← hpre] at hq
    exact hq.imp (fun h => h.of_isOpenEmbedding hc) fun h => h.of_isOpenEmbedding hc
  · have h : (⟨_, hHmem (x, 0)⟩ : I) = 0 := Subtype.ext (by simp)
    exact (congrArg (fun s => k (γ.toBoundary x, s)) h).trans (hk0 (γ.toBoundary x))
  · refine congrArg k (Prod.ext (γ.collarLift_eq_self fun _ _ t _ => gapMotion_one t).symm
      (Subtype.ext ?_))
    rfl
  · have ha := (γ.mem_boundary_surfaceR_iff x).1 hx
    have h : (⟨_, hHmem (x, t)⟩ : I) = 0 :=
      Subtype.ext (by simp [γ.edgeGap_toBoundary_of_mem_annuli ha])
    have h1 : H (x, t) = x :=
      (congrArg (fun s => k (γ.toBoundary x, s)) h).trans (hk0 (γ.toBoundary x))
    rwa [h1]

end SuturedManifold

end Sutured
