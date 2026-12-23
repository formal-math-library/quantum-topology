/-
Rescaling the cusp weights of a complex.
-/
import Canon.Triangulation.Basic
import Mathlib.Topology.Homotopy.Basic

/-!
# A complex with cusp vertices and its truncation

Let no face of a finite complex have two cusp vertices.  Multiplying the cusp weight of a point and
correcting the others keeps the point in its face.  In this way the complex without its cusp
vertices is squeezed onto the inside of the truncation, retracts onto the truncation, homotopically
to the squeeze, and the part of the truncation with positive weight at a cusp is a collar on the
link of the cusp.

## Main definitions

* `LowDimensionalTopology.Tower.cuspWeight`, `LowDimensionalTopology.Tower.rescale`, `LowDimensionalTopology.Tower.offCusps`,
  `LowDimensionalTopology.Tower.truncatedAt`, `LowDimensionalTopology.Tower.cuspLink`.

## Main results

* `LowDimensionalTopology.Tower.exists_squeeze`, `LowDimensionalTopology.Tower.exists_retraction`,
  `LowDimensionalTopology.Tower.exists_linkCollar`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : AbstractSimplicialComplex ι} {A : Finset ι}
  {b c : ℝ} {x : ι → ℝ}

/-- The weight at the cusp vertices. -/
def cuspWeight (A : Finset ι) (x : ι → ℝ) : ℝ := ∑ a ∈ A, x a

/-- The cusp weight times `c`, the other weights corrected to keep the sum. -/
def rescale (A : Finset ι) (c : ℝ) (x : ι → ℝ) : ι → ℝ := fun v =>
  if v ∈ A then c * x v else (1 - c * cuspWeight A x) / (1 - cuspWeight A x) * x v

omit [Fintype ι] in
/-- Rescaling multiplies the cusp weight. -/
theorem cuspWeight_rescale : cuspWeight A (rescale A c x) = c * cuspWeight A x := by
  rw [cuspWeight, cuspWeight, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a ha => if_pos ha

omit [Fintype ι] in
/-- The rescaled weight at a cusp vertex. -/
theorem rescale_apply {a : ι} (ha : a ∈ A) : rescale A c x a = c * x a := if_pos ha

omit [Fintype ι] in
/-- Rescalings compose. -/
theorem rescale_rescale {c' : ℝ} (h : c * cuspWeight A x ≠ 1) :
    rescale A c' (rescale A c x) = rescale A (c' * c) x := by
  funext v
  show (if v ∈ A then _ else _) = if v ∈ A then _ else _
  rw [cuspWeight_rescale]
  by_cases hv : v ∈ A
  · rw [if_pos hv, if_pos hv, rescale_apply hv, mul_assoc]
  · rw [if_neg hv, if_neg hv, rescale, if_neg hv]
    rw [← mul_assoc, div_mul_div_comm, mul_comm (1 - c * cuspWeight A x),
      mul_div_mul_right _ _ (sub_ne_zero.2 (Ne.symm h)), mul_assoc]

omit [Fintype ι] in
/-- Rescaling by one changes nothing. -/
theorem rescale_one (h : cuspWeight A x ≠ 1) : rescale A 1 x = x := by
  funext v
  rw [rescale, one_mul, one_mul, div_self (sub_ne_zero.2 (Ne.symm h)), one_mul, ite_self]

/-- Rescaling keeps the faces. -/
theorem rescale_mem (hx : x ∈ K.stdRealization) (hσ : cuspWeight A x < 1) (hc : 0 ≤ c)
    (hcσ : c * cuspWeight A x ≤ 1) : rescale A c x ∈ K.stdRealization := by
  obtain ⟨s, hs, ⟨hnn, hsum⟩, hzero⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨s, hs, ⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · show (0 : ℝ) ≤ if v ∈ A then _ else _
    split_ifs
    · exact mul_nonneg hc (hnn v)
    · exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (hnn v)
  · have hsplit := Finset.sum_compl_add_sum A (rescale A c x)
    have h2 : ∑ v ∈ Aᶜ, x v = 1 - cuspWeight A x := by
      have := Finset.sum_compl_add_sum A x
      rw [hsum] at this
      exact eq_sub_of_add_eq this
    have h3 : ∀ v ∈ Aᶜ,
        rescale A c x v = (1 - c * cuspWeight A x) / (1 - cuspWeight A x) * x v :=
      fun v hv => if_neg (Finset.mem_compl.1 hv)
    have h4 : ∑ v ∈ Aᶜ, rescale A c x v = 1 - c * cuspWeight A x := by
      rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, h2,
        div_mul_cancel₀ _ (by linarith : (1 : ℝ) - cuspWeight A x ≠ 0)]
    rw [← hsplit, h4, ← cuspWeight, cuspWeight_rescale, sub_add_cancel]
  · show (if v ∈ A then _ else _) = (0 : ℝ)
    split_ifs <;> rw [hzero v hv, mul_zero]

omit [Fintype ι] in
/-- Rescaling is continuous off the cusp vertices. -/
theorem continuous_rescale {X : Type*} [TopologicalSpace X] {f : X → ι → ℝ} {g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ p, cuspWeight A (f p) ≠ 1) :
    Continuous fun p => rescale A (g p) (f p) := by
  have hw : Continuous fun p => cuspWeight A (f p) :=
    continuous_finsetSum _ fun a _ => (continuous_apply a).comp hf
  refine continuous_pi fun v => ?_
  unfold rescale
  by_cases hv : v ∈ A
  · simp only [if_pos hv]
    exact hg.mul ((continuous_apply v).comp hf)
  · simp only [if_neg hv]
    exact ((continuous_const.sub (hg.mul hw)).div (continuous_const.sub hw)
      fun p => sub_ne_zero.2 (h p).symm).mul ((continuous_apply v).comp hf)

/-- The complex without its cusp vertices. -/
def offCusps (K : AbstractSimplicialComplex ι) (A : Finset ι) : Set (ι → ℝ) :=
  K.stdRealization ∩ {x | cuspWeight A x < 1}

/-- The truncation at the weight `b`. -/
def truncatedAt (K : AbstractSimplicialComplex ι) (A : Finset ι) (b : ℝ) : Set (ι → ℝ) :=
  K.stdRealization ∩ {x | cuspWeight A x ≤ b}

/-- The link of a cusp vertex at the weight `b`. -/
def cuspLink (K : AbstractSimplicialComplex ι) (a : ι) (b : ℝ) : Set (ι → ℝ) :=
  K.stdRealization ∩ {x | x a = b}

section OneCusp

variable (hA : ∀ s ∈ K.faces, ∀ v ∈ s, ∀ w ∈ s, v ∈ A → w ∈ A → v = w)
include hA

omit [DecidableEq ι] in
/-- A point has positive weight at one cusp vertex at most, and this is its cusp weight. -/
theorem cuspWeight_eq (hx : x ∈ K.stdRealization) {a : ι} (ha : a ∈ A) (hpos : 0 < x a) :
    cuspWeight A x = x a := by
  obtain ⟨s, hs, -, hzero⟩ := mem_iUnion₂.1 hx
  have hmem : ∀ v, x v ≠ 0 → v ∈ s := fun v hv => by_contra fun h => hv (hzero v h)
  refine Finset.sum_eq_single a (fun v hv hva => by_contra fun h0 => hva ?_) fun h => absurd ha h
  exact hA s hs v (hmem v h0) a (hmem a hpos.ne') hv ha

omit [DecidableEq ι] in
/-- The truncation bounds each cusp weight. -/
theorem cuspWeight_le_iff (hb : 0 ≤ b) (hx : x ∈ K.stdRealization) :
    cuspWeight A x ≤ b ↔ ∀ a ∈ A, x a ≤ b := by
  obtain ⟨s, -, ⟨hnn, -⟩, -⟩ := mem_iUnion₂.1 hx
  refine ⟨fun h a ha => (Finset.single_le_sum (fun v _ => hnn v) ha).trans h, fun h => ?_⟩
  by_cases hex : ∃ a ∈ A, 0 < x a
  · obtain ⟨a, ha, hpos⟩ := hex
    exact (cuspWeight_eq hA hx ha hpos).le.trans (h a ha)
  · push Not at hex
    exact (Finset.sum_nonpos hex).trans hb

/-- **The collar on the link of a cusp vertex.** -/
theorem exists_linkCollar (hb : b ∈ Ioo (0 : ℝ) 1) {a : ι} (ha : a ∈ A) :
    ∃ col : cuspLink K a b × Ico (0 : ℝ) 1 → truncatedAt K A b, IsOpenEmbedding col ∧
      range col = {y | 0 < y.1 a} ∧
      ∀ p, (col p).1 = rescale A (1 - p.2) p.1 ∧ (col p).1 a = (1 - p.2) * b := by
  have hσ : ∀ z : cuspLink K a b, cuspWeight A z.1 = b := fun z => by
    rw [cuspWeight_eq hA z.2.1 ha (by rw [show z.1 a = b from z.2.2]; exact hb.1)]
    exact z.2.2
  have hc : ∀ s : Ico (0 : ℝ) 1, (0 : ℝ) < 1 - s ∧ (1 - s : ℝ) * b ≤ b := fun s =>
    ⟨sub_pos.2 s.2.2, mul_le_of_le_one_left hb.1.le (by linarith [s.2.1])⟩
  let col : cuspLink K a b × Ico (0 : ℝ) 1 → truncatedAt K A b := fun p =>
    ⟨rescale A (1 - p.2) p.1, rescale_mem p.1.2.1 ((hσ p.1).trans_lt hb.2) (hc p.2).1.le
      (by rw [hσ]; exact (hc p.2).2.trans hb.2.le),
      by show cuspWeight A _ ≤ b; rw [cuspWeight_rescale, hσ]; exact (hc p.2).2⟩
  have hval : ∀ p, (col p).1 a = (1 - p.2) * b := fun p => by
    show rescale A _ _ a = _
    rw [rescale_apply ha, show p.1.1 a = b from p.1.2.2]
  set W : Set (truncatedAt K A b) := {y | 0 < y.1 a}
  have hW : IsOpen W :=
    isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)
  have hcW : ∀ p, col p ∈ W := fun p => by
    show 0 < (col p).1 a
    rw [hval]
    exact mul_pos (hc p.2).1 hb.1
  have hwt : ∀ y : W, cuspWeight A y.1.1 = y.1.1 a := fun y => cuspWeight_eq hA y.1.2.1 ha y.2
  have hle : ∀ y : W, y.1.1 a ≤ b := fun y => (hwt y).symm.le.trans y.1.2.2
  have hcc : ∀ y : W, b / y.1.1 a * y.1.1 a = b := fun y => div_mul_cancel₀ _ y.2.ne'
  have hlink : ∀ y : W, rescale A (b / y.1.1 a) y.1.1 ∈ cuspLink K a b := fun y =>
    ⟨rescale_mem y.1.2.1 (((hwt y).trans_le (hle y)).trans_lt hb.2) (div_nonneg hb.1.le y.2.le)
      (by rw [hwt, hcc]; exact hb.2.le), by show rescale A _ _ a = b; rw [rescale_apply ha, hcc]⟩
  let e : cuspLink K a b × Ico (0 : ℝ) 1 ≃ₜ W :=
    { toFun := fun p => ⟨col p, hcW p⟩
      invFun := fun y => (⟨_, hlink y⟩, ⟨1 - y.1.1 a / b,
        sub_nonneg.2 ((div_le_one hb.1).2 (hle y)), sub_lt_self _ (div_pos y.2 hb.1)⟩)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · show rescale A (b / (col p).1 a) (rescale A _ _) = p.1.1
          rw [hval, rescale_rescale (by rw [hσ]; exact ((hc p.2).2.trans_lt hb.2).ne),
            div_mul_eq_mul_div, mul_comm b, div_self (mul_pos (hc p.2).1 hb.1).ne']
          exact rescale_one (by rw [hσ]; exact hb.2.ne)
        · show 1 - (col p).1 a / b = p.2.1
          rw [hval, mul_div_cancel_right₀ _ hb.1.ne', sub_sub_cancel]
      right_inv := fun y => by
        refine Subtype.ext (Subtype.ext ?_)
        show rescale A (1 - (1 - y.1.1 a / b)) (rescale A (b / y.1.1 a) y.1.1) = y.1.1
        rw [sub_sub_cancel, rescale_rescale (by rw [hwt, hcc]; exact hb.2.ne),
          div_mul_div_comm, mul_comm, div_self (mul_pos hb.1 y.2).ne']
        exact rescale_one (by rw [hwt]; exact ((hle y).trans_lt hb.2).ne)
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_rescale (by fun_prop)
          (by fun_prop) fun p => ?_) _) _
        rw [hσ]
        exact hb.2.ne
      continuous_invFun := by
        have hy : Continuous fun y : W => y.1.1 a :=
          (continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)
        refine Continuous.prodMk (Continuous.subtype_mk (continuous_rescale (by fun_prop)
          (continuous_const.div hy fun y => y.2.ne') fun y => ?_) _) ?_
        · rw [hwt]
          exact ((hle y).trans_lt hb.2).ne
        · exact (continuous_const.sub (hy.div_const _)).subtype_mk _ }
  refine ⟨col, hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_,
    fun p => ⟨rfl, hval p⟩⟩
  exact (range_comp Subtype.val e).trans
    (by rw [e.surjective.range_eq, image_univ, Subtype.range_coe])

end OneCusp

/-- **The squeeze** onto the inside of the truncation. -/
theorem exists_squeeze (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ q : C(offCusps K A, truncatedAt K A b), IsOpenEmbedding q ∧
      range q = {y | cuspWeight A y.1 < b} ∧ ∀ x, (q x).1 = rescale A b x.1 := by
  have hlt : ∀ x : offCusps K A, b * cuspWeight A x.1 < b := fun x =>
    mul_lt_of_lt_one_right hb.1 x.2.2
  let q : C(offCusps K A, truncatedAt K A b) :=
    ⟨fun x => ⟨rescale A b x.1, rescale_mem x.2.1 x.2.2 hb.1.le ((hlt x).le.trans hb.2.le),
      by show cuspWeight A _ ≤ b; rw [cuspWeight_rescale]; exact (hlt x).le⟩,
      (continuous_rescale continuous_subtype_val continuous_const fun x => x.2.2.ne).subtype_mk _⟩
  set W : Set (truncatedAt K A b) := {y | cuspWeight A y.1 < b}
  have hW : IsOpen W := isOpen_lt
    (continuous_finsetSum _ fun a _ => (continuous_apply a).comp continuous_subtype_val)
    continuous_const
  have hqW : ∀ x, q x ∈ W := fun x => by
    show cuspWeight A (rescale A b x.1) < b
    rw [cuspWeight_rescale]
    exact hlt x
  have hlt' : ∀ y : W, b⁻¹ * cuspWeight A y.1.1 < 1 := fun y => by
    rw [inv_mul_lt_one₀ hb.1]
    exact y.2
  let e : offCusps K A ≃ₜ W :=
    { toFun := fun x => ⟨q x, hqW x⟩
      invFun := fun y => ⟨rescale A b⁻¹ y.1.1,
        rescale_mem y.1.2.1 (lt_trans y.2 hb.2) (inv_nonneg.2 hb.1.le) (hlt' y).le,
        by show cuspWeight A _ < 1; rw [cuspWeight_rescale]; exact hlt' y⟩
      left_inv := fun x => Subtype.ext <| by
        show rescale A b⁻¹ (rescale A b x.1) = x.1
        rw [rescale_rescale ((hlt x).trans hb.2).ne, inv_mul_cancel₀ hb.1.ne',
          rescale_one x.2.2.ne]
      right_inv := fun y => Subtype.ext <| Subtype.ext <| by
        show rescale A b (rescale A b⁻¹ y.1.1) = y.1.1
        rw [rescale_rescale (hlt' y).ne, mul_inv_cancel₀ hb.1.ne',
          rescale_one (lt_trans y.2 hb.2).ne]
      continuous_toFun := q.continuous.subtype_mk _
      continuous_invFun := (continuous_rescale (by fun_prop) continuous_const
        fun y => (lt_trans y.2 hb.2).ne).subtype_mk _ }
  refine ⟨q, hW.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_, fun x => rfl⟩
  exact (range_comp Subtype.val e).trans
    (by rw [e.surjective.range_eq, image_univ, Subtype.range_coe])

/-- **The retraction** onto the truncation; every squeeze is homotopic to it. -/
theorem exists_retraction (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ r : C(offCusps K A, truncatedAt K A b),
      (∀ x : offCusps K A, x.1 ∈ truncatedAt K A b → (r x).1 = x.1) ∧
      ∀ q : C(offCusps K A, truncatedAt K A b), (∀ x, (q x).1 = rescale A b x.1) →
        q.Homotopic r := by
  let m : offCusps K A → ℝ := fun x => b / max (cuspWeight A x.1) b
  have hm : ∀ x : offCusps K A, 0 ≤ m x ∧ m x * cuspWeight A x.1 ≤ b := fun x => by
    have hpos : 0 < max (cuspWeight A x.1) b := hb.1.trans_le (le_max_right _ _)
    refine ⟨div_nonneg hb.1.le hpos.le, ?_⟩
    calc m x * cuspWeight A x.1 ≤ m x * max (cuspWeight A x.1) b :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (div_nonneg hb.1.le hpos.le)
      _ = b := div_mul_cancel₀ _ hpos.ne'
  have hmc : Continuous m := continuous_const.div ((continuous_finsetSum _ fun a _ =>
    (continuous_apply a).comp continuous_subtype_val).max continuous_const)
    fun x => (hb.1.trans_le (le_max_right _ _)).ne'
  have hmix : ∀ p : I × offCusps K A, 0 ≤ (1 - p.1 : ℝ) * b + p.1 * m p.2 ∧
      ((1 - p.1 : ℝ) * b + p.1 * m p.2) * cuspWeight A p.2.1 ≤ b := fun p => by
    have h1 : 0 ≤ (1 - p.1 : ℝ) := sub_nonneg.2 p.1.2.2
    have h2 : b * cuspWeight A p.2.1 ≤ b := mul_le_of_le_one_right hb.1.le (le_of_lt p.2.2.2)
    refine ⟨add_nonneg (mul_nonneg h1 hb.1.le) (mul_nonneg p.1.2.1 (hm p.2).1), ?_⟩
    calc ((1 - p.1 : ℝ) * b + p.1 * m p.2) * cuspWeight A p.2.1
        = (1 - p.1 : ℝ) * (b * cuspWeight A p.2.1) + p.1 * (m p.2 * cuspWeight A p.2.1) := by ring
      _ ≤ (1 - p.1 : ℝ) * b + p.1 * b :=
          add_le_add (mul_le_mul_of_nonneg_left h2 h1)
            (mul_le_mul_of_nonneg_left (hm p.2).2 p.1.2.1)
      _ = b := by ring
  let H : C(I × offCusps K A, truncatedAt K A b) :=
    ⟨fun p => ⟨rescale A ((1 - p.1 : ℝ) * b + p.1 * m p.2) p.2.1,
      rescale_mem p.2.2.1 p.2.2.2 (hmix p).1 ((hmix p).2.trans hb.2.le),
      by show cuspWeight A _ ≤ b; rw [cuspWeight_rescale]; exact (hmix p).2⟩,
      (continuous_rescale (by fun_prop) (by fun_prop) fun p => p.2.2.2.ne).subtype_mk _⟩
  let r : C(offCusps K A, truncatedAt K A b) :=
    ⟨fun x => H (1, x), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨r, fun x hx => ?_, fun q hq => ⟨⟨H, fun x => ?_, fun x => rfl⟩⟩⟩
  · have hx1 : m x = 1 := by
      show b / max (cuspWeight A x.1) b = 1
      rw [max_eq_right hx.2, div_self hb.1.ne']
    show rescale A ((1 - (1 : ℝ)) * b + 1 * m x) x.1 = x.1
    rw [hx1, sub_self, zero_mul, zero_add, one_mul, rescale_one x.2.2.ne]
  · refine Subtype.ext ?_
    show rescale A ((1 - (0 : ℝ)) * b + 0 * m x) x.1 = (q x).1
    rw [hq, sub_zero, one_mul, zero_mul, add_zero]

end LowDimensionalTopology.Tower
