/-
The weights of the parts of a reduced sheet.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Compress
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerProdFinite

/-!
# The weights of the parts of a reduced sheet

The first of two reduced sheets, cut by the second at a small width, has as weight twice its Euler
characteristic. As its components with zeros have no positive weight, every closed and relatively
open part has weight at least minus twice its Euler bound.

## Main results

* `Manifold3.DoubleSum.IsReduced.exists_weight_ge`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped Manifold ContDiff

namespace Manifold3.DoubleSum

open Canon Canon.Sutured

/-- Where the real part is large a cosine bound is a bound on the turn. -/
theorem cos_le_re_iff {z : ℂ} (hz : ‖z‖ = 1) (hre : 1 / 4 ≤ z.re) {w : ℝ} (h0 : 0 ≤ w)
    (h1 : w ≤ 1 / 2) : cos (2 * π * w) ≤ z.re ↔ |nearTurn z| ≤ w := by
  have hcos : z.re = cos (2 * π * |nearTurn z|) := by
    rw [← abs_of_pos two_pi_pos, ← abs_mul, cos_abs, nearTurn_eq hre]
    conv_lhs => rw [← exp_signedTurn hz (by linarith)]
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have hb : |nearTurn z| ≤ 1 / 4 := by
    rw [nearTurn_eq hre]; exact (abs_lt.2 (signedTurn_mem_Ioo z)).le
  rw [hcos, strictAntiOn_cos.le_iff_ge ⟨by positivity, by nlinarith [pi_pos]⟩
    ⟨by positivity, by nlinarith [pi_pos, abs_nonneg (nearTurn z)]⟩,
    mul_le_mul_iff_right₀ two_pi_pos]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {φ ψ : N → ℂ}

/-- In a reduced pair every part of the first sheet cut by the second has weight at least minus
twice the Euler bound. -/
theorem IsReduced.exists_weight_ge (hred : IsReduced h φ ψ) (hN : IsOrientableManifold 3 N)
    (hc : IsCrossing h φ ψ) {a : ℕ} (ha : EulerBound (sheet h φ) a) :
    ∃ ε > (0 : ℝ), ∀ w ∈ Ioo 0 ε,
      IsCut (sheet h φ) {x | 3 / 4 < (φ x).re} h (fun y => nearTurn (φ y)) (gap ψ w) ∧
      ∀ P W : Set N, IsClosed P → IsOpen W → P = sheet h φ ∩ {x | 0 ≤ gap ψ w x} ∩ W →
        ∃ m, HasWeight (gap ψ w) P m ∧ -m ≤ 2 * a := by
  obtain ⟨ε₀, hε₀, hε₀40, hcutw⟩ := hc.exists_width
  obtain ⟨ε₁, hε₁, hredw⟩ := hred
  obtain ⟨r, hr, -, -, hbox⟩ := hc.exists_crossingBox
  refine ⟨min ε₀ (min ε₁ r), lt_min hε₀ (lt_min hε₁ hr), fun w hw => ?_⟩
  obtain ⟨hw₀, hw'⟩ := lt_min_iff.1 hw.2
  obtain ⟨hw₁, hwr⟩ := lt_min_iff.1 hw'
  have hcut := hcutw w ⟨hw.1, hw₀⟩
  refine ⟨hcut, fun P W hPc hW hP => ?_⟩
  set S := sheet h φ
  set D := S ∩ {x | 0 ≤ gap ψ w x}
  set Z := {x | gap ψ w x = 0}
  have hgc := hcut.contMDiff.continuous
  have hDc : IsCompact D := hcut.isCompact_nonneg
  have hPD : P ⊆ D := hP ▸ inter_subset_left
  choose V hV hVe using fun x (hx : x ∈ D) => hcut.exists_isOpen_component hN hx
  -- components outside the part, with and without zeros
  have hout : ∀ x ∈ D, x ∉ P → connectedComponentIn D x ⊆ D \ P := by
    intro x hx hxP y hy
    refine ⟨connectedComponentIn_subset _ _ hy, fun hyP => ?_⟩
    obtain ⟨z, hz, hzW, hzP⟩ := isPreconnected_connectedComponentIn W Pᶜ hW hPc.isOpen_compl
      (fun z hz => (em (z ∈ W)).imp id fun hn h' => hn (hP.subset h').2)
      ⟨y, hy, (hP.subset hyP).2⟩ ⟨x, mem_connectedComponentIn hx, hxP⟩
    exact hzP (hP.superset ⟨connectedComponentIn_subset _ _ hz, hzW⟩)
  set R := {x | x ∈ D ∧ x ∉ P ∧ connectedComponentIn D x ∩ Z = ∅}
  set R' := {x | x ∈ D ∧ x ∉ P ∧ (connectedComponentIn D x ∩ Z).Nonempty}
  set UR := ⋃ (x) (hx : x ∈ R), V x hx.1
  set UR' := ⋃ (x) (hx : x ∈ R'), V x hx.1
  have hURo : IsOpen UR := isOpen_iUnion fun x => isOpen_iUnion fun hx => hV x hx.1
  have hUR'o : IsOpen UR' := isOpen_iUnion fun x => isOpen_iUnion fun hx => hV x hx.1
  have hsame : ∀ x (hx : x ∈ D), ∀ y ∈ D, y ∈ V x hx →
      connectedComponentIn D y = connectedComponentIn D x :=
    fun x hx y hy hyV => (connectedComponentIn_eq ((hVe x hx).superset ⟨hy, hyV⟩)).symm
  have hmemR : ∀ y, y ∈ R ↔ y ∈ D ∩ UR := by
    refine fun y => ⟨fun hy => ⟨hy.1, mem_iUnion₂.2 ⟨y, hy, ((hVe y hy.1).subset
      (mem_connectedComponentIn hy.1)).2⟩⟩, ?_⟩
    rintro ⟨hy, hyU⟩
    obtain ⟨x, hx, hyV⟩ := mem_iUnion₂.1 hyU
    refine ⟨hy, (hout x hx.1 hx.2.1 ((hVe x hx.1).superset ⟨hy, hyV⟩)).2, ?_⟩
    rw [hsame x hx.1 y hy hyV]; exact hx.2.2
  have hmemR' : ∀ y, y ∈ R' ↔ y ∈ D ∩ UR' := by
    refine fun y => ⟨fun hy => ⟨hy.1, mem_iUnion₂.2 ⟨y, hy, ((hVe y hy.1).subset
      (mem_connectedComponentIn hy.1)).2⟩⟩, ?_⟩
    rintro ⟨hy, hyU⟩
    obtain ⟨x, hx, hyV⟩ := mem_iUnion₂.1 hyU
    refine ⟨hy, (hout x hx.1 hx.2.1 ((hVe x hx.1).superset ⟨hy, hyV⟩)).2, ?_⟩
    rw [hsame x hx.1 y hy hyV]; exact hx.2.2
  have hcases : ∀ y ∈ D, y ∈ P ∨ y ∈ R ∨ y ∈ R' := fun y hy => by
    by_cases hyP : y ∈ P
    · exact Or.inl hyP
    rcases (connectedComponentIn D y ∩ Z).eq_empty_or_nonempty with he | hne
    · exact Or.inr (Or.inl ⟨hy, hyP, he⟩)
    · exact Or.inr (Or.inr ⟨hy, hyP, hne⟩)
  have hRR' : ∀ y ∈ R, y ∉ R' := fun y hy hy' => by
    have := hy'.2.2; rw [hy.2.2] at this; exact not_nonempty_empty this
  have hR'eq : R' = D ∩ UR' := Set.ext hmemR'
  have hR'c : IsClosed R' := by
    have : R' = D \ (W ∪ UR) := by
      ext y
      refine ⟨fun hy => ⟨hy.1, fun h' => h'.elim (fun hyW => hy.2.1 (hP.superset ⟨hy.1, hyW⟩))
        fun hyU => hRR' y ((hmemR y).2 ⟨hy.1, hyU⟩) hy⟩, fun ⟨hy, hn⟩ => ?_⟩
      rcases hcases y hy with h' | h' | h'
      · exact absurd (Or.inl (hP.subset h').2) hn
      · exact absurd (Or.inr ((hmemR y).1 h').2) hn
      · exact h'
    rw [this]
    exact hDc.isClosed.sdiff (hW.union hURo)
  have hRc : IsClosed R := by
    have : R = D \ (W ∪ UR') := by
      ext y
      refine ⟨fun hy => ⟨hy.1, fun h' => h'.elim (fun hyW => hy.2.1 (hP.superset ⟨hy.1, hyW⟩))
        fun hyU => hRR' y hy ((hmemR' y).2 ⟨hy.1, hyU⟩)⟩, fun ⟨hy, hn⟩ => ?_⟩
      rcases hcases y hy with h' | h' | h'
      · exact absurd (Or.inl (hP.subset h').2) hn
      · exact h'
      · exact absurd (Or.inr ((hmemR' y).1 h').2) hn
    rw [this]
    exact hDc.isClosed.sdiff (hW.union hUR'o)
  obtain ⟨m, hm⟩ := hcut.exists_hasWeight hN hPc hW hP
  obtain ⟨m', hm'⟩ := hcut.exists_hasWeight hN hR'c hUR'o hR'eq
  -- the components with zeros outside the part have no positive weight
  have hcompR' : ∀ x ∈ R', connectedComponentIn R' x = connectedComponentIn D x := fun x hx => by
    refine Subset.antisymm (connectedComponentIn_mono x fun y hy => hy.1) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun y hy => ⟨connectedComponentIn_subset _ _ hy,
        (hout x hx.1 hx.2.1 hy).2, ?_⟩
    rw [← connectedComponentIn_eq hy]; exact hx.2.2
  have hm'0 : m' ≤ 0 := hcut.weight_nonpos hN hR'c hUR'o hR'eq
    (fun x hx => by rw [hcompR' x hx]; exact hx.2.2)
    (fun x hx n hn => hredw w ⟨hw.1, hw₁⟩ x hx.1 hx.2.2 n (hcompR' x hx ▸ hn)) hm'
  -- the rest of the sheet is a part, with the weight as twice its Euler characteristic
  have hRgap : R = S ∩ (UR ∩ {x | 0 < gap ψ w x}) := by
    ext y
    refine ⟨fun hy => ⟨hy.1.1, ((hmemR y).1 hy).2,
        show 0 < gap ψ w y from lt_of_le_of_ne hy.1.2 fun e => ?_⟩,
      fun ⟨hyS, hyU, hg⟩ => (hmemR y).2 ⟨⟨hyS, (show 0 < gap ψ w y from hg).le⟩, hyU⟩⟩
    exact hy.2.2.subset ⟨mem_connectedComponentIn hy.1, e.symm⟩
  set S' := S \ R
  have hSc : IsClosed S := hc.left.isClosed_sheet
  have hS'e : S' = S ∩ Rᶜ := rfl
  have hS'c : IsClosed S' := by
    have : S' = S \ (UR ∩ {x | 0 < gap ψ w x}) := by
      show S \ R = _
      rw [hRgap, sdiff_self_inter]
    rw [this]
    exact hSc.sdiff (hURo.inter (isOpen_lt continuous_const hgc))
  have hD' : S' ∩ {x | 0 ≤ gap ψ w x} = P ∪ R' := by
    ext y
    constructor
    · rintro ⟨⟨hyS, hyR⟩, hg⟩
      exact (hcases y ⟨hyS, hg⟩).imp id fun h' => h'.resolve_left hyR
    · rintro (hy | hy)
      · exact ⟨⟨(hPD hy).1, fun h' => h'.2.1 hy⟩, (hPD hy).2⟩
      · exact ⟨⟨hy.1.1, fun h' => hRR' y h' hy⟩, hy.1.2⟩
  obtain ⟨χ, hχ, hle⟩ := ha S' hS'c ⟨Rᶜ, hRc.isOpen_compl, hS'e⟩
  have hPR' : Disjoint P R' := disjoint_left.2 fun y hy hy' => hy'.2.1 hy
  obtain ⟨a₁, c₁, ha₁, hc₁, e₁⟩ := hm.union hgc (hDc.of_isClosed_subset hPc hPD)
    (hDc.of_isClosed_subset hR'c fun y hy => hy.1) hPR' hm'
  -- near the crossings the sheet is their product with an interval
  have hψn := hc.right.norm_eq_one
  have hw40 : w ≤ 1 / 40 := hw₀.le.trans hε₀40
  have hA : ∀ J : Set ℝ, J ⊆ Icc (-w) w →
      ({0} : Set ℝ) ×ˢ J ⊆ Metric.ball (0 : ℝ × ℝ) r := fun J hJ p hp => by
    obtain ⟨h1, h2⟩ := hp
    rw [mem_ball_zero_iff, Prod.norm_def, show p.1 = 0 from h1, norm_zero,
      max_eq_right (norm_nonneg _), Real.norm_eq_abs]
    exact (abs_le.2 (hJ h2)).trans_lt hwr
  set K₂ : Set N := {x | 7 / 8 ≤ (ψ x).re ∧ 0 ≤ h x} ∩ {x | 7 / 8 ≤ (φ x).re}
  set G : N → ℝ × ℝ := fun x => (nearTurn (φ x), nearTurn (ψ x))
  have hgap : ∀ {x}, gap ψ w x ≤ 0 → 7 / 8 ≤ (ψ x).re ∧ |nearTurn (ψ x)| ≤ w ∧
      (gap ψ w x = 0 → |nearTurn (ψ x)| = w) := fun {x} hg => by
    simp only [gap] at hg ⊢
    have hb : |2 * π * w| ≤ 1 / 5 := by
      rw [abs_of_pos (mul_pos two_pi_pos hw.1)]
      nlinarith [mul_le_mul pi_lt_four.le hw40 hw.1.le (by norm_num : (0 : ℝ) ≤ 4)]
    have h78 : 7 / 8 ≤ (ψ x).re := by
      nlinarith [one_sub_sq_div_two_le_cos (x := 2 * π * w),
        sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2]
    have h1 := (cos_le_re_iff (hψn x) (by linarith) hw.1.le (by linarith)).1 (by linarith)
    refine ⟨h78, h1, fun h0 => le_antisymm h1 (not_lt.1 fun hlt => ?_)⟩
    have h2 := cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π * |nearTurn (ψ x)|) (y := 2 * π * w)
      (by positivity) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rw [← abs_of_pos two_pi_pos, ← abs_mul, cos_abs, abs_of_pos two_pi_pos,
      nearTurn_eq (by linarith)] at h2
    have h3 : (ψ x).re = cos (2 * π * signedTurn (ψ x)) := by
      conv_lhs => rw [← exp_signedTurn (hψn x) (by linarith)]
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    linarith
  have hgap' : ∀ {x}, 7 / 8 ≤ (ψ x).re → |nearTurn (ψ x)| ≤ w → gap ψ w x ≤ 0 ∧
      (|nearTurn (ψ x)| = w → gap ψ w x = 0) := fun {x} h78 h1 => by
    have h2 := (cos_le_re_iff (hψn x) (by linarith) hw.1.le (by linarith)).2 h1
    refine ⟨by simp only [gap]; linarith, fun he => ?_⟩
    have h3 : (ψ x).re = cos (2 * π * |nearTurn (ψ x)|) := by
      rw [← abs_of_pos two_pi_pos, ← abs_mul, cos_abs, nearTurn_eq (by linarith)]
      conv_lhs => rw [← exp_signedTurn (hψn x) (by linarith)]
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rw [gap, h3, he, sub_self]
  have hφ0 : ∀ {x}, x ∈ S → 7 / 8 ≤ (φ x).re ∧ nearTurn (φ x) = 0 := fun {x} hx => by
    have h1 : (φ x).re = 1 := by rw [hx.2, Complex.one_re]
    exact ⟨by rw [h1]; norm_num,
      (eq_one_iff_nearTurn (hc.left.norm_eq_one x) (by rw [h1]; norm_num)).1 hx.2⟩
  have hS : ∀ {x}, x ∈ K₂ → nearTurn (φ x) = 0 → x ∈ S := fun {x} hx h0 =>
    ⟨hx.1.2, (eq_one_iff_nearTurn (hc.left.norm_eq_one x)
      (by linarith [show 7 / 8 ≤ (φ x).re from hx.2])).2 h0⟩
  have hneg : ∀ {x}, x ∈ S → gap ψ w x ≤ 0 → x ∉ R := fun {x} _ hg hR => by
    obtain ⟨-, -, h' : 0 < gap ψ w x⟩ := hRgap.subset hR
    linarith
  have hcolI : S' ∩ {x | gap ψ w x ≤ 0} =
      {x | x ∈ K₂ ∧ G x ∈ ({0} : Set ℝ) ×ˢ Icc (-w) w} := by
    ext x
    constructor
    · rintro ⟨⟨hxS, -⟩, hg⟩
      obtain ⟨h78, hle', -⟩ := hgap hg
      exact ⟨⟨⟨h78, hxS.1⟩, (hφ0 hxS).1⟩, (hφ0 hxS).2, abs_le.1 hle'⟩
    · rintro ⟨hx, h0, hle'⟩
      have hxS := hS hx h0
      have hg := (hgap' hx.1.1 (abs_le.2 hle')).1
      exact ⟨⟨hxS, hneg hxS hg⟩, hg⟩
  have hcolJ : (P ∪ R') ∩ Z = {x | x ∈ K₂ ∧ G x ∈ ({0} : Set ℝ) ×ˢ ({-w, w} : Set ℝ)} := by
    rw [← hD']
    ext x
    constructor
    · rintro ⟨⟨⟨hxS, -⟩, -⟩, hg : gap ψ w x = 0⟩
      obtain ⟨h78, -, heq⟩ := hgap hg.le
      refine ⟨⟨⟨h78, hxS.1⟩, (hφ0 hxS).1⟩, (hφ0 hxS).2, ?_⟩
      rcases le_total 0 (nearTurn (ψ x)) with h' | h'
      · exact Or.inr (by have := heq hg; rwa [abs_of_nonneg h'] at this)
      · exact Or.inl (by have := heq hg; rw [abs_of_nonpos h'] at this; linarith)
    · rintro ⟨hx, h0, hJ⟩
      have hxS := hS hx h0
      have he : |nearTurn (ψ x)| = w := by
        rcases hJ with e | e <;> rw [show nearTurn (ψ x) = _ from e] <;> simp [hw.1.le]
      have hg := (hgap' hx.1.1 he.le).2 he
      exact ⟨⟨⟨hxS, hneg hxS hg.le⟩, hg.ge⟩, hg⟩
  set C := sheet h φ ∩ sheet h ψ
  have hCc : IsCompact C := hc.left.isCompact_sheet.inter_right hc.right.isClosed_sheet
  have := isCompact_iff_compactSpace.1 hCc
  obtain ⟨cC, hcC, -⟩ := (oneManifoldBoundary_pairLevel (C := C) hc.left.contMDiff_nearTurn
    hc.right.contMDiff_nearTurn hc.left.isCompactSide.contMDiff
    (O := {x | 3 / 4 < (φ x).re} ∩ {x | 3 / 4 < (ψ x).re})
    ((isOpen_lt continuous_const (Complex.continuous_re.comp hc.left.contMDiff.continuous)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hc.right.contMDiff.continuous)))
    (by
      show sheet h φ ∩ sheet h ψ = _
      rw [hc.left.sheet_eq, hc.right.sheet_eq]
      ext x
      exact ⟨fun ⟨⟨a, b, c⟩, d, _, e⟩ => ⟨⟨a, d⟩, c, e, b⟩,
        fun ⟨⟨a, d⟩, c, e, b⟩ => ⟨⟨a, b, c⟩, d, b, e⟩⟩)
    hc.pair fun x hx => hc.triple x hx).exists_hasEulerChar
  obtain ⟨eI⟩ := hbox _ (hA _ subset_rfl)
  obtain ⟨eJ⟩ := hbox _ (hA {-w, w} (by
    rintro t (rfl | rfl) <;> constructor <;> linarith [hw.1]))
  have : ContractibleSpace ↥(({0} : Set ℝ) ×ˢ Icc (-w) w) :=
    ((convex_singleton (0 : ℝ)).prod (convex_Icc (-w) w)).contractibleSpace
      ⟨(0, 0), rfl, by constructor <;> linarith [hw.1]⟩
  have hχI : HasEulerChar ↥(S' ∩ {x | gap ψ w x ≤ 0}) cC :=
    ((hcC.prod_contractible (Y := ↥(({0} : Set ℝ) ×ˢ Icc (-w) w))).of_homeomorph
      eI.symm).of_homeomorph (Homeomorph.setCongr hcolI.symm)
  have : Finite ↥(({0} : Set ℝ) ×ˢ ({-w, w} : Set ℝ)) :=
    ((finite_singleton (0 : ℝ)).prod ((finite_singleton w).insert (-w))).to_subtype
  have hχJ : HasEulerChar ↥((P ∪ R') ∩ Z) (2 * cC) := by
    have h1 := ((hcC.prod_finite ↥(({0} : Set ℝ) ×ˢ ({-w, w} : Set ℝ))).of_homeomorph
      eJ.symm).of_homeomorph (Homeomorph.setCongr hcolJ.symm)
    rwa [Nat.card_coe_set_eq, ncard_prod, ncard_singleton, one_mul,
      ncard_pair (by linarith [hw.1]), Nat.cast_two] at h1
  obtain rfl := hc₁.unique hχJ
  have hS'L := hc.left.isLevelPart.restrict hS'c hRc.isOpen_compl hS'e
  have hχS' := hasEulerChar_of_cut hS'L hcut.contMDiff (fun x hx => hcut.pair x hx.1)
    (fun x hx => hcut.triple x hx.1) hχI (ha₁.of_homeomorph (Homeomorph.setCongr hD'.symm))
    (hχJ.of_homeomorph (Homeomorph.setCongr (by
      rw [← hD', inter_assoc]
      refine congrArg (S' ∩ ·) ?_
      ext x
      exact ⟨fun h' => h'.2, fun h' => ⟨(show gap ψ w x = 0 from h').ge, h'⟩⟩)))
  rw [hχ.unique hχS'] at hle
  exact ⟨m, hm, by linarith⟩

end Manifold3.DoubleSum

end
