import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The stabiliser of a good pair is unipotent

An operator that commutes with the operator of a good pair and is killed by its covector lowers
the content: on the outermost cell of a hook it cannot reach a hook of larger arm without
breaking the length of the chain, and the covector kills the coefficient of the cell itself.  So
it is nilpotent.

## Main definitions

* `SkeinStructure.PlaneCurve.patternOp`, `SkeinStructure.PlaneCurve.patternCovector`: the pair
  following the pattern in a given basis.

## Main results

* `SkeinStructure.PlaneCurve.map_mem_span_of_commute_goodBasis`
* `SkeinStructure.PlaneCurve.isNilpotent_of_commute_goodBasis`
-/

open Module

noncomputable section

namespace SkeinStructure.PlaneCurve

/-- The next cell has content one less. -/
theorem content_nextCell (p : ℕ × ℕ) : content (nextCell p) = content p - 1 := by
  unfold content nextCell
  split <;> simp only <;> omega

/-- `k` steps lower the content by `k`. -/
theorem content_iterate_nextCell (p : ℕ × ℕ) (k : ℕ) :
    content (nextCell^[k] p) = content p - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', content_nextCell, ih]
    push_cast
    ring

/-- Different cells have different next cells. -/
theorem nextCell_injective : Function.Injective nextCell := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold nextCell at h
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, Prod.ext_iff] at h ⊢
  split_ifs at h <;> omega

/-- The steps run back along an arm to its diagonal cell. -/
theorem iterate_nextCell_arm {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    nextCell^[k] (i, j + k) = (i, j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,
      show nextCell (i, j + (k + 1)) = (i, j + k) by
        simp [nextCell, show i < j + (k + 1) by omega], ih]

/-- The steps run down along a leg. -/
theorem iterate_nextCell_leg {i j : ℕ} (h : j ≤ i) (k : ℕ) :
    nextCell^[k] (i, j) = (i + k, j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [nextCell, show ¬ i + k < j by omega]
    omega

/-- The operator of the pattern. -/
def patternOp {W : Type*} [AddCommGroup W] [Module ℂ W] {ν : YoungDiagram}
    (b : Basis ν.cells ℂ W) : End ℂ W :=
  b.constr ℂ (goodNext ν b)

/-- The covector of the pattern. -/
def patternCovector {W : Type*} [AddCommGroup W] [Module ℂ W] {ν : YoungDiagram}
    (b : Basis ν.cells ℂ W) : Dual ℂ W :=
  b.constr ℂ fun p => diagValue p.1

/-- A basis is good for its own pattern. -/
theorem isGoodBasis_pattern {W : Type*} [AddCommGroup W] [Module ℂ W] {ν : YoungDiagram}
    (b : Basis ν.cells ℂ W) :
    IsGoodBasis ν (patternOp b) (patternCovector b) b :=
  ⟨fun p => b.constr_basis ℂ _ p, fun p => b.constr_basis ℂ _ p⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {μ : YoungDiagram} {a T : End ℂ V}
  {η : Dual ℂ V} {b : Basis μ.cells ℂ V}

/-- A power of the operator moves a cell of a good basis along its hook. -/
theorem IsGoodBasis.pow_apply (hb : IsGoodBasis μ a η b) (k : ℕ) (p : μ.cells) :
    (a ^ k) (b p) = if h : nextCell^[k] p.1 ∈ μ.cells then b ⟨_, h⟩ else 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, hb.1, goodNext]
    split_ifs with h1 h2 h2
    · rw [ih]
      exact dif_pos h2
    · rw [ih]
      exact dif_neg h2
    · exfalso
      obtain ⟨⟨i, j⟩, hp⟩ := p
      simp only [Function.iterate_succ_apply] at h1 h2
      rcases lt_or_ge i j with hij | hij
      · refine h1 ?_
        rw [nextCell, if_pos hij]
        exact μ.up_left_mem le_rfl (by simp) hp
      · simp only [nextCell, if_neg (not_lt.2 hij)] at h1 h2
        rw [iterate_nextCell_leg (by omega)] at h2
        exact h1 (μ.up_left_mem (by omega) le_rfl h2)
    · exact map_zero _

/-- An operator commuting with a good pair and killed by its covector lowers the content. -/
theorem map_mem_span_of_commute_goodBasis (hb : IsGoodBasis μ a η b) (hT : Commute T a)
    (hη : η ∘ₗ T = 0) (p : μ.cells) :
    T (b p) ∈ Submodule.span ℂ (b '' {q | content q.1 < content p.1}) := by
  classical
  obtain ⟨⟨r, s⟩, hp⟩ := p
  set i := min r s
  have hii : (i, i) ∈ μ := μ.up_left_mem (min_le_left _ _) (min_le_right _ _) hp
  have hrow : i < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 hii
  -- the outer cell of the hook
  obtain ⟨c, hc⟩ : ∃ c, μ.rowLen i = i + c + 1 := ⟨μ.rowLen i - i - 1, by omega⟩
  have ht : (i, i + c) ∈ μ.cells := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, nextCell^[k] (i, i + c) = (r, s) := by
    rcases le_total r s with h | h
    · have hs : s < μ.rowLen r := YoungDiagram.mem_iff_lt_rowLen.1 hp
      have hir : i = r := min_eq_left h
      rw [hir] at hc ⊢
      obtain ⟨d, hd⟩ : ∃ d, r + c = s + d := ⟨r + c - s, by omega⟩
      exact ⟨d, hd ▸ iterate_nextCell_arm h d⟩
    · have hir : i = s := min_eq_right h
      rw [hir]
      refine ⟨(r - s) + c, ?_⟩
      rw [Function.iterate_add_apply, iterate_nextCell_arm le_rfl, iterate_nextCell_leg le_rfl,
        Nat.add_sub_cancel' h]
  have hcomm : ∀ m w, T ((a ^ m) w) = (a ^ m) (T w) := fun m w =>
    LinearMap.congr_fun (hT.pow_right m).eq w
  set v := T (b ⟨(i, i + c), ht⟩) with hv
  -- a cell of larger content is not reached
  have hout : ∀ q : μ.cells, (c : ℤ) ≤ content q.1 → q.1 ≠ (i, i + c) → b.repr v q = 0 := by
    rintro ⟨⟨x, y⟩, hq⟩ hcq hne
    simp only [content] at hcq
    obtain ⟨e, rfl⟩ : ∃ e, y = x + e := ⟨y - x, by omega⟩
    have he : c ≤ e := by omega
    have hrow' : x + e < μ.rowLen x := YoungDiagram.mem_iff_lt_rowLen.1 hq
    have hxi : x < i := by
      by_contra hle
      rw [not_lt] at hle
      have hanti := μ.rowLen_anti i x hle
      exact hne (Prod.ext (show x = i by omega) (show x + e = i + c by omega))
    obtain ⟨m, hm⟩ : ∃ m, μ.colLen i = i + m :=
      ⟨μ.colLen i - i, by have := YoungDiagram.mem_iff_lt_colLen.1 hii; omega⟩
    have hin : nextCell^[m + e] (x, x + e) ∈ μ.cells := by
      rw [Function.iterate_add_apply, iterate_nextCell_arm le_rfl, iterate_nextCell_leg le_rfl]
      exact μ.up_left_mem le_rfl hxi.le (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    have hzero : (a ^ (m + e)) (b ⟨(i, i + c), ht⟩) = 0 := by
      rw [hb.pow_apply]
      refine dif_neg fun h => ?_
      rw [show m + e = (m + (e - c)) + c by omega, Function.iterate_add_apply,
        iterate_nextCell_arm le_rfl, iterate_nextCell_leg le_rfl, YoungDiagram.mem_cells,
        YoungDiagram.mem_iff_lt_colLen] at h
      omega
    have hcoord : (b.coord ⟨_, hin⟩).comp (a ^ (m + e)) = b.coord ⟨(x, x + e), hq⟩ :=
      b.ext fun q => by
        rw [LinearMap.comp_apply, hb.pow_apply]
        simp only [Basis.coord_apply, Basis.repr_self]
        split_ifs with h
        · simp only [Basis.repr_self, Finsupp.single_apply, Subtype.ext_iff,
            (nextCell_injective.iterate (m + e)).eq_iff]
        · rw [map_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
          rintro rfl
          exact h hin
    rw [← Basis.coord_apply, ← hcoord, LinearMap.comp_apply, hv, ← hcomm, hzero, map_zero,
      map_zero]
  -- nor, as the covector kills the image, the cell itself
  have hdiag : ∀ q : μ.cells, content q.1 = 0 → η (b q) = 1 := fun q h => by
    rw [hb.2, diagValue, if_pos]
    simp only [content] at h
    omega
  have hself : b.repr v ⟨(i, i + c), ht⟩ = 0 := by
    have h0 : η ((a ^ c) v) = 0 := by
      rw [hv, ← hcomm]
      exact LinearMap.congr_fun hη _
    have : Fintype μ.cells := inferInstance
    rw [← b.sum_repr v, map_sum, map_sum, Finset.sum_eq_single ⟨(i, i + c), ht⟩, map_smul,
      map_smul, hb.pow_apply, dif_pos (show nextCell^[c] (i, i + c) ∈ μ.cells by
        rw [iterate_nextCell_arm le_rfl]; exact hii), hdiag _ (by
          rw [content_iterate_nextCell]; simp [content])] at h0
    · simpa using h0
    · intro q _ hq
      rcases le_or_gt (c : ℤ) (content q.1) with h | h
      · rw [hout q h fun e => hq (Subtype.ext e), zero_smul, map_zero, map_zero]
      · rw [map_smul, map_smul, hb.pow_apply]
        split_ifs with h'
        · rw [hb.2, diagValue, if_neg, smul_zero]
          have := content_iterate_nextCell q.1 c
          simp only [content] at this h ⊢
          omega
        · rw [map_zero, smul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  -- push down the hook
  have hmem : v ∈ Submodule.span ℂ (b '' {q | content q.1 < c}) := by
    rw [← b.linearCombination_repr v, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun q hq => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨q, show content q.1 < c from not_le.1 fun h => Finsupp.mem_support_iff.1 hq ?_, rfl⟩)
    by_cases he : q = ⟨(i, i + c), ht⟩
    exacts [he ▸ hself, hout q h fun e => he (Subtype.ext e)]
  have hpk : (a ^ k) (b ⟨(i, i + c), ht⟩) = b ⟨(r, s), hp⟩ := by
    rw [hb.pow_apply, dif_pos (show nextCell^[k] (i, i + c) ∈ μ.cells from hk ▸ hp)]
    simp only [hk]
  rw [← hpk, hcomm, ← hv]
  refine (Submodule.map_span_le _ _ _).2 ?_ ⟨v, hmem, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  rw [hb.pow_apply]
  split_ifs with h
  · refine Submodule.subset_span ⟨_, ?_, rfl⟩
    have hq' : content q.1 < c := hq
    have hck := content_iterate_nextCell (i, i + c) k
    rw [hk] at hck
    simp only [Set.mem_ofPred_eq, content_iterate_nextCell, hck]
    have : content (i, i + c) = c := by simp [content]
    omega
  · exact Submodule.zero_mem _

/-- The stabiliser of a good pair is unipotent: what commutes with the operator and is killed by
the covector is nilpotent. -/
theorem isNilpotent_of_commute_goodBasis {ι : Type*} {μ : YoungDiagram}
    {a T : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {b : Basis μ.cells ℂ (ι → ℂ)}
    (hb : IsGoodBasis μ a η b) (hT : Commute T a) (hη : η ∘ₗ T = 0) : IsNilpotent T := by
  have hdown : ∀ (k : ℕ) (p : μ.cells),
      (T ^ k) (b p) ∈ Submodule.span ℂ (b '' {q | content q.1 + k ≤ content p.1}) := by
    intro k
    induction k with
    | zero => exact fun p => Submodule.subset_span ⟨p, by simp, by simp⟩
    | succ k ih =>
      intro p
      rw [pow_succ, Module.End.mul_apply]
      refine (Submodule.map_span_le _ _ _).2 ?_
        ⟨_, map_mem_span_of_commute_goodBasis hb hT hη p, rfl⟩
      rintro _ ⟨q, hq, rfl⟩
      refine Submodule.span_mono (Set.image_mono fun r hr => ?_) (ih q)
      simp only [Set.mem_ofPred_eq] at hq hr ⊢
      push_cast
      omega
  set K := μ.cells.sup fun q => (content q).natAbs with hK
  refine ⟨2 * K + 1, b.ext fun p => ?_⟩
  rw [LinearMap.zero_apply]
  have hempty : {q : μ.cells | content q.1 + (2 * K + 1 : ℕ) ≤ content p.1} = ∅ := by
    ext q
    have h1 : (content p.1).natAbs ≤ K := Finset.le_sup (f := fun q => (content q).natAbs) p.2
    have h2 : (content q.1).natAbs ≤ K := Finset.le_sup (f := fun q => (content q).natAbs) q.2
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    push_cast
    omega
  have h := hdown (2 * K + 1) p
  rwa [hempty, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at h

end SkeinStructure.PlaneCurve

end
