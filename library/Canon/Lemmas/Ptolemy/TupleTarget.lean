/-
The system of generic tuples of cosets.
-/
import Canon.Lemmas.Ptolemy.CellValue
import Canon.Lemmas.Ptolemy.DecorationIndependenceFiveTerm
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Generic tuples of cosets as a tuple system

A coset of the unitriangular group in `SL(n, ℂ)` is a flag with volumes. Cosets are in general
position when every choice of initial pieces of their flags with dimensions of sum `n` spans the
whole space. The tuples in general position form a tuple system for every group that acts by left
translations: a cone point is built column by column, each column outside finitely many proper
subspaces.

Route: the source takes the generic chains for granted; general position is phrased by spans, so
that the cone point needs no polynomial argument.

## Main definitions and results

* `Ptolemy.cosetFlag`: the flag of a coset.
* `Ptolemy.cosetTuples`: the tuple system.
* `Ptolemy.cosetTuples_mem_three_iff`: four cosets are in the system exactly when all their
  coordinates are nonzero.
* `Ptolemy.sum_cosetClass_eq_zero_of_mem`: the class of four cosets kills the boundaries of
  tuples of five.
* `Ptolemy.eq_one_of_smul_eq_of_mem`: positive-dimensional tuples have trivial stabiliser.
-/

noncomputable section

open Matrix Set Submodule Module

namespace Ptolemy

variable {n : ℕ}

/-! ### Spans of columns -/

/-- Vectors have nonzero determinant exactly when they span. -/
lemma seqDet_ne_zero_iff_span_eq_top (U : ℕ → Fin n → ℂ) :
    seqDet U ≠ 0 ↔ span ℂ (U '' Iio n) = ⊤ := by
  have hr : U '' Iio n = Set.range fun k : Fin n => U k := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_range]
    exact ⟨fun ⟨k, hk, e⟩ => ⟨⟨k, hk⟩, e⟩, fun ⟨k, e⟩ => ⟨k, k.2, e⟩⟩
  rw [hr, seqDet, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    ← linearIndependent_cols_iff_isUnit]
  exact ⟨fun h => h.span_eq_top_of_card_eq_finrank' (by simp),
    fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge (by simp)⟩

/-- The span of four blocks. -/
lemma span_blockCol (c : Fin 4 → ℕ → Fin n → ℂ) (t : Fin 4 → ℕ) :
    span ℂ (blockCol c t '' Iio (∑ i, t i)) = ⨆ i, span ℂ (c i '' Iio (t i)) := by
  refine le_antisymm (span_le.2 ?_) (iSup_le fun i => span_le.2 ?_)
  · rintro _ ⟨k, hk, rfl⟩
    obtain ⟨i, j, hj, rfl⟩ := exists_start_add hk
    rw [blockCol_start_add c hj]
    exact mem_iSup_of_mem i (subset_span ⟨j, hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨blockStart t i + j,
      lt_of_lt_of_le (Nat.add_lt_add_left hj _) (blockStart_add_le t i),
      blockCol_start_add c hj⟩

/-! ### The flag of a coset -/

/-- The span of the first `j` columns of a coset. -/
def cosetFlag (y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) (j : ℕ) :
    Submodule ℂ (Fin n → ℂ) :=
  span ℂ (colSeq (y.out : SpecialLinearGroup (Fin n) ℂ) '' Iio j)

/-- Any representative gives the flag. -/
lemma cosetFlag_mk (a : SpecialLinearGroup (Fin n) ℂ) (j : ℕ) :
    cosetFlag (a : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) j =
      span ℂ (colSeq (a : Matrix (Fin n) (Fin n) ℂ) '' Iio j) := by
  have key : ∀ g g' : SpecialLinearGroup (Fin n) ℂ,
      (g : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = g' →
      span ℂ (colSeq (g' : Matrix (Fin n) (Fin n) ℂ) '' Iio j) ≤
        span ℂ (colSeq (g : Matrix (Fin n) (Fin n) ℂ) '' Iio j) := by
    intro g g' h
    refine span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    by_cases hkn : k < n
    · rw [← sub_add_cancel (colSeq (g' : Matrix (Fin n) (Fin n) ℂ) k)
        (colSeq (g : Matrix (Fin n) (Fin n) ℂ) k)]
      exact add_mem (span_mono (Set.image_mono (Iio_subset_Iio (le_of_lt hk)))
        (coset_eq_iff.1 h k hkn)) (subset_span ⟨k, hk, rfl⟩)
    · simp [colSeq, hkn]
  exact le_antisymm (key _ _ (QuotientGroup.out_eq' _).symm) (key _ _ (QuotientGroup.out_eq' _))

/-- A translation moves the flag. -/
lemma cosetFlag_smul (a : SpecialLinearGroup (Fin n) ℂ)
    (y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) (j : ℕ) :
    cosetFlag (a • y) j = (cosetFlag y j).map (a : Matrix (Fin n) (Fin n) ℂ).mulVecLin := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  rw [MulAction.Quotient.smul_mk, cosetFlag_mk, cosetFlag_mk, Submodule.map_span, Set.image_image]
  refine congrArg (span ℂ) (Set.image_congr fun k _ => ?_)
  rw [smul_eq_mul, SpecialLinearGroup.coe_mul, colSeq_mul]
  rfl

/-- The flag begins with zero. -/
lemma cosetFlag_zero (y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    cosetFlag y 0 = ⊥ := by
  simp [cosetFlag]

/-- The flag ends with the whole space. -/
lemma cosetFlag_self (y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    cosetFlag y n = ⊤ :=
  (seqDet_ne_zero_iff_span_eq_top _).1 (by simp [seqDet_colSeq])

/-- A coordinate is nonzero exactly when the flags span. -/
lemma cosetDet_ne_zero_iff (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    {t : Fin 4 → ℕ} (ht : ∑ i, t i = n) :
    cosetDet q t ≠ 0 ↔ ⨆ i, cosetFlag (q i) (t i) = ⊤ := by
  rw [cosetDet, blockDet, seqDet_ne_zero_iff_span_eq_top]
  have hspan := span_blockCol (cosetCols q) t
  rw [ht] at hspan
  rw [hspan]
  rfl

/-- Vectors whose initial pieces are transversal to finitely many subspaces. -/
lemma exists_transversal (𝒲 : Finset (Submodule ℂ (Fin n → ℂ))) :
    ∃ v : ℕ → Fin n → ℂ, ∀ W ∈ 𝒲, ∀ j ≤ n,
      min n (finrank ℂ W + j) ≤ finrank ℂ ↥(W ⊔ span ℂ (v '' Iio j)) := by
  classical
  suffices h : ∀ m : ℕ, ∃ v : ℕ → Fin n → ℂ, ∀ W ∈ 𝒲, ∀ j ≤ m,
      min n (finrank ℂ W + j) ≤ finrank ℂ ↥(W ⊔ span ℂ (v '' Iio j)) from h n
  intro m
  induction m with
  | zero =>
    refine ⟨0, fun W _ j hj => (min_le_right _ _).trans ?_⟩
    rw [Nat.le_zero.1 hj, add_zero]
    exact Submodule.finrank_mono le_sup_left
  | succ m ih =>
    obtain ⟨v, hv⟩ := ih
    have : Finite {W // W ∈ 𝒲 ∧ W ⊔ span ℂ (v '' Iio m) ≠ ⊤} :=
      (𝒲.finite_toSet.subset fun W hW => hW.1).to_subtype
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
      (fun W : {W // W ∈ 𝒲 ∧ W ⊔ span ℂ (v '' Iio m) ≠ ⊤} => W.1 ⊔ span ℂ (v '' Iio m))
      (fun W => W.2.2)
    refine ⟨Function.update v m x, fun W hW j hj => ?_⟩
    have himage : ∀ j ≤ m, Function.update v m x '' Iio j = v '' Iio j := fun j hj =>
      Set.image_congr fun k hk => Function.update_of_ne (lt_of_lt_of_le hk hj).ne x v
    rcases hj.lt_or_eq with hj | rfl
    · rw [himage j (Nat.lt_succ_iff.1 hj)]
      exact hv W hW j (Nat.lt_succ_iff.1 hj)
    · have hle : W ⊔ span ℂ (v '' Iio m) ≤
          W ⊔ span ℂ (Function.update v m x '' Iio (m + 1)) := by
        rw [← himage m le_rfl]
        exact sup_le_sup_left (span_mono (Set.image_mono (Iio_subset_Iio m.le_succ))) _
      by_cases htop : W ⊔ span ℂ (v '' Iio m) = ⊤
      · rw [htop, top_le_iff] at hle
        rw [hle, finrank_top, finrank_fin_fun]
        exact min_le_left _ _
      · have hlt : W ⊔ span ℂ (v '' Iio m) <
            W ⊔ span ℂ (Function.update v m x '' Iio (m + 1)) :=
          lt_of_le_of_ne hle fun e => hx ⟨W, hW, htop⟩ <| by
            rw [show W ⊔ span ℂ (v '' Iio m) = _ from e]
            exact mem_sup_right (subset_span ⟨m, Nat.lt_succ_self m, Function.update_self ..⟩)
        have := hv W hW m le_rfl
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega

/-- A coset whose flag is transversal to finitely many subspaces. -/
lemma exists_coset_transversal (𝒲 : Finset (Submodule ℂ (Fin n → ℂ))) :
    ∃ y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n,
      ∀ W ∈ 𝒲, ∀ j ≤ n, n ≤ finrank ℂ W + j → W ⊔ cosetFlag y j = ⊤ := by
  classical
  obtain ⟨v, hv⟩ := exists_transversal (insert ⊥ 𝒲)
  have hd : seqDet v ≠ 0 := (seqDet_ne_zero_iff_span_eq_top v).2 <| by
    have h := hv ⊥ (Finset.mem_insert_self _ _) n le_rfl
    rw [bot_sup_eq, finrank_bot, zero_add, min_self] at h
    exact Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by rwa [finrank_fin_fun]))
  set e : Fin n → ℂ := fun k => if (k : ℕ) = 0 then (seqDet v)⁻¹ else 1 with he
  have he0 : ∀ k, e k ≠ 0 := fun k => by
    simp only [he]
    split_ifs
    exacts [inv_ne_zero hd, one_ne_zero]
  have hdet : (Matrix.of fun r (k : Fin n) => e k * v k r).det = 1 := by
    refine (det_mul_row e (Matrix.of fun r (k : Fin n) => v k r)).trans ?_
    change (∏ k, e k) * seqDet v = 1
    cases n with
    | zero => simp [seqDet]
    | succ n => simp [he, hd]
  let a : SpecialLinearGroup (Fin n) ℂ := ⟨_, hdet⟩
  refine ⟨QuotientGroup.mk a, fun W hW j hj hrank => ?_⟩
  have hspan : span ℂ (v '' Iio j) ≤ cosetFlag (QuotientGroup.mk a) j := by
    rw [cosetFlag_mk, span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hkn : k < n := lt_of_lt_of_le hk hj
    have : colSeq (Matrix.of fun r (k : Fin n) => e k * v k r) k = e ⟨k, hkn⟩ • v k := by
      ext r
      simp [colSeq, hkn]
    rw [SetLike.mem_coe, ← inv_smul_smul₀ (he0 ⟨k, hkn⟩) (v k), ← this]
    exact smul_mem _ _ (subset_span ⟨k, hk, rfl⟩)
  have h := hv W (Finset.mem_insert_of_mem hW) j hj
  rw [min_eq_left hrank] at h
  exact top_le_iff.1 <| (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (by rwa [finrank_fin_fun]))).ge.trans (sup_le_sup_left hspan W)

/-! ### The tuple system -/

/-- Cosets in general position. -/
def IsGeneralPosition {k : ℕ}
    (x : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) : Prop :=
  ∀ t : Fin (k + 1) → ℕ, ∑ i, t i = n → ⨆ i, cosetFlag (x i) (t i) = ⊤

/-- A subtuple of cosets in general position is in general position. -/
lemma IsGeneralPosition.comp {k l : ℕ}
    {x : Fin (l + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hx : IsGeneralPosition x) {e : Fin (k + 1) → Fin (l + 1)} (he : Function.Injective e) :
    IsGeneralPosition (x ∘ e) := by
  classical
  intro t ht
  have hzero : ∀ i, i ∉ Set.range e → Function.extend e t 0 i = 0 := fun i hi =>
    Function.extend_apply' t (0 : Fin (l + 1) → ℕ) i hi
  refine top_le_iff.1 ((hx (Function.extend e t 0) ?_).ge.trans (iSup_le fun i => ?_))
  · rw [← ht]
    refine (Fintype.sum_of_injective e he t (Function.extend e t 0) hzero fun i => ?_).symm
    exact (he.extend_apply t 0 i).symm
  · by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      rw [he.extend_apply]
      exact le_iSup (fun j => cosetFlag ((x ∘ e) j) (t j)) j
    · rw [hzero i hi, cosetFlag_zero]
      exact bot_le

/-- Finitely many tuples in general position have a common cone point. -/
lemma exists_cone_point {k : ℕ}
    (F : Finset (Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n))
    (hF : ∀ x ∈ F, IsGeneralPosition x) :
    ∃ y, ∀ x ∈ F, IsGeneralPosition (Fin.cons y x) := by
  classical
  let S : Finset (Fin (k + 1) → ℕ) := Fintype.piFinset fun _ => Finset.range (n + 1)
  obtain ⟨y, hy⟩ := exists_coset_transversal
    ((F ×ˢ S).image fun p => ⨆ i, cosetFlag (p.1 i) (p.2 i))
  refine ⟨y, fun x hx t ht => ?_⟩
  rw [Fin.sum_univ_succ] at ht
  have hle : ∀ i : Fin (k + 1), t i.succ ≤ n := fun i =>
    le_trans (Finset.single_le_sum (f := fun i => t i.succ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (by omega)
  set W := ⨆ i, cosetFlag (x i) (t i.succ) with hWdef
  have hW : W ∈ (F ×ˢ S).image fun p => ⨆ i, cosetFlag (p.1 i) (p.2 i) :=
    Finset.mem_image.2 ⟨(x, fun i => t i.succ), Finset.mem_product.2
      ⟨hx, Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (hle i))⟩, rfl⟩
  -- adding `t 0` columns of one coset spans, so `W` is not too small
  set P : Submodule ℂ (Fin n → ℂ) := span ℂ (Set.range fun j : Fin (t 0) =>
    colSeq ((x 0).out : SpecialLinearGroup (Fin n) ℂ) (t (Fin.succ 0) + j))
  have hP : finrank ℂ P ≤ t 0 := (finrank_range_le_card _).trans (Fintype.card_fin _).le
  have htop : (⊤ : Submodule ℂ (Fin n → ℂ)) ≤ W ⊔ P := by
    rw [← hF x hx (fun i => t i.succ + if i = 0 then t 0 else 0)
      (by simp [Finset.sum_add_distrib]; omega)]
    refine iSup_le fun i => ?_
    have hWi : cosetFlag (x i) (t i.succ) ≤ W ⊔ P :=
      le_sup_of_le_left (le_iSup (fun i => cosetFlag (x i) (t i.succ)) i)
    by_cases hi : i = 0
    · subst hi
      rw [if_pos rfl, cosetFlag, span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j < t (Fin.succ 0) + t 0 := hj
      by_cases hjt : j < t (Fin.succ 0)
      · exact hWi (subset_span ⟨j, hjt, rfl⟩)
      · refine mem_sup_right (subset_span ⟨⟨j - t (Fin.succ 0), by omega⟩, ?_⟩)
        show colSeq _ (t (Fin.succ 0) + (j - t (Fin.succ 0))) = _
        rw [Nat.add_sub_cancel' (not_lt.1 hjt)]
    · rw [if_neg hi, add_zero]
      exact hWi
  have hrank : n ≤ finrank ℂ W + t 0 := by
    have h1 := Submodule.finrank_mono htop
    rw [finrank_top, finrank_fin_fun] at h1
    have h2 := Submodule.finrank_add_le_finrank_add_finrank W P
    omega
  refine top_le_iff.1 ((hy W hW (t 0) (by omega) hrank).ge.trans (sup_le (iSup_le fun i => ?_) ?_))
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ i.succ)
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ 0)

variable {G : Type*} [Group G]
  [MulAction G (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)]

/-- The tuples of cosets in general position, for a group that acts by left translations. -/
def cosetTuples (h : ∀ g : G, ∃ a : SpecialLinearGroup (Fin n) ℂ,
      ∀ y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n, g • y = a • y) :
    CuspChains.TupleSystem G (SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) where
  mem _ x := IsGeneralPosition x
  comp_mem _ he hx := hx.comp he.injective
  smul_mem {k} g x hx t ht := by
    obtain ⟨a, ha⟩ := h g
    simp only [Pi.smul_apply, ha, cosetFlag_smul]
    rw [← Submodule.map_iSup, hx t ht, Submodule.map_top, LinearMap.range_eq_top]
    exact fun w => ⟨(↑(a⁻¹ : SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).mulVec w, by
      rw [mulVecLin_apply, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
        SpecialLinearGroup.coe_one, one_mulVec]⟩
  single_mem y t ht := by
    rw [Fin.sum_univ_one] at ht
    exact top_le_iff.1 ((cosetFlag_self y).ge.trans
      (le_trans (le_of_eq (by rw [ht])) (le_iSup _ 0)))
  exists_cone F hF := exists_cone_point F hF

variable {h : ∀ g : G, ∃ a : SpecialLinearGroup (Fin n) ℂ,
  ∀ y : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n, g • y = a • y}

/-- Four cosets are in the system exactly when no coordinate vanishes. -/
theorem cosetTuples_mem_three_iff
    (q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :
    (cosetTuples h).mem 3 q ↔ ∀ t : Fin 4 → ℕ, ∑ i, t i = n → cosetDet q t ≠ 0 :=
  ⟨fun hq t ht => (cosetDet_ne_zero_iff q ht).2 (hq t ht),
    fun hq t ht => (cosetDet_ne_zero_iff q ht).1 (hq t ht)⟩

/-- Five cosets of the system are generic. -/
theorem fiveGeneric_of_mem {q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hq : (cosetTuples h).mem 4 q) : FiveGeneric q := by
  intro t ht
  rw [seqDet_ne_zero_iff_span_eq_top]
  refine top_le_iff.1 ((hq t ht).ge.trans (iSup_le fun i => span_le.2 ?_))
  rintro _ ⟨j, hj, rfl⟩
  rw [Fin.sum_univ_five] at ht
  rcases Fin.eq_castSucc_or_eq_last i with ⟨l, rfl⟩ | rfl
  · set p : Fin 4 → ℕ := fun i => t i.castSucc with hp
    have hlt : blockStart p l + j < t 0 + t 1 + t 2 + t 3 := by
      have := blockStart_add_le p l
      simp only [Fin.sum_univ_four] at this
      have hj' : j < p l := hj
      simp only [hp] at this hj' ⊢
      simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc] at this
      omega
    refine subset_span ⟨blockStart p l + j, Set.mem_Iio.2 (by omega), ?_⟩
    rw [fiveCol, concatSeq, if_pos hlt]
    exact blockCol_start_add (fun i => fiveCosetCols q i.castSucc) hj
  · have hj' : j < t 4 := hj
    refine subset_span ⟨t 0 + t 1 + t 2 + t 3 + j, Set.mem_Iio.2 (by omega), ?_⟩
    rw [fiveCol, concatSeq, if_neg (by omega), Nat.add_sub_cancel_left]
    rfl

/-- The class of four cosets kills the boundaries of tuples of five. -/
theorem sum_cosetClass_eq_zero_of_mem (hn : 2 ≤ n)
    (q : Fin 5 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    (hq : (cosetTuples h).mem 4 q) :
    ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • cosetClass (q ∘ i.succAbove) = 0 :=
  sum_cosetClass_eq_zero hn (fiveGeneric_of_mem hq)

/-- A translation fixing a positive-dimensional tuple of the system is trivial. -/
theorem eq_one_of_smul_eq_of_mem {k : ℕ}
    {x : Fin (k + 2) → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n}
    (hx : (cosetTuples h).mem (k + 1) x) {a : SpecialLinearGroup (Fin n) ℂ}
    (ha : ∀ i, a • x i = x i) : a = 1 := by
  refine eq_one_of_smul_eq (q := ![x 0, x 1, x 1, x 1]) (i := 0) (j := 1) (by decide)
    (fun b c hbc => ?_) (ha 0) (ha 1)
  have he : Function.Injective ![(0 : Fin (k + 2)), 1] := by
    intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all
  have ht : ∑ i, (Pi.single 0 b + Pi.single 1 c : Fin 4 → ℕ) i = n := by
    simpa [Finset.sum_add_distrib] using hbc
  refine (cosetDet_ne_zero_iff _ ht).2 (top_le_iff.1 ?_)
  refine ((hx.comp he) ![b, c] (by simpa using hbc)).ge.trans (iSup_le fun i => ?_)
  fin_cases i
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ (0 : Fin 4))
  · exact le_trans (le_of_eq (by simp)) (le_iSup _ (1 : Fin 4))

end Ptolemy

end
