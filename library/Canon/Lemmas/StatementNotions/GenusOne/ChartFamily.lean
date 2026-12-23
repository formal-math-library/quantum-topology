/-
The sections of a sheaf on a projective scheme, as submodules of its generic fibre.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ChartSystem
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Sum.Order

/-!
# Sheaves on a projective scheme as families of submodules

A sheaf without torsion on a projective scheme with the homogeneous coordinates `x i` is given by
its sections `C i` on the charts `x i ≠ 0`. Linear forms `y j` give other charts. Over the local
ring at a prime over which they cover, the complexes of the two coverings are exact together.

## Main definitions

* `StatementNotions.GenusOne.IsChartFamily`: the sections on the charts `x i ≠ 0`.
* `StatementNotions.GenusOne.sections`: the sections on the common parts of other charts.

## Main results

* `StatementNotions.GenusOne.IsChartFamily.isChartSystem`: the sections are a system of sections.
* `StatementNotions.GenusOne.IsChartFamily.isExact_iff`: the change of the charts.
* `StatementNotions.GenusOne.IsChartFamily.isWeaklyRegular_sections`: weak regularity on other charts.
-/

universe u

open RingTheory.Sequence

namespace StatementNotions.GenusOne

variable {R K W : Type u} [CommRing R] [Field K] [Algebra R K] [AddCommGroup W] [Module R W]
  [Module K W] [IsScalarTower R K W] {ι Ω : Type} [LinearOrder Ω]

/-- The submodules `C i` are the sections of a sheaf on the charts `x i ≠ 0`, where the `x i` are
homogeneous coordinates. -/
structure IsChartFamily (x : ι → K) (C : ι → Submodule R W) : Prop where
  ne_zero : ∀ i, x i ≠ 0
  smul_mem : ∀ i j, ∀ w ∈ C i, (x j / x i) • w ∈ C i
  exists_smul_mem : ∀ i j, ∀ w ∈ C i, ∃ k : ℕ, (x i / x j) ^ k • w ∈ C j

/-- The sections on the common part of the charts `z b ≠ 0`, `b ∈ t`: what the large powers of
`∏ z b / x i` bring into `C i`, for all `i`. -/
def sections (x : ι → K) (C : ι → Submodule R W) (z : Ω → K) (t : Finset Ω) : Submodule R W where
  carrier := {w | ∀ i, ∃ k : ℕ, ∀ n ≥ k, (∏ b ∈ t, z b / x i) ^ n • w ∈ C i}
  add_mem' {v w} hv hw i := by
    obtain ⟨k, hk⟩ := hv i
    obtain ⟨l, hl⟩ := hw i
    exact ⟨max k l, fun n hn => by
      rw [smul_add]
      exact add_mem (hk n (le_of_max_le_left hn)) (hl n (le_of_max_le_right hn))⟩
  zero_mem' i := ⟨0, fun n _ => by
    rw [smul_zero]
    exact zero_mem _⟩
  smul_mem' r w hw i := by
    obtain ⟨k, hk⟩ := hw i
    exact ⟨k, fun n hn => by
      rw [smul_comm]
      exact (C i).smul_mem r (hk n hn)⟩

variable {x : ι → K} {C : ι → Submodule R W} {z : Ω → K}

/-- Linear forms act on the sections on a chart. -/
theorem IsChartFamily.div_smul_mem (hC : IsChartFamily x C) {y : K}
    (hy : y ∈ Submodule.span R (Set.range x)) (i : ι) {w : W} (hw : w ∈ C i) :
    (y / x i) • w ∈ C i := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact hC.smul_mem i j w hw
  | zero =>
    rw [zero_div, zero_smul]
    exact zero_mem _
  | add y y' _ _ hy hy' =>
    rw [add_div, add_smul]
    exact add_mem hy hy'
  | smul r y _ hy =>
    rw [Algebra.smul_def, mul_div_assoc, mul_smul, algebraMap_smul]
    exact (C i).smul_mem r hy

theorem IsChartFamily.pow_div_smul_mem (hC : IsChartFamily x C) {y : K}
    (hy : y ∈ Submodule.span R (Set.range x)) (i : ι) (n : ℕ) {w : W} (hw : w ∈ C i) :
    (y / x i) ^ n • w ∈ C i := by
  induction n with
  | zero => rwa [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact hC.div_smul_mem hy i ih

theorem IsChartFamily.prod_smul_mem (hC : IsChartFamily x C)
    (hz : ∀ b, z b ∈ Submodule.span R (Set.range x)) (t : Finset Ω) (i : ι) (n : ℕ) {w : W}
    (hw : w ∈ C i) : (∏ b ∈ t, z b / x i) ^ n • w ∈ C i := by
  induction t using Finset.induction_on with
  | empty => rwa [Finset.prod_empty, one_pow, one_smul]
  | insert b t hb ih =>
    rw [Finset.prod_insert hb, mul_pow, mul_smul]
    exact hC.pow_div_smul_mem (hz b) i n ih

theorem IsChartFamily.mem_sections_iff (hC : IsChartFamily x C)
    (hz : ∀ b, z b ∈ Submodule.span R (Set.range x)) {t : Finset Ω} {w : W} :
    w ∈ sections x C z t ↔ ∀ i, ∃ k : ℕ, (∏ b ∈ t, z b / x i) ^ k • w ∈ C i := by
  refine forall_congr' fun i =>
    ⟨fun ⟨k, hk⟩ => ⟨k, hk k le_rfl⟩, fun ⟨k, hk⟩ => ⟨k, fun n hn => ?_⟩⟩
  rw [← Nat.sub_add_cancel hn, pow_add, mul_smul]
  exact hC.prod_smul_mem hz t i _ hk

/-- The sections of a chart family are a chart system. -/
theorem IsChartFamily.isChartSystem [Finite ι] (hC : IsChartFamily x C)
    (hz : ∀ b, z b ∈ Submodule.span R (Set.range x)) (hz0 : ∀ b, z b ≠ 0) :
    IsChartSystem z (sections x C z) where
  ne_zero := hz0
  mono s t hst w hw := by
    rw [hC.mem_sections_iff hz] at hw ⊢
    intro i
    obtain ⟨k, hk⟩ := hw i
    refine ⟨k, ?_⟩
    rw [← Finset.prod_sdiff hst, mul_pow, mul_smul]
    exact hC.prod_smul_mem hz _ i k hk
  smul_mem a t b hb w hw := by
    rw [hC.mem_sections_iff hz] at hw ⊢
    intro i
    obtain ⟨k, hk⟩ := hw i
    refine ⟨k + 1, ?_⟩
    have hx := hC.ne_zero i
    have hb0 := hz0 b
    have h : (∏ b ∈ t, z b / x i) ^ (k + 1) * (z a / z b) =
        (z a / x i) * ((∏ b ∈ t.erase b, z b / x i) ^ 1 * (∏ b ∈ t, z b / x i) ^ k) := by
      rw [pow_succ, ← Finset.mul_prod_erase t _ hb]
      field_simp
    rw [smul_smul, h, mul_smul, mul_smul]
    exact hC.div_smul_mem (hz a) i (hC.prod_smul_mem hz _ i 1 hk)
  exists_smul_mem a t b hb w hw := by
    rw [hC.mem_sections_iff hz] at hw
    choose k hk using hw
    have := Fintype.ofFinite ι
    refine ⟨Finset.univ.sup k, (hC.mem_sections_iff hz).2 fun i =>
      ⟨Finset.univ.sup k + Finset.univ.sup k, ?_⟩⟩
    have hN : (∏ b ∈ insert a t, z b / x i) ^ Finset.univ.sup k • w ∈ C i := by
      rw [← Nat.sub_add_cancel (Finset.le_sup (f := k) (Finset.mem_univ i)), pow_add, mul_smul]
      exact hC.prod_smul_mem hz _ i _ (hk i)
    generalize Finset.univ.sup k = n at hN ⊢
    have hx := hC.ne_zero i
    have hb0 := hz0 b
    have h : (∏ b ∈ t, z b / x i) ^ (n + n) * (z a / z b) ^ n =
        (∏ b ∈ t.erase b, z b / x i) ^ n * ((z a / x i) ^ n * (∏ b ∈ t, z b / x i) ^ n) := by
      rw [pow_add, ← Finset.mul_prod_erase t _ hb, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    rw [smul_smul, h, mul_smul]
    refine hC.prod_smul_mem hz _ i n ?_
    by_cases ha : a ∈ t
    · rw [Finset.insert_eq_of_mem ha] at hN
      rw [mul_smul]
      exact hC.pow_div_smul_mem (hz a) i n hN
    · rw [Finset.prod_insert ha] at hN
      rwa [← mul_pow]

omit [LinearOrder Ω] in
theorem sections_empty (z : Ω → K) : sections x C z ∅ = ⨅ i, C i := by
  ext w
  rw [Submodule.mem_iInf]
  refine forall_congr' fun i => ?_
  simp only [Finset.prod_empty, one_pow, one_smul]
  exact ⟨fun ⟨k, hk⟩ => hk k le_rfl, fun h => ⟨0, fun _ _ => h⟩⟩

theorem sections_map {Ω' : Type} [LinearOrder Ω'] (f : Ω ↪o Ω') (z : Ω' → K) (t : Finset Ω) :
    sections x C z (t.map f.toEmbedding) = sections x C (z ∘ f) t := by
  ext w
  refine forall_congr' fun i => exists_congr fun k => forall₂_congr fun n _ => ?_
  rw [Finset.prod_map]
  rfl

variable {κ : Type} {y : κ → K}

/-- The coordinates `x` and `y`, one after the other. -/
def joined (x : ι → K) (y : κ → K) (b : ι ⊕ₗ κ) : K := Sum.elim x y (ofLex b)

theorem joined_mem_span (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (b : ι ⊕ₗ κ) :
    joined x y b ∈ Submodule.span R (Set.range x) := match b with
  | Sum.inl i => Submodule.subset_span ⟨i, rfl⟩
  | Sum.inr j => hy j

variable [LinearOrder ι]

/-- The sections on one chart. -/
theorem IsChartFamily.sections_singleton (hC : IsChartFamily x C) (i : ι) :
    sections x C x {i} = C i := by
  ext w
  rw [hC.mem_sections_iff fun j => Submodule.subset_span ⟨j, rfl⟩]
  simp only [Finset.prod_singleton]
  refine ⟨fun h => ?_, fun h j => hC.exists_smul_mem i j w h⟩
  obtain ⟨k, hk⟩ := h i
  rwa [div_self (hC.ne_zero i), one_pow, one_smul] at hk

variable [LinearOrder κ]

/-- The order embedding of the first summand. -/
def inlEmb (ι κ : Type) [LinearOrder ι] [LinearOrder κ] : ι ↪o ι ⊕ₗ κ :=
  OrderEmbedding.ofStrictMono _ Sum.Lex.inl_strictMono

/-- The order embedding of the second summand. -/
def inrEmb (ι κ : Type) [LinearOrder ι] [LinearOrder κ] : κ ↪o ι ⊕ₗ κ :=
  OrderEmbedding.ofStrictMono _ Sum.Lex.inr_strictMono

variable [Fintype ι]

theorem IsChartFamily.isChartSystem_joined (hC : IsChartFamily x C)
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) :
    IsChartSystem (joined x y) (sections x C (joined x y)) :=
  hC.isChartSystem (joined_mem_span hy) fun b => match b with
    | Sum.inl i => hC.ne_zero i
    | Sum.inr j => hy0 j

/-- The charts `x i ≠ 0` cover. -/
theorem IsChartFamily.covers_inl [FaithfulSMul R K] (hC : IsChartFamily x C)
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) (ξ : Ideal R)
    [ξ.IsPrime] : Covers (joined x y) (fun t => atPrime ξ (sections x C (joined x y) t))
      (Finset.univ.map (inlEmb ι κ).toEmbedding) :=
  covers_atPrime (hC.isChartSystem_joined hy hy0) ξ (inlEmb ι κ) (inlEmb ι κ).toEmbedding (k := 0)
    fun b => by
      rw [zero_add, pow_one, pow_zero, mul_one]
      exact le_atPrime ξ _ (joined_mem_span hy b)

/-- A sequence that is weakly regular on the charts `x i ≠ 0` is weakly regular on the charts
`y j ≠ 0`, and on their common parts. -/
theorem IsChartFamily.isWeaklyRegular_sections [FaithfulSMul R K] (hC : IsChartFamily x C)
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) (ξ : Ideal R)
    [ξ.IsPrime] {rs : List R} (h : ∀ i, IsWeaklyRegular (atPrime ξ (C i)) rs) {t : Finset κ}
    (ht : t.Nonempty) : IsWeaklyRegular (atPrime ξ (sections x C y t)) rs := by
  have hG := (hC.isChartSystem_joined hy hy0).atPrime ξ
  have h₁ := hG.isWeaklyRegular_of_covers (hC.covers_inl hy hy0 ξ)
    (ht.map (f := (inrEmb ι κ).toEmbedding)) (rs := rs) fun a ha => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 ha
    refine hG.isWeaklyRegular_of_subset (s := ({i} : Finset ι).map (inlEmb ι κ).toEmbedding)
      (by simp) (by simp) ?_
    have h₂ : sections x C (joined x y) (({i} : Finset ι).map (inlEmb ι κ).toEmbedding) = C i :=
      (sections_map _ _ _).trans (hC.sections_singleton i)
    rw [h₂]
    exact h i
  have h₃ : sections x C (joined x y) (t.map (inrEmb ι κ).toEmbedding) = sections x C y t :=
    sections_map _ _ _
  rwa [h₃] at h₁

variable [Fintype κ]

/-- The charts `y j ≠ 0` cover over the local ring at `ξ`, if the `x i` are integral over the
`y j` there. -/
theorem IsChartFamily.covers_inr [FaithfulSMul R K] (hC : IsChartFamily x C)
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) (ξ : Ideal R)
    [ξ.IsPrime] {k : ℕ} (h : Submodule.span R (Set.range x) ^ (k + 1) ≤
      atPrime ξ (Submodule.span R (Set.range y) * Submodule.span R (Set.range x) ^ k)) :
    Covers (joined x y) (fun t => atPrime ξ (sections x C (joined x y) t))
      (Finset.univ.map (inrEmb ι κ).toEmbedding) :=
  covers_atPrime (hC.isChartSystem_joined hy hy0) ξ (inlEmb ι κ) (inrEmb ι κ).toEmbedding fun b =>
    h (Submodule.pow_mem_pow _ (joined_mem_span hy b) _)

/-- **Change of the charts**: the complex of the charts `x i ≠ 0` is exact over the local ring at
`ξ` if and only if the complex of the charts `y j ≠ 0` is. -/
theorem IsChartFamily.isExact_iff [FaithfulSMul R K] (hC : IsChartFamily x C)
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) (ξ : Ideal R)
    [ξ.IsPrime] {k : ℕ} (h : Submodule.span R (Set.range x) ^ (k + 1) ≤
      atPrime ξ (Submodule.span R (Set.range y) * Submodule.span R (Set.range x) ^ k)) :
    (IsExact fun t => atPrime ξ (sections x C x t)) ↔
      IsExact fun t => atPrime ξ (sections x C y t) := by
  have hG := (hC.isChartSystem_joined hy hy0).atPrime ξ
  have hx := isExactOn_map_iff (G := fun t => atPrime ξ (sections x C (joined x y) t)) (inlEmb ι κ)
  have hy' := isExactOn_map_iff (G := fun t => atPrime ξ (sections x C (joined x y) t)) (inrEmb ι κ)
  simp only [sections_map] at hx hy'
  have h₁ := hC.covers_inl hy hy0 ξ
  have h₂ := hC.covers_inr hy hy0 ξ h
  exact (hx.symm.trans ⟨IsExactOn.of_covers hG.mono (fun _ hA => hG.isExactOn (h₁.mono hA))
    fun _ hA => hG.isExactOn (h₂.mono hA), IsExactOn.of_covers hG.mono
    (fun _ hA => hG.isExactOn (h₂.mono hA)) fun _ hA => hG.isExactOn (h₁.mono hA)⟩).trans hy'

/-- One chart that covers over the local ring at `ξ` has only global sections there. -/
theorem IsChartFamily.isExact_of_one [FaithfulSMul R K] (hC : IsChartFamily x C) {y : Fin 1 → K}
    (hy : ∀ j, y j ∈ Submodule.span R (Set.range x)) (hy0 : ∀ j, y j ≠ 0) (ξ : Ideal R)
    [ξ.IsPrime] {k : ℕ} (h : Submodule.span R (Set.range x) ^ (k + 1) ≤
      atPrime ξ (Submodule.span R (Set.range y) * Submodule.span R (Set.range x) ^ k)) :
    IsExact fun t => atPrime ξ (sections x C y t) := by
  have hle : atPrime ξ (sections x C y {0}) ≤ atPrime ξ (sections x C y ∅) := by
    rintro w ⟨a, ha, hw⟩
    suffices H : ∀ i, w ∈ atPrime ξ (C i) by
      obtain ⟨b, hb, hbw⟩ := exists_forall_smul_mem Finset.univ ξ fun i _ => H i
      refine ⟨b, hb, ?_⟩
      rw [sections_empty, Submodule.mem_iInf]
      exact fun i => hbw i (Finset.mem_univ i)
    intro i
    obtain ⟨n, hn⟩ := hw i
    have h₁ := hn n le_rfl
    rw [Finset.prod_singleton] at h₁
    have h₂ : ∀ v ∈ atPrime ξ (C i), (x i / y 0) • v ∈ atPrime ξ (C i) := fun v hv => by
      obtain ⟨g, hg, hgG⟩ := hC.covers_inr hy hy0 ξ h (inlEmb ι (Fin 1) i)
      rw [Finset.sum_map, Fin.sum_univ_one] at hg
      have h₃ : g (inrEmb ι (Fin 1) 0) = x i / y 0 := by
        rw [← inv_div]
        exact eq_inv_of_mul_eq_one_left hg
      have h₄ : atPrime ξ (sections x C (joined x y)
          (({i} : Finset ι).map (inlEmb ι (Fin 1)).toEmbedding)) = atPrime ξ (C i) :=
        congrArg _ ((sections_map _ _ _).trans (hC.sections_singleton i))
      have h₅ := hgG (inrEmb ι (Fin 1) 0) (Finset.mem_map_of_mem _ (Finset.mem_univ _))
        (({i} : Finset ι).map (inlEmb ι (Fin 1)).toEmbedding) (by simp) v (h₄.ge hv)
      rw [h₃] at h₅
      exact h₄.le h₅
    have h₆ : ∀ n : ℕ, ∀ v ∈ atPrime ξ (C i), (x i / y 0) ^ n • v ∈ atPrime ξ (C i) := by
      intro n v hv
      induction n with
      | zero => rwa [pow_zero, one_smul]
      | succ n ih =>
        rw [pow_succ', mul_smul]
        exact h₂ _ ih
    have h₇ := h₆ n _ (le_atPrime ξ _ h₁)
    rw [smul_smul, ← mul_pow, div_mul_div_cancel₀ (hy0 0), div_self (hC.ne_zero i), one_pow,
      one_smul] at h₇
    obtain ⟨b, hb, hbw⟩ := h₇
    exact ⟨b * a, ξ.primeCompl.mul_mem hb ha, by rwa [mul_smul]⟩
  intro c hc h0
  refine ⟨shift 0 c, fun t => ?_, ?_⟩
  · rw [shift]
    split_ifs with ht
    · exact zero_mem _
    · obtain rfl : t = ∅ := Finset.eq_empty_of_forall_notMem fun j => by rwa [Subsingleton.elim j 0]
      exact zsmul_mem (hle (hc _)) _
  · have := coboundary_shift_add_shift_coboundary 0 c
    rw [h0] at this
    have h₀ : shift 0 (0 : Finset (Fin 1) → W) = 0 := funext fun t => shift_eq_zero rfl
    rwa [h₀, add_zero] at this

end StatementNotions.GenusOne
