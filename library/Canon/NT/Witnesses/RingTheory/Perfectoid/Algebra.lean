import Canon.RingTheory.Perfectoid.Algebra
import Canon.RingTheory.Perfectoid.Algebra.Sanity
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsPerfectClosure
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean


noncomputable section

open Filter Topology

namespace NT.Witnesses.RingTheory.Perfectoid.Algebra

variable (p : ℕ) [hp : Fact p.Prime]

def padicRoot : ℕ → ℂ_[p]
  | 0 => p
  | n + 1 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (padicRoot n) hp.out.pos)

theorem padicRoot_succ_pow (n : ℕ) : padicRoot p (n + 1) ^ p = padicRoot p n :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (padicRoot p n) hp.out.pos)

theorem norm_natCast_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  have := NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_natCast_lt_one p
  rwa [NT.Witnesses.RingTheory.Perfectoid.Field.padicComplexAbs_apply] at this

theorem natCast_ne_zero : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

def pseudoUniformizerRoots : PerfectoidField.PseudoUniformizerRoots ℂ_[p] p where
  root := padicRoot p
  root_succ_pow := padicRoot_succ_pow p
  root_zero_ne_zero := natCast_ne_zero p
  norm_root_zero_lt_one := norm_natCast_lt_one p
  norm_natCast_le := le_rfl

abbrev integers : Subring ℂ_[p] := (Valued.v : Valuation ℂ_[p] NNReal).integer

theorem mem_integers_iff {x : ℂ_[p]} : x ∈ integers p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (val := PadicComplex.valued p)).symm

theorem coe_integers : (integers p : Set ℂ_[p]) = Metric.closedBall 0 1 := by
  ext x; simp [mem_integers_iff]

theorem mem_span_singleton_iff {a : integers p} (ha : (a : ℂ_[p]) ≠ 0) (x : integers p) :
    x ∈ Ideal.span {a} ↔ ‖(x : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mem_integers_iff p).1 c.2)
  · intro h
    refine ⟨⟨(x : ℂ_[p]) / a, (mem_integers_iff p).2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp [div_mul_cancel₀ _ ha]

theorem mem_span_singleton_pow_iff {a : integers p} (ha : (a : ℂ_[p]) ≠ 0) (n : ℕ)
    (x : integers p) :
    x ∈ Ideal.span {a} ^ n ↔ ‖(x : ℂ_[p])‖ ≤ ‖(a : ℂ_[p])‖ ^ n := by
  rw [Ideal.span_singleton_pow, mem_span_singleton_iff p (by simpa using pow_ne_zero n ha),
    Subring.coe_pow, norm_pow]

theorem smodEq_iff {a : integers p} (ha : (a : ℂ_[p]) ≠ 0) (n : ℕ) (x y : integers p) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule (integers p) (integers p))] ↔
      ‖(x : ℂ_[p]) - y‖ ≤ ‖(a : ℂ_[p])‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, mem_span_singleton_pow_iff p ha,
    AddSubgroupClass.coe_sub]

theorem isAdicComplete {a : integers p} (ha : (a : ℂ_[p]) ≠ 0) (ha1 : ‖(a : ℂ_[p])‖ < 1) :
    IsAdicComplete (Ideal.span {a}) (integers p) := by
  have hpos : 0 < ‖(a : ℂ_[p])‖ := norm_pos_iff.2 ha
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · simp_rw [smodEq_iff p ha, ZeroMemClass.coe_zero, sub_zero] at hx
    refine Subtype.ext (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    simpa using (hx n).trans_lt hn
  · simp_rw [smodEq_iff p ha] at hf
    have hc : CauchySeq fun n => (f n : ℂ_[p]) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
      exact ⟨N, fun n hn => by rw [dist_eq_norm, norm_sub_rev]; exact (hf hn).trans_lt hN⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : ℂ_[p]) - L‖ ≤ ‖(a : ℂ_[p])‖ ^ n := fun n =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (eventually_atTop.2 ⟨n, fun m hm => hf hm⟩)
    have hL1 : L ∈ integers p := by
      rw [mem_integers_iff]
      have := hLn 0
      rw [pow_zero] at this
      calc ‖L‖ = ‖(L - f 0) + (f 0 : ℂ_[p])‖ := by rw [sub_add_cancel]
        _ ≤ max ‖L - f 0‖ ‖(f 0 : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact this) ((mem_integers_iff p).1 (f 0).2)
    exact ⟨⟨L, hL1⟩, fun n => (smodEq_iff p ha n _ _).2 (hLn n)⟩

theorem exists_pow_eq (x : integers p) : ∃ y : integers p, y ^ p = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ_[p]) hp.out.pos
  have h : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy]; exact (mem_integers_iff p).1 x.2
  exact ⟨⟨y, (mem_integers_iff p).2 ((pow_le_one_iff_of_nonneg (norm_nonneg y)
    hp.out.ne_zero).1 h)⟩, Subtype.ext (by simpa using hy)⟩

theorem norm_le_of_pow_le {x y : ℂ_[p]} (h : ‖x‖ ^ p ≤ ‖y‖ ^ p) : ‖x‖ ≤ ‖y‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.out.ne_zero).1 h

def rootOne : integers p :=
  ⟨padicRoot p 1, (mem_integers_iff p).2 (by
    have h : ‖padicRoot p 1‖ ^ p ≤ 1 := by
      rw [← norm_pow, padicRoot_succ_pow]; exact (norm_natCast_lt_one p).le
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h)⟩

theorem coe_rootOne_pow : ((rootOne p ^ p : integers p) : ℂ_[p]) = p := by
  rw [SubmonoidClass.coe_pow]; exact padicRoot_succ_pow p 0

theorem coe_rootOne_ne_zero : ((rootOne p : integers p) : ℂ_[p]) ≠ 0 := fun h => by
  have := coe_rootOne_pow p
  rw [SubmonoidClass.coe_pow, h, zero_pow hp.out.ne_zero] at this
  exact natCast_ne_zero p this.symm

theorem coe_rootOne_pow_ne_zero : ((rootOne p ^ p : integers p) : ℂ_[p]) ≠ 0 := by
  rw [coe_rootOne_pow]; exact natCast_ne_zero p

theorem norm_rootOne_pow_lt_one : ‖((rootOne p ^ p : integers p) : ℂ_[p])‖ < 1 := by
  rw [coe_rootOne_pow]; exact norm_natCast_lt_one p

theorem mem_span_rootOne {y : integers p}
    (h : ‖(y : ℂ_[p])‖ ^ p ≤ ‖((rootOne p ^ p : integers p) : ℂ_[p])‖) :
    ∃ d : integers p, y = rootOne p * d := by
  rw [SubmonoidClass.coe_pow, norm_pow] at h
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1
    ((mem_span_singleton_iff p (coe_rootOne_ne_zero p) y).2 (norm_le_of_pow_le p h))
  exact ⟨d, by rw [← hd, mul_comm]⟩

def maxIdeal : Ideal (integers p) where
  carrier := {x | ‖(x : ℂ_[p])‖ < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, norm_mul] at hx ⊢
    exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_integers_iff p).1 c.2)).trans_lt hx

theorem almostFlat_self {R : Type} [CommRing R] (I : Ideal R) : Module.AlmostFlat I R := by
  intro X Y _ _ _ _ f hf t ht ε _
  have := Module.Flat.lTensor_preserves_injective_linearMap (M := R) f hf
  rw [this (ht.trans (map_zero _).symm), smul_zero]

theorem isPerfectoidAlmost_integers :
    Algebra.IsPerfectoidAlmost p (maxIdeal p) (rootOne p) (integers p) where
  almostFlat := almostFlat_self _
  isAdicComplete := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]
    exact isAdicComplete p (coe_rootOne_pow_ne_zero p) (norm_rootOne_pow_lt_one p)
  frobenius_surjective x ε _ := by
    obtain ⟨y, hy⟩ := exists_pow_eq p (ε • x)
    exact ⟨y, 0, by rw [mul_zero, add_zero, hy]⟩
  frobenius_injective y c h ε _ := by
    rw [Algebra.algebraMap_self, RingHom.id_apply] at h
    obtain ⟨d, rfl⟩ := mem_span_rootOne p (y := y) (by
      rw [← norm_pow, ← SubmonoidClass.coe_pow, h, Subring.coe_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) ((mem_integers_iff p).1 c.2))
    exact ⟨ε * d, by rw [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]; ring⟩

theorem isPerfectoidAlmostQuotient_integers :
    Algebra.IsPerfectoidAlmostQuotient p (maxIdeal p) (rootOne p)
      (integers p ⧸ Ideal.span {rootOne p ^ p}) where
  almostFlat := almostFlat_self _
  frobenius_surjective x ε _ := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨w, hw⟩ := exists_pow_eq p (ε * z)
    exact ⟨Ideal.Quotient.mk _ w, by rw [← map_pow, hw, map_mul, smul_eq_mul]⟩
  frobenius_injective y hy ε _ := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem,
      mem_span_singleton_iff p (coe_rootOne_pow_ne_zero p)] at hy
    obtain ⟨d, rfl⟩ := mem_span_rootOne p (y := z) (by rwa [← norm_pow, ← SubmonoidClass.coe_pow])
    refine ⟨Ideal.Quotient.mk _ (ε * d), ?_⟩
    rw [Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, ← map_mul, ← map_mul]
    congr 1; ring

theorem isOpen_integers : IsOpen (integers p : Set ℂ_[p]) := by
  rw [coe_integers]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

theorem isAdic_integers : IsAdic (Ideal.span {rootOne p ^ p}) := by
  have ha := coe_rootOne_pow_ne_zero p
  have hpos : 0 < ‖((rootOne p ^ p : integers p) : ℂ_[p])‖ := norm_pos_iff.2 ha
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {rootOne p ^ p} ^ n : Ideal (integers p)) : Set (integers p)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖((rootOne p ^ p : integers p) : ℂ_[p])‖ ^ n) := by
      ext x; simp [mem_span_singleton_pow_iff p ha]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_rootOne_pow_lt_one p)
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, mem_span_singleton_pow_iff p ha] at hx
    simpa using hx.trans_lt hn

theorem isHuberRing : IsHuberRing ℂ_[p] where
  exists_isRingOfDefinition := ⟨integers p, isOpen_integers p, _,
    Submodule.fg_span_singleton _, isAdic_integers p⟩

theorem isIntegrallyClosedIn : IsIntegrallyClosedIn (integers p) ℂ_[p] := by
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  exact ⟨⟨x, (Valuation.integer.integers _).isIntegral_iff_v_le_one.1 hx⟩, rfl⟩

def huberPair : HuberPair ℂ_[p] where
  isHuberRing := isHuberRing p
  plus := integers p
  isRingOfIntegralElements := ⟨isOpen_integers p, isIntegrallyClosedIn p,
    by rw [coe_integers, powerBounded_eq_closedBall]⟩

attribute [local instance] NT.Witnesses.RingTheory.Perfectoid.Field.isPerfectoidField_padicComplex

def perfectoidAffinoidAlgebra : PerfectoidAffinoidAlgebra ℂ_[p] p ℂ_[p] where
  toHuberPair := huberPair p
  continuous_algebraMap := continuous_id
  isPerfectoidAlgebra := isPerfectoidAlgebra_padicComplex p

section Two

def pseudoUniformizerRootsTwo : PerfectoidField.PseudoUniformizerRoots ℂ_[2] 2 :=
  pseudoUniformizerRoots 2

theorem isPerfectoidAlmost_integersTwo :
    Algebra.IsPerfectoidAlmost 2 (maxIdeal 2) (rootOne 2) (integers 2) :=
  isPerfectoidAlmost_integers 2

theorem isPerfectoidAlmostQuotient_integersTwo :
    Algebra.IsPerfectoidAlmostQuotient 2 (maxIdeal 2) (rootOne 2)
      (integers 2 ⧸ Ideal.span {rootOne 2 ^ 2}) :=
  isPerfectoidAlmostQuotient_integers 2

def perfectoidAffinoidAlgebraTwo : PerfectoidAffinoidAlgebra ℂ_[2] 2 ℂ_[2] :=
  perfectoidAffinoidAlgebra 2

end Two


section Ball

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]

variable (C) in
def ball : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

omit [CompleteSpace C] in
theorem mem_ball_iff {x : C} : x ∈ ball C ↔ ‖x‖ ≤ 1 := Iff.rfl

omit [CompleteSpace C] in
theorem ball_mem_span_singleton_iff {a : ball C} (ha : (a : C) ≠ 0) (x : ball C) :
    x ∈ Ideal.span {a} ↔ ‖(x : C)‖ ≤ ‖(a : C)‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_iff.1 c.2)
  · intro h
    refine ⟨⟨(x : C) / a, mem_ball_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp [div_mul_cancel₀ _ ha]

omit [CompleteSpace C] in
theorem ball_mem_span_singleton_pow_iff {a : ball C} (ha : (a : C) ≠ 0) (n : ℕ) (x : ball C) :
    x ∈ Ideal.span {a} ^ n ↔ ‖(x : C)‖ ≤ ‖(a : C)‖ ^ n := by
  rw [Ideal.span_singleton_pow, ball_mem_span_singleton_iff (by simpa using pow_ne_zero n ha),
    SubmonoidClass.coe_pow, norm_pow]

omit [CompleteSpace C] in
theorem ball_smodEq_iff {a : ball C} (ha : (a : C) ≠ 0) (n : ℕ) (x y : ball C) :
    x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule (ball C) (ball C))] ↔
      ‖(x : C) - y‖ ≤ ‖(a : C)‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ball_mem_span_singleton_pow_iff ha,
    AddSubgroupClass.coe_sub]

theorem ball_isAdicComplete {a : ball C} (ha : (a : C) ≠ 0) (ha1 : ‖(a : C)‖ < 1) :
    IsAdicComplete (Ideal.span {a}) (ball C) := by
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · simp_rw [ball_smodEq_iff ha, ZeroMemClass.coe_zero, sub_zero] at hx
    refine Subtype.ext (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    simpa using (hx n).trans_lt hn
  · simp_rw [ball_smodEq_iff ha] at hf
    have hc : CauchySeq fun n => (f n : C) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
      exact ⟨N, fun n hn => by rw [dist_eq_norm, norm_sub_rev]; exact (hf hn).trans_lt hN⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : C) - L‖ ≤ ‖(a : C)‖ ^ n := fun n =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (eventually_atTop.2 ⟨n, fun m hm => hf hm⟩)
    have hL1 : L ∈ ball C := by
      rw [mem_ball_iff]
      have := hLn 0
      rw [pow_zero] at this
      calc ‖L‖ = ‖(L - f 0) + (f 0 : C)‖ := by rw [sub_add_cancel]
        _ ≤ max ‖L - f 0‖ ‖(f 0 : C)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact this) (mem_ball_iff.1 (f 0).2)
    exact ⟨⟨L, hL1⟩, fun n => (ball_smodEq_iff ha n _ _).2 (hLn n)⟩

omit [CompleteSpace C] in
theorem isOpen_ball : IsOpen (ball C : Set C) := by
  have h := IsUltrametricDist.isOpen_closedBall (0 : C) one_ne_zero
  convert h using 1
  ext; simp [mem_ball_iff]

omit [CompleteSpace C] in
theorem ball_isAdic {a : ball C} (ha : (a : C) ≠ 0) (ha1 : ‖(a : C)‖ < 1) :
    IsAdic (Ideal.span {a}) := by
  have hpos : 0 < ‖(a : C)‖ := norm_pos_iff.2 ha
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {a} ^ n : Ideal (ball C)) : Set (ball C)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖(a : C)‖ ^ n) := by
      ext x; simp [ball_mem_span_singleton_pow_iff ha]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, ball_mem_span_singleton_pow_iff ha] at hx
    simpa using hx.trans_lt hn

variable (C) in
def ballUnif : ball C :=
  ⟨Classical.choose (NormedField.exists_norm_lt_one C),
    (Classical.choose_spec (NormedField.exists_norm_lt_one C)).2.le⟩

omit [CompleteSpace C] in
theorem ballUnif_ne_zero : (ballUnif C : C) ≠ 0 :=
  norm_pos_iff.1 (Classical.choose_spec (NormedField.exists_norm_lt_one C)).1

omit [CompleteSpace C] in
theorem norm_ballUnif_lt_one : ‖(ballUnif C : C)‖ < 1 :=
  (Classical.choose_spec (NormedField.exists_norm_lt_one C)).2

omit [CompleteSpace C] in
theorem isHuberRing_of_ball : IsHuberRing C where
  exists_isRingOfDefinition := ⟨ball C, isOpen_ball, _, Submodule.fg_span_singleton _,
    ball_isAdic ballUnif_ne_zero norm_ballUnif_lt_one⟩

omit [CompleteSpace C] in
theorem ball_integers : Valuation.Integers (NormedField.valuation (K := C)) (ball C) where
  hom_inj := Subtype.val_injective
  map_le_one x := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact x.2
  exists_of_le_one {r} hr := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at hr
    exact ⟨⟨r, hr⟩, rfl⟩

omit [CompleteSpace C] in
theorem isIntegrallyClosedIn_ball : IsIntegrallyClosedIn (ball C) C := by
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  have h := ball_integers.isIntegral_iff_v_le_one.1 hx
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h
  exact ⟨⟨x, h⟩, rfl⟩

variable (C) in
def huberPairBall : HuberPair C where
  isHuberRing := isHuberRing_of_ball
  plus := ball C
  isRingOfIntegralElements := ⟨isOpen_ball, isIntegrallyClosedIn_ball,
    by rw [powerBounded_eq_closedBall]; intro x hx; exact mem_closedBall_zero_iff.2 hx⟩

end Ball

section PerfectField

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]
  [CharP C p] (hroot : ∀ x : C, ∃ y : C, y ^ p = x)

omit [CompleteSpace C] [IsUltrametricDist C] [CharP C p] in
theorem normedAbs_apply (x : C) : NormedField.toAbsoluteValue C x = ‖x‖ := rfl

include hroot

omit [CompleteSpace C] [IsUltrametricDist C] [CharP C p] [Fact p.Prime] in
theorem exists_pow_pow_eq (k : ℕ) (x : C) : ∃ y : C, y ^ p ^ k = x := by
  induction k generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih x
    obtain ⟨y, hy⟩ := hroot z
    exact ⟨y, by rw [pow_succ', pow_mul, hy, hz]⟩

omit [CompleteSpace C] [IsUltrametricDist C] [CharP C p] in
theorem exists_between_one (ε : ℝ) (hε : 1 < ε) : ∃ x : C, 1 < ‖x‖ ∧ ‖x‖ < ε := by
  obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm C
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖z‖ hε
  obtain ⟨y, hy⟩ := exists_pow_pow_eq p hroot k z
  have hyn : ‖y‖ ^ p ^ k = ‖z‖ := by rw [← norm_pow, hy]
  refine ⟨y, ?_, ?_⟩
  · by_contra h
    have := pow_le_one₀ (norm_nonneg y) (not_lt.1 h) (n := p ^ k)
    linarith
  · by_contra h
    have h1 := pow_le_pow_left₀ (zero_le_one.trans hε.le) (not_lt.1 h) (p ^ k)
    have h2 : ε ^ k ≤ ε ^ p ^ k :=
      pow_le_pow_right₀ hε.le (Nat.lt_pow_self hp.out.one_lt).le
    linarith

theorem definesPerfectoidField : (NormedField.toAbsoluteValue C).DefinesPerfectoidField p where
  definesNonarchimedeanField :=
    { isNonarchimedean := IsUltrametricDist.norm_add_le_max
      isNontrivial := by
        obtain ⟨z, hz⟩ := NormedField.exists_one_lt_norm C
        exact ⟨z, norm_pos_iff.1 (zero_lt_one.trans hz), hz.ne'⟩
      hasBasis_nhds := fun x => by
        refine (Metric.nhds_basis_ball (x := x)).congr (fun _ => Iff.rfl) fun ε _ => ?_
        ext y
        simp [Metric.mem_ball, dist_eq_norm, normedAbs_apply]
      exists_tendsto := fun u hu => by
        refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε => ?_)
        obtain ⟨N, hN⟩ := hu ε hε
        exact ⟨N, fun m hm n hn => by
          simpa [dist_eq_norm, normedAbs_apply] using hN m hm n hn⟩ }
  lt_one := by
    show ‖(p : C)‖ < 1
    rw [CharP.cast_eq_zero, norm_zero]; exact one_pos
  exists_between_one ε hε := exists_between_one p hroot ε hε
  exists_pow_add_mul x hx := by
    obtain ⟨y, hy⟩ := hroot x
    refine ⟨y, 0, ?_, by simp, by rw [hy, mul_zero, add_zero]⟩
    have h : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy]; exact hx
    exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 h

theorem isPerfectoidField_of : IsPerfectoidField C p :=
  ⟨hp.out, ⟨_, definesPerfectoidField p hroot⟩⟩

theorem isPerfectoidAlgebra_self [IsPerfectoidField C p] : IsPerfectoidAlgebra C p C := by
  have hpb := powerBounded_eq_closedBall (F := C)
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one C
  refine ⟨?_, ?_, ⟨ϖ, norm_pos_iff.1 h0, h1, ?_, fun x hx => ?_⟩⟩
  · rw [hpb]; exact IsUltrametricDist.isOpen_closedBall (0 : C) one_ne_zero
  · rw [hpb]; exact isBounded_closedBall
  · rw [CharP.cast_eq_zero, norm_zero]; exact h0.le
  · rw [hpb, mem_closedBall_zero_iff] at hx
    obtain ⟨y, hy⟩ := hroot x
    refine ⟨y, ?_, 0, by rw [hpb]; simp, by rw [hy, mul_zero, add_zero]⟩
    rw [hpb, mem_closedBall_zero_iff]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 (by rwa [← norm_pow, hy])

omit [CompleteSpace C] [Fact p.Prime] hroot in
theorem ball_charP : CharP (ball C) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff C p x, ← map_natCast (ball C).subtype x]
    exact ⟨fun h => by rw [h, map_zero], fun h => Subtype.ext (by simpa using h)⟩⟩

omit [CompleteSpace C] in
theorem ball_perfectRing : letI := ball_charP (C := C) p; PerfectRing (ball C) p := by
  let := ball_charP (C := C) p
  refine PerfectRing.ofSurjective _ p fun x => ?_
  obtain ⟨y, hy⟩ := hroot (x : C)
  have h : ‖y‖ ^ p ≤ 1 := by rw [← norm_pow, hy]; exact x.2
  exact ⟨⟨y, (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 h⟩,
    Subtype.ext (by simp [frobenius_def, hy])⟩

end PerfectField

theorem isAdicComplete_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (a : A) (b : B) (hab : e a = b) [IsAdicComplete (Ideal.span {b}) B] :
    IsAdicComplete (Ideal.span {a}) A := by
  have key : ∀ n (x y : A), x ≡ y [SMOD (Ideal.span {a} ^ n • ⊤ : Submodule A A)] ↔
      e x ≡ e y [SMOD (Ideal.span {b} ^ n • ⊤ : Submodule B B)] := fun n x y => by
    simp only [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, ← hab, ← map_sub, ← map_pow, map_dvd_iff]
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · refine e.injective ((IsHausdorff.haus' (I := Ideal.span {b}) (e x) fun n => ?_).trans
      (map_zero e).symm)
    simpa using (key n x 0).1 (hx n)
  · obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := Ideal.span {b}) (fun n => e (f n))
      fun {m n} h => (key m _ _).1 (hf h)
    exact ⟨e.symm L, fun n => (key n _ _).2 (by simpa using hL n)⟩

section PFinite

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]
  [CharP C p] (hroot : ∀ x : C, ∃ y : C, y ^ p = x) [IsPerfectoidField C p]
  [IsNonarchimedeanField C]

variable (C) in
def affinoidAlgebraBall : AffinoidAlgebra C C where
  toHuberPair := huberPairBall C
  continuous_algebraMap := continuous_id

def affinoidBall : PerfectoidAffinoidAlgebra C p C where
  toAffinoidAlgebra := affinoidAlgebraBall C
  isPerfectoidAlgebra := isPerfectoidAlgebra_self p hroot

omit [CompleteSpace C] [IsNonarchimedeanField C] in
theorem finsupp_fin_zero (t : Fin 0 →₀ ℕ) : t = 0 := Finsupp.ext fun i => i.elim0

variable (C) in
def tateZeroEval : MvPowerSeries.tateAlgebra C (Fin 0) →ₐ[C] C :=
  { (MvPowerSeries.constantCoeff (σ := Fin 0) (R := C)).comp
      (MvPowerSeries.tateAlgebra C (Fin 0)).val.toRingHom with
    commutes' := fun c => by
      change MvPowerSeries.constantCoeff (algebraMap C (MvPowerSeries (Fin 0) C) c) = c
      rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] }

omit [CompleteSpace C] [IsNonarchimedeanField C] in
theorem tateZeroEval_apply (f : MvPowerSeries.tateAlgebra C (Fin 0)) :
    tateZeroEval C f = MvPowerSeries.coeff (0 : Fin 0 →₀ ℕ) (f : MvPowerSeries (Fin 0) C) := rfl

omit [CompleteSpace C] [IsNonarchimedeanField C] in
theorem continuous_tateZeroEval : Continuous (tateZeroEval C) := by
  have h : Continuous fun f : MvPowerSeries.tateAlgebra C (Fin 0) => UniformFun.ofFun
      fun t : Fin 0 →₀ ℕ => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 0) C) :=
    continuous_induced_dom
  exact (UniformFun.uniformContinuous_eval (β := C) (0 : Fin 0 →₀ ℕ)).continuous.comp h

omit [CompleteSpace C] [IsNonarchimedeanField C] in
theorem continuous_algebraMap_tate :
    Continuous (algebraMap C (MvPowerSeries.tateAlgebra C (Fin 0))) := by
  refine continuous_induced_rng.2 ?_
  have h : (fun c : C => UniformFun.ofFun fun t : Fin 0 →₀ ℕ => MvPowerSeries.coeff t
      ((algebraMap C (MvPowerSeries.tateAlgebra C (Fin 0)) c : MvPowerSeries (Fin 0) C))) =
      fun c => UniformFun.ofFun fun _ => c := by
    funext c
    congr 1
    funext t
    rw [finsupp_fin_zero t, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.constantCoeff (algebraMap C (MvPowerSeries (Fin 0) C) c) = c
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C]
  rw [Function.comp_def, h]
  exact UniformContinuous.continuous <|
    (UniformFun.hasBasis_uniformity (Fin 0 →₀ ℕ) C).tendsto_right_iff.2 fun V hV =>
      Filter.mem_of_superset hV fun _ hx _ => hx

omit [CompleteSpace C] [IsNonarchimedeanField C] in
theorem isQuotientMap_tateZeroEval : IsQuotientMap (tateZeroEval C) := by
  have l : Function.LeftInverse (tateZeroEval C) (algebraMap C _) := fun c =>
    (tateZeroEval C).commutes c
  have r : Function.RightInverse (tateZeroEval C) (algebraMap C _) := fun f => by
    refine Subtype.ext (MvPowerSeries.ext fun t => ?_)
    rw [finsupp_fin_zero t, tateZeroEval_apply]
    change MvPowerSeries.coeff 0 (algebraMap C (MvPowerSeries (Fin 0) C) _) = _
    rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.constantCoeff_C]
  exact (IsOpenMap.of_inverse continuous_algebraMap_tate l r).isQuotientMap
    continuous_tateZeroEval l.surjective

def perfectClosureEquiv :
    letI := ball_charP (C := C) p; PerfectClosure (ball C) p ≃+* ball C :=
  letI := ball_charP (C := C) p
  letI := ball_perfectRing p hroot
  IsPerfectClosure.equiv (PerfectClosure.of (ball C) p) (RingHom.id _) p

omit [CompleteSpace C] [IsPerfectoidField C p] [IsNonarchimedeanField C] in
theorem perfectClosureEquiv_of (x : ball C) :
    letI := ball_charP (C := C) p
    perfectClosureEquiv p hroot (PerfectClosure.of (ball C) p x) = x := by
  let := ball_charP (C := C) p
  let := ball_perfectRing p hroot
  exact IsPerfectClosure.equiv_comp_apply (PerfectClosure.of (ball C) p) (RingHom.id _) p x

omit [IsPerfectoidField C p] [IsNonarchimedeanField C] in
include hroot in
theorem perfectClosure_isAdicComplete :
    letI := ball_charP (C := C) p
    IsAdicComplete (Ideal.span {PerfectClosure.of (ball C) p (ballUnif C)})
      (PerfectClosure (ball C) p) := by
  let := ball_charP (C := C) p
  have := ball_isAdicComplete (ballUnif_ne_zero (C := C)) norm_ballUnif_lt_one
  exact isAdicComplete_of_ringEquiv (perfectClosureEquiv p hroot) _ (ballUnif C)
    (perfectClosureEquiv_of p hroot _)

def pFinitePresentation : (affinoidBall p hroot).PFinitePresentation where
  S := C
  affinoid := affinoidAlgebraBall C
  isTopologicallyFiniteType := ⟨⟨0, tateZeroEval C, isQuotientMap_tateZeroEval⟩, by
    rw [powerBounded_eq_closedBall]; ext x; exact mem_closedBall_zero_iff.symm⟩
  isReduced := inferInstance
  ϖ := ballUnif C
  ϖ_ne_zero := ballUnif_ne_zero
  norm_ϖ_lt_one := norm_ballUnif_lt_one
  ϖplus := ballUnif C
  coe_ϖplus := rfl
  charP := ball_charP p
  equiv :=
    letI := ball_charP (C := C) p
    haveI := perfectClosure_isAdicComplete p hroot
    (perfectClosureEquiv p hroot).symm.trans (AdicCompletion.ofAlgEquiv
      (Ideal.span {PerfectClosure.of (ball C) p (ballUnif C)})).toRingEquiv
  equiv_symm_algebraMap c x hx := by
    let := ball_charP (C := C) p
    have := perfectClosure_isAdicComplete p hroot
    show ((perfectClosureEquiv p hroot) ((AdicCompletion.ofAlgEquiv
      (Ideal.span {PerfectClosure.of (ball C) p (ballUnif C)})).symm
      (algebraMap _ _ (PerfectClosure.of (ball C) p x))) : C) = algebraMap C C c
    rw [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact (congrArg Subtype.val (perfectClosureEquiv_of p hroot x)).trans hx

end PFinite

section Concrete

abbrev LaurentFp : Type := LaurentSeries (ZMod p)

instance laurentFp_isRankOneDiscrete :
    (Valued.v : Valuation (LaurentFp p) (WithZero (Multiplicative ℤ))).IsRankOneDiscrete := by
  have : (Valued.v : Valuation (LaurentFp p) (WithZero (Multiplicative ℤ))).IsNontrivial := by
    refine ⟨⟨HahnSeries.ofPowerSeries ℤ (ZMod p) PowerSeries.X, ?_, ?_⟩⟩
    all_goals
      have := LaurentSeries.valuation_X_pow (ZMod p) 1
      rw [pow_one] at this
      rw [this]
      decide
  exact Valuation.IsRankOneDiscrete.mk' _

instance laurentFp_rankOne :
    (Valued.v : Valuation (LaurentFp p) (WithZero (Multiplicative ℤ))).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne _ (e := 2) one_lt_two

instance : NontriviallyNormedField (LaurentFp p) := Valued.toNontriviallyNormedField _ _

instance : IsUltrametricDist (LaurentFp p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (Valued.isNonarchimedean_norm (LaurentFp p) (WithZero (Multiplicative ℤ)))

instance : CharP (LaurentFp p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (LaurentFp p)).injective p

abbrev LaurentFpAlgCl : Type := AlgebraicClosure (LaurentFp p)

instance : NontriviallyNormedField (LaurentFpAlgCl p) :=
  spectralNorm.nontriviallyNormedField (LaurentFp p) (LaurentFpAlgCl p)

instance : NormedAlgebra (LaurentFp p) (LaurentFpAlgCl p) := spectralNorm.normedAlgebra _ _

instance : IsUltrametricDist (LaurentFpAlgCl p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := LaurentFp p) (L := LaurentFpAlgCl p))

instance : CharP (LaurentFpAlgCl p) p :=
  charP_of_injective_algebraMap (algebraMap (LaurentFp p) (LaurentFpAlgCl p)).injective p

abbrev LaurentFpComplete : Type := UniformSpace.Completion (LaurentFpAlgCl p)

instance : IsUltrametricDist (LaurentFpComplete p) :=
  IsUltrametricDist.of_normedAlgebra (LaurentFpAlgCl p)

instance : NontriviallyNormedField (LaurentFpComplete p) where
  __ := (inferInstance : NormedField (LaurentFpComplete p))
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := LaurentFpAlgCl p)
    exact ⟨x, by rwa [UniformSpace.Completion.norm_coe]⟩

instance : CharP (LaurentFpComplete p) p :=
  charP_of_injective_ringHom (UniformSpace.Completion.coeRingHom
    (α := LaurentFpAlgCl p)).injective p

theorem laurentFpComplete_exists_pow_eq (x : LaurentFpComplete p) :
    ∃ y : LaurentFpComplete p, y ^ p = x := by
  have hx : x ∈ closure (Set.range fun y : LaurentFpComplete p => y ^ p) := by
    refine closure_mono ?_ (UniformSpace.Completion.denseRange_coe x)
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq z hp.out.pos
    exact ⟨(w : LaurentFpComplete p), by
      rw [← hw]; exact (map_pow UniformSpace.Completion.coeRingHom w p).symm⟩
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose y hy using hu
  have hy' : ∀ n, y n ^ p = u n := hy
  have key : ∀ a b : LaurentFpComplete p, ‖a - b‖ ^ p = ‖a ^ p - b ^ p‖ := fun a b => by
    rw [← norm_pow, sub_pow_char]
  have hc : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε ^ p) (pow_pos hε p)
    refine ⟨N, fun m hm n hn => ?_⟩
    have := hN m hm n hn
    rw [dist_eq_norm, ← hy' m, ← hy' n, ← key] at this
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ p hε.le this
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨z, tendsto_nhds_unique (hz.pow p) ?_⟩
  have : (fun n => y n ^ p) = u := funext hy'
  rw [this]; exact hlim

theorem isPerfectoidField_laurentFpComplete : IsPerfectoidField (LaurentFpComplete p) p :=
  isPerfectoidField_of p (laurentFpComplete_exists_pow_eq p)

attribute [local instance] isPerfectoidField_laurentFpComplete

instance isNonarchimedeanField_laurentFpComplete : IsNonarchimedeanField (LaurentFpComplete p) :=
  ⟨⟨_, (definesPerfectoidField p (laurentFpComplete_exists_pow_eq p)).definesNonarchimedeanField⟩⟩

def laurentAffinoid : PerfectoidAffinoidAlgebra (LaurentFpComplete p) p (LaurentFpComplete p) :=
  affinoidBall p (laurentFpComplete_exists_pow_eq p)

def laurentPFinitePresentation : (laurentAffinoid p).PFinitePresentation :=
  pFinitePresentation p (laurentFpComplete_exists_pow_eq p)

def laurentPFinitePresentationTwo : (laurentAffinoid 2).PFinitePresentation :=
  laurentPFinitePresentation 2

end Concrete


section EvalOne

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]

omit [CompleteSpace C] in
theorem tendsto_coeff_tate (f : MvPowerSeries.tateAlgebra C (Fin 1)) :
    Tendsto (fun t => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C)) cofinite (𝓝 0) := by
  have h := f.2
  change MvPowerSeries.IsRestricted (1 : Fin 1 → ℝ) _ at h
  rw [MvPowerSeries.IsRestricted] at h
  simp only [Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one] at h
  exact tendsto_zero_iff_norm_tendsto_zero.2 h

theorem summable_coeff_tate (f : MvPowerSeries.tateAlgebra C (Fin 1)) :
    Summable fun t => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_coeff_tate f)

omit [CompleteSpace C] in
theorem nonarchimedeanRing : NonarchimedeanRing C where
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

variable (C) in
def tateEvalOne : MvPowerSeries.tateAlgebra C (Fin 1) →ₐ[C] C where
  toFun f := ∑' t, MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C)
  map_one' := by
    change ∑' t, MvPowerSeries.coeff t (1 : MvPowerSeries (Fin 1) C) = 1
    classical
    simp_rw [MvPowerSeries.coeff_one]
    exact tsum_ite_eq (0 : Fin 1 →₀ ℕ) (fun _ => (1 : C))
  map_mul' f g := by
    let := nonarchimedeanRing (C := C)
    change ∑' t, MvPowerSeries.coeff t
      ((f : MvPowerSeries (Fin 1) C) * (g : MvPowerSeries (Fin 1) C)) = _
    simp_rw [MvPowerSeries.coeff_mul]
    exact ((summable_coeff_tate f).tsum_mul_tsum_eq_tsum_sum_antidiagonal (summable_coeff_tate g)
      ((summable_coeff_tate f).mul_of_nonarchimedean (summable_coeff_tate g))).symm
  map_zero' := by
    change ∑' t, MvPowerSeries.coeff t (0 : MvPowerSeries (Fin 1) C) = 0
    simp
  map_add' f g := by
    change ∑' t, MvPowerSeries.coeff t
      ((f : MvPowerSeries (Fin 1) C) + (g : MvPowerSeries (Fin 1) C)) = _
    simp_rw [map_add]
    exact (summable_coeff_tate f).tsum_add (summable_coeff_tate g)
  commutes' c := by
    classical
    change ∑' t, MvPowerSeries.coeff t (algebraMap C (MvPowerSeries (Fin 1) C) c) = c
    simp_rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C]
    exact tsum_ite_eq (0 : Fin 1 →₀ ℕ) (fun _ => c)

theorem tateEvalOne_apply (f : MvPowerSeries.tateAlgebra C (Fin 1)) :
    tateEvalOne C f = ∑' t, MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C) := rfl

theorem norm_tateEvalOne_le (f : MvPowerSeries.tateAlgebra C (Fin 1)) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t, ‖MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C)‖ ≤ ε) :
    ‖tateEvalOne C f‖ ≤ ε :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hε h

omit [CompleteSpace C] in
theorem tate_nhds_basis (f : MvPowerSeries.tateAlgebra C (Fin 1)) :
    (𝓝 f).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {g | ∀ t,
      dist (MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C))
        (MvPowerSeries.coeff t (g : MvPowerSeries (Fin 1) C)) < ε} := by
  rw [nhds_induced]
  exact (UniformFun.hasBasis_nhds_of_basis _ _ _ Metric.uniformity_basis_dist).comap _

theorem continuous_tateEvalOne : Continuous (tateEvalOne C) := by
  refine continuous_iff_continuousAt.2 fun f => ?_
  rw [ContinuousAt, (tate_nhds_basis f).tendsto_iff Metric.nhds_basis_ball]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, fun g hg => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub]
  refine (norm_tateEvalOne_le _ (half_pos hε).le fun t => ?_).trans_lt (half_lt_self hε)
  rw [Subalgebra.coe_sub, map_sub, ← dist_eq_norm, dist_comm]
  exact (hg t).le

variable (C) in
def tateEvalZero : MvPowerSeries.tateAlgebra C (Fin 1) →ₐ[C] C :=
  { (MvPowerSeries.constantCoeff (σ := Fin 1) (R := C)).comp
      (MvPowerSeries.tateAlgebra C (Fin 1)).val.toRingHom with
    commutes' := fun c => by
      change MvPowerSeries.constantCoeff (algebraMap C (MvPowerSeries (Fin 1) C) c) = c
      rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.constantCoeff_C] }

omit [CompleteSpace C] in
theorem continuous_tateEvalZero : Continuous (tateEvalZero C) := by
  have h : Continuous fun f : MvPowerSeries.tateAlgebra C (Fin 1) => UniformFun.ofFun
      fun t : Fin 1 →₀ ℕ => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) C) :=
    continuous_induced_dom
  exact (UniformFun.uniformContinuous_eval (β := C) (0 : Fin 1 →₀ ℕ)).continuous.comp h

variable (C) in
def tateX : MvPowerSeries.tateAlgebra C (Fin 1) :=
  ⟨MvPowerSeries.X 0, MvPowerSeries.isRestricted_monomial _ _ _⟩

omit [CompleteSpace C] in
theorem coeff_tateX (t : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff t ((tateX C : MvPowerSeries.tateAlgebra C (Fin 1)) :
      MvPowerSeries (Fin 1) C) = if t = Finsupp.single 0 1 then 1 else 0 := by
  classical
  exact MvPowerSeries.coeff_X _ _

omit [CompleteSpace C] in
theorem tateEvalZero_tateX : tateEvalZero C (tateX C) = 0 := by
  change MvPowerSeries.coeff 0 (MvPowerSeries.X (0 : Fin 1) : MvPowerSeries (Fin 1) C) = 0
  classical
  rw [MvPowerSeries.coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]

theorem tateEvalOne_tateX : tateEvalOne C (tateX C) = 1 := by
  classical
  rw [tateEvalOne_apply]
  simp_rw [coeff_tateX]
  exact tsum_ite_eq (Finsupp.single (0 : Fin 1) 1) (fun _ => (1 : C))

variable (C) in
def tateEvalZeroOne : MvPowerSeries.tateAlgebra C (Fin 1) →ₐ[C] C × C :=
  (tateEvalZero C).prod (tateEvalOne C)

variable (C) in
def tateSection (x : C × C) : MvPowerSeries.tateAlgebra C (Fin 1) :=
  algebraMap C _ x.1 + algebraMap C _ (x.2 - x.1) * tateX C

theorem tateEvalZeroOne_tateSection (x : C × C) : tateEvalZeroOne C (tateSection C x) = x := by
  refine Prod.ext ?_ ?_
  · simp [tateEvalZeroOne, tateSection, tateEvalZero_tateX]
  · simp [tateEvalZeroOne, tateSection, tateEvalOne_tateX]

omit [CompleteSpace C] in
theorem coeff_tateSection (x : C × C) (t : Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff t ((tateSection C x : MvPowerSeries.tateAlgebra C (Fin 1)) :
      MvPowerSeries (Fin 1) C) =
      (if t = 0 then x.1 else 0) + (if t = Finsupp.single 0 1 then x.2 - x.1 else 0) := by
  classical
  change MvPowerSeries.coeff t (algebraMap C (MvPowerSeries (Fin 1) C) x.1 +
    algebraMap C (MvPowerSeries (Fin 1) C) (x.2 - x.1) * MvPowerSeries.X 0) = _
  rw [map_add, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul,
    MvPowerSeries.coeff_X]
  split_ifs <;> simp

omit [CompleteSpace C] in
theorem continuous_tateSection : Continuous (tateSection C) := by
  refine continuous_induced_rng.2 (UniformContinuous.continuous ?_)
  rw [Metric.uniformity_basis_dist.uniformContinuous_iff
    (UniformFun.hasBasis_uniformity_of_basis _ _ Metric.uniformity_basis_dist)]
  intro ε hε
  refine ⟨ε, hε, fun x y hxy t => ?_⟩
  change dist (MvPowerSeries.coeff t ((tateSection C x : MvPowerSeries.tateAlgebra C (Fin 1)) :
    MvPowerSeries (Fin 1) C)) (MvPowerSeries.coeff t ((tateSection C y :
      MvPowerSeries.tateAlgebra C (Fin 1)) : MvPowerSeries (Fin 1) C)) < ε
  replace hxy : dist x y < ε := hxy
  rw [Prod.dist_eq] at hxy
  have h1 : dist x.1 y.1 < ε := (le_max_left _ _).trans_lt hxy
  have h2 : dist x.2 y.2 < ε := (le_max_right _ _).trans_lt hxy
  have h3 : dist (x.2 - x.1) (y.2 - y.1) < ε :=
    (IsUltrametricDist.dist_triangle_max _ (y.2 - x.1) _).trans_lt
      (by rw [dist_sub_right, dist_sub_left]; exact max_lt h2 h1)
  rw [coeff_tateSection, coeff_tateSection]
  have hne : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.2 one_ne_zero).symm
  by_cases ht0 : t = 0
  · subst ht0; simpa [hne] using h1
  · by_cases ht1 : t = Finsupp.single 0 1
    · simpa [ht0, ht1] using h3
    · simpa [ht0, ht1] using hε

theorem isQuotientMap_tateEvalZeroOne : IsQuotientMap (tateEvalZeroOne C) :=
  IsQuotientMap.of_inverse continuous_tateSection
    (continuous_tateEvalZero.prodMk continuous_tateEvalOne) tateEvalZeroOne_tateSection

end EvalOne

section ProdBall

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]

omit [CompleteSpace C] in
instance isUltrametricDist_prod : IsUltrametricDist (C × C) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    simp only [Prod.norm_def, Prod.fst_add, Prod.snd_add]
    exact max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_left _ _) (le_max_left _ _)))
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (le_max_right _ _) (le_max_right _ _)))

variable (C) in
def ballProd : Subring (C × C) := (ball C).prod (ball C)

omit [CompleteSpace C] in
theorem coe_ballProd : (ballProd C : Set (C × C)) = Metric.closedBall 0 1 := by
  ext x
  rw [SetLike.mem_coe, ballProd, Subring.mem_prod, mem_ball_iff, mem_ball_iff,
    mem_closedBall_zero_iff, norm_prod_le_iff]

variable (C) in
def ballProdUnif : ballProd C :=
  ⟨((ballUnif C : C), (ballUnif C : C)), Subring.mem_prod.2 ⟨(ballUnif C).2, (ballUnif C).2⟩⟩

omit [CompleteSpace C] in
theorem ballProd_mem_span_pow_iff (n : ℕ) (x : ballProd C) :
    x ∈ Ideal.span {ballProdUnif C} ^ n ↔ ‖(x : C × C)‖ ≤ ‖(ballUnif C : C)‖ ^ n := by
  have ha0 : (ballUnif C : C) ^ n ≠ 0 := pow_ne_zero _ ballUnif_ne_zero
  have hpos : 0 < ‖(ballUnif C : C)‖ ^ n := pow_pos (norm_pos_iff.2 ballUnif_ne_zero) n
  have hcoe : ∀ c : ballProd C, ((c * ballProdUnif C ^ n : ballProd C) : C × C) =
      ((ballUnif C : C) ^ n) • (c : C × C) := fun c => by
    ext <;> simp [ballProdUnif, mul_comm]
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [hcoe, norm_smul, norm_pow]
    have hc := c.2
    rw [← SetLike.mem_coe, coe_ballProd, mem_closedBall_zero_iff] at hc
    exact mul_le_of_le_one_right hpos.le hc
  · intro h
    refine ⟨⟨((ballUnif C : C) ^ n)⁻¹ • (x : C × C), ?_⟩, Subtype.ext ?_⟩
    · rw [← SetLike.mem_coe, coe_ballProd, mem_closedBall_zero_iff, norm_smul, norm_inv,
        norm_pow, inv_mul_le_iff₀ hpos, mul_one]
      exact h
    · rw [hcoe, smul_smul, mul_inv_cancel₀ ha0, one_smul]

omit [CompleteSpace C] in
theorem ballProd_smodEq_iff (n : ℕ) (x y : ballProd C) :
    x ≡ y [SMOD (Ideal.span {ballProdUnif C} ^ n • ⊤ : Submodule (ballProd C) (ballProd C))] ↔
      ‖(x : C × C) - y‖ ≤ ‖(ballUnif C : C)‖ ^ n := by
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem, ballProd_mem_span_pow_iff,
    AddSubgroupClass.coe_sub]

theorem ballProd_isAdicComplete : IsAdicComplete (Ideal.span {ballProdUnif C}) (ballProd C) := by
  have ha1 := norm_ballUnif_lt_one (C := C)
  refine { toIsHausdorff := ⟨fun x hx => ?_⟩, toIsPrecomplete := ⟨fun f hf => ?_⟩ }
  · simp_rw [ballProd_smodEq_iff, ZeroMemClass.coe_zero, sub_zero] at hx
    refine Subtype.ext (norm_le_zero_iff.1 (le_of_forall_pos_lt_add fun ε hε => ?_))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    simpa using (hx n).trans_lt hn
  · simp_rw [ballProd_smodEq_iff] at hf
    have hc : CauchySeq fun n => (f n : C × C) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε ha1
      exact ⟨N, fun n hn => by rw [dist_eq_norm, norm_sub_rev]; exact (hf hn).trans_lt hN⟩
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLn : ∀ n, ‖(f n : C × C) - L‖ ≤ ‖(ballUnif C : C)‖ ^ n := fun n =>
      le_of_tendsto ((tendsto_const_nhds.sub hL).norm)
        (eventually_atTop.2 ⟨n, fun m hm => hf hm⟩)
    have hL1 : L ∈ ballProd C := by
      rw [← SetLike.mem_coe, coe_ballProd, mem_closedBall_zero_iff]
      have := hLn 0
      rw [pow_zero] at this
      have hf0 := (f 0).2
      rw [← SetLike.mem_coe, coe_ballProd, mem_closedBall_zero_iff] at hf0
      calc ‖L‖ = ‖(L - f 0) + (f 0 : C × C)‖ := by rw [sub_add_cancel]
        _ ≤ max ‖L - f 0‖ ‖(f 0 : C × C)‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ 1 := max_le (by rw [norm_sub_rev]; exact this) hf0
    exact ⟨⟨L, hL1⟩, fun n => (ballProd_smodEq_iff n _ _).2 (hLn n)⟩

omit [CompleteSpace C] in
theorem isOpen_ballProd : IsOpen (ballProd C : Set (C × C)) := by
  rw [coe_ballProd]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero

omit [CompleteSpace C] in
theorem isAdic_ballProd : IsAdic (Ideal.span {ballProdUnif C}) := by
  have hpos : 0 < ‖(ballUnif C : C)‖ := norm_pos_iff.2 ballUnif_ne_zero
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {ballProdUnif C} ^ n : Ideal _) : Set (ballProd C)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖(ballUnif C : C)‖ ^ n) := by
      ext x; simp [ballProd_mem_span_pow_iff]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (norm_ballUnif_lt_one (C := C))
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, ballProd_mem_span_pow_iff] at hx
    simpa using hx.trans_lt hn

omit [CompleteSpace C] in
theorem isHuberRing_prod : IsHuberRing (C × C) where
  exists_isRingOfDefinition := ⟨ballProd C, isOpen_ballProd, _, Submodule.fg_span_singleton _,
    isAdic_ballProd⟩

omit [CompleteSpace C] in
theorem isIntegrallyClosedIn_ballProd : IsIntegrallyClosedIn (ballProd C) (C × C) := by
  have := isIntegrallyClosedIn_ball (C := C)
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  have h1 : IsIntegral (ball C) x.1 :=
    hx.map_of_comp_eq ((RingHom.fst C C).restrict _ (ball C)
      fun y hy => (Subring.mem_prod.1 hy).1) (RingHom.fst C C) (RingHom.ext fun _ => rfl)
  have h2 : IsIntegral (ball C) x.2 :=
    hx.map_of_comp_eq ((RingHom.snd C C).restrict _ (ball C)
      fun y hy => (Subring.mem_prod.1 hy).2) (RingHom.snd C C) (RingHom.ext fun _ => rfl)
  obtain ⟨y₁, hy₁⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 h1
  obtain ⟨y₂, hy₂⟩ := IsIntegrallyClosedIn.isIntegral_iff.1 h2
  refine ⟨⟨x, Subring.mem_prod.2 ⟨?_, ?_⟩⟩, rfl⟩
  · rw [← hy₁]; exact y₁.2
  · rw [← hy₂]; exact y₂.2

end ProdBall

section PFiniteProd

variable {C : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]
  [CharP C p] (hroot : ∀ x : C, ∃ y : C, y ^ p = x)

def unifRoot : ℕ → C
  | 0 => ballUnif C
  | n + 1 => Classical.choose (hroot (unifRoot n))

def unifRoots : PerfectoidField.PseudoUniformizerRoots C p where
  root := unifRoot p hroot
  root_succ_pow n := Classical.choose_spec (hroot (unifRoot p hroot n))
  root_zero_ne_zero := ballUnif_ne_zero
  norm_root_zero_lt_one := norm_ballUnif_lt_one
  norm_natCast_le := by rw [CharP.cast_eq_zero, norm_zero]; exact norm_nonneg _

omit [CompleteSpace C] [Fact p.Prime] in
include hroot in
theorem powerBounded_prod : powerBounded (C × C) = Metric.closedBall 0 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro hx
    obtain ⟨M, hM⟩ :=
      PerfectoidAlgebra.exists_norm_pow_le_of_mem_powerBounded _ (unifRoots p hroot) hx
    have h1 : ∀ z : C, (∀ n, ‖z‖ ^ n ≤ M) → ‖z‖ ≤ 1 := fun z hz => not_lt.1 fun h => by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M h
      exact absurd (hz n) (not_le.2 hn)
    refine norm_prod_le_iff.2 ⟨h1 _ fun n => ?_, h1 _ fun n => ?_⟩
    · rw [← norm_pow, ← Prod.pow_fst]; exact (norm_fst_le _).trans (hM n)
    · rw [← norm_pow, ← Prod.pow_snd]; exact (norm_snd_le _).trans (hM n)
  · intro hx
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isBounded_closedBall U hU
    refine ⟨V, hV, fun v hv s hs => hVU v hv s ?_⟩
    obtain ⟨n, rfl⟩ := hs
    rw [mem_closedBall_zero_iff]
    exact (norm_pow_le _ n).trans (pow_le_one₀ (norm_nonneg _) hx)

include hroot in
theorem isPerfectoidAlgebra_prod [IsPerfectoidField C p] : IsPerfectoidAlgebra C p (C × C) := by
  have hpb := powerBounded_prod p hroot
  refine ⟨?_, ?_, ⟨ballUnif C, ballUnif_ne_zero, norm_ballUnif_lt_one, ?_, fun x hx => ?_⟩⟩
  · rw [hpb]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [hpb]; exact isBounded_closedBall
  · rw [CharP.cast_eq_zero, norm_zero]; exact norm_nonneg _
  · rw [hpb, mem_closedBall_zero_iff, norm_prod_le_iff] at hx
    obtain ⟨y₁, hy₁⟩ := hroot x.1
    obtain ⟨y₂, hy₂⟩ := hroot x.2
    have hr : ∀ {y z : C}, y ^ p = z → ‖z‖ ≤ 1 → ‖y‖ ≤ 1 := fun hy hz =>
      (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, hy]; exact hz)
    refine ⟨(y₁, y₂), ?_, 0, by rw [hpb]; exact Metric.mem_closedBall_self zero_le_one, ?_⟩
    · rw [hpb, mem_closedBall_zero_iff, norm_prod_le_iff]
      exact ⟨hr hy₁ hx.1, hr hy₂ hx.2⟩
    · rw [mul_zero, add_zero]
      exact Prod.ext (by simp [hy₁]) (by simp [hy₂])

omit [CompleteSpace C] [Fact p.Prime] in
theorem ballProd_charP : CharP (ballProd C) p :=
  have := Prod.charP C C p
  CharP.subring (C × C) p (ballProd C)

omit [CompleteSpace C] in
include hroot in
theorem ballProd_perfectRing : letI := ballProd_charP (C := C) p; PerfectRing (ballProd C) p := by
  let := ballProd_charP (C := C) p
  have : IsReduced (ballProd C) := isReduced_of_injective (ballProd C).subtype Subtype.val_injective
  refine PerfectRing.ofSurjective _ p fun x => ?_
  have hx := x.2
  rw [← SetLike.mem_coe, coe_ballProd, mem_closedBall_zero_iff, norm_prod_le_iff] at hx
  obtain ⟨y₁, hy₁⟩ := hroot (x : C × C).1
  obtain ⟨y₂, hy₂⟩ := hroot (x : C × C).2
  have hr : ∀ {y z : C}, y ^ p = z → ‖z‖ ≤ 1 → ‖y‖ ≤ 1 := fun hy hz =>
    (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 (by rw [← norm_pow, hy]; exact hz)
  refine ⟨⟨(y₁, y₂), Subring.mem_prod.2 ⟨hr hy₁ hx.1, hr hy₂ hx.2⟩⟩, Subtype.ext ?_⟩
  exact Prod.ext (by simp [frobenius_def, hy₁]) (by simp [frobenius_def, hy₂])

def perfectClosureEquivProd :
    letI := ballProd_charP (C := C) p; PerfectClosure (ballProd C) p ≃+* ballProd C :=
  letI := ballProd_charP (C := C) p
  letI := ballProd_perfectRing p hroot
  IsPerfectClosure.equiv (PerfectClosure.of (ballProd C) p) (RingHom.id _) p

omit [CompleteSpace C] in
theorem perfectClosureEquivProd_of (x : ballProd C) :
    letI := ballProd_charP (C := C) p
    perfectClosureEquivProd p hroot (PerfectClosure.of (ballProd C) p x) = x := by
  let := ballProd_charP (C := C) p
  let := ballProd_perfectRing p hroot
  exact IsPerfectClosure.equiv_comp_apply (PerfectClosure.of (ballProd C) p) (RingHom.id _) p x

include hroot in
theorem perfectClosureProd_isAdicComplete :
    letI := ballProd_charP (C := C) p
    IsAdicComplete (Ideal.span {PerfectClosure.of (ballProd C) p (ballProdUnif C)})
      (PerfectClosure (ballProd C) p) := by
  let := ballProd_charP (C := C) p
  have := ballProd_isAdicComplete (C := C)
  exact isAdicComplete_of_ringEquiv (perfectClosureEquivProd p hroot) _ (ballProdUnif C)
    (perfectClosureEquivProd_of p hroot _)

variable [IsPerfectoidField C p] [IsNonarchimedeanField C]

def affinoidAlgebraProd : AffinoidAlgebra C (C × C) where
  isHuberRing := isHuberRing_prod
  plus := ballProd C
  isRingOfIntegralElements := ⟨isOpen_ballProd, isIntegrallyClosedIn_ballProd,
    by rw [coe_ballProd, powerBounded_prod p hroot]⟩
  continuous_algebraMap := by
    have h : (algebraMap C (C × C) : C → C × C) = fun c => (c, c) := funext fun _ => rfl
    rw [h]; exact continuous_id.prodMk continuous_id

def affinoidProd : PerfectoidAffinoidAlgebra C p (C × C) where
  toAffinoidAlgebra := affinoidAlgebraProd p hroot
  isPerfectoidAlgebra := isPerfectoidAlgebra_prod p hroot

def pFinitePresentationProd : (affinoidProd p hroot).PFinitePresentation where
  S := C × C
  affinoid := affinoidAlgebraProd p hroot
  isTopologicallyFiniteType := ⟨⟨1, tateEvalZeroOne C, isQuotientMap_tateEvalZeroOne⟩,
    coe_ballProd.trans (powerBounded_prod p hroot).symm⟩
  isReduced := inferInstance
  ϖ := ballUnif C
  ϖ_ne_zero := ballUnif_ne_zero
  norm_ϖ_lt_one := norm_ballUnif_lt_one
  ϖplus := ballProdUnif C
  coe_ϖplus := rfl
  charP := ballProd_charP p
  equiv :=
    letI := ballProd_charP (C := C) p
    haveI := perfectClosureProd_isAdicComplete p hroot
    (perfectClosureEquivProd p hroot).symm.trans (AdicCompletion.ofAlgEquiv
      (Ideal.span {PerfectClosure.of (ballProd C) p (ballProdUnif C)})).toRingEquiv
  equiv_symm_algebraMap c x hx := by
    let := ballProd_charP (C := C) p
    have := perfectClosureProd_isAdicComplete p hroot
    show ((perfectClosureEquivProd p hroot) ((AdicCompletion.ofAlgEquiv
      (Ideal.span {PerfectClosure.of (ballProd C) p (ballProdUnif C)})).symm
      (algebraMap _ _ (PerfectClosure.of (ballProd C) p x))) : C × C) = algebraMap C (C × C) c
    rw [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    exact (congrArg Subtype.val (perfectClosureEquivProd_of p hroot x)).trans hx

end PFiniteProd

section ConcreteProd

attribute [local instance] isPerfectoidField_laurentFpComplete

def laurentProdAffinoid :
    PerfectoidAffinoidAlgebra (LaurentFpComplete p) p (LaurentFpComplete p × LaurentFpComplete p) :=
  affinoidProd p (laurentFpComplete_exists_pow_eq p)

def laurentProdPFinitePresentation : (laurentProdAffinoid p).PFinitePresentation :=
  pFinitePresentationProd p (laurentFpComplete_exists_pow_eq p)

def laurentProdPFinitePresentationTwo : (laurentProdAffinoid 2).PFinitePresentation :=
  laurentProdPFinitePresentation 2

theorem exists_idempotent_mem_plus_laurentProdPFinitePresentationTwo :
    ∃ e ∈ (laurentProdPFinitePresentationTwo).affinoid.plus, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 :=
  ⟨((1, 0) : LaurentFpComplete 2 × LaurentFpComplete 2), Subring.mem_prod.2 ⟨one_mem _, zero_mem _⟩,
    Prod.ext (mul_one _) (mul_zero _), fun h => one_ne_zero (congrArg Prod.fst h),
    fun h => zero_ne_one (congrArg Prod.snd h)⟩

theorem tateEvalZeroOne_tateX_laurentFpComplete :
    tateEvalZeroOne (LaurentFpComplete 2) (tateX _) = (0, 1) :=
  Prod.ext tateEvalZero_tateX tateEvalOne_tateX

end ConcreteProd

end NT.Witnesses.RingTheory.Perfectoid.Algebra
