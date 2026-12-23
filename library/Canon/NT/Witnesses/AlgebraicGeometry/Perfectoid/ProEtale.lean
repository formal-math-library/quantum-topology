import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Canon.AlgebraicGeometry.Perfectoid.ProEtale.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Instances.ZMod

noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.PreAdicSpace

namespace NT.Witnesses.AlgebraicGeometry.Perfectoid.ProEtale

/-- The finite group `ℤ/2`, written multiplicatively, with the discrete topology. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

section ProdModel

open TopologicalSpace Topology Filter

section Helpers

/-- The closed unit ball of a normed ring is bounded. -/
theorem isBounded_closedBall {A : Type*} [NormedCommRing A] :
    TopologicalRing.IsBounded (Metric.closedBall (0 : A) 1) := by
  intro U hU
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball 0 ε, Metric.ball_mem_nhds _ hε, fun v hv s hs => hU' ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢
  rw [mem_closedBall_zero_iff] at hs
  calc ‖v * s‖ ≤ ‖v‖ * ‖s‖ := norm_mul_le _ _
    _ ≤ ‖v‖ * 1 := by gcongr
    _ < ε := by rwa [mul_one]

/-- In a nontrivially normed field, `K° = {x | ‖x‖ ≤ 1}`. -/
theorem powerBounded_eq_closedBall {F : Type*} [NontriviallyNormedField F] :
    powerBounded F = Metric.closedBall (0 : F) 1 := by
  ext x
  rw [mem_closedBall_zero_iff]
  constructor
  · intro (hx : TopologicalRing.IsBounded _)
    by_contra h
    obtain ⟨V, hV, hVU⟩ := hx (Metric.ball 0 1) (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨v, hv0, hvδ⟩ := NormedField.exists_norm_lt F hδ
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖v‖) (not_le.1 h)
    have := hVU v (hδV (mem_ball_zero_iff.2 hvδ)) (x ^ n) ⟨n, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, norm_pow] at this
    rw [div_lt_iff₀ hv0] at hn
    linarith [mul_comm ‖v‖ (‖x‖ ^ n)]
  · intro hx
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨V, hV, hVU⟩ := isBounded_closedBall U hU
    refine ⟨V, hV, fun v hv s hs => hVU v hv s ?_⟩
    obtain ⟨n, rfl⟩ := hs
    rw [mem_closedBall_zero_iff, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx

end Helpers

section LaurentModel

variable (p : ℕ) [hp : Fact p.Prime]

section Ball

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]

variable (C) in
/-- `C° = {x | ‖x‖ ≤ 1}`, as a subring of a nonarchimedean field. -/
def unitBall : Subring C where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *; exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp only [Set.mem_ofPred_eq, norm_one, le_refl]
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp only [Set.mem_ofPred_eq, norm_zero, zero_le_one]
  neg_mem' {a} ha := by simpa only [Set.mem_ofPred_eq, norm_neg] using ha

theorem mem_unitBall_iff {x : C} : x ∈ unitBall C ↔ ‖x‖ ≤ 1 := Iff.rfl

/-- `x ∈ (a)` in `C°` iff `‖x‖ ≤ ‖a‖`. -/
theorem unitBall_mem_span_singleton_iff {a : unitBall C} (ha : (a : C) ≠ 0) (x : unitBall C) :
    x ∈ Ideal.span {a} ↔ ‖(x : C)‖ ≤ ‖(a : C)‖ := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (mem_unitBall_iff.1 c.2)
  · intro h
    refine ⟨⟨(x : C) / a, mem_unitBall_iff.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _)
    · simp only [Subring.coe_mul, div_mul_cancel₀ _ ha]

/-- `x ∈ (a)ⁿ` in `C°` iff `‖x‖ ≤ ‖a‖ⁿ`. -/
theorem unitBall_mem_span_singleton_pow_iff {a : unitBall C} (ha : (a : C) ≠ 0) (n : ℕ)
    (x : unitBall C) : x ∈ Ideal.span {a} ^ n ↔ ‖(x : C)‖ ≤ ‖(a : C)‖ ^ n := by
  rw [Ideal.span_singleton_pow,
    unitBall_mem_span_singleton_iff (by simpa only [SubmonoidClass.coe_pow] using pow_ne_zero n ha),
    SubmonoidClass.coe_pow, norm_pow]

/-- `C°` is open. -/
theorem isOpen_unitBall : IsOpen (unitBall C : Set C) := by
  have h := IsUltrametricDist.isOpen_closedBall (0 : C) one_ne_zero
  convert h using 1
  ext; simp only [SetLike.mem_coe, mem_unitBall_iff, Metric.mem_closedBall,
    dist_zero_right]

/-- The topology of `C°` is `a`-adic for `0 < ‖a‖ < 1`. -/
theorem unitBall_isAdic {a : unitBall C} (ha : (a : C) ≠ 0) (ha1 : ‖(a : C)‖ < 1) :
    IsAdic (Ideal.span {a}) := by
  have hpos : 0 < ‖(a : C)‖ := norm_pos_iff.2 ha
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · have : ((Ideal.span {a} ^ n : Ideal (unitBall C)) : Set (unitBall C)) =
        Subtype.val ⁻¹' Metric.closedBall 0 (‖(a : C)‖ ^ n) := by
      ext x; simp only [SetLike.mem_coe, unitBall_mem_span_singleton_pow_iff ha, Set.mem_preimage,
        Metric.mem_closedBall, dist_zero_right]
    rw [this]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos hpos n).ne').preimage
      continuous_subtype_val
  · obtain ⟨u, hu, hus⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ha1
    refine ⟨n, fun x hx => hus (hεu ?_)⟩
    rw [SetLike.mem_coe, unitBall_mem_span_singleton_pow_iff ha] at hx
    simpa only [ZeroMemClass.coe_zero, Metric.mem_ball, dist_zero_right] using hx.trans_lt hn

variable (C) in
/-- A pseudo-uniformiser `ϖ ∈ C°`, `0 < ‖ϖ‖ < 1`. -/
def unitBallUnif : unitBall C :=
  ⟨Classical.choose (NormedField.exists_norm_lt_one C),
    (Classical.choose_spec (NormedField.exists_norm_lt_one C)).2.le⟩

theorem unitBallUnif_ne_zero : (unitBallUnif C : C) ≠ 0 :=
  norm_pos_iff.1 (Classical.choose_spec (NormedField.exists_norm_lt_one C)).1

theorem norm_unitBallUnif_lt_one : ‖(unitBallUnif C : C)‖ < 1 :=
  (Classical.choose_spec (NormedField.exists_norm_lt_one C)).2

/-- `C` is a Huber ring with ring of definition `C°`. -/
theorem isHuberRing_of_unitBall : IsHuberRing C where
  exists_isRingOfDefinition := ⟨unitBall C, isOpen_unitBall, _, Submodule.fg_span_singleton _,
    unitBall_isAdic unitBallUnif_ne_zero norm_unitBallUnif_lt_one⟩

/-- `C°` is the ring of integers of the norm valuation. -/
theorem unitBall_integers :
    Valuation.Integers (NormedField.valuation (K := C)) (unitBall C) where
  hom_inj := Subtype.val_injective
  map_le_one x := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    exact x.2
  exists_of_le_one {r} hr := by
    rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at hr
    exact ⟨⟨r, hr⟩, rfl⟩

/-- `C°` is integrally closed in `C`. -/
theorem isIntegrallyClosedIn_unitBall : IsIntegrallyClosedIn (unitBall C) C := by
  refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ?_⟩
  have h : NormedField.valuation x ≤ 1 := unitBall_integers.mem_of_integral hx
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one] at h
  exact ⟨⟨x, h⟩, rfl⟩

variable (C) in
/-- The Huber pair `(C, C°)`. -/
def unitBallPair : HuberPair C where
  isHuberRing := isHuberRing_of_unitBall
  plus := unitBall C
  isRingOfIntegralElements := ⟨isOpen_unitBall, isIntegrallyClosedIn_unitBall,
    by rw [powerBounded_eq_closedBall]; intro x hx; exact mem_closedBall_zero_iff.2 hx⟩

end Ball

/-- `F_p((t))`, complete for the `t`-adic valuation. -/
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

/-- An algebraic closure of `F_p((t))`, with the spectral norm. -/
abbrev LaurentFpAlgCl : Type := AlgebraicClosure (LaurentFp p)

instance : NontriviallyNormedField (LaurentFpAlgCl p) :=
  spectralNorm.nontriviallyNormedField (LaurentFp p) (LaurentFpAlgCl p)

instance : NormedAlgebra (LaurentFp p) (LaurentFpAlgCl p) := spectralNorm.normedAlgebra _ _

instance : IsUltrametricDist (LaurentFpAlgCl p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    (isNonarchimedean_spectralNorm (K := LaurentFp p) (L := LaurentFpAlgCl p))

instance : CharP (LaurentFpAlgCl p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (LaurentFpAlgCl p)).injective p

/-- `C = (F_p((t))^alg)^∧`, the completed algebraic closure of `F_p((t))`. -/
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

/-- `C = (F_p((t))^alg)^∧` is perfect. -/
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

instance : PerfectRing (LaurentFpComplete p) p :=
  PerfectRing.ofSurjective _ p fun x =>
    let ⟨y, hy⟩ := laurentFpComplete_exists_pow_eq p x
    ⟨y, by rw [frobenius_def, hy]⟩

end LaurentModel

section Point

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]

/-- The valuative relation of the norm. -/
abbrev normRel : ValuativeRel C :=
  ValuativeRel.ofValuation (NormedField.valuation (K := C))

theorem normRel_vle (a b : C) : (normRel C).vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  change NormedField.valuation a ≤ NormedField.valuation b ↔ _
  rw [NormedField.valuation_apply, NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm,
    coe_nnnorm]

/-- The norm valuation, a point of `Spa(C, C°)`. -/
def normPoint : Spa (unitBallPair C) :=
  ⟨normRel C, fun b => by
    have : {a : C | ¬ (normRel C).vle b a} = {a | ‖a‖ < ‖b‖} := by
      ext a; simp [normRel_vle]
    rw [this]; exact isOpen_lt continuous_norm continuous_const,
   fun a ha => by rw [normRel_vle, norm_one]; exact ha⟩

variable {C} in
/-- Every point of `Spa(C, C°)` is the norm valuation. -/
theorem spa_vle_iff (x : Spa (unitBallPair C)) (a b : C) : x.1.vle a b ↔ ‖a‖ ≤ ‖b‖ := by
  let _ := x.1
  let w := ValuativeRel.valuation C
  have hw : ∀ a b : C, x.1.vle a b ↔ w a ≤ w b := fun a b =>
    Valuation.Compatible.vle_iff_le (v := w) a b
  have h1 : ∀ a : C, ‖a‖ ≤ 1 → w a ≤ 1 := fun a ha => by
    rw [← map_one w, ← hw]; exact x.2.2 a ha
  have h2 : ∀ a : C, ‖a‖ < 1 → w a < 1 := by
    intro a ha
    have hopen : IsOpen {y : C | w y < w 1} := by
      convert x.2.1 1 using 1; ext y; simp [hw, not_le]
    have hmem : {y : C | w y < w 1} ∈ 𝓝 (0 : C) := hopen.mem_nhds (by simp)
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).eventually hmem).exists
    by_contra h
    have : w a = 1 := le_antisymm (h1 a ha.le) (not_lt.1 h)
    simp [map_pow, this] at hn
  rw [hw]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hwb : 0 < w b := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hb
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have ha : a ≠ 0 := by rintro rfl; simp at h'; linarith [norm_nonneg b]
    have hwa : 0 < w a := by rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 ha
    have := h2 (b / a) (by rw [norm_div, div_lt_one (norm_pos_iff.2 ha)]; exact h')
    rw [map_div₀, div_lt_one₀ hwa] at this
    exact absurd h (not_le.2 this)
  · intro h
    have := h1 (a / b) (by rw [norm_div]; exact div_le_one_of_le₀ h (norm_nonneg _))
    rwa [map_div₀, div_le_one₀ hwb] at this

theorem spa_eq (x : Spa (unitBallPair C)) : x = normPoint C :=
  Subtype.ext (ValuativeRel.ext (funext fun a => funext fun b =>
    propext ((spa_vle_iff x a b).trans (normRel_vle C a b).symm)))

instance : Unique (Spa (unitBallPair C)) :=
  ⟨⟨normPoint C⟩, spa_eq C⟩

theorem spa_str_eq_top : (TopCat.of (Spa (unitBallPair C))).str = ⊤ := by
  have key : ∀ s : Set (Spa (unitBallPair C)), s = ∅ ∨ s = Set.univ := fun s => by
    rcases s.eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact Or.inl h
    · exact Or.inr (Set.eq_univ_of_forall fun z => Subsingleton.elim y z ▸ hy)
  refine TopologicalSpace.ext (funext fun s => propext ⟨fun _ => ?_, fun _ => ?_⟩)
  · exact (TopologicalSpace.isOpen_top_iff s).2 (key s)
  · change IsOpen s
    rcases key s with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

end Point

section Rational

variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]

/-- The indiscrete ring topology is the indiscrete topology. -/
theorem top_toTopologicalSpace (L : Type) [Ring L] :
    (⊤ : RingTopology L).toTopologicalSpace = ⊤ :=
  top_unique (le_top : (default : RingTopology L) ≤ ⊤)

/-- A ring topology whose only neighbourhood of `0` is everything is indiscrete. -/
theorem eq_top_of_forall_nhds_zero {L : Type} [Ring L] (τ : RingTopology L)
    (h : ∀ U ∈ @nhds L τ.toTopologicalSpace 0, U = Set.univ) : τ = ⊤ := by
  apply RingTopology.toTopologicalSpace_injective
  rw [top_toTopologicalSpace]
  let _ := τ.toTopologicalSpace
  have := τ.toIsTopologicalRing
  refine TopologicalSpace.ext (funext fun s => propext ⟨fun hs => ?_, fun hs => ?_⟩)
  · rcases s.eq_empty_or_nonempty with h0 | ⟨y, hy⟩
    · exact (TopologicalSpace.isOpen_top_iff s).2 (Or.inl h0)
    · have hpre : (fun z => z + y) ⁻¹' s ∈ 𝓝 (0 : L) :=
        (continuous_add_const y).continuousAt.preimage_mem_nhds (by simpa using hs.mem_nhds hy)
      have hu := h _ hpre
      refine (TopologicalSpace.isOpen_top_iff s).2 (Or.inr (Set.eq_univ_of_forall fun z => ?_))
      have : z - y ∈ (fun z => z + y) ⁻¹' s := hu ▸ Set.mem_univ _
      simpa using this
  · change IsOpen s
    rcases (TopologicalSpace.isOpen_top_iff s).1 hs with rfl | rfl
    · exact isOpen_empty
    · exact isOpen_univ

omit [IsUltrametricDist C] in
/-- If `|t| > |s| ≠ 0` for some `t ∈ T`, the topology of `C(T/s)` is indiscrete: `t/s`
would be a power-bounded element of absolute value `> 1`. -/
theorem rat_topology_eq_top (T : Finset C) (s : C) {t : C} (ht : t ∈ T) (hs : s ≠ 0)
    (hst : ‖s‖ < ‖t‖) : Spa.rationalLocalizationTopology T s = ⊤ := by
  unfold Spa.rationalLocalizationTopology
  refine sInf_eq_top.2 fun τ hτ => ?_
  obtain ⟨-, hcont, hpb⟩ := hτ
  let _ := τ.toTopologicalSpace
  have := τ.toIsTopologicalRing
  refine eq_top_of_forall_nhds_zero τ fun U hU => ?_
  let x : Localization.Away s := IsLocalization.mk' _ t ⟨s, Submonoid.mem_powers s⟩
  obtain ⟨V, hV, hVU⟩ := hpb t ht U hU
  have hpre : algebraMap C (Localization.Away s) ⁻¹' V ∈ 𝓝 (0 : C) :=
    hcont.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have ht0 : t ≠ 0 := by rintro rfl; simp at hst; linarith [norm_nonneg s]
  have hx1 : algebraMap C (Localization.Away s) (s / t) * x = 1 := by
    have hspec := IsLocalization.mk'_spec (Localization.Away s) t
      ⟨s, Submonoid.mem_powers s⟩
    calc algebraMap C (Localization.Away s) (s / t) * x
        = (x * algebraMap C _ s) * algebraMap C _ t⁻¹ := by
          rw [div_eq_mul_inv, map_mul]; ring
      _ = algebraMap C _ t * algebraMap C _ t⁻¹ := by rw [← hspec]
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
  have hr : ‖s / t‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 ht0)]; exact hst
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨⟨a, ⟨b, hb⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s) z
  have hb0 : b ≠ 0 := by
    obtain ⟨n, rfl⟩ := hb; exact pow_ne_zero n hs
  have hzc : z = algebraMap C _ (a / b) := by
    rw [div_eq_mul_inv, map_mul, ← hz, mul_assoc, ← map_mul, mul_inv_cancel₀ hb0, map_one, mul_one]
  have htend : Tendsto (fun n : ℕ => a / b * (s / t) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).const_mul (a / b)
  obtain ⟨n, hn⟩ := (htend.eventually (Metric.ball_mem_nhds 0 hε)).exists
  have hmem := hVU _ (hball hn) (x ^ n) ⟨n, rfl⟩
  rw [hzc]
  convert hmem using 1
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, hx1, one_pow, mul_one]

/-- Over an empty rational subset (`s = 0`, or `|t| > |s|` for some `t ∈ T`),
`C⟨T/s⟩ = 0`. -/
theorem subsingleton_rationalCompletion (T : Finset C) (s : C)
    (h : ¬ (s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖)) : Subsingleton (Spa.RationalCompletion T s) := by
  apply subsingleton_of_zero_eq_one
  by_cases hs : s = 0
  · have : Subsingleton (Spa.RationalLocalization T s) :=
      IsLocalization.subsingleton (S := Localization.Away s) (M := Submonoid.powers s)
        ⟨1, by simp [hs]⟩
    rw [← UniformSpace.Completion.coe_zero, ← UniformSpace.Completion.coe_one,
      Subsingleton.elim (0 : Spa.RationalLocalization T s) 1]
  · obtain ⟨t, ht, hst⟩ : ∃ t ∈ T, ‖s‖ < ‖t‖ := by
      by_contra h'
      push_neg at h'
      exact h ⟨hs, h'⟩
    have htop := rat_topology_eq_top T s ht hs hst
    have hins : Inseparable (0 : Spa.RationalLocalization T s) 1 := by
      refine inseparable_iff_forall_isOpen.2 fun U hU => ?_
      have : IsOpen[(Spa.rationalLocalizationTopology T s).toTopologicalSpace] U := hU
      rw [htop, top_toTopologicalSpace] at this
      rcases (TopologicalSpace.isOpen_top_iff U).1 this with rfl | rfl <;> simp
    rw [← UniformSpace.Completion.coe_zero, ← UniformSpace.Completion.coe_one]
    exact (hins.map (UniformSpace.Completion.continuous_coe _)).eq

/-- `C[1/s] → C` for `s ≠ 0`. -/
def ratLift {s : C} (hs : s ≠ 0) : Localization.Away s →+* C :=
  IsLocalization.Away.lift (g := RingHom.id C) s (Ne.isUnit hs)

omit [IsUltrametricDist C] in
theorem ratLift_algebraMap {s : C} (hs : s ≠ 0) (a : C) :
    ratLift hs (algebraMap C _ a) = a :=
  IsLocalization.Away.lift_eq (g := RingHom.id C) s (Ne.isUnit hs) a

omit [IsUltrametricDist C] in
theorem algebraMap_ratLift {s : C} (hs : s ≠ 0) (z : Localization.Away s) :
    algebraMap C _ (ratLift hs z) = z := by
  obtain ⟨a, rfl⟩ := (IsLocalization.atUnit C (Localization.Away s) s (Ne.isUnit hs)).surjective z
  have h : ∀ b : C, IsLocalization.atUnit C (Localization.Away s) s (Ne.isUnit hs) b =
      algebraMap C _ b := fun b => AlgEquiv.commutes _ b
  rw [h, ratLift_algebraMap]

omit [IsUltrametricDist C] in
theorem ratLift_mk' {s : C} (hs : s ≠ 0) (t : C) :
    ratLift hs (IsLocalization.mk' (Localization.Away s) t
      (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)) = t / s := by
  have h := congrArg (ratLift hs) (IsLocalization.mk'_spec (Localization.Away s) t
    (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s))
  simp only [map_mul, ratLift_algebraMap] at h
  exact eq_div_of_mul_eq hs h

/-- The topology on `C[1/s]` induced from `C` by `ratLift`. -/
def ratTopology {s : C} (hs : s ≠ 0) : RingTopology (Localization.Away s) :=
  letI : TopologicalSpace (Localization.Away s) := .induced (ratLift hs) inferInstance
  haveI := topologicalAddGroup_induced (ratLift hs)
  haveI := continuousMul_induced (ratLift hs)
  { toTopologicalSpace := .induced (ratLift hs) inferInstance
    continuous_add := continuous_add
    continuous_mul := continuous_mul
    continuous_neg := continuous_neg }

/-- For `|t| ≤ |s| ≠ 0` (`t ∈ T`) the norm topology is among those defining `C(T/s)`. -/
theorem rat_topology_le (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Spa.rationalLocalizationTopology T s ≤ ratTopology hs := by
  refine sInf_le ⟨fun U hU => ?_, ?_, ?_⟩
  · obtain ⟨V, hV, hVU⟩ := (@mem_nhds_induced _ _ _ (ratLift hs) 0 U).1 hU
    rw [map_zero] at hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨(IsUltrametricDist.ball_openAddSubgroup C hε).toAddSubgroup.comap
      (ratLift hs).toAddMonoidHom, ?_, fun z hz => hVU (hball hz)⟩
    exact isOpen_induced (IsUltrametricDist.ball_openAddSubgroup C hε).isOpen
  · refine continuous_induced_rng.2 ?_
    have : (ratLift hs) ∘ algebraMap C _ = id := funext (ratLift_algebraMap hs)
    rw [this]; exact continuous_id
  · intro t ht U hU
    obtain ⟨V, hV, hVU⟩ := (@mem_nhds_induced _ _ _ (ratLift hs) 0 U).1 hU
    rw [map_zero] at hV
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨ratLift hs ⁻¹' Metric.ball 0 ε,
      (@mem_nhds_induced _ _ _ (ratLift hs) 0 _).2
        ⟨_, by rw [map_zero]; exact Metric.ball_mem_nhds 0 hε, subset_rfl⟩, ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    refine hVU (hball ?_)
    have hx : ‖t / s‖ ≤ 1 := by
      rw [norm_div]; exact div_le_one_of_le₀ (hT t ht) (norm_nonneg _)
    show ratLift hs (v * _ ^ n) ∈ Metric.ball 0 ε
    rw [map_mul, map_pow, ratLift_mk', mem_ball_zero_iff, norm_mul, norm_pow]
    calc ‖ratLift hs v‖ * ‖t / s‖ ^ n ≤ ‖ratLift hs v‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx) (norm_nonneg _)
      _ < ε := by rw [mul_one]; exact mem_ball_zero_iff.1 hv

omit [IsUltrametricDist C] in
/-- `C → C(T/s)` is continuous. -/
theorem continuous_algebraMap_rat (T : Finset C) (s : C) :
    Continuous (algebraMap C (Spa.RationalLocalization T s)) := by
  have hle : RingTopology.coinduced (algebraMap C (Localization.Away s)) ≤
      Spa.rationalLocalizationTopology T s :=
    le_sInf fun τ hτ => sInf_le (continuous_iff_coinduced_le.1 hτ.2.1)
  exact continuous_le_rng hle (RingTopology.coinduced_continuous _)

theorem continuous_ratLift (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Continuous (fun z : Spa.RationalLocalization T s => ratLift hs z) :=
  continuous_le_dom (rat_topology_le T hs hT) continuous_induced_dom

/-- `ratLift` on `C(T/s)`. -/
def ratLiftR (T : Finset C) {s : C} (hs : s ≠ 0) : Spa.RationalLocalization T s →+* C :=
  ratLift hs

/-- `C(T/s) ≃ C` as uniform spaces, for `|t| ≤ |s| ≠ 0` (`t ∈ T`). -/
def ratUniformEquiv (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Spa.RationalLocalization T s ≃ᵤ C where
  toFun z := ratLift hs z
  invFun a := algebraMap C (Spa.RationalLocalization T s) a
  left_inv := algebraMap_ratLift hs
  right_inv := ratLift_algebraMap hs
  uniformContinuous_toFun := uniformContinuous_addMonoidHom_of_continuous
    (f := ratLiftR T hs) (continuous_ratLift T hs hT)
  uniformContinuous_invFun := uniformContinuous_addMonoidHom_of_continuous
    (f := algebraMap C (Spa.RationalLocalization T s))
    (continuous_algebraMap_rat T s)

variable [CompleteSpace C]

/-- `C(T/s) → C⟨T/s⟩` is bijective for `|t| ≤ |s| ≠ 0` (`C(T/s) ≅ C` is complete). -/
theorem rat_coe_bijective (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Function.Bijective
      ((↑) : Spa.RationalLocalization T s → Spa.RationalCompletion T s) := by
  let e := ratUniformEquiv T hs hT
  have : CompleteSpace (Spa.RationalLocalization T s) :=
    (completeSpace_iff_isComplete_range e.isUniformEmbedding.isUniformInducing).2
      (by rw [e.surjective.range_eq]; exact isComplete_univ)
  have : T2Space (Spa.RationalLocalization T s) := e.isUniformEmbedding.isEmbedding.t2Space
  refine ⟨UniformSpace.Completion.coe_injective _, ?_⟩
  have h := (UniformSpace.Completion.isUniformEmbedding_coe
    (Spa.RationalLocalization T s)).isUniformInducing.isComplete_range.isClosed
  rw [← Set.range_eq_univ, ← UniformSpace.Completion.denseRange_coe.closure_range, h.closure_eq]

/-- `C → C⟨T/s⟩` is bijective for `|t| ≤ |s| ≠ 0` (`t ∈ T`). -/
theorem toRC_bijective (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Function.Bijective (Spa.toRationalCompletion T s) :=
  (rat_coe_bijective T hs hT).comp (ratUniformEquiv T hs hT).symm.bijective

/-- `C → C⟨T/s⟩` is onto. -/
theorem toRC_surjective (T : Finset C) (s : C) :
    Function.Surjective (Spa.toRationalCompletion T s) := by
  by_cases h : s ≠ 0 ∧ ∀ t ∈ T, ‖t‖ ≤ ‖s‖
  · exact (toRC_bijective T h.1 h.2).2
  · have := subsingleton_rationalCompletion T s h
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- `C⟨T/s⟩ → C`, the extension of `ratLift`, for `|t| ≤ |s| ≠ 0` (`t ∈ T`). -/
def ratE (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Spa.RationalCompletion T s → C :=
  UniformSpace.Completion.extension (ratUniformEquiv T hs hT)

theorem ratE_toRC (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) (a : C) :
    ratE T hs hT (Spa.toRationalCompletion T s a) = a := by
  show UniformSpace.Completion.extension _
    ((algebraMap C (Spa.RationalLocalization T s) a : Spa.RationalLocalization T s) :
      Spa.RationalCompletion T s) = a
  rw [UniformSpace.Completion.extension_coe (ratUniformEquiv T hs hT).uniformContinuous]
  exact ratLift_algebraMap hs a

theorem continuous_ratE (T : Finset C) {s : C} (hs : s ≠ 0) (hT : ∀ t ∈ T, ‖t‖ ≤ ‖s‖) :
    Continuous (ratE T hs hT) :=
  UniformSpace.Completion.continuous_extension

theorem continuous_toRC (T : Finset C) (s : C) : Continuous (Spa.toRationalCompletion T s) :=
  (UniformSpace.Completion.continuous_coe _).comp (continuous_algebraMap_rat T s)

end Rational

/-- The pullback `|σ(·)|` of a valuative relation along a ring map `σ`. -/
abbrev relComap {R R' : Type*} [CommRing R] [CommRing R'] (σ : R →+* R')
    (v : ValuativeRel R') : ValuativeRel R where
  vle a b := v.vle (σ a) (σ b)
  vle_total a b := v.vle_total _ _
  vle_trans h₁ h₂ := v.vle_trans h₁ h₂
  vle_add h₁ h₂ := by rw [map_add]; exact v.vle_add h₁ h₂
  mul_vle_mul_left h z := by rw [map_mul, map_mul]; exact v.mul_vle_mul_left h _
  vle_mul_cancel h₀ h := by
    rw [map_mul, map_mul] at h; rw [map_zero] at h₀; exact v.vle_mul_cancel h₀ h
  not_vle_one_zero := by rw [map_one, map_zero]; exact v.not_vle_one_zero
  vle_mul_comm := fun {_ _} => by rw [map_mul, map_mul]; exact v.vle_mul_comm

section SpaSpace

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]

/-- Every prime of a field is `0`. -/
theorem primeCompl_le_isUnit (x : PrimeSpectrum C) :
    x.asIdeal.primeCompl ≤ IsUnit.submonoid C :=
  fun _ hm => Ne.isUnit fun h => hm (h ▸ x.asIdeal.zero_mem)

/-- `Spec C` as a locally ringed space. -/
abbrev specSpace : LocallyRingedSpace.{0} :=
  Spec.locallyRingedSpaceObj (CommRingCat.of C)

/-- The stalk of `Spec C` at its point is `C`. -/
def stalkEquiv (x : PrimeSpectrum C) : C ≃+* (specSpace C).presheaf.stalk x :=
  (IsLocalization.atUnits C x.asIdeal.primeCompl
    (S := (Spec.structureSheaf C).presheaf.stalk x) (primeCompl_le_isUnit C x)).toRingEquiv

theorem stalkEquiv_apply (x : PrimeSpectrum C) (a : C) :
    stalkEquiv C x a = StructureSheaf.toStalk C x a :=
  AlgEquiv.commutes (IsLocalization.atUnits C x.asIdeal.primeCompl
    (S := (Spec.structureSheaf C).presheaf.stalk x) (primeCompl_le_isUnit C x)) a

/-- `Spa(C, C°)` as a valued locally ringed space: `Spec C` with the norm on its stalk. -/
abbrev spaV : ValuedLocallyRingedSpace.{0} where
  toLocallyRingedSpace := specSpace C
  valuation x := relComap (stalkEquiv C x).symm.toRingHom (normRel C)
  vle_zero_iff x f := by
    obtain ⟨a, rfl⟩ := (stalkEquiv C x).surjective f
    show (normRel C).vle ((stalkEquiv C x).symm (stalkEquiv C x a)) ((stalkEquiv C x).symm 0) ↔ _
    rw [map_zero, RingEquiv.symm_apply_apply, normRel_vle, norm_zero, norm_le_zero_iff]
    refine ⟨fun h hu => ?_, fun h => ?_⟩
    · rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    · by_contra ha
      exact h ((Ne.isUnit ha).map _)

/-- The map `C → 𝒪(U)`. -/
abbrev sec (U : Opens (spaV C).carrier) : C →+* (spaV C).presheaf.obj (op U) :=
  @algebraMap C _ _ _ (StructureSheaf.openAlgebra C (op U))

theorem germ_sec (U : Opens (spaV C).carrier) (x : (spaV C).carrier) (hx : x ∈ U) (a : C) :
    (spaV C).presheaf.germ U x hx (sec C U a) = stalkEquiv C x a :=
  (StructureSheaf.algebraMap_germ_apply U x hx a).trans (stalkEquiv_apply C x a).symm

omit [IsUltrametricDist C] in
/-- A complete normed field: Cauchy filters (in the additive form) converge. -/
theorem complete_normed (F : Filter C) (hF : F.NeBot)
    (hC : ∀ V ∈ 𝓝 (0 : C), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) : ∃ a, F ≤ 𝓝 a :=
  CompleteSpace.complete (Metric.cauchy_iff.2 ⟨hF, fun ε hε => by
    obtain ⟨S, hS, hSS⟩ := hC _ (Metric.ball_mem_nhds 0 hε)
    exact ⟨S, hS, fun x hx y hy => by
      simpa only [dist_eq_norm, mem_ball_zero_iff] using hSS x hx y hy⟩⟩)

end SpaSpace

section Perfectoid

variable (p : ℕ) [hp : Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [CharP C p] (hroot : ∀ x : C, ∃ y : C, y ^ p = x)

omit [CompleteSpace C] in
theorem mem_powerBounded_iff (x : C) : x ∈ powerBounded C ↔ ‖x‖ ≤ 1 := by
  rw [powerBounded_eq_closedBall, mem_closedBall_zero_iff]

include hroot in
/-- A complete nonarchimedean perfect field of characteristic `p` is a perfectoid Tate ring. -/
theorem isPerfectoidTateRing : IsPerfectoidTateRing C p := by
  have hpu : IsPseudoUniformizer (unitBallUnif C : C) :=
    ⟨Ne.isUnit unitBallUnif_ne_zero,
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_unitBallUnif_lt_one⟩
  have hϖ0 : 0 < ‖(unitBallUnif C : C)‖ := norm_pos_iff.2 unitBallUnif_ne_zero
  have hpb0 : (0 : C) ∈ powerBounded C := by rw [mem_powerBounded_iff, norm_zero]; exact zero_le_one
  refine ⟨{ toIsHuberRing := isHuberRing_of_unitBall, exists_isPseudoUniformizer := ⟨_, hpu⟩ },
    { toIsHuberRing := isHuberRing_of_unitBall,
      isBounded_powerBounded := by rw [powerBounded_eq_closedBall]; exact isBounded_closedBall },
    inferInstance, complete_normed C, unitBallUnif C, hpu, ⟨0, hpb0, ?_⟩, fun x hx => ?_,
    fun y hy hc => ?_⟩
  · rw [CharP.cast_eq_zero, mul_zero]
  · obtain ⟨y, hy⟩ := hroot x
    refine ⟨y, ?_, 0, hpb0, by rw [hy, mul_zero, add_zero]⟩
    rw [mem_powerBounded_iff] at hx ⊢
    exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp.out.ne_zero).1 (by rwa [← norm_pow, hy])
  · obtain ⟨c, hc, hyc⟩ := hc
    rw [mem_powerBounded_iff] at hc
    have hle : ‖y‖ ^ p ≤ ‖(unitBallUnif C : C)‖ ^ p := by
      rw [← norm_pow, hyc, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hc
    have hle' : ‖y‖ ≤ ‖(unitBallUnif C : C)‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp.out.ne_zero).1 hle
    refine ⟨y / unitBallUnif C, ?_, (mul_div_cancel₀ _ unitBallUnif_ne_zero).symm⟩
    rw [mem_powerBounded_iff, norm_div]
    exact div_le_one_of_le₀ hle' (norm_nonneg _)

end Perfectoid

section Chart

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]
  {V : ValuedLocallyRingedSpace.{0}} {U : Opens V.carrier} {y0 : V.carrier}

/-- A one-point open `U = {y₀}` identified with `Spa(C, C°)`. -/
def chartHomeo (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0) : U ≃ₜ Spa (unitBallPair C) where
  toFun _ := normPoint C
  invFun _ := ⟨y0, hy0⟩
  left_inv y := Subtype.ext (hU y.1 y.2).symm
  right_inv x := (spa_eq C x).symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

theorem chart_mem_iff (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (W : RationalPreimage (chartHomeo C hy0 hU)) :
    y0 ∈ W.V ↔ (W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖) := by
  refine (W.mem_iff ⟨y0, hy0⟩).trans ?_
  show (∀ t ∈ W.T, (normRel C).vle t W.s) ∧ ¬ (normRel C).vle W.s 0 ↔ _
  simp only [normRel_vle, norm_zero, norm_le_zero_iff]
  exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

theorem chart_subsingleton (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (W : RationalPreimage (chartHomeo C hy0 hU)) (h : ¬ (W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖)) :
    Subsingleton (V.presheaf.obj (op W.V)) :=
  CommRingCat.subsingleton_of_isTerminal (V.toSheafedSpace.sheaf.isTerminalOfEqEmpty
    (eq_bot_iff.2 fun x hx => (h ((chart_mem_iff C hy0 hU W).1
      (by have hx0 := hU x (W.le hx); subst hx0; exact hx))).elim))

omit [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] in
theorem chart_ext (hU : ∀ y ∈ U, y = y0) {W : Opens V.carrier} (hW : W ≤ U)
    (f g : V.presheaf.obj (op W))
    (h : ∀ hy : y0 ∈ W, V.presheaf.germ W y0 hy f = V.presheaf.germ W y0 hy g) : f = g :=
  TopCat.Presheaf.section_ext V.toSheafedSpace.sheaf W f g fun y hy => by
    obtain rfl := hU y (hW hy); exact h hy

variable (sec : ∀ W : Opens V.carrier, C →+* V.presheaf.obj (op W))
  (σ : C ≃+* V.presheaf.stalk y0)
  (germ_sec : ∀ (W : Opens V.carrier) (hW : y0 ∈ W) (a : C),
    V.presheaf.germ W y0 hW (sec W a) = σ a)

include germ_sec in
theorem chart_sec_res (hU : ∀ y ∈ U, y = y0) {W W' : Opens V.carrier} (h : W ≤ W')
    (hW' : W' ≤ U) (a : C) : V.presheaf.map (homOfLE h).op (sec W' a) = sec W a :=
  chart_ext hU (h.trans hW') _ _ fun hy => by
    rw [TopCat.Presheaf.germ_res_apply, germ_sec, germ_sec]

include germ_sec in
theorem chart_sec_bijective (hU : ∀ y ∈ U, y = y0) {W : Opens V.carrier} (hW : W ≤ U)
    (hy : y0 ∈ W) : Function.Bijective (sec W) := by
  refine ⟨fun a b hab => σ.injective ?_, fun f => ?_⟩
  · rw [← germ_sec W hy a, ← germ_sec W hy b, hab]
  · obtain ⟨a, ha⟩ := σ.surjective (V.presheaf.germ W y0 hy f)
    exact ⟨a, chart_ext hU hW _ _ fun hy' => by rw [germ_sec, ha]⟩

/-- `ψ_W : C⟨T/s⟩ → 𝒪(W)`: `C⟨T/s⟩` is `C` or `0`. -/
def chartψ (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0) (W : RationalPreimage (chartHomeo C hy0 hU)) :
    Spa.RationalCompletion W.T W.s →+* V.presheaf.obj (op W.V) :=
  RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
    (Function.rightInverse_surjInv (toRC_surjective W.T W.s))
    ⟨sec W.V, fun a ha => by
      by_cases h : W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖
      · rw [RingHom.mem_ker] at ha ⊢
        rw [(toRC_bijective W.T h.1 h.2).1 (ha.trans (map_zero _).symm), map_zero]
      · exact @Subsingleton.elim _ (chart_subsingleton C hy0 hU W h) _ _⟩

theorem chartψ_comp (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (W : RationalPreimage (chartHomeo C hy0 hU)) :
    (chartψ C sec hy0 hU W).comp (Spa.toRationalCompletion W.T W.s) = sec W.V :=
  RingHom.liftOfRightInverse_comp _ _ _ _

theorem chartψ_apply (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (W : RationalPreimage (chartHomeo C hy0 hU)) (a : C) :
    chartψ C sec hy0 hU W (Spa.toRationalCompletion W.T W.s a) = sec W.V a :=
  RingHom.congr_fun (chartψ_comp C sec hy0 hU W) a

include germ_sec in
theorem chartψ_bijective (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (W : RationalPreimage (chartHomeo C hy0 hU)) : Function.Bijective (chartψ C sec hy0 hU W) := by
  by_cases h : W.s ≠ 0 ∧ ∀ t ∈ W.T, ‖t‖ ≤ ‖W.s‖
  · have hb := chart_sec_bijective C sec σ germ_sec hU W.le ((chart_mem_iff C hy0 hU W).2 h)
    have hc : ⇑(chartψ C sec hy0 hU W) ∘ Spa.toRationalCompletion W.T W.s = sec W.V :=
      funext (chartψ_apply C sec hy0 hU W)
    have hr := toRC_bijective W.T h.1 h.2
    rw [← hc] at hb
    exact (Function.Bijective.of_comp_iff _ hr).1 hb
  · have := subsingleton_rationalCompletion W.T W.s h
    have := chart_subsingleton C hy0 hU W h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- The chart `{y₀} ≅ Spa^ind(C, C°)` on a one-point open whose sections are `C`. -/
def mkChart (hy0 : y0 ∈ U) (hU : ∀ y ∈ U, y = y0)
    (hval : ∀ a b : C, (V.valuation y0).vle (σ a) (σ b) ↔ ‖a‖ ≤ ‖b‖) : V.AffinoidChart where
  U := U
  A := C
  P := unitBallPair C
  t2Space := inferInstance
  complete := complete_normed C
  e := chartHomeo C hy0 hU
  φ := sec U
  vle_iff y a b := by
    obtain ⟨y, hy⟩ := y
    have hyy : y = y0 := hU y hy
    subst hyy
    rw [germ_sec, germ_sec, hval]
    exact (spa_vle_iff _ a b).symm
  ψ := chartψ C sec hy0 hU
  ψ_comp W := by
    rw [chartψ_comp]
    exact RingHom.ext fun a => (chart_sec_res C sec σ germ_sec hU W.le le_rfl a).symm
  exists_restrict W W' h := by
    have hker : RingHom.ker (Spa.toRationalCompletion W.T W.s) ≤
        RingHom.ker (Spa.toRationalCompletion W'.T W'.s) := by
      by_cases h' : W'.s ≠ 0 ∧ ∀ t ∈ W'.T, ‖t‖ ≤ ‖W'.s‖
      · have hW := (chart_mem_iff C hy0 hU W).1 (h ((chart_mem_iff C hy0 hU W').2 h'))
        intro a ha
        rw [RingHom.mem_ker] at ha ⊢
        rw [(toRC_bijective W.T hW.1 hW.2).1 (ha.trans (map_zero _).symm), map_zero]
      · have := subsingleton_rationalCompletion W'.T W'.s h'
        exact fun _ _ => Subsingleton.elim _ _
    let ρ := RingHom.liftOfRightInverse (Spa.toRationalCompletion W.T W.s) _
      (Function.rightInverse_surjInv (toRC_surjective W.T W.s)) ⟨_, hker⟩
    have hρ : ρ.comp (Spa.toRationalCompletion W.T W.s) = Spa.toRationalCompletion W'.T W'.s :=
      RingHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨ρ, ?_, hρ, ?_⟩
    · by_cases h' : W'.s ≠ 0 ∧ ∀ t ∈ W'.T, ‖t‖ ≤ ‖W'.s‖
      · have hW := (chart_mem_iff C hy0 hU W).1 (h ((chart_mem_iff C hy0 hU W').2 h'))
        have : (ρ : Spa.RationalCompletion W.T W.s → Spa.RationalCompletion W'.T W'.s) =
            fun z => Spa.toRationalCompletion W'.T W'.s (ratE W.T hW.1 hW.2 z) := by
          funext z
          obtain ⟨a, rfl⟩ := toRC_surjective W.T W.s z
          rw [ratE_toRC]
          exact RingHom.congr_fun hρ a
        rw [this]
        exact (continuous_toRC W'.T W'.s).comp (continuous_ratE W.T hW.1 hW.2)
      · have := subsingleton_rationalCompletion W'.T W'.s h'
        exact continuous_of_const fun _ _ => Subsingleton.elim _ _
    · refine (RingHom.cancel_right (toRC_surjective W.T W.s)).1 (RingHom.ext fun a => ?_)
      have h3 := RingHom.congr_fun hρ a
      simp only [RingHom.comp_apply] at h3 ⊢
      rw [chartψ_apply, h3, chartψ_apply]
      exact chart_sec_res C sec σ germ_sec hU h W.le a
  exists_germ_eq y f := by
    obtain ⟨y, hy⟩ := y
    have hyy : y = y0 := hU y hy
    subst hyy
    let W₀ : RationalPreimage (chartHomeo C hy0 hU) :=
      ⟨{1}, 1, by
        rw [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe]
        exact isOpen_univ, U, le_rfl, fun z => iff_of_true z.2
        ⟨fun t ht => by rw [Finset.mem_singleton.1 ht]; exact (normRel_vle C 1 1).2 le_rfl,
          fun h => absurd ((normRel_vle C 1 0).1 h) (by simp)⟩⟩
    refine ⟨W₀, hy, Spa.toRationalCompletion W₀.T W₀.s (σ.symm f), ?_⟩
    exact (congrArg _ (chartψ_apply C sec hy0 hU W₀ _)).trans
      ((germ_sec W₀.V hy _).trans (RingEquiv.apply_symm_apply _ f))
  exists_restrict_eq_zero y W hy g h0 := by
    obtain ⟨y, hyU⟩ := y
    have hyy : y = y0 := hU y hyU
    subst hyy
    obtain ⟨a, rfl⟩ := toRC_surjective W.T W.s g
    refine ⟨W, le_rfl, hy, RingHom.id _, continuous_id, RingHom.id_comp _, ?_⟩
    rw [chartψ_apply, germ_sec] at h0
    rw [RingHom.id_apply, σ.map_eq_zero_iff.1 h0, map_zero]
  isOpen_not_vle W y hy b := by
    obtain ⟨y, hyU⟩ := y
    have hyy : y = y0 := hU y hyU
    subst hyy
    have hW := (chart_mem_iff C hy0 hU W).1 hy
    have key : ∀ g, V.presheaf.germ W.V y hy (chartψ C sec hy0 hU W g) =
        σ (ratE W.T hW.1 hW.2 g) := fun g => by
      obtain ⟨a, rfl⟩ := toRC_surjective W.T W.s g
      rw [chartψ_apply, germ_sec, ratE_toRC]
    have hiff : ∀ g, ¬ (V.valuation y).vle (V.presheaf.germ W.V y hy (chartψ C sec hy0 hU W b))
        (V.presheaf.germ W.V y hy (chartψ C sec hy0 hU W g)) ↔
        ‖ratE W.T hW.1 hW.2 g‖ < ‖ratE W.T hW.1 hW.2 b‖ := fun g => by
      rw [key, key, hval, not_le]
    simp only [hiff]
    exact isOpen_lt (continuous_norm.comp (continuous_ratE W.T hW.1 hW.2)) continuous_const

end Chart

section Model

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]

/-- The point of `Spa(C, C°)`. -/
abbrev ptX : (spaV C).carrier := (default : PrimeSpectrum C)

/-- The chart of `X = Spa(C, C°)` on all of `X`. -/
def chartX : (spaV C).AffinoidChart :=
  mkChart C (U := ⊤) (y0 := ptX C) (sec C) (stalkEquiv C (ptX C))
    (fun W hW a => germ_sec C W (ptX C) hW a) trivial
    (fun _ _ => Subsingleton.elim (α := PrimeSpectrum C) _ _) fun a b => by
      show (normRel C).vle ((stalkEquiv C _).symm (stalkEquiv C _ a))
        ((stalkEquiv C _).symm (stalkEquiv C _ b)) ↔ _
      rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, normRel_vle]

/-- The diagonal `C → C × C`. -/
def diag : C →+* C × C := RingHom.prod (RingHom.id C) (RingHom.id C)

theorem diag_apply (a : C) : diag C a = (a, a) := rfl

/-- A prime of `C × C` avoids `(1, 0)` or `(0, 1)`; the coordinate `π` it sees. -/
theorem exists_proj (y : PrimeSpectrum (C × C)) : ∃ (π : C × C →+* C) (f : C × C),
    (∀ r, r * f = diag C (π r) * f) ∧ π f = 1 ∧ f ∉ y.asIdeal := by
  by_cases h : ((1 : C), (0 : C)) ∈ y.asIdeal
  · refine ⟨RingHom.snd C C, (0, 1), fun r => Prod.ext (by simp [diag]) (by simp [diag]), rfl,
      fun h' => y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)⟩
    have e : ((1 : C), (0 : C)) + (0, 1) = 1 := Prod.ext (by simp) (by simp)
    rw [← e]; exact y.asIdeal.add_mem h h'
  · exact ⟨RingHom.fst C C, (1, 0), fun r => Prod.ext (by simp [diag]) (by simp [diag]), rfl, h⟩

theorem mem_iff_eq_zero (π : C × C →+* C) (f : C × C) (hf : ∀ r, r * f = diag C (π r) * f)
    {y : PrimeSpectrum (C × C)} (hy : f ∉ y.asIdeal) (r : C × C) :
    r ∈ y.asIdeal ↔ π r = 0 := by
  constructor
  · intro hr
    by_contra h0
    apply hy
    have h1 : diag C (π r) * f ∈ y.asIdeal := by
      rw [← hf r]; exact y.asIdeal.mul_mem_right f hr
    have h2 : f = diag C (π r)⁻¹ * (diag C (π r) * f) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]
    rw [h2]; exact y.asIdeal.mul_mem_left _ h1
  · intro h0
    have : r * f ∈ y.asIdeal := by rw [hf r, h0, map_zero, zero_mul]; exact y.asIdeal.zero_mem
    exact (y.isPrime.mem_or_mem this).resolve_right hy

theorem eq_of_not_mem (π : C × C →+* C) (f : C × C) (hf : ∀ r, r * f = diag C (π r) * f)
    {y y' : PrimeSpectrum (C × C)} (hy : f ∉ y.asIdeal) (hy' : f ∉ y'.asIdeal) : y = y' :=
  PrimeSpectrum.ext (Ideal.ext fun r =>
    (mem_iff_eq_zero C π f hf hy r).trans (mem_iff_eq_zero C π f hf hy' r).symm)

/-- `Spec (C × C)`. -/
abbrev specP : LocallyRingedSpace.{0} :=
  Spec.locallyRingedSpaceObj (CommRingCat.of (C × C))

/-- `C → 𝒪_{y}`, `a ↦ (a, a)`. -/
abbrev γ (y : PrimeSpectrum (C × C)) : C →+* (Spec.structureSheaf (C × C)).presheaf.stalk y :=
  (algebraMap (C × C) ((Spec.structureSheaf (C × C)).presheaf.stalk y)).comp (diag C)

theorem γ_bijective (y : PrimeSpectrum (C × C)) : Function.Bijective (γ C y) := by
  haveI : IsLocalRing ((Spec.structureSheaf (C × C)).presheaf.stalk y) :=
    IsLocalization.AtPrime.isLocalRing _ y.asIdeal
  refine ⟨RingHom.injective _, fun z => ?_⟩
  obtain ⟨π, f, hf, -, hfy⟩ := exists_proj C y
  have hγ : ∀ r, algebraMap (C × C) ((Spec.structureSheaf (C × C)).presheaf.stalk y) r =
      algebraMap (C × C) _ (diag C (π r)) := fun r => by
    have hu : IsUnit (algebraMap (C × C) ((Spec.structureSheaf (C × C)).presheaf.stalk y) f) :=
      IsLocalization.map_units (M := y.asIdeal.primeCompl) _ ⟨f, hfy⟩
    exact hu.mul_left_injective (by simp only; rw [← map_mul, ← map_mul, hf])
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
  have hs : π s ≠ 0 := fun h => s.2 ((mem_iff_eq_zero C π f hf hfy s).2 h)
  refine ⟨π r / π s, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, RingHom.comp_apply, hγ s, hγ r, ← map_mul, ← map_mul,
    div_mul_cancel₀ _ hs]

/-- The stalk of `Spec (C × C)` at either point is `C`. -/
def stalkP (y : PrimeSpectrum (C × C)) : C ≃+* (specP C).presheaf.stalk y :=
  RingEquiv.ofBijective (γ C y) (γ_bijective C y)

/-- The map `C → 𝒪(W)`, `a ↦ (a, a)`. -/
abbrev secP (W : Opens (specP C).carrier) : C →+* (specP C).presheaf.obj (op W) :=
  (@algebraMap (C × C) _ _ _ (StructureSheaf.openAlgebra (C × C) (op W))).comp (diag C)

theorem germ_secP (W : Opens (specP C).carrier) (y : (specP C).carrier) (hy : y ∈ W) (a : C) :
    (specP C).presheaf.germ W y hy (secP C W a) = stalkP C y a :=
  StructureSheaf.algebraMap_germ_apply W y hy (diag C a)

/-- `Spec (C × C)` with the norm on each stalk. -/
abbrev specPV : ValuedLocallyRingedSpace.{0} where
  toLocallyRingedSpace := specP C
  valuation y := relComap (stalkP C y).symm.toRingHom (normRel C)
  vle_zero_iff y f := by
    obtain ⟨a, rfl⟩ := (stalkP C y).surjective f
    show (normRel C).vle ((stalkP C y).symm (stalkP C y a)) ((stalkP C y).symm 0) ↔ _
    rw [map_zero, RingEquiv.symm_apply_apply, normRel_vle, norm_zero, norm_le_zero_iff]
    refine ⟨fun h hu => ?_, fun h => ?_⟩
    · rw [h, map_zero] at hu
      exact not_isUnit_zero hu
    · by_contra ha
      exact h ((Ne.isUnit ha).map _)

/-- The point `ker π` of `Spec (C × C)`. -/
abbrev ptP (π : C × C →+* C) : (specPV C).carrier :=
  (⟨RingHom.ker π, RingHom.ker_isPrime π⟩ : PrimeSpectrum (C × C))

/-- `D(f)` as an open of `Spec (C × C)`. -/
abbrev basicP (f : C × C) : Opens (specPV C).carrier := PrimeSpectrum.basicOpen f

theorem ptP_mem (π : C × C →+* C) (f : C × C) (hπf : π f = 1) : ptP C π ∈ basicP C f :=
  (PrimeSpectrum.mem_basicOpen _ _).2 (by rw [RingHom.mem_ker, hπf]; exact one_ne_zero)

theorem ptP_eq (π : C × C →+* C) (f : C × C) (hf : ∀ r, r * f = diag C (π r) * f)
    (hπf : π f = 1) : ∀ y ∈ basicP C f, y = ptP C π := fun y hy =>
  eq_of_not_mem C π f hf hy (by rw [RingHom.mem_ker, hπf]; exact one_ne_zero)

theorem ptP_vle (π : C × C →+* C) (a b : C) :
    ((specPV C).valuation (ptP C π)).vle (stalkP C (ptP C π) a) (stalkP C (ptP C π) b) ↔
      ‖a‖ ≤ ‖b‖ := by
  show (normRel C).vle ((stalkP C _).symm (stalkP C _ a)) ((stalkP C _).symm (stalkP C _ b)) ↔ _
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, normRel_vle]

/-- The chart of `Spec (C × C)` on the point `D(f) = {ker π}`. -/
def chartP (π : C × C →+* C) (f : C × C) (hf : ∀ r, r * f = diag C (π r) * f) (hπf : π f = 1) :
    (specPV C).AffinoidChart :=
  mkChart C (U := basicP C f) (y0 := ptP C π) (secP C) (stalkP C (ptP C π))
    (fun W hW a => germ_secP C W _ hW a) (ptP_mem C π f hπf) (ptP_eq C π f hf hπf) (ptP_vle C π)

end Model

section Universal

variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C]

/-- The adjunct `R → Γ(T)` of `h : T → Spec R`. -/
def adj {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
    (h : T ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) : R →+* T.presheaf.obj (op ⊤) :=
  ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R))).symm h).unop.hom

/-- The map `T → Spec R` adjunct to `g : R → Γ(T)`. -/
def toSpec {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
    (g : R →+* T.presheaf.obj (op ⊤)) : T ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R) :=
  ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R)) (CommRingCat.ofHom g).op

theorem adj_toSpec {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
    (g : R →+* T.presheaf.obj (op ⊤)) : adj (toSpec g) = g :=
  congrArg (fun φ : LocallyRingedSpace.Γ.rightOp.obj T ⟶ op (CommRingCat.of R) => φ.unop.hom)
    ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R))).symm_apply_apply
      (CommRingCat.ofHom g).op)

theorem adj_injective {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R] :
    Function.Injective (adj (T := T) (R := R)) := fun h₁ h₂ e => by
  apply (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R))).symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext e

/-- The stalk map of `h : T → Spec R` on the germ of `r ∈ R` is the germ of `adj h r`. -/
theorem stalkMap_germ_top {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
    (h : T ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) (x : T) (r : R) :
    h.stalkMap x ((Spec.locallyRingedSpaceObj (CommRingCat.of R)).presheaf.germ ⊤ (h.base x)
      trivial (@algebraMap R _ _ _ (StructureSheaf.openAlgebra R (op ⊤)) r)) =
      T.presheaf.germ ⊤ x trivial (adj h r) := by
  obtain ⟨f, rfl⟩ :=
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R))).surjective h
  have e := ΓSpec.toOpen_comp_locallyRingedSpaceAdjunction_homEquiv_app f (op ⊤)
  have e' := congrArg (fun φ => φ.hom r) e
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at e'
  have hadj : adj (ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R)) f) =
      f.unop.hom :=
    congrArg (fun φ : LocallyRingedSpace.Γ.rightOp.obj T ⟶ op (CommRingCat.of R) => φ.unop.hom)
    ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv T (op (CommRingCat.of R))).symm_apply_apply f)
  erw [LocallyRingedSpace.stalkMap_germ_apply, hadj]
  erw [e', TopCat.Presheaf.germ_res_apply]
  rfl

theorem not_mem_iff_isUnit {T : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
    (h : T ⟶ Spec.locallyRingedSpaceObj (CommRingCat.of R)) (x : T) (r : R) :
    r ∉ PrimeSpectrum.asIdeal (h.base x) ↔ IsUnit (T.presheaf.germ ⊤ x trivial (adj h r)) := by
  rw [← stalkMap_germ_top, show ∀ z, IsUnit (h.stalkMap x z) ↔ IsUnit z from
    fun z => isUnit_map_iff (h.stalkMap x).hom z]
  erw [StructureSheaf.algebraMap_germ_apply]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff (R := R)
    ((Spec.structureSheaf R).presheaf.stalk (show PrimeSpectrum R from h.base x))
    (show PrimeSpectrum R from h.base x).asIdeal r).symm

/-- The fold map `P = X ⊔ X → X`, adjunct to the diagonal `C → C × C`. -/
def fold : specP C ⟶ specSpace C := toSpec (secP C ⊤)

theorem adj_fold : adj (fold C) = secP C ⊤ := adj_toSpec _

theorem adj_comp_fold {T : LocallyRingedSpace.{0}} (h : T ⟶ specP C) :
    adj (h ≫ fold C) = (adj h).comp (diag C) :=
  RingHom.ext fun a => TopCat.Presheaf.section_ext T.toSheafedSpace.sheaf ⊤ _ _ fun x _ => by
    show T.presheaf.germ ⊤ x trivial (adj (h ≫ fold C) a) =
      T.presheaf.germ ⊤ x trivial (adj h (diag C a))
    rw [← stalkMap_germ_top (h ≫ fold C) x a, ← stalkMap_germ_top h x,
      LocallyRingedSpace.stalkMap_comp]
    erw [CommRingCat.comp_apply, stalkMap_germ_top (fold C) (h.base x) a, adj_fold]
    rfl

theorem stalkMap_stalkEquiv {T : LocallyRingedSpace.{0}} (h : T ⟶ specSpace C) (x : T) (a : C) :
    h.stalkMap x (stalkEquiv C (h.base x) a) = T.presheaf.germ ⊤ x trivial (adj h a) := by
  rw [← germ_sec C ⊤ (h.base x) trivial a]
  exact stalkMap_germ_top h x a

theorem stalkMap_stalkP {T : LocallyRingedSpace.{0}} (h : T ⟶ specP C) (x : T) (a : C) :
    h.stalkMap x (stalkP C (h.base x) a) = T.presheaf.germ ⊤ x trivial (adj h (diag C a)) := by
  rw [← germ_secP C ⊤ (h.base x) trivial a]
  exact stalkMap_germ_top h x (diag C a)

theorem valX_iff (y : (spaV C).carrier) (a b : C) :
    ((spaV C).valuation y).vle (stalkEquiv C y a) (stalkEquiv C y b) ↔ ‖a‖ ≤ ‖b‖ := by
  show (normRel C).vle ((stalkEquiv C y).symm (stalkEquiv C y a))
    ((stalkEquiv C y).symm (stalkEquiv C y b)) ↔ _
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, normRel_vle]

theorem valP_iff (y : (specPV C).carrier) (a b : C) :
    ((specPV C).valuation y).vle (stalkP C y a) (stalkP C y b) ↔ ‖a‖ ≤ ‖b‖ := by
  show (normRel C).vle ((stalkP C y).symm (stalkP C y a)) ((stalkP C y).symm (stalkP C y b)) ↔ _
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply, normRel_vle]

theorem mem_e_iff (y : PrimeSpectrum (C × C)) :
    ((1 : C), (0 : C)) ∈ y.asIdeal ↔ ((0 : C), (1 : C)) ∉ y.asIdeal := by
  constructor
  · intro h h'
    apply y.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have e : ((1 : C), (0 : C)) + (0, 1) = 1 := Prod.ext (by simp) (by simp)
    rw [← e]; exact y.asIdeal.add_mem h h'
  · intro h
    have : ((1 : C), (0 : C)) * (0, 1) ∈ y.asIdeal := by
      have e : ((1 : C), (0 : C)) * (0, 1) = 0 := Prod.ext (by simp) (by simp)
      rw [e]; exact y.asIdeal.zero_mem
    exact (y.isPrime.mem_or_mem this).resolve_right h

open Classical in
/-- The projection `|P| → {0, 1}`, `y ↦ [(1, 0) ∉ y]`. -/
def sndMap : C(PrimeSpectrum (C × C), Bool) where
  toFun y := decide (((1 : C), (0 : C)) ∉ y.asIdeal)
  continuous_toFun := continuous_discrete_rng.2 fun b => by
    cases b
    · convert (PrimeSpectrum.basicOpen ((0 : C), (1 : C))).isOpen using 1
      ext y
      simp [PrimeSpectrum.mem_basicOpen, mem_e_iff]
    · convert (PrimeSpectrum.basicOpen ((1 : C), (0 : C))).isOpen using 1
      ext y
      simp [PrimeSpectrum.mem_basicOpen]

theorem sndMap_eq_true (y : PrimeSpectrum (C × C)) :
    sndMap C y = true ↔ ((1 : C), (0 : C)) ∉ y.asIdeal := by
  simp [sndMap]

theorem exists_idem (T : LocallyRingedSpace.{0}) (s : C(T, Bool)) :
    ∃ ε : T.presheaf.obj (op ⊤), ∀ x, T.presheaf.germ ⊤ x trivial ε = if s x then 1 else 0 := by
  let U : Bool → Opens T := fun b => ⟨s ⁻¹' {b}, (isOpen_discrete _).preimage s.continuous⟩
  let sf : ∀ b, T.presheaf.obj (op (U b)) := fun b => if b then 1 else 0
  have compat : TopCat.Presheaf.IsCompatible T.presheaf U sf := by
    intro i j
    by_cases hij : i = j
    · subst hij
      cases i <;> simp [sf]
    · haveI : Subsingleton (T.presheaf.obj (op (U i ⊓ U j))) :=
        CommRingCat.subsingleton_of_isTerminal (T.toSheafedSpace.sheaf.isTerminalOfEqEmpty
          (eq_bot_iff.2 fun x hx => (hij ((show s x = i from (Opens.mem_inf.1 hx).1).symm.trans
            (show s x = j from (Opens.mem_inf.1 hx).2))).elim))
      exact Subsingleton.elim _ _
  obtain ⟨ε, hε, -⟩ := T.toSheafedSpace.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨s x, rfl⟩) sf compat
  refine ⟨ε, fun x => ?_⟩
  have hx : x ∈ U (s x) := rfl
  have := congrArg (T.presheaf.germ (U (s x)) x hx) (hε (s x))
  erw [TopCat.Presheaf.germ_res_apply] at this
  refine this.trans ?_
  simp only [sf]
  split <;> simp

/-- The split ring map `(a, c) ↦ f(a) ε + f(c) (1 - ε)`. -/
def splitHom {A : Type*} [CommRing A] (f : C →+* A) (ε : A) (hε : ε * ε = ε) : C × C →+* A where
  toFun r := f r.1 * ε + f r.2 * (1 - ε)
  map_one' := by simp
  map_mul' r r' := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
    linear_combination (-(f r.1 - f r.2) * (f r'.1 - f r'.2)) * hε
  map_zero' := by simp
  map_add' r r' := by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring

omit [IsUltrametricDist C] [CompleteSpace C] in
theorem decomp {A : Type*} [CommRing A] (g : C × C →+* A) (r : C × C) :
    g r = g (diag C r.1) * g (1, 0) + g (diag C r.2) * (1 - g (1, 0)) := by
  have hr : r = diag C r.1 * (1, 0) + diag C r.2 * (1 - (1, 0)) :=
    Prod.ext (by simp [diag]) (by simp [diag])
  conv_lhs => rw [hr]
  rw [map_add, map_mul, map_mul, map_sub, map_one]

theorem idem_eq {A : Type*} [CommRing A] [IsLocalRing A] {u v : A} (hu : u * u = u)
    (hv : v * v = v) (h : IsUnit u ↔ IsUnit v) : u = v := by
  have key : ∀ w : A, w * w = w → (IsUnit w → w = 1) ∧ (¬ IsUnit w → w = 0) := fun w hw =>
    ⟨fun h1 => h1.mul_left_cancel (by rw [hw, mul_one]),
      fun h0 => ((IsLocalRing.isUnit_or_isUnit_one_sub_self w).resolve_left h0).mul_right_eq_zero.1
        (by rw [sub_mul, one_mul, hw, sub_self])⟩
  by_cases hu' : IsUnit u
  · rw [(key u hu).1 hu', (key v hv).1 (h.1 hu')]
  · rw [(key u hu).2 hu', (key v hv).2 (fun hv' => hu' (h.2 hv'))]

theorem germ_idem {T : LocallyRingedSpace.{0}} (h : T ⟶ specP C) (x : T) :
    T.presheaf.germ ⊤ x trivial (adj h (1, 0)) * T.presheaf.germ ⊤ x trivial (adj h (1, 0)) =
      T.presheaf.germ ⊤ x trivial (adj h (1, 0)) := by
  rw [← map_mul, ← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]

end Universal

end ProdModel

/-- `C = (F₂((t))^alg)^∧`, a complete perfect (perfectoid) nonarchimedean field of
characteristic `2`. -/
abbrev KField : Type := LaurentFpComplete 2

end NT.Witnesses.AlgebraicGeometry.Perfectoid.ProEtale
