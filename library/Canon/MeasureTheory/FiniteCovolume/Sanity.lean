/-
Tests of finite covolume.
-/
import Canon.MeasureTheory.FiniteCovolume
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Constructions
import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Modular
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups

/-!
# Tests of finite covolume

In a countable group a subgroup has finite covolume exactly when it has finite index, a
cocompact subgroup of a commutative group has finite covolume, as have the integers in the
line, and neither the trivial subgroup of the integers nor the rationals in the line have.

For a discrete subgroup of a unimodular group finite covolume is the finiteness of the Haar measure
of a fundamental domain. The image of `SL(2, ℤ)` in `SL(2, ℝ)` has finite covolume and is not
cocompact: the cone over a set of matrices in the space of all matrices gives a Haar measure, for
which the region over the standard fundamental domain of the upper half plane is finite.
-/

namespace Subgroup.FiniteCovolumeSanity

open MeasureTheory Set

/-- The whole group has finite covolume. -/
theorem hasFiniteCovolume_top {G : Type*} [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G).HasFiniteCovolume := by
  let : MeasurableSpace (G ⧸ (⊤ : Subgroup G)) := borel _
  refine ⟨by rw [Subgroup.coe_top]; exact isClosed_univ,
    Measure.dirac ((1 : G) : G ⧸ (⊤ : Subgroup G)), Measure.dirac_ne_zero, inferInstance, ⟨?_⟩⟩
  intro g s _
  have := QuotientGroup.subsingleton_quotient_top (G := G)
  congr 1
  ext q
  rw [mem_preimage, Subsingleton.elim (g • q) q]

/-- In a countable discrete group, finite covolume is finite index. -/
theorem hasFiniteCovolume_iff_finite {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] (Γ : Subgroup G) :
    Γ.HasFiniteCovolume ↔ Finite (G ⧸ Γ) := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have : Countable (G ⧸ Γ) := Quotient.countable
  constructor
  · rintro ⟨-, μ, h0, hfin, hinv⟩
    have := hfin
    have := hinv
    by_contra hn
    rw [not_finite_iff_infinite] at hn
    have hconst : ∀ q : G ⧸ Γ, μ {q} = μ {((1 : G) : G ⧸ Γ)} := fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← SMulInvariantMeasure.measure_preimage_smul (μ := μ) g
        (s := {(g : G ⧸ Γ)}) (measurableSet_singleton _)]
      congr 1
      ext p
      simp only [mem_preimage, mem_singleton_iff]
      rw [show (g : G ⧸ Γ) = g • ((1 : G) : G ⧸ Γ) by
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one], smul_left_cancel_iff]
    have hsum : μ univ = ∑' q : G ⧸ Γ, μ {q} := by
      rw [← measure_iUnion (fun a b hab => disjoint_singleton.2 hab)
        (fun q => measurableSet_singleton q), iUnion_of_singleton]
    simp only [hconst] at hsum
    by_cases hc : μ {((1 : G) : G ⧸ Γ)} = 0
    · rw [hc, tsum_zero] at hsum
      exact h0 (Measure.measure_univ_eq_zero.1 hsum)
    · rw [ENNReal.tsum_const_eq_top_of_ne_zero hc] at hsum
      exact measure_ne_top μ univ hsum
  · intro h
    have := Fintype.ofFinite (G ⧸ Γ)
    refine ⟨isClosed_discrete _, Measure.count, ?_, inferInstance, ⟨fun g s hs => ?_⟩⟩
    · exact Measure.measure_univ_ne_zero.1 (Measure.count_ne_zero univ_nonempty)
    · rw [Measure.count_apply hs, Measure.count_apply (by exact (Set.toFinite _).measurableSet)]
      congr 1
      rw [show (fun q : G ⧸ Γ => g • q) ⁻¹' s = (fun q => g⁻¹ • q) '' s from by
        ext p; simp [inv_smul_eq_iff]]
      rw [(MulAction.injective g⁻¹).encard_image]

/-- The trivial subgroup of the integers does not have finite covolume. -/
theorem not_hasFiniteCovolume_bot_int :
    ¬ (⊥ : Subgroup (Multiplicative ℤ)).HasFiniteCovolume := by
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  rw [hasFiniteCovolume_iff_finite]
  intro h
  have := Finite.of_equiv _ (QuotientGroup.quotientBot (G := Multiplicative ℤ)).toEquiv
  exact not_finite (Multiplicative ℤ)

/-- A cocompact closed subgroup of a commutative group has finite covolume: the quotient is a
compact group and carries a Haar measure. -/
theorem hasFiniteCovolume_of_compactSpace {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Γ : Subgroup G) [CompactSpace (G ⧸ Γ)] [T2Space (G ⧸ Γ)] :
    Γ.HasFiniteCovolume := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have hclosed : IsClosed (Γ : Set G) := by
    rw [show (Γ : Set G) = QuotientGroup.mk ⁻¹' {((1 : G) : G ⧸ Γ)} by ext; simp]
    exact isClosed_singleton.preimage continuous_quotient_mk'
  refine ⟨hclosed, Measure.haarMeasure ⊤, NeZero.ne _, inferInstance, ⟨fun g s _ => ?_⟩⟩
  rw [← measure_preimage_mul (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (G ⧸ Γ)))
    (g : G ⧸ Γ) s]
  rfl

/-- The integers are a lattice in the line. -/
theorem hasFiniteCovolume_int_real :
    (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ))).HasFiniteCovolume := by
  set Γ := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (1 : ℝ))
  have hc : IsClosed (Γ : Set (Multiplicative ℝ)) := by
    show IsClosed (Multiplicative.toAdd ⁻¹' (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ))
    exact (AddSubgroup.isClosed_of_discrete).preimage continuous_toAdd
  have : IsClosed (Γ : Set (Multiplicative ℝ)) := hc
  have : CompactSpace (Multiplicative ℝ ⧸ Γ) := by
    refine ⟨?_⟩
    have hk : IsCompact ((fun t : ℝ => ((Multiplicative.ofAdd t : Multiplicative ℝ) :
        Multiplicative ℝ ⧸ Γ)) '' Icc 0 1) :=
      isCompact_Icc.image (QuotientGroup.continuous_mk.comp continuous_ofAdd)
    convert hk
    refine eq_of_subset_of_subset (fun q _ => ?_) (subset_univ _)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨Int.fract (Multiplicative.toAdd x), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [QuotientGroup.eq]
    show -Int.fract (Multiplicative.toAdd x) + Multiplicative.toAdd x ∈
      AddSubgroup.zmultiples (1 : ℝ)
    exact ⟨⌊Multiplicative.toAdd x⌋, by simp [← Int.self_sub_fract]; ring⟩
  exact hasFiniteCovolume_of_compactSpace Γ

/-- The rationals, a dense subgroup, do not have finite covolume in the line. -/
theorem not_hasFiniteCovolume_rat_real :
    ¬ (AddSubgroup.toSubgroup (Rat.castHom ℝ).toAddMonoidHom.range).HasFiniteCovolume := by
  rintro ⟨hc, -⟩
  have hd : Dense (Set.range (Rat.cast : ℚ → ℝ)) := Rat.denseRange_cast
  have h : Set.range (Rat.cast : ℚ → ℝ) = univ :=
    (IsClosed.closure_eq (hc.preimage continuous_ofAdd)).symm.trans hd.closure_eq
  exact irrational_sqrt_two (h ▸ mem_univ (√2))

section FundamentalDomain

open Topology
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

/-- A neighbourhood of the identity meets each coset at most once. -/
theorem exists_isOpen_injOn :
    ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧ ∀ x : G, InjOn (QuotientGroup.mk : G → G ⧸ Γ) (x • V) := by
  obtain ⟨W, hWo, hW⟩ := isOpen_induced_iff.1 (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1 : (1 : G) ∈ W := (Set.ext_iff.1 hW 1).2 rfl
  have hc : ContinuousAt (fun p : G × G => p.1⁻¹ * p.2) (1, 1) := by fun_prop
  have hn := hc.preimage_mem_nhds (by simpa using hWo.mem_nhds h1)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hn
  obtain ⟨U₁, hU₁, U₂, hU₂, h⟩ := hn
  obtain ⟨V, hVsub, hVo, hV1⟩ := mem_nhds_iff.1 (Filter.inter_mem hU₁ hU₂)
  refine ⟨V, hVo, hV1, ?_⟩
  rintro x _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have hmem : a⁻¹ * b ∈ Γ := by simpa [smul_eq_mul, mul_assoc] using QuotientGroup.eq.1 hab
  have hp : (⟨a⁻¹ * b, hmem⟩ : Γ) ∈ Subtype.val ⁻¹' W := h (mk_mem_prod (hVsub ha).1 (hVsub hb).2)
  rw [hW, mem_singleton_iff] at hp
  show x • a = x • b
  rw [inv_mul_eq_one.1 (congrArg Subtype.val hp)]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- There is a Borel set with exactly one point in each coset. -/
theorem exists_measurableSet_representatives :
    ∃ F : Set G, MeasurableSet F ∧ ∀ x : G, ∃! γ : Γ.op, γ • x ∈ F := by
  obtain ⟨V, hVo, hV1, hV⟩ := exists_isOpen_injOn Γ
  let u : ℕ → Set G := fun k => TopologicalSpace.denseSeq G k • V
  let π : G → G ⧸ Γ := QuotientGroup.mk
  let U : ℕ → Set G := fun k => π ⁻¹' (π '' u k)
  have hUo : ∀ k, IsOpen (U k) := fun k =>
    (QuotientGroup.isOpenMap_coe _ (hVo.smul _)).preimage continuous_quotient_mk'
  let F : Set G := ⋃ k, u k ∩ ⋂ j < k, (U j)ᶜ
  have hcover : ∀ x : G, ∃ k, x ∈ U k := fun x => by
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq G).exists_mem_open
      ((hVo.inv).smul x) ⟨x, by simpa [mem_smul_set_iff_inv_smul_mem] using hV1⟩
    refine ⟨k, mem_image_of_mem π ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hk ⊢
    simpa using hk
  have hinv : ∀ (k : ℕ) (y z : G), π y = π z → y ∈ U k → z ∈ U k := fun k y z h hy => by
    simpa [U, mem_preimage, h] using hy
  refine ⟨F, MeasurableSet.iUnion fun k => (hVo.smul _).measurableSet.inter
    (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hUo j).measurableSet.compl),
    fun x => ?_⟩
  classical
  obtain ⟨y, hy, hyx⟩ := Nat.find_spec (hcover x)
  have hmem : x⁻¹ * y ∈ Γ := QuotientGroup.eq.1 hyx.symm
  refine ⟨⟨MulOpposite.op (x⁻¹ * y), hmem⟩, ?_, fun γ hγ => ?_⟩
  · show x * (x⁻¹ * y) ∈ F
    rw [mul_inv_cancel_left]
    exact mem_iUnion.2 ⟨_, hy, mem_iInter₂.2 fun j hj hyj =>
      Nat.find_min (hcover x) hj (hinv j y x hyx hyj)⟩
  · obtain ⟨⟨g⟩, hg⟩ := γ
    obtain ⟨k, hzk, hmin⟩ := mem_iUnion.1 hγ
    change x * g ∈ u k at hzk
    have hzx : π (x * g) = π x := QuotientGroup.mk_mul_of_mem x hg
    have hk : k = Nat.find (hcover x) := by
      refine le_antisymm (not_lt.1 fun hlt => mem_iInter₂.1 hmin _ hlt ?_) (Nat.find_min' _ ?_)
      · exact hinv _ x (x * g) hzx.symm (Nat.find_spec (hcover x))
      · exact hinv k (x * g) x hzx (mem_image_of_mem π hzk)
    have hxy : x * g = y := hV _ (hk ▸ hzk) hy (hzx.trans hyx.symm)
    exact Subtype.ext (congrArg MulOpposite.op (eq_inv_mul_of_mul_eq hxy))

/-- A fundamental domain of finite measure, for a non-zero measure invariant on both sides, gives
finite covolume. -/
theorem hasFiniteCovolume_of_isFundamentalDomain [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] (hμ : μ ≠ 0) {F : Set G} (hF : IsFundamentalDomain Γ.op F μ)
    (hfin : μ F < ∞) : Γ.HasFiniteCovolume := by
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  let π : G → G ⧸ Γ := QuotientGroup.mk
  have hπ : Measurable π := continuous_quotient_mk'.measurable
  have happ : ∀ A : Set (G ⧸ Γ), MeasurableSet A →
      (μ.restrict F).map π A = μ (π ⁻¹' A ∩ F) := fun A hA => by
    rw [Measure.map_apply hπ hA, Measure.restrict_apply (hπ hA)]
  have hsat : ∀ (A : Set (G ⧸ Γ)) (γ : Γ.op), (fun x : G => γ • x) ⁻¹' (π ⁻¹' A) = π ⁻¹' A := by
    rintro A ⟨⟨g⟩, hg⟩
    ext x
    show π (x * g) ∈ A ↔ _
    rw [show π (x * g) = π x from QuotientGroup.mk_mul_of_mem x hg]
    rfl
  refine ⟨Subgroup.isClosed_of_discrete, (μ.restrict F).map π, fun h => hμ ?_, ⟨?_⟩, ⟨fun g A hA => ?_⟩⟩
  · have h0 := happ univ MeasurableSet.univ
    rw [h, Measure.coe_zero, Pi.zero_apply, preimage_univ] at h0
    exact Measure.measure_univ_eq_zero.1
      (hF.measure_zero_of_invariant univ (fun γ => smul_set_univ) h0.symm)
  · rw [happ univ MeasurableSet.univ]
    simpa using hfin
  · have hgA : MeasurableSet ((fun q : G ⧸ Γ => g • q) ⁻¹' A) :=
      (continuous_const_smul g).measurable hA
    rw [happ _ hgA, happ A hA,
      hF.measure_set_eq (hF.smul_of_comm g) (hπ hA) (hsat A)]
    rw [show π ⁻¹' ((fun q : G ⧸ Γ => g • q) ⁻¹' A) ∩ F = (g * ·) ⁻¹' (π ⁻¹' A ∩ g • F) by
      ext x; simp [π, mem_smul_set_iff_inv_smul_mem], measure_preimage_mul]

variable [T2Space G] [LocallyCompactSpace G]

/-- For a discrete subgroup of a unimodular locally compact second countable group, finite
covolume is the finiteness of the Haar measure of a fundamental domain. -/
theorem hasFiniteCovolume_iff_exists_isFundamentalDomain (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] :
    Γ.HasFiniteCovolume ↔ ∃ F : Set G, IsFundamentalDomain Γ.op F μ ∧ μ F < ∞ := by
  refine ⟨?_, fun ⟨F, hF, hfin⟩ => hasFiniteCovolume_of_isFundamentalDomain Γ μ (NeZero.ne μ) hF hfin⟩
  let : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  have : BorelSpace (G ⧸ Γ) := ⟨rfl⟩
  rintro ⟨hclosed, ν, hν0, hνfin, hνinv⟩
  have := hνfin
  have := hνinv
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have : Countable Γ.op := Function.Injective.countable Γ.equivOp.symm.injective
  obtain ⟨F, hFm, hFex⟩ := exists_measurableSet_representatives Γ
  refine ⟨F, .mk' hFm.nullMeasurableSet hFex, ?_⟩
  let π : G → G ⧸ Γ := QuotientGroup.mk
  have hπ : Measurable π := continuous_quotient_mk'.measurable
  obtain ⟨V, hVo, hV1, hV⟩ := exists_isOpen_injOn Γ
  have himage : ∀ {B : Set G}, MeasurableSet B → MeasurableSet (π '' B) := fun {B} hB => by
    let u : ℕ → Set G := fun k => TopologicalSpace.denseSeq G k • V
    have hu : B = ⋃ k, B ∩ u k := by
      rw [← inter_iUnion, inter_eq_left.2]
      intro x _
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq G).exists_mem_open
        ((hVo.inv).smul x) ⟨x, by simpa [mem_smul_set_iff_inv_smul_mem] using hV1⟩
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hk ⊢
      simpa using hk
    rw [hu, image_iUnion]
    refine MeasurableSet.iUnion fun k => ?_
    have he : IsOpenEmbedding (fun x : u k => π x) := .of_continuous_injective_isOpenMap
      (continuous_quotient_mk'.comp continuous_subtype_val)
      (fun a b hab => Subtype.ext (hV _ a.2 b.2 hab))
      (QuotientGroup.isOpenMap_coe.comp (hVo.smul _).isOpenEmbedding_subtypeVal.isOpenMap)
    have h := he.measurableEmbedding.measurableSet_image.2 (measurable_subtype_coe hB)
    rwa [show (fun x : u k => π x) = π ∘ Subtype.val from rfl, image_comp,
      Subtype.image_preimage_coe, inter_comm] at h
  have hFinj : ∀ γ : Γ.op, InjOn π (γ • F) := by
    rintro γ _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have hmem : a⁻¹ * b ∈ Γ := by
      obtain ⟨⟨g⟩, hg⟩ := γ
      have h : (a * g)⁻¹ * (b * g) ∈ Γ := QuotientGroup.eq.1 hab
      have hg' : g ∈ Γ := hg
      simpa [mul_assoc] using mul_mem (mul_mem hg' h) (inv_mem hg')
    have h1 := (hFex a).unique (y₁ := 1) (y₂ := ⟨MulOpposite.op (a⁻¹ * b), hmem⟩)
      (by simpa using ha) (by show a * (a⁻¹ * b) ∈ F; rwa [mul_inv_cancel_left])
    have h2 : (1 : G) = a⁻¹ * b := congrArg (fun γ : Γ.op => MulOpposite.unop γ.1) h1
    show γ • a = γ • b
    rw [inv_mul_eq_one.1 h2.symm]
  have hFdisj : Pairwise (Function.onFun Disjoint fun γ : Γ.op => γ • F) := fun γ γ' hne =>
    disjoint_left.2 fun x hx hx' => by
      rw [mem_smul_set_iff_inv_smul_mem] at hx hx'
      exact hne (inv_injective ((hFex x).unique hx hx'))
  have hFcover : (⋃ γ : Γ.op, γ • F) = univ := eq_univ_of_forall fun x => by
    obtain ⟨γ, hγ, -⟩ := hFex x
    exact mem_iUnion.2 ⟨γ⁻¹, by rwa [mem_smul_set_iff_inv_smul_mem, inv_inv]⟩
  have hγF : ∀ γ : Γ.op, MeasurableSet (γ • F) := fun γ => hFm.const_smul γ
  -- the lift of `ν` to `G`, counting the points of each coset
  let m : Measure G := Measure.sum fun γ : Γ.op =>
    (Measure.comap (fun x : (γ • F : Set G) => π x) ν).map Subtype.val
  have hm : ∀ A : Set G, MeasurableSet A → m A = ∑' γ : Γ.op, ν (π '' (A ∩ γ • F)) := fun A hA => by
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun γ => ?_
    rw [Measure.map_apply measurable_subtype_coe hA, Measure.comap_apply _
      (fun a b hab => Subtype.ext (hFinj γ a.2 b.2 hab)) (fun B hB => ?_) _
      (measurable_subtype_coe hA)]
    · congr 1
      rw [show (fun x : (γ • F : Set G) => π x) = π ∘ Subtype.val from rfl, image_comp,
        Subtype.image_preimage_coe, inter_comm]
    · rw [show (fun x : (γ • F : Set G) => π x) = π ∘ Subtype.val from rfl, image_comp]
      exact himage ((MeasurableEmbedding.subtype_coe (hγF γ)).measurableSet_image.2 hB)
  have hminj : ∀ B : Set G, MeasurableSet B → InjOn π B → m B = ν (π '' B) := fun B hB hi => by
    rw [hm B hB, ← measure_iUnion (fun γ γ' hne => ?_)
      (fun γ => himage (hB.inter (hγF γ))), ← image_iUnion,
      ← inter_iUnion, hFcover, inter_univ]
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ⟨haB, ha⟩, rfl⟩ ⟨b, ⟨hbB, hb⟩, hba⟩
    exact disjoint_left.1 (hFdisj hne) ha (hi hbB haB hba ▸ hb)
  have : m.IsMulLeftInvariant := forall_measure_preimage_mul_iff m |>.1 fun g A hA => by
    have hsplit : (g * ·) ⁻¹' A = ⋃ γ : Γ.op, (g * ·) ⁻¹' (A ∩ γ • F) := by
      rw [← preimage_iUnion, ← inter_iUnion, hFcover, inter_univ]
    rw [hsplit, measure_iUnion (fun γ γ' hne => ((hFdisj hne).inter_left' A).inter_right' A |>.preimage _)
      (fun γ => measurable_const_mul g (hA.inter (hγF γ))), hm A hA]
    refine tsum_congr fun γ => ?_
    have hi : InjOn π (A ∩ γ • F) := (hFinj γ).mono inter_subset_right
    have himg : π '' ((g * ·) ⁻¹' (A ∩ γ • F)) =
        (fun q : G ⧸ Γ => g • q) ⁻¹' (π '' (A ∩ γ • F)) := by
      ext q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨g * y, hy, by rw [show (x : G ⧸ Γ) = π y from hyx.symm]; rfl⟩
      · rintro ⟨z, hz, hzx⟩
        refine ⟨g⁻¹ * z, by simpa using hz, ?_⟩
        show g⁻¹ • π z = _
        rw [hzx, inv_smul_smul]
    rw [hminj _ (measurable_const_mul g (hA.inter (hγF γ))) ?_, himg,
      SMulInvariantMeasure.measure_preimage_smul g (himage (hA.inter (hγF γ)))]
    intro a ha b hb hab
    exact mul_left_cancel (hi ha hb (congrArg (g • ·) hab))
  have : IsLocallyFiniteMeasure m := ⟨fun x => ⟨x • V, (hVo.smul x).mem_nhds
    (by simpa [mem_smul_set_iff_inv_smul_mem] using hV1),
    (hminj _ (hVo.smul x).measurableSet (hV x)).trans_lt (measure_lt_top ν _)⟩⟩
  have hmF : m F = ν univ := by
    have hi : InjOn π F := by simpa using hFinj 1
    rw [hminj F hFm hi]
    congr 1
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨⟨⟨g⟩, hg⟩, hγ, -⟩ := hFex x
    exact ⟨x * g, hγ, QuotientGroup.mk_mul_of_mem x hg⟩
  refine lt_top_iff_ne_top.2 fun htop => ?_
  have heq := congrArg (fun η : Measure G => η F) (Measure.isMulLeftInvariant_eq_smul m μ)
  simp only [Measure.smul_apply, hmF, htop] at heq
  rcases eq_or_ne (Measure.haarScalarFactor m μ) 0 with hc | hc
  · rw [hc, zero_smul] at heq
    exact hν0 (Measure.measure_univ_eq_zero.1 heq)
  · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.mul_top (by simpa using hc)] at heq
    exact measure_ne_top ν univ heq

end FundamentalDomain

section ModularGroup

open Topology
open scoped Pointwise ENNReal MatrixGroups Modular

/-- The two by two arrays of real numbers. -/
abbrev M₂ : Type := Fin 2 → Fin 2 → ℝ

/-- The group `SL(2, ℝ)`. -/
abbrev SL₂ : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- The image of `SL(2, ℤ)` in `SL(2, ℝ)`. -/
abbrev modularSubgroup : Subgroup SL₂ :=
  (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)).range

noncomputable local instance : MeasurableSpace SL₂ := borel _
local instance : BorelSpace SL₂ := ⟨rfl⟩

/-- The determinant of a two by two array. -/
def det₂ (M : M₂) : ℝ := M 0 0 * M 1 1 - M 0 1 * M 1 0

theorem det₂_eq (M : M₂) : det₂ M = (Matrix.of M).det := by
  rw [Matrix.det_fin_two]; rfl

theorem continuous_det₂ : Continuous det₂ := by unfold det₂; fun_prop

/-- The matrices of determinant in `(0, 1]`. -/
def cone : Set M₂ := {M | 0 < det₂ M ∧ det₂ M ≤ 1}

open Classical in
/-- The multiple of determinant one, for a matrix of positive determinant. -/
noncomputable def normalise (M : M₂) : SL₂ :=
  if h : 0 < det₂ M then
    ⟨Matrix.of ((√(det₂ M))⁻¹ • M), by
      rw [show Matrix.of ((√(det₂ M))⁻¹ • M) = (√(det₂ M))⁻¹ • Matrix.of M from rfl,
        Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt h.le, ← det₂_eq,
        inv_mul_cancel₀ h.ne']⟩
  else 1

theorem coe_normalise {M : M₂} (hM : 0 < det₂ M) :
    (normalise M).1 = (√(det₂ M))⁻¹ • Matrix.of M := by
  rw [show normalise M = _ from dif_pos hM]
  rfl

theorem continuousOn_normalise : ContinuousOn normalise {M | 0 < det₂ M} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (R := ℝ) (n := Fin 2)).isInducing.continuous_iff.2 ?_
  have h : Continuous fun M : {M : M₂ | 0 < det₂ M} => (√(det₂ M.1))⁻¹ • M.1 :=
    (((continuous_det₂.comp continuous_subtype_val).sqrt).inv₀
      fun M => (Real.sqrt_pos.2 M.2).ne').smul continuous_subtype_val
  refine h.congr fun M => ?_
  exact (coe_normalise M.2).symm

theorem measurable_normalise : Measurable normalise :=
  measurable_of_restrict_of_restrict_compl (isOpen_lt continuous_const continuous_det₂).measurableSet
    (continuousOn_iff_continuous_domRestrict.1 continuousOn_normalise).measurable (by
      rw [show ({M : M₂ | 0 < det₂ M}ᶜ).domRestrict normalise = fun _ => 1 from
        funext fun M => dif_neg M.2]
      exact measurable_const)

theorem measurableSet_cone : MeasurableSet cone :=
  ((isOpen_lt continuous_const continuous_det₂).measurableSet).inter
    (isClosed_le continuous_det₂ continuous_const).measurableSet

/-- The volume of the cone over a set: a Haar measure of `SL(2, ℝ)`. -/
noncomputable def coneMeasure : Measure SL₂ := (volume.restrict cone).map normalise

theorem coneMeasure_apply {A : Set SL₂} (hA : MeasurableSet A) :
    coneMeasure A = volume (normalise ⁻¹' A ∩ cone) := by
  rw [coneMeasure, Measure.map_apply measurable_normalise hA,
    Measure.restrict_apply (measurable_normalise hA)]

/-- Multiplication on the right of an array by a matrix. -/
def mulRight (h : SL₂) (M : M₂) : M₂ := fun i => Matrix.vecMul (M i) h.1

theorem measurePreserving_mulRight (h : SL₂) :
    MeasurePreserving (mulRight h) (volume : Measure M₂) volume := by
  refine volume_preserving_pi (f := fun _ v => Matrix.vecMul v h.1) fun _ => ?_
  have hdet : LinearMap.det (Matrix.toLin' h.1.transpose) = 1 := by
    rw [LinearMap.det_toLin', Matrix.det_transpose, h.2]
  have heq : (fun v : Fin 2 → ℝ => Matrix.vecMul v h.1) = Matrix.toLin' h.1.transpose := by
    funext v; simp [Matrix.mulVec_transpose]
  rw [heq]
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero), hdet]
  simp

/-- Transposition of an array, as a linear map. -/
def transposeLin : M₂ →ₗ[ℝ] M₂ where
  toFun M i j := M j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem measurePreserving_transposeLin :
    MeasurePreserving transposeLin (volume : Measure M₂) volume := by
  have h2 : transposeLin ∘ₗ transposeLin = LinearMap.id := rfl
  have hsq : LinearMap.det transposeLin * LinearMap.det transposeLin = 1 := by
    rw [← LinearMap.det_comp, h2, LinearMap.det_id]
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, Measure.ext fun s hs => ?_⟩
  have h0 : LinearMap.det transposeLin ≠ 0 := left_ne_zero_of_mul_eq_one hsq
  rw [Measure.map_apply (LinearMap.continuous_of_finiteDimensional _).measurable hs,
    Measure.addHaar_preimage_linearMap _ h0]
  rcases mul_self_eq_one_iff.1 hsq with h | h <;> simp [h]

/-- Multiplication on the left of an array by a matrix. -/
def mulLeft (g : SL₂) : M₂ → M₂ :=
  transposeLin ∘ mulRight g.transpose ∘ transposeLin

theorem measurePreserving_mulLeft (g : SL₂) :
    MeasurePreserving (mulLeft g) (volume : Measure M₂) volume :=
  measurePreserving_transposeLin.comp
    ((measurePreserving_mulRight _).comp measurePreserving_transposeLin)

theorem mulRight_eq (h : SL₂) (M : M₂) : mulRight h M = Matrix.of M * h.1 := rfl

theorem mulLeft_eq (g : SL₂) (M : M₂) : mulLeft g M = g.1 * Matrix.of M := by
  ext i j
  simp [mulLeft, mulRight, transposeLin, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Matrix.SpecialLinearGroup.transpose, mul_comm]

theorem det₂_mulRight (h : SL₂) (M : M₂) : det₂ (mulRight h M) = det₂ M := by
  rw [det₂_eq, det₂_eq, mulRight_eq]
  show ((Matrix.of M) * h.1).det = _
  rw [Matrix.det_mul, h.2, mul_one]

theorem det₂_mulLeft (g : SL₂) (M : M₂) : det₂ (mulLeft g M) = det₂ M := by
  rw [det₂_eq, det₂_eq, mulLeft_eq]
  show (g.1 * (Matrix.of M)).det = _
  rw [Matrix.det_mul, g.2, one_mul]

theorem normalise_mulRight (h : SL₂) {M : M₂} (hM : 0 < det₂ M) :
    normalise (mulRight h M) = normalise M * h := by
  have hM' : 0 < det₂ (mulRight h M) := by rwa [det₂_mulRight]
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_normalise hM, coe_normalise hM', det₂_mulRight,
    mulRight_eq]
  exact (smul_mul_assoc (√(det₂ M))⁻¹ (Matrix.of M) h.1).symm

theorem normalise_mulLeft (g : SL₂) {M : M₂} (hM : 0 < det₂ M) :
    normalise (mulLeft g M) = g * normalise M := by
  have hM' : 0 < det₂ (mulLeft g M) := by rwa [det₂_mulLeft]
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_normalise hM, coe_normalise hM', det₂_mulLeft,
    mulLeft_eq]
  exact (mul_smul_comm (√(det₂ M))⁻¹ g.1 (Matrix.of M)).symm

instance : coneMeasure.IsMulRightInvariant := forall_measure_preimage_mul_right_iff coneMeasure |>.1
  fun h A hA => by
    rw [coneMeasure_apply (measurable_mul_const h hA), coneMeasure_apply hA,
      ← (measurePreserving_mulRight h).measure_preimage
        ((measurable_normalise hA).inter measurableSet_cone).nullMeasurableSet]
    congr 1
    ext M
    simp only [mem_preimage, mem_inter_iff, cone, mem_ofPred_eq, det₂_mulRight]
    exact and_congr_left fun hM => by rw [normalise_mulRight h hM.1]

instance : coneMeasure.IsMulLeftInvariant := forall_measure_preimage_mul_iff coneMeasure |>.1
  fun g A hA => by
    rw [coneMeasure_apply (measurable_const_mul g hA), coneMeasure_apply hA,
      ← (measurePreserving_mulLeft g).measure_preimage
        ((measurable_normalise hA).inter measurableSet_cone).nullMeasurableSet]
    congr 1
    ext M
    simp only [mem_preimage, mem_inter_iff, cone, mem_ofPred_eq, det₂_mulLeft]
    exact and_congr_left fun hM => by rw [normalise_mulLeft g hM.1]

theorem coneMeasure_ne_zero : coneMeasure ≠ 0 := by
  intro h
  have h0 := coneMeasure_apply MeasurableSet.univ
  rw [h, Measure.coe_zero, Pi.zero_apply, preimage_univ, univ_inter] at h0
  have hopen : IsOpen {M : M₂ | 0 < det₂ M ∧ det₂ M < 1} :=
    (isOpen_lt continuous_const continuous_det₂).inter (isOpen_lt continuous_det₂ continuous_const)
  refine hopen.measure_ne_zero volume ⟨(![![1, 0], ![0, 1 / 2]] : M₂), ?_, ?_⟩
    (measure_mono_null (fun M hM => show M ∈ cone from ⟨hM.1, hM.2.le⟩) h0.symm) <;>
    norm_num [det₂]

/-- Over the standard fundamental domain of the upper half plane: with rows `(a, b)` and `(c, d)`,
`a² + c² ≤ 2` and `|ab + cd| ≤ (a² + c²) / 2`. -/
def siegelSet : Set SL₂ :=
  {g | g.1 0 0 ^ 2 + g.1 1 0 ^ 2 ≤ 2 ∧
    |g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1| ≤ (g.1 0 0 ^ 2 + g.1 1 0 ^ 2) / 2}

theorem continuous_entry (i j : Fin 2) : Continuous fun g : SL₂ => g.1 i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem measurableSet_siegelSet : MeasurableSet siegelSet := by
  have h := continuous_entry
  have hf : Continuous fun g : SL₂ => g.1 0 0 ^ 2 + g.1 1 0 ^ 2 :=
    ((h 0 0).pow 2).add ((h 1 0).pow 2)
  exact ((isClosed_le hf continuous_const).inter (isClosed_le
    (((h 0 0).mul (h 0 1)).add ((h 1 0).mul (h 1 1))).abs (hf.div_const 2))).measurableSet

theorem exists_smul_mem_siegelSet (g : SL₂) :
    ∃ γ : modularSubgroup.op, γ • g ∈ siegelSet := by
  obtain ⟨a, ha⟩ := ModularGroup.exists_smul_mem_fd ((g⁻¹) • UpperHalfPlane.I)
  set A : SL₂ := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a with hA
  refine ⟨⟨MulOpposite.op A⁻¹, inv_mem ⟨a, rfl⟩⟩, ?_⟩
  show g * A⁻¹ ∈ siegelSet
  set k : SL₂ := g * A⁻¹ with hk
  have haz : a • ((g⁻¹) • UpperHalfPlane.I) = k⁻¹ • UpperHalfPlane.I := by
    rw [hk, mul_inv_rev, inv_inv, mul_smul]
    generalize g⁻¹ • UpperHalfPlane.I = w
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    rfl
  rw [haz] at ha
  obtain ⟨hn, hre⟩ := ha
  set z := k⁻¹ • UpperHalfPlane.I with hz
  set p : ℝ := k.1 0 0
  set q : ℝ := k.1 0 1
  set r : ℝ := k.1 1 0
  set s : ℝ := k.1 1 1
  have hdet : p * s - q * r = 1 := by rw [← Matrix.det_fin_two]; exact k.2
  have hpr : 0 < p ^ 2 + r ^ 2 := by
    rcases eq_or_ne p 0 with h | h
    · have h1 : r ≠ 0 := fun h1 => by rw [h, h1] at hdet; simp at hdet
      positivity
    · positivity
  have e1 : -(p * q + r * s) / (p ^ 2 + r ^ 2) * p + 1 / (p ^ 2 + r ^ 2) * r = -q := by
    field_simp
    linear_combination -r * hdet
  have e2 : 1 / (p ^ 2 + r ^ 2) * p - -(p * q + r * s) / (p ^ 2 + r ^ 2) * r = s := by
    field_simp
    linear_combination -p * hdet
  have hzc : (z : ℂ) = ⟨-(p * q + r * s) / (p ^ 2 + r ^ 2), 1 / (p ^ 2 + r ^ 2)⟩ := by
    rw [hz, UpperHalfPlane.coe_specialLinearGroup_apply, div_eq_iff]
    · apply Complex.ext
      · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, p, q, r, s] using e1.symm
      · simpa [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, p, q, r, s, sub_eq_add_neg,
          add_comm] using e2.symm
    · intro h0
      simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Complex.ext_iff] at h0
      rw [show p = 0 from h0.1, show r = 0 from h0.2] at hdet
      simp at hdet
  have hre' : |p * q + r * s| ≤ (p ^ 2 + r ^ 2) / 2 := by
    have h := hre
    rw [show z.re = -(p * q + r * s) / (p ^ 2 + r ^ 2) from congrArg Complex.re hzc, abs_div,
      abs_neg, abs_of_pos hpr, div_le_iff₀ hpr] at h
    linarith
  refine ⟨?_, hre'⟩
  have him : 1 / 2 ≤ 1 / (p ^ 2 + r ^ 2) := by
    rw [← show z.im = 1 / (p ^ 2 + r ^ 2) from congrArg Complex.im hzc]
    have h1 : 1 ≤ z.re * z.re + z.im * z.im := hn
    nlinarith [abs_le.1 hre, z.im_pos]
  exact (one_div_le_one_div (by norm_num) hpr).1 him

/-- The second rows that complete a given first row to a transposed element of the cone over the
Siegel set. -/
def slice (v : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {u | (0 ≤ v 0 * u 1 - v 1 * u 0 ∧ v 0 * u 1 - v 1 * u 0 ≤ 1) ∧
    |v 0 * u 0 + v 1 * u 1| ≤ (v 0 ^ 2 + v 1 ^ 2) / 2}

theorem volume_slice_le {v : Fin 2 → ℝ} (hv : v ≠ 0) : volume (slice v) ≤ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![-v 1, v 0; v 0, v 1]
  have hs : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    rcases eq_or_ne (v 0) 0 with h | h
    · have h1 : v 1 ≠ 0 := fun h1 => hv (funext fun i => by fin_cases i <;> assumption)
      positivity
    · positivity
  have hdet : LinearMap.det (Matrix.toLin' A) = -(v 0 ^ 2 + v 1 ^ 2) := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]; simp [A]; ring
  have hsub : slice v ⊆ Matrix.toLin' A ⁻¹'
      Icc ![0, -((v 0 ^ 2 + v 1 ^ 2) / 2)] ![1, (v 0 ^ 2 + v 1 ^ 2) / 2] := by
    rintro u ⟨⟨h1, h2⟩, h3⟩
    rw [abs_le] at h3
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;>
      simp [A, Matrix.mulVec, dotProduct] <;> linarith
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_preimage_linearMap _ (by rw [hdet]; linarith), hdet, Real.volume_Icc_pi,
    Fin.prod_univ_two, abs_inv, abs_neg, abs_of_pos hs, ← ENNReal.ofReal_mul (by simp),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  simp
  field_simp

theorem coneMeasure_siegelSet_lt_top : coneMeasure siegelSet < ∞ := by
  have h0 : coneMeasure siegelSet = volume (normalise ⁻¹' siegelSet ∩ cone) :=
    coneMeasure_apply measurableSet_siegelSet
  let T : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 2 ∧ x.2 ∈ slice x.1}
  have c1 : ∀ i, Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) => x.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have c2 : ∀ i, Continuous fun x : (Fin 2 → ℝ) × (Fin 2 → ℝ) => x.2 i :=
    fun i => (continuous_apply i).comp continuous_snd
  have hd := ((c1 0).mul (c2 1)).sub ((c1 1).mul (c2 0))
  have hq := ((c1 0).pow 2).add ((c1 1).pow 2)
  have hT : MeasurableSet T := ((isClosed_le hq continuous_const).inter
    (((isClosed_le continuous_const hd).inter (isClosed_le hd continuous_const)).inter
      (isClosed_le (((c1 0).mul (c2 0)).add ((c1 1).mul (c2 1))).abs (hq.div_const 2)))).measurableSet
  have hmp := (volume_preserving_piFinTwo fun _ : Fin 2 => Fin 2 → ℝ).comp
    measurePreserving_transposeLin
  have hsub : normalise ⁻¹' siegelSet ∩ cone ⊆
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Fin 2 → ℝ) ∘ transposeLin) ⁻¹' T := by
    rintro M ⟨hS, hpos, hle⟩
    rw [mem_preimage, siegelSet, mem_ofPred_eq, coe_normalise hpos] at hS
    have hsq := Real.sq_sqrt hpos.le
    have hw : 0 < √(det₂ M) := Real.sqrt_pos.2 hpos
    set w := √(det₂ M)
    obtain ⟨h1, h2⟩ := hS
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_pow] at h1 h2
    have h1' : M 0 0 ^ 2 + M 1 0 ^ 2 ≤ 2 := by
      have h : w⁻¹ ^ 2 * (M 0 0 ^ 2 + M 1 0 ^ 2) ≤ 2 := by linarith
      rw [inv_pow, hsq, inv_mul_le_iff₀ hpos] at h
      linarith
    have h2' : |M 0 0 * M 0 1 + M 1 0 * M 1 1| ≤ (M 0 0 ^ 2 + M 1 0 ^ 2) / 2 := by
      rw [show w⁻¹ * M 0 0 * (w⁻¹ * M 0 1) + w⁻¹ * M 1 0 * (w⁻¹ * M 1 1) =
          w⁻¹ ^ 2 * (M 0 0 * M 0 1 + M 1 0 * M 1 1) by ring, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < w⁻¹ ^ 2)] at h2
      exact le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < w⁻¹ ^ 2)
    simp only [det₂] at hpos hle
    exact ⟨h1', ⟨show 0 ≤ M 0 0 * M 1 1 - M 1 0 * M 0 1 by linarith,
      show M 0 0 * M 1 1 - M 1 0 * M 0 1 ≤ 1 by linarith⟩, h2'⟩
  refine h0 ▸ (measure_mono hsub).trans_lt ?_
  rw [hmp.measure_preimage hT.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply hT]
  refine lt_of_le_of_lt (lintegral_mono_ae (g := (Metric.closedBall (0 : Fin 2 → ℝ) 2).indicator 1) ?_) ?_
  · filter_upwards [Measure.ae_ne (volume : Measure (Fin 2 → ℝ)) 0] with v hv
    by_cases h : v 0 ^ 2 + v 1 ^ 2 ≤ 2
    · have hb : v ∈ Metric.closedBall (0 : Fin 2 → ℝ) 2 := by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i
        rw [Real.norm_eq_abs, abs_le]
        have hi : v i ^ 2 ≤ 2 := by
          fin_cases i
          · exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h
          · exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) h
        constructor <;> nlinarith
      rw [indicator_of_mem hb]
      exact (measure_mono fun u hu => hu.2).trans (volume_slice_le hv)
    · rw [show Prod.mk v ⁻¹' T = ∅ from eq_empty_of_forall_notMem fun u hu => h hu.1]
      simp
  · rw [lintegral_indicator_one Metric.isClosed_closedBall.measurableSet]
    exact measure_closedBall_lt_top

/-- The image of `SL(2, ℤ)` is a lattice in `SL(2, ℝ)`. -/
theorem hasFiniteCovolume_modularSubgroup : modularSubgroup.HasFiniteCovolume := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology M₂)
  have : SecondCountableTopology SL₂ :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (R := ℝ) (n := Fin 2)).isEmbedding.isInducing.secondCountableTopology
  have : Countable modularSubgroup := countable_of_Lindelof_of_discrete
  have : Countable modularSubgroup.op :=
    Function.Injective.countable modularSubgroup.equivOp.symm.injective
  obtain ⟨F, hFm, hFex⟩ := exists_measurableSet_representatives modularSubgroup
  have hF : IsFundamentalDomain modularSubgroup.op F coneMeasure :=
    .mk' hFm.nullMeasurableSet hFex
  refine hasFiniteCovolume_of_isFundamentalDomain _ coneMeasure coneMeasure_ne_zero hF
    (lt_of_le_of_lt ?_ coneMeasure_siegelSet_lt_top)
  rw [hF.measure_eq_tsum siegelSet]
  refine le_trans (measure_mono fun y hy => ?_) (measure_iUnion_le _)
  obtain ⟨γ, hγ⟩ := exists_smul_mem_siegelSet y
  exact mem_iUnion.2 ⟨γ⁻¹, ⟨γ • y, hγ, inv_smul_smul γ y⟩, hy⟩

/-- The space of cosets of `SL(2, ℤ)` in `SL(2, ℝ)` is not compact. -/
theorem not_compactSpace_modularSubgroup : ¬ CompactSpace (SL₂ ⧸ modularSubgroup) := by
  intro hcpt
  let π : SL₂ → SL₂ ⧸ modularSubgroup := QuotientGroup.mk
  let W : ℕ → Set SL₂ := fun n => {g | ∀ i j, |(g⁻¹).1 i j| < n}
  have hW : ∀ n, IsOpen (W n) := fun n => by
    rw [show W n = ⋂ i, ⋂ j, {g : SL₂ | |(g⁻¹).1 i j| < n} by ext; simp [W]]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨n, hn⟩ := isCompact_univ.elim_directed_cover (fun n => π '' W n)
    (fun n => QuotientGroup.isOpenMap_coe _ (hW n))
    (fun q _ => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ i, ∑ j, |(g⁻¹).1 i j|)
      exact mem_iUnion.2 ⟨n, g, fun i j =>
        lt_of_le_of_lt ((Finset.single_le_sum (f := fun j => |(g⁻¹).1 i j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |(g⁻¹).1 i j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))) hn, rfl⟩)
    (Monotone.directed_le fun m n hmn => image_mono fun g hg i j =>
      lt_of_lt_of_le (hg i j) (by exact_mod_cast hmn))
  have hN : (0 : ℝ) < n + 1 := by positivity
  let D : SL₂ := ⟨!![(n : ℝ) + 1, 0; 0, ((n : ℝ) + 1)⁻¹], by simp [Matrix.det_fin_two, hN.ne']⟩
  obtain ⟨g, hg, hgD⟩ := hn (mem_univ (π D⁻¹))
  obtain ⟨a, ha⟩ : g⁻¹ * D⁻¹ ∈ modularSubgroup := QuotientGroup.eq.1 hgD
  have hginv : g⁻¹ = Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a * D := by
    rw [ha, mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨i, hi⟩ : ∃ i, a.1 i 0 ≠ 0 := by
    by_contra! h
    have hdet := a.2
    rw [Matrix.det_fin_two, h 0, h 1] at hdet
    simp at hdet
  have h := hg i 0
  rw [hginv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h
  simp [D, abs_mul, abs_of_pos hN] at h
  have h1 : (1 : ℝ) ≤ |(a.1 i 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  nlinarith

/-- Finite covolume does not force the space of cosets to be compact. -/
theorem exists_hasFiniteCovolume_not_compactSpace :
    ∃ Γ : Subgroup SL₂, DiscreteTopology Γ ∧ Γ.HasFiniteCovolume ∧ ¬ CompactSpace (SL₂ ⧸ Γ) :=
  ⟨modularSubgroup, inferInstance, hasFiniteCovolume_modularSubgroup,
    not_compactSpace_modularSubgroup⟩

end ModularGroup

end Subgroup.FiniteCovolumeSanity
