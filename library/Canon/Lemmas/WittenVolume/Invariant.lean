/-
Invariant weights, central approximate units and orbit spaces of simultaneous conjugation.
-/
import Canon.Lemmas.WittenVolume.Concentration
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Conjugation invariant functions and the orbit space

* `WittenVolume.exists_centralApproxUnit`: an approximate unit of class functions.
* `WittenVolume.exists_invariant_weights`: invariant weights equal to one near a closed invariant
  null set of pairs, with averages tending to zero.
* `WittenVolume.ConjOrbits I G`: the families `I → G` up to simultaneous conjugation, a compact
  metrisable space.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section Approx

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

omit [T2Space G] [μ.IsMulLeftInvariant] in
/-- The average over conjugation of a continuous function is continuous and invariant. -/
theorem exists_conjAverage {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [LocallyCompactSpace X]
    (act : G → X → X) (hact : Continuous fun p : G × X => act p.1 p.2)
    (hmul : ∀ a b x, act a (act b x) = act (a * b) x) (f : C(X, ℝ)) :
    ∃ F : C(X, ℝ), (∀ x, F x = ∫ a, f (act a x) ∂μ) ∧ ∀ b x, F (act b x) = F x := by
  have hc : Continuous fun x => ∫ a, f (act a x) ∂μ := by
    refine (continuous_parametric_integral_of_continuous (μ := μ) ?_ isCompact_univ).congr
      fun x => setIntegral_univ
    exact f.continuous.comp (hact.comp (continuous_snd.prodMk continuous_fst))
  refine ⟨⟨_, hc⟩, fun x => rfl, fun b x => ?_⟩
  show ∫ a, f (act a (act b x)) ∂μ = ∫ a, f (act a x) ∂μ
  simp only [hmul]
  exact integral_mul_right_eq_self (fun a => f (act a x)) b

include μ in
/-- There is an approximate unit made of class functions. -/
theorem exists_centralApproxUnit : ∃ χ : ℕ → G → ℝ, IsApproxUnit atTop μ χ ∧
    ∀ n a z, χ n (a * z * a⁻¹) = χ n z := by
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ
    isCompact_univ (by simp)
  let _ := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨h, hh, hinv⟩ := exists_conjAverage μ (fun a z => a * z * a⁻¹) (by fun_prop)
    (fun a b z => by group) ⟨fun z => dist z 1, continuous_id.dist continuous_const⟩
  have hh1 : h 1 = 0 := by simp [hh]
  have hhpos : ∀ z, z ≠ 1 → 0 < h z := by
    intro z hz
    have hf : Continuous fun a : G => dist (a * z * a⁻¹) 1 := by fun_prop
    rw [hh]
    exact hf.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun a => dist_nonneg) (x := 1)
      (by simpa [dist_eq_zero] using hz)
  have hh0 : ∀ z, 0 ≤ h z := fun z => by rw [hh]; exact integral_nonneg fun a => dist_nonneg
  let b : ℕ → G → ℝ := fun n z => max 0 (1 / ((n : ℝ) + 1) - h z)
  have hbc : ∀ n, Continuous (b n) := fun n =>
    continuous_const.max (continuous_const.sub h.continuous)
  have hbpos : ∀ n, 0 < ∫ z, b n z ∂μ := fun n =>
    (hbc n).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) (fun z => le_max_left _ _) (x := 1)
      (ne_of_gt (lt_of_lt_of_le (by rw [hh1]; simp [Nat.cast_add_one_pos]) (le_max_right _ _)))
  refine ⟨fun n z => b n z / ∫ y, b n y ∂μ, ⟨fun n => (hbc n).div_const _,
    fun n z => div_nonneg (le_max_left _ _) (hbpos n).le, fun n => by
      rw [integral_div, div_self (hbpos n).ne'], fun U hU => ?_⟩, fun n a z => by
      simp only [b, hinv a z]⟩
  obtain ⟨V, hVU, hVo, h1V⟩ := mem_nhds_iff.1 hU
  rcases Set.eq_empty_or_nonempty Vᶜ with hV | hV
  · exact .of_forall fun n z hz => absurd (hVU (Set.compl_empty_iff.1 hV ▸ trivial)) hz
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hVo.isClosed_compl.isCompact.exists_isMinOn hV h.continuous.continuousOn
  have hc : 0 < h z₀ := hhpos z₀ fun e => hz₀ (e ▸ h1V)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc
  filter_upwards [eventually_ge_atTop N] with n hn z hz
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos N) (by gcongr)
  have h2 : h z₀ ≤ h z := hmin (fun hzV => hz (hVU hzV))
  show max 0 (1 / ((n : ℝ) + 1) - h z) / _ = 0
  rw [max_eq_left (by linarith), zero_div]

/-- Invariant weights on pairs, equal to one near a closed invariant null set, with averages
tending to zero. -/
theorem exists_invariant_weights {E : Set (G × G)} (hE : IsClosed E)
    (hnull : μ.prod μ E = 0)
    (hEinv : ∀ a : G, ∀ p ∈ E, (a * p.1 * a⁻¹, a * p.2 * a⁻¹) ∈ E) :
    ∃ φ : ℕ → C(G × G, ℝ), (∀ n p, 0 ≤ φ n p) ∧ (∀ n p, φ n p ≤ 1) ∧
      (∀ n (a : G) p, φ n (a * p.1 * a⁻¹, a * p.2 * a⁻¹) = φ n p) ∧
      (∀ n, ∃ U, IsOpen U ∧ E ⊆ U ∧ ∀ p ∈ U, φ n p = 1) ∧
      Tendsto (fun n => ∫ p, φ n p ∂μ.prod μ) atTop (𝓝 0) := by
  let _ := TopologicalSpace.metrizableSpaceMetric G
  obtain ⟨ψ, hψc, hψ0, hψ1, hψE, hψt⟩ := exists_weights_tendsto_zero (μ.prod μ) hE hnull
  let act : G → G × G → G × G := fun a p => (a * p.1 * a⁻¹, a * p.2 * a⁻¹)
  have hact : Continuous fun q : G × (G × G) => act q.1 q.2 :=
    .prodMk (by fun_prop) (by fun_prop)
  let ψ' : ℕ → C(G × G, ℝ) := fun n =>
    ⟨fun p => min 1 (2 * ψ n p), continuous_const.min (continuous_const.mul (hψc n))⟩
  choose φ hφ hφinv using fun n => exists_conjAverage μ act hact
    (fun a b p => Prod.ext (by simp [act, mul_assoc]) (by simp [act, mul_assoc])) (ψ' n)
  have hψ'0 : ∀ n p, 0 ≤ ψ' n p := fun n p => le_min zero_le_one (by linarith [hψ0 n p])
  have hψ'i : ∀ n, Integrable (fun q : G × (G × G) => ψ' n (act q.1 q.2)) (μ.prod (μ.prod μ)) :=
    fun n => ((ψ' n).continuous.comp hact).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨φ, fun n p => hφ n p ▸ integral_nonneg fun a => hψ'0 n _, fun n p => ?_, hφinv,
    fun n => ?_, ?_⟩
  · rw [hφ]
    refine (integral_mono (((ψ' n).continuous.comp (hact.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const 1)
      fun a => min_le_left _ _).trans_eq ?_
    simp
  · refine ⟨{p | ∀ a : G, 1 / 2 < ψ n (act a p)}, ?_, fun p hp a => ?_, fun p hp => ?_⟩
    · rw [← isClosed_compl_iff]
      have : {p : G × G | ∀ a : G, 1 / 2 < ψ n (act a p)}ᶜ =
          Prod.snd '' {q : G × (G × G) | ψ n (act q.1 q.2) ≤ 1 / 2} := by
        ext p
        simp [not_forall, not_lt]
      rw [this]
      exact ((isClosed_le ((hψc n).comp hact) continuous_const).isCompact.image
        continuous_snd).isClosed
    · rw [hψE n _ (hEinv a p hp)]
      norm_num
    · rw [hφ]
      have : ∀ a, ψ' n (act a p) = 1 := fun a => min_eq_left (by linarith [hp a])
      simp [this]
  · refine squeeze_zero (fun n => integral_nonneg fun p => hφ n p ▸ integral_nonneg fun a =>
      hψ'0 n _) (fun n => ?_) (by simpa using hψt.const_mul 2)
    simp only [hφ]
    rw [← integral_integral_swap (f := fun a p => ψ' n (act a p)) (hψ'i n)]
    have : ∀ a, ∫ p, ψ' n (act a p) ∂μ.prod μ = ∫ p, ψ' n p ∂μ.prod μ := by
      intro a
      let e := ((MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight a⁻¹)).prodCongr
        ((MeasurableEquiv.mulLeft a).trans (MeasurableEquiv.mulRight a⁻¹))
      have hmp : MeasurePreserving e (μ.prod μ) (μ.prod μ) :=
        ((measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a)).prod
          ((measurePreserving_mul_right μ a⁻¹).comp (measurePreserving_mul_left μ a))
      exact hmp.integral_comp' (ψ' n)
    simp only [this]
    rw [integral_const, probReal_univ, one_smul]
    refine (integral_mono ((ψ' n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (((hψc n).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul 2) fun p => min_le_right _ _).trans_eq ?_
    rw [integral_const_mul]

end Approx

/-! ### The orbit space -/

/-- Two families are in one orbit if a single element conjugates one to the other. -/
def conjFamilySetoid (I : Type*) (G : Type*) [Group G] : Setoid (I → G) where
  r x y := ∃ a : G, (fun i => a * x i * a⁻¹) = y
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨a, rfl⟩
        exact ⟨a⁻¹, by funext i; simp [mul_assoc]⟩
      trans := by
        rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨b * a, by funext i; simp [mul_assoc]⟩ }

/-- The families `I → G` up to simultaneous conjugation. -/
abbrev ConjOrbits (I : Type*) (G : Type*) [Group G] : Type _ :=
  Quotient (conjFamilySetoid I G)

/-- The orbit of a family. -/
abbrev conjOrbit {I : Type*} (x : I → G) : ConjOrbits I G :=
  Quotient.mk (conjFamilySetoid I G) x

omit [CompactSpace G] in
/-- The orbit map is open. -/
theorem isOpenMap_conjOrbit {I : Type*} : IsOpenMap (conjOrbit : (I → G) → ConjOrbits I G) := by
  intro U hU
  rw [← (isQuotientMap_quotient_mk' (s := conjFamilySetoid I G)).isOpen_preimage]
  have : Quotient.mk' (s := conjFamilySetoid I G) ⁻¹' (conjOrbit '' U) =
      ⋃ a : G, (fun x : I → G => fun i => a * x i * a⁻¹) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨y, hy, hyx⟩
      obtain ⟨a, ha⟩ := Quotient.exact hyx
      refine ⟨a⁻¹, ?_⟩
      subst ha
      convert hy using 1
      funext i
      simp [mul_assoc]
    · rintro ⟨a, ha⟩
      refine ⟨fun i => a * x i * a⁻¹, ha, Quotient.sound ?_⟩
      exact ⟨a⁻¹, by funext i; simp [mul_assoc]⟩
  rw [this]
  exact isOpen_iUnion fun a => hU.preimage (by fun_prop)

instance conjOrbits_t2Space {I : Type*} [T2Space G] : T2Space (ConjOrbits I G) := by
  refine t2Space_iff_disjoint_nhds.2 ?_
  have hc : IsClosed {p : (I → G) × (I → G) | ∃ a : G, (fun i => a * p.1 i * a⁻¹) = p.2} := by
    have : {p : (I → G) × (I → G) | ∃ a : G, (fun i => a * p.1 i * a⁻¹) = p.2} =
        Prod.snd '' {q : G × ((I → G) × (I → G)) | (fun i => q.1 * q.2.1 i * q.1⁻¹) = q.2.2} := by
      ext p
      simp
    rw [this]
    exact ((isClosed_eq (by fun_prop) (by fun_prop)).isCompact.image continuous_snd).isClosed
  intro a b hab
  induction a using Quotient.inductionOn with | _ x => ?_
  induction b using Quotient.inductionOn with | _ y => ?_
  have hxy : (x, y) ∈ {p : (I → G) × (I → G) | ∃ a : G, (fun i => a * p.1 i * a⁻¹) = p.2}ᶜ :=
    fun h => hab (Quotient.sound h)
  obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.1 hc.isOpen_compl x y hxy
  refine Filter.disjoint_iff.2 ⟨conjOrbit '' u, (isOpenMap_conjOrbit u hu).mem_nhds ⟨x, hxu, rfl⟩,
    conjOrbit '' v, (isOpenMap_conjOrbit v hv).mem_nhds ⟨y, hyv, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨x', hx', rfl⟩ ⟨y', hy', h⟩
  exact huv (Set.mk_mem_prod hx' hy') (Quotient.exact h.symm)

omit [CompactSpace G] in
/-- The orbit space of a countable index set is second countable. -/
theorem secondCountableTopology_conjOrbits (I : Type*) [Countable I] [SecondCountableTopology G] :
    SecondCountableTopology (ConjOrbits I G) :=
  (isQuotientMap_quotient_mk' (s := conjFamilySetoid I G)).secondCountableTopology
    isOpenMap_conjOrbit

instance conjOrbits_metrizableSpace {I : Type*} [Countable I] [T2Space G]
    [SecondCountableTopology G] : TopologicalSpace.MetrizableSpace (ConjOrbits I G) :=
  have := secondCountableTopology_conjOrbits (G := G) I
  inferInstance

end WittenVolume
