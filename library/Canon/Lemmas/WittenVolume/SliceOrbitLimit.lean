/-
The local limit near a slice on the space of conjugation orbits.
-/
import Canon.Lemmas.WittenVolume.SliceLimit

/-!
# The local limit on the space of orbits

A measure on the space of conjugation orbits which is carried by the orbits with product of
commutators `1`, and which on the orbits of the slice is a constant multiple of the slice
density, is the local limit of the laws weighted by an approximate unit of class functions on
the orbits meeting the slice.

## Main statements

* `WittenVolume.Slice.isLocalLimit_orbitLaw`: the local limit.
-/

open Filter Topology MeasureTheory NormedSpace Matrix
open scoped ContDiff ENNReal

namespace WittenVolume

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
  {ι : G →* 𝔸} (hι : Continuous ι) (hinj : Function.Injective ι)
  {𝔤 : Submodule ℝ 𝔸} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
  {ν : Type*} [Fintype ν] (bs : Module.Basis ν ℝ 𝔤)
  {ec : (ν → ℝ) → G} (hec : ∀ w, ι (ec w) = exp (ofCoordCLM bs w))
  {U₀ : Set (ν → ℝ)} {c : ℝ≥0∞} {g : ℕ} {κ : Type*} [Fintype κ] {x₀ : Fin g × Fin 2 → G}

namespace Slice

variable (S : Slice x₀ ec U₀ ι κ) (e : (ν ⊕ κ) ⊕ ν ≃ (Fin g × Fin 2) × ν)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ 𝔸] in
/-- The slice at `w = 0` meets every orbit at most once. -/
theorem injOn_conjOrbit_τ : Set.InjOn (fun u => conjOrbit (S.τ u 0)) S.Bu := by
  intro u hu u' hu' h
  obtain ⟨a, ha⟩ := Quotient.exact h
  exact congrArg Prod.fst (S.conj_τ a (u, 0) ⟨hu, S.zero_mem_Bw⟩ (u', 0) ⟨hu', S.zero_mem_Bw⟩
    fun i => congrFun ha i).2

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ 𝔸] in
/-- The orbits meeting the conjugates of the slice pull back to them. -/
theorem preimage_image_orbitSet : conjOrbit ⁻¹' (conjOrbit '' S.orbitSet) = S.orbitSet := by
  refine (Set.subset_preimage_image _ _).antisymm' ?_
  rintro x ⟨y, hy, hyx⟩
  obtain ⟨a, rfl⟩ := Quotient.exact hyx
  exact S.conj_mem_orbitSet hy a

variable [MeasurableSpace (ConjOrbits (Fin g × Fin 2) G)]
  [BorelSpace (ConjOrbits (Fin g × Fin 2) G)]

include hι hinj h𝔤 hec in
/-- **The local limit on the orbits.** -/
theorem isLocalLimit_orbitLaw (hU₀ : IsOpen U₀) (hU₀i : Set.InjOn ec U₀)
    (himg : IsOpen (ec '' U₀)) (hc0 : c ≠ 0) (hc : c ≠ ⊤)
    (hμ : μ.restrict (ec '' U₀) = c • Measure.map ec ((volume.restrict U₀).withDensity
      fun w => ENNReal.ofReal (coordDensity bs w)))
    [Finite (Subgroup.center G)] {M : Measure (ConjOrbits (Fin g × Fin 2) G)}
    (hM : M (conjOrbit '' {x | relator x g = 1})ᶜ = 0)
    (hMW : ∀ W ⊆ S.Bu, MeasurableSet W → M ((fun u => conjOrbit (S.τ u 0)) '' W) =
      ENNReal.ofReal (c.toReal ^ (2 * g) /
          ((Nat.card (Subgroup.center G) : ℝ) * c.toReal ^ 2)) *
        ∫⁻ u in W, ENNReal.ofReal (S.jac bs e (0, u, 0)))
    {α : Type*} {l : Filter α} {χ : α → G → ℝ}
    (hχ : IsApproxUnit l μ χ) (hχinv : ∀ i a z, χ i (a * z * a⁻¹) = χ i z) :
    IsLocalLimit l (fun i => orbitLaw μ (χ i)) M (conjOrbit '' S.orbitSet) := by
  classical
  have := secondCountableTopology_conjOrbits (G := G) (Fin g × Fin 2)
  intro F hF
  set σ := fun u => conjOrbit (S.τ u 0) with hσdef
  set K := c.toReal ^ (2 * g) / ((Nat.card (Subgroup.center G) : ℝ) * c.toReal ^ 2) with hKdef
  set d := fun u => S.jac bs e (0, u, 0) with hddef
  set O := conjOrbit '' S.orbitSet with hOdef
  have hιi := (hι.isClosedEmbedding hinj).isInducing
  have hσc : ContinuousOn σ S.Bu := continuous_conjOrbit.comp_continuousOn
    ((S.continuousOn_τ hιi).comp (Continuous.prodMk_left 0).continuousOn
      fun u hu => ⟨hu, S.zero_mem_Bw⟩)
  have hσm : AEMeasurable σ (volume.restrict S.Bu) :=
    hσc.aemeasurable S.isOpen_Bu.measurableSet
  obtain ⟨Kc, hKc, hBK, hjc⟩ := S.exists_compact_jac bs e
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hjc
  have hdc : ContinuousOn d S.Bu :=
    hjc.comp ((continuous_const.prodMk (continuous_id.prodMk continuous_const))).continuousOn
      fun u hu => hBK ⟨S.zero_mem_B, hu, S.zero_mem_Bw⟩
  have hdm : AEMeasurable d (volume.restrict S.Bu) := hdc.aemeasurable S.isOpen_Bu.measurableSet
  have hBufin : volume S.Bu < ⊤ := lt_of_le_of_lt
    (measure_mono fun u hu => show u ∈ _ '' Kc from
      ⟨(0, u, 0), hBK ⟨S.zero_mem_B, hu, S.zero_mem_Bw⟩, rfl⟩)
    (hKc.image (show Continuous fun p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ) => p.2.1 by fun_prop)
      ).measure_lt_top
  have : IsFiniteMeasure (volume.restrict S.Bu : Measure (κ → ℝ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hBufin⟩
  have hint : Integrable d (volume.restrict S.Bu) :=
    Integrable.of_bound hdm.aestronglyMeasurable C ((ae_restrict_mem
      S.isOpen_Bu.measurableSet).mono fun u hu =>
        hC _ (hBK ⟨S.zero_mem_B, hu, S.zero_mem_Bw⟩))
  set P := (volume.restrict S.Bu).withDensity fun u => ENNReal.ofReal (d u) with hP
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hσP : AEMeasurable σ P := hσm.mono_ac (withDensity_absolutelyContinuous _ _)
  -- the measure on the orbits of the slice
  have hrest : M.restrict O = ENNReal.ofReal K • Measure.map σ P := by
    refine Measure.ext fun A hA => ?_
    have hW : MeasurableSet (S.Bu ∩ σ ⁻¹' A) := by
      rw [← Subtype.image_preimage_coe]
      exact S.isOpen_Bu.measurableSet.subtype_image
        ((continuousOn_iff_continuous_domRestrict.1 hσc).measurable hA)
    have h := hMW _ Set.inter_subset_left hW
    rw [Measure.restrict_apply hA, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply_of_aemeasurable hσP hA, hP, withDensity_apply' _ (σ ⁻¹' A),
      Measure.restrict_restrict' S.isOpen_Bu.measurableSet, Set.inter_comm (σ ⁻¹' A), ← h]
    refine measure_congr (ae_eq_set.2 ⟨measure_mono_null ?_ hM, measure_mono_null ?_ hM⟩)
    · rintro _ ⟨⟨hqA, x, hx, rfl⟩, hq⟩ ⟨y, hy, hyx⟩
      have hxrel : relator x g = 1 := by
        obtain ⟨a, rfl⟩ := Quotient.exact hyx
        rw [relator_conj, show relator y g = 1 from hy, mul_one, mul_inv_cancel]
      obtain ⟨k, u, hu, hxu⟩ := S.exists_conj_of_relator_eq_one hinj bs hec hU₀i hx hxrel
      have hsame : σ u = conjOrbit x := Quotient.sound ⟨k, funext fun i => (hxu i).symm⟩
      exact hq ⟨u, ⟨hu, show σ u ∈ A by rw [hsame]; exact hqA⟩, hsame⟩
    · rintro _ ⟨⟨u, ⟨hu, huA⟩, rfl⟩, hq⟩ -
      exact hq ⟨huA, _, ⟨1, (u, 0), ⟨hu, S.zero_mem_Bw⟩, fun i => by simp⟩, rfl⟩
  have : IsFiniteMeasure (M.restrict O) := ⟨by
    rw [hrest, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hFO : ∀ q ∉ O, F q = 0 := fun q hq => image_eq_zero_of_notMem_tsupport fun h => hq (hF h)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  have hFi : IntegrableOn F O M :=
    Integrable.of_bound F.continuous.aestronglyMeasurable B (.of_forall fun q => hB q trivial)
  refine ⟨hFi.integrable_of_forall_notMem_eq_zero hFO, ?_⟩
  -- its integrals
  have hval : ∫ q, F q ∂M = K * ∫ u in S.Bu, F (σ u) * d u := by
    have hK0 : 0 ≤ K := by positivity
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hFO, hrest, integral_smul_measure,
      integral_map hσP F.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hdm.ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal hK0, smul_eq_mul]
    refine congrArg (K * ·) (integral_congr_ae (.of_forall fun u => ?_))
    simp only [hddef, ENNReal.toReal_ofReal (S.jac_nonneg bs e _), smul_eq_mul, mul_comm]
  have hψ : Continuous fun x : Fin g × Fin 2 → G => F (conjOrbit x) :=
    F.continuous.comp continuous_conjOrbit
  have hlim := (S.tendsto_integral μ hι hinj h𝔤 bs hec e hU₀ hU₀i himg hc0 hc hμ hψ
    (fun k x => congrArg F (Quotient.sound ⟨k⁻¹, by funext i; simp [mul_assoc]⟩))
    ((tsupport_comp_subset_preimage F continuous_conjOrbit).trans
      ((Set.preimage_mono hF).trans S.preimage_image_orbitSet.subset)) hχ hχinv).2
  rw [hval]
  refine hlim.congr fun i => ?_
  rw [integral_orbitLaw μ (hχ.continuous i) (hχ.nonneg i)]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end Slice

end WittenVolume
