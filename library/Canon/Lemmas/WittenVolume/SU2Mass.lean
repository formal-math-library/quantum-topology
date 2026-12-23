/-
The mass of the Liouville measure on the representation space of a surface group in SU(2).
-/
import Canon.Lemmas.WittenVolume.SliceLimit
import Canon.Lemmas.WittenVolume.SU2Family

/-!
# The symplectic volume of the representation space in SU(2)

Near the class of an irreducible representation the slice chart shows that the laws weighted by
an approximate unit tend to a multiple of the Liouville measure, so its mass is a multiple of
`∑ (n + 1) ^ (2 - 2 g)`.

## Main statements

* `SU2Rep.IsStandardGenerators.liouvilleMeasure_univ`: the mass.
-/

open Matrix MeasureTheory Filter Topology WittenVolume SymplecticVolume
open scoped ENNReal ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace SU2Rep


attribute [local instance] isTopologicalGroup_su2 compactSpace_su2 secondCountableTopology_su2
attribute [local instance] homTopology

/-- An element of `SU(2)` is central exactly when it is `1` or `-1`. -/
theorem mem_center_su2_iff {z : (specialUnitaryGroup (Fin 2) ℂ)} : z ∈ Subgroup.center
    (specialUnitaryGroup (Fin 2) ℂ) ↔ z.1 = 1 ∨ z.1 = -1 := by
  refine ⟨fun hz => ?_, ?_⟩
  · let ρ : FreeGroup (Fin 2) →* (specialUnitaryGroup (Fin 2) ℂ) := FreeGroup.lift ![diagI, rotJ]
    refine eq_one_or_eq_neg_one_of_commute (ρ := ρ) ?_ fun γ => (Subgroup.mem_center_iff.1 hz
        _).symm
    exact (forall_invariant_iff_exists_not_commute ρ).2 ⟨FreeGroup.of 0, FreeGroup.of 1, by
      simpa [ρ] using diagI_mul_rotJ_ne_rotJ_mul_diagI⟩
  · rintro (h | h) <;> refine Subgroup.mem_center_iff.2 fun k => Subtype.ext ?_ <;>
      simp [h]

/-- The centre of `SU(2)` has two elements. -/
theorem natCard_center_su2 : Nat.card (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) = 2 := by
  let n : (specialUnitaryGroup (Fin 2) ℂ) := ⟨-1, mem_specialUnitaryGroup_iff.2
      ⟨mem_unitaryGroup_iff.2 (by simp), by
    simp [Matrix.det_neg]⟩⟩
  have h : (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) : Set (specialUnitaryGroup (Fin 2) ℂ))
      = {1, n} := by
    ext z
    rw [SetLike.mem_coe, mem_center_su2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine or_congr ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
      ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  have hne : (1 : (specialUnitaryGroup (Fin 2) ℂ)) ≠ n := fun h => by
    have := congrArg (fun A : (specialUnitaryGroup (Fin 2) ℂ) => A.1 0 0) h
    simp [n] at this
    norm_num at this
  exact (Nat.card_coe_set_eq (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) : Set
      (specialUnitaryGroup (Fin 2) ℂ))).trans (h ▸ Set.ncard_pair hne)

variable {Γ : Type*} [Group Γ] {g : ℕ} {a b : Fin g → Γ}
  [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- **The mass of the Liouville measure.** -/
theorem IsStandardGenerators.liouvilleMeasure_univ (hab : IsStandardGenerators a b) (hg : 2 ≤ g) :
    liouvilleMeasure g Γ Set.univ = ENNReal.ofReal
      (2 * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g)) /
        (2 * Real.pi ^ 2) ^ (g - 1)) := by
  let _ : MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ) := borel (specialUnitaryGroup (Fin 2) ℂ)
  have : BorelSpace (specialUnitaryGroup (Fin 2) ℂ) := ⟨rfl⟩
  let _ : MeasurableSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) := borel _
  have : BorelSpace (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) := ⟨rfl⟩
  set μ : Measure (specialUnitaryGroup (Fin 2) ℂ) := Measure.haarMeasure ⊤ with hμdef
  have : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ :
      TopologicalSpace.PositiveCompacts (specialUnitaryGroup (Fin 2) ℂ)))⟩
  have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
  have : FiniteDimensional ℝ (Matrix (Fin 2) (Fin 2) ℂ) := Module.Finite.trans ℂ _
  have : Finite (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) := Nat.finite_of_card_ne_zero (by
    rw [natCard_center_su2]; norm_num)
  have hι : Continuous (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) := continuous_subtype_val
  have hinj : Function.Injective (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)) :=
      Subtype.val_injective
  obtain ⟨ec, hec⟩ := exists_expCoord_su2
  obtain ⟨U₀, hU₀, hU₀0, himg, hU₀i, c, hc0, hc, hμU⟩ :=
    exists_coordChart μ su2Basis hι hinj mem_su2_iff_mem_lieAlgebra hec
  have hcval := coordChartConst_su2 μ hec hU₀ hU₀0 hU₀i hc hμU
  have hecc := continuous_expCoord hι hinj su2Basis hec
  obtain ⟨χ, hχ, hcen⟩ := exists_centralApproxUnit μ
  set P : ℝ := (4 * Real.pi ^ 2) ^ (3 * g - 3) with hP
  have hP0 : 0 < P := by positivity
  set cR := c.toReal with hcR
  have hcR0 : 0 < cR := ENNReal.toReal_pos hc0 hc
  set K : ℝ := cR ^ (2 * g) / (2 * cR ^ 2) * P with hK
  have hK0 : 0 < K := by positivity
  have key := hab.mul_liouvilleMeasure_univ_of_localLimit μ hg (ENNReal.ofReal K) hχ hcen ?_
  · have hK' : ENNReal.ofReal K ≠ 0 := by simpa using hK0
    have hval : liouvilleMeasure g Γ Set.univ = ENNReal.ofReal
        ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (2 * g)) / K) := by
      rw [ENNReal.ofReal_div_of_pos hK0, ← key, mul_comm,
        ENNReal.mul_div_cancel_right hK' ENNReal.ofReal_ne_top]
    rw [hval]
    congr 1
    have hcv : cR = 1 / (4 * √2 * Real.pi ^ 2) := by
      rw [hcR, hcval, ENNReal.toReal_ofReal (by positivity)]
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    rw [hK, hP, hcv, show 2 * (k + 1) = 2 * k + 2 by ring, show 3 * (k + 1) - 3 = 3 * k by omega,
      Nat.add_sub_cancel, pow_add, pow_mul, pow_mul]
    have h2 : (1 / (4 * √2 * Real.pi ^ 2)) ^ 2 = 1 / (32 * Real.pi ^ 4) := by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [h2]
    have h3 : (1 / (32 * Real.pi ^ 4)) * (4 * Real.pi ^ 2) ^ 3 = 2 * Real.pi ^ 2 := by
      field_simp
      ring
    rw [← h3, mul_pow]
    field_simp
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
  intro ρ hρ
  set x₀ := generatorTuple a b ρ with hx₀
  obtain ⟨p₀, q₀, hpq⟩ := (hab.mk_mem_irreducibleLocus_iff_generatorTuple ρ).1 hρ
  have hcent : ∀ k, (∀ i, k * x₀ i = x₀ i * k) → k ∈ Subgroup.center
      (specialUnitaryGroup (Fin 2) ℂ) := by
    intro k hk
    let σ : FreeGroup (Fin g × Fin 2) →* (specialUnitaryGroup (Fin 2) ℂ) := FreeGroup.lift x₀
    refine mem_center_su2_iff.2 (eq_one_or_eq_neg_one_of_commute (ρ := σ)
      ((forall_invariant_iff_exists_not_commute σ).2 ⟨FreeGroup.of p₀, FreeGroup.of q₀,
        by simpa [σ] using hpq⟩) fun γ => ?_)
    induction γ using FreeGroup.induction_on with
    | C1 => simp
    | of i => simpa [σ] using hk i
    | inv_of i h => exact map_inv σ _ ▸ (Commute.inv_right (h : Commute k (σ _))).eq
    | mul u v hu hv => exact map_mul σ u v ▸ (Commute.mul_right (hu : Commute k _) hv).eq
  let e : (Fin 3 ⊕ Fin (6 * g - 6)) ⊕ Fin 3 ≃ (Fin g × Fin 2) × Fin 3 :=
    Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨S, hS⟩ := exists_slice hι hinj mem_su2_iff_mem_lieAlgebra su2Basis hec
    adMatrix_mul_transpose e x₀ (hab.relator_generatorTuple ρ) hcent hU₀ hU₀0 hU₀i
  set σ : (Fin (6 * g - 6) → ℝ) → Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ) := fun u => S.τ u
      0 with hσ
  set Q : Set (ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ)) := conjOrbit ''
      S.orbitSet with hQ
  have hQo : IsOpen Q := isOpenMap_conjOrbit _ S.isOpen_orbitSet
  have hQpre : conjOrbit ⁻¹' Q = S.orbitSet := by
    refine (Set.subset_preimage_image _ _).antisymm' ?_
    rintro x ⟨y, hy, hyx⟩
    obtain ⟨k, rfl⟩ := Quotient.exact hyx
    exact S.conj_mem_orbitSet hy k
  refine ⟨Q, hQo, ⟨x₀, S.mem_orbitSet, rfl⟩, fun F hF => ?_⟩
  set ψ : (Fin g × Fin 2 → (specialUnitaryGroup (Fin 2) ℂ)) → ℝ := fun x => F (conjOrbit x) with hψ
  have hψinv : ∀ (k : (specialUnitaryGroup (Fin 2) ℂ)) x, ψ (fun i => k * x i * k⁻¹) = ψ x := fun k
      x =>
    congrArg F (Quotient.sound ⟨k⁻¹, funext fun i => by simp [mul_assoc]⟩)
  have hψS : tsupport ψ ⊆ S.orbitSet :=
    hQpre ▸ (tsupport_comp_subset_preimage F continuous_conjOrbit).trans (Set.preimage_mono hF)
  obtain ⟨hint, hlim⟩ := S.tendsto_integral μ hι hinj mem_su2_iff_mem_lieAlgebra su2Basis hec e
    hU₀ hU₀i himg hc0 hc hμU (F.continuous.comp continuous_conjOrbit) hψinv hψS hχ hcen
  -- the family `σ`
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun u => (σ u i : (Matrix (Fin 2) (Fin 2) ℂ))) S.Bu := fun i u hu
      =>
    ((S.contDiffAt_τ u hu 0 S.zero_mem_Bw i).comp u
      (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt
  have hirrσ : ∀ u ∈ S.Bu, ∃ p q, σ u p * σ u q ≠ σ u q * σ u p := by
    intro u hu
    by_contra! hcom
    have hcen' : ∀ i, σ u i ∈ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ) := fun i =>
      (S.conj_τ _ (u, 0) ⟨hu, S.zero_mem_Bw⟩ (u, 0) ⟨hu, S.zero_mem_Bw⟩
        fun j => mul_inv_eq_of_eq_mul (hcom i j)).1
    have hall : ∀ k : (specialUnitaryGroup (Fin 2) ℂ), k ∈ Subgroup.center
        (specialUnitaryGroup (Fin 2) ℂ) := fun k =>
      (S.conj_τ _ (u, 0) ⟨hu, S.zero_mem_Bw⟩ (u, 0) ⟨hu, S.zero_mem_Bw⟩
        fun j => mul_inv_eq_of_eq_mul (Subgroup.mem_center_iff.1 (hcen' j) k)).1
    exact hpq (Subgroup.mem_center_iff.1 (hall (x₀ q₀)) (x₀ p₀))
  have hinjσ : Set.InjOn (fun u => conjOrbit (σ u)) S.Bu := by
    intro u hu v hv huv
    obtain ⟨k, hk⟩ := Quotient.exact huv
    exact congrArg Prod.fst
      (S.conj_τ k (u, 0) ⟨hu, S.zero_mem_Bw⟩ (v, 0) ⟨hv, S.zero_mem_Bw⟩ (congrFun hk)).2
  have hrelσ : ∀ u ∈ S.Bu, relator (σ u) g = 1 := fun u hu => by
    rw [hσ, S.relator_τ u hu 0 S.zero_mem_Bw]
    exact hinj (by rw [hec, map_zero, NormedSpace.exp_zero, map_one])
  set D : (Fin (6 * g - 6) → ℝ) → ℝ := fun u => S.jac su2Basis e (0, u, 0) with hD
  have hfam := fun (W : Set (Fin (6 * g - 6) → ℝ)) =>
    hab.map_toOrbit_liouvilleMeasure_image S.isOpen_Bu hsm hrelσ hirrσ hinjσ (D := D)
      (fun u hu => by
        obtain ⟨H, -, hH, hHD⟩ := hS u hu
        exact ⟨H, hH, hHD⟩) (W := W)
  -- the measure on the image of the family
  classical
  set σ' : (Fin (6 * g - 6) → ℝ) → ConjOrbits (Fin g × Fin 2) (specialUnitaryGroup (Fin 2) ℂ) :=
    S.Bu.piecewise (fun u => conjOrbit (σ u)) fun _ => conjOrbit x₀ with hσ'
  have hσc : ContinuousOn (fun u => conjOrbit (σ u)) S.Bu :=
    continuous_conjOrbit.comp_continuousOn ((S.continuousOn_τ
      (hι.isClosedEmbedding hinj).isInducing).comp (continuous_id.prodMk
          continuous_const).continuousOn
      fun u hu => ⟨hu, S.zero_mem_Bw⟩)
  have hσm : Measurable σ' :=
    hσc.measurable_piecewise continuousOn_const S.isOpen_Bu.measurableSet
  set m := (liouvilleMeasure g Γ).map (toOrbit a b) with hm
  set S' := Q ∩ Set.range (toOrbit a b) with hS'
  have hS'm : MeasurableSet S' :=
    hQo.measurableSet.inter hab.isClosedEmbedding_toOrbit.isClosed_range.measurableSet
  have hS'eq : S' = (fun u => conjOrbit (σ u)) '' S.Bu := by
    rw [hS', hab.range_toOrbit]
    ext q
    constructor
    · rintro ⟨hq, x, hx, rfl⟩
      obtain ⟨k, u, hu, hxu⟩ := S.exists_conj_of_relator_eq_one hinj su2Basis hec hU₀i
        (hQpre ▸ hq : x ∈ S.orbitSet) hx
      exact ⟨u, hu, Quotient.sound ⟨k, funext fun i => (hxu i).symm⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨σ u, ⟨1, (u, 0), ⟨hu, S.zero_mem_Bw⟩, fun i => by simp [hσ]⟩, rfl⟩,
        σ u, hrelσ u hu, rfl⟩
  set w : (Fin (6 * g - 6) → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (D u / P) with hw
  have hDc : ContinuousOn D S.Bu := by
    obtain ⟨T, -, hBT, hj⟩ := S.exists_compact_jac su2Basis e
    exact hj.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
      fun u hu => hBT ⟨S.zero_mem_B, hu, S.zero_mem_Bw⟩
  have hrest : m.restrict S' = ((volume.restrict S.Bu).withDensity w).map σ' := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.map_apply hσm hA,
      withDensity_apply _ (hσm hA), Measure.restrict_restrict (hσm hA)]
    have hWm : MeasurableSet (σ' ⁻¹' A ∩ S.Bu) := (hσm hA).inter S.isOpen_Bu.measurableSet
    rw [show A ∩ S' = (fun u => conjOrbit (σ u)) '' (σ' ⁻¹' A ∩ S.Bu) from ?_,
      hfam _ Set.inter_subset_right hWm]
    rw [hS'eq]
    ext q
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨hq, u, hu, rfl⟩
      exact ⟨u, ⟨by rwa [hσ', Set.piecewise_eq_of_mem _ _ _ hu], hu⟩, rfl⟩
    · rintro ⟨u, ⟨hu', hu⟩, rfl⟩
      rw [hσ', Set.piecewise_eq_of_mem _ _ _ hu] at hu'
      exact ⟨hu', u, hu, rfl⟩
  have hwm : AEMeasurable w (volume.restrict S.Bu) :=
    ((hDc.aemeasurable S.isOpen_Bu.measurableSet).div_const _).ennreal_ofReal
  have hwt : ∀ᵐ u ∂volume.restrict S.Bu, w u < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hdens : ∀ u ∈ S.Bu, (w u).toReal • F (σ' u) = ψ (σ u) * D u / P := fun u hu => by
    rw [hw, ENNReal.toReal_ofReal (div_nonneg (S.jac_nonneg _ _ _) hP0.le), hσ',
      Set.piecewise_eq_of_mem _ _ _ hu, smul_eq_mul, hψ]
    ring
  have hvan : ∀ᵐ q ∂m, q ∉ S' → F q = 0 := by
    have hnull : m (Set.range (toOrbit a b))ᶜ = 0 := by
      rw [hm, hab.isClosedEmbedding_toOrbit.measurableEmbedding.map_apply]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with q hq hqS
    exact image_eq_zero_of_notMem_tsupport fun h => hqS ⟨hF h, not_not.1 hq⟩
  have hIon : IntegrableOn F S' m := by
    rw [IntegrableOn, hrest, integrable_map_measure F.continuous.aestronglyMeasurable
      hσm.aemeasurable, integrable_withDensity_iff_integrable_smul₀' hwm hwt]
    exact (hint.div_const P).congr
      ((ae_restrict_mem S.isOpen_Bu.measurableSet).mono fun u hu => (hdens u hu).symm)
  have hIm : Integrable F m :=
    hIon.integrable_of_ae_notMem_eq_zero hvan
  refine ⟨hIm.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  have hval : ∫ q, F q ∂(ENNReal.ofReal K • m) =
      cR ^ (2 * g) / ((Nat.card (Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) : ℝ) * cR ^ 2) *
        ∫ u in S.Bu, ψ (σ u) * D u := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hK0.le,
      ← setIntegral_eq_integral_of_ae_compl_eq_zero hvan, hrest,
      integral_map hσm.aemeasurable F.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hwm hwt,
      setIntegral_congr_fun S.isOpen_Bu.measurableSet hdens, integral_div, natCard_center_su2,
      smul_eq_mul, hK]
    push_cast
    field_simp
  rw [hval]
  refine hlim.congr fun n => ?_
  rw [integral_orbitLaw μ (hχ.continuous n) (hχ.nonneg n)]
  exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

end SU2Rep
