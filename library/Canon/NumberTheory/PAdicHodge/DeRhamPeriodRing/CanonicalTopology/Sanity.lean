import Canon.Lemmas.ComplementaryLemmas.PAdicHodge.DeRhamTopology
import Canon.NumberTheory.PAdicHodge.DeRhamPeriodRing.CanonicalTopology

universe u

open Filter Topology WittVector

noncomputable section

section PeriodRingTopology

variable (O : Type u) [CommRing O] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

set_option hygiene false in
local notation "𝕎" => WittVector p (PreTilt O p)
set_option hygiene false in
local notation "𝕃" => Localization.Away (p : WittVector p (PreTilt O p))
set_option hygiene false in
local notation "𝕀" => RingHom.ker (fontaineThetaInvertP O p)

/-- The map `W(R) → B_dR⁺` is continuous from the `p`-adic topology of `W(R)` to the canonical
topology (it is not when the stages `𝕃/𝕀ⁿ` are discrete, the valuation topology).
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem continuous_wittVector_canonicalTopology :
    Continuous[(Ideal.span {(p : 𝕎)}).adicTopology, BDeRhamPlus.canonicalTopology O p]
      ((algebraMap 𝕃 (AdicCompletion 𝕀 𝕃)).comp (algebraMap 𝕎 𝕃)) := by
  let _ : TopologicalSpace 𝕎 := (Ideal.span {(p : 𝕎)}).adicTopology
  let _ : TopologicalSpace 𝕃 := WittVector.invPAdicTopology p (PreTilt O p)
  let _ : ∀ n : ℕ, TopologicalSpace (𝕃 ⧸ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃)) :=
    BDeRhamPlus.canonicalStageTopology O p
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  have h0 : Continuous (fun x : 𝕎 => IsLocalization.mk' 𝕃 x
      (⟨(p : 𝕎) ^ 0, 0, rfl⟩ : Submonoid.powers (p : 𝕎))) :=
    continuous_iSup_rng (i := 0) continuous_coinduced_rng
  have h1 : Continuous (algebraMap 𝕎 𝕃) := h0.congr fun x => by
    rw [IsLocalization.mk'_eq_iff_eq_mul]
    change _ = _ * algebraMap _ _ ((p : 𝕎) ^ 0)
    rw [pow_zero, map_one, mul_one]
  exact continuous_induced_rng.2 (continuous_pi fun n =>
    (continuous_coinduced_rng.comp h1).congr fun x =>
      (AdicCompletion.of_apply 𝕀 𝕃 (algebraMap 𝕎 𝕃 x) n).symm)

/-- `pⁿ → 0` in `B_dR⁺` for the canonical topology (false for the valuation topology, where `pⁿ`
are units).
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem tendsto_pow_canonicalTopology :
    Tendsto (fun n : ℕ => (p : BDeRhamPlus O p) ^ n) atTop
      (@nhds _ (BDeRhamPlus.canonicalTopology O p) 0) := by
  let _ : TopologicalSpace 𝕎 := (Ideal.span {(p : 𝕎)}).adicTopology
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  have h : Tendsto (fun n : ℕ => (p : 𝕎) ^ n) atTop (𝓝 0) := by
    refine (Ideal.hasBasis_nhds_zero_adic _).tendsto_right_iff.2 fun k _ => ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact Ideal.pow_le_pow_right hn (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
  have h2 := ((continuous_wittVector_canonicalTopology O p).tendsto 0).comp h
  rw [map_zero] at h2
  have e (n : ℕ) : (algebraMap 𝕃 (AdicCompletion 𝕀 𝕃)).comp (algebraMap 𝕎 𝕃) ((p : 𝕎) ^ n) =
      (p : AdicCompletion 𝕀 𝕃) ^ n := by
    rw [map_pow, map_natCast]
  exact Tendsto.congr e h2

/-- `A^{n-1}_inf + Fil^n B_dR⁺`, the `x` whose image in `𝕃/𝕀ⁿ = A^{n-1}_{inf,K}` comes from `W(R)`,
is open for the canonical topology (false for the indiscrete topology when `C ≠ O_C`).
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem isOpen_wittVector_add_fil_canonicalTopology (n : ℕ) :
    IsOpen[BDeRhamPlus.canonicalTopology O p] {x : BDeRhamPlus O p | ∃ w : 𝕎,
      Submodule.mkQ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃) (algebraMap 𝕎 𝕃 w) =
        (x : AdicCompletion 𝕀 𝕃).val n} := by
  let _ : TopologicalSpace 𝕎 := (Ideal.span {(p : 𝕎)}).adicTopology
  let _ : ∀ n : ℕ, TopologicalSpace (𝕃 ⧸ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃)) :=
    BDeRhamPlus.canonicalStageTopology O p
  let T : Set (𝕃 ⧸ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃)) :=
    {y | ∃ w : 𝕎, Submodule.mkQ (𝕀 ^ n • ⊤ : Submodule 𝕃 𝕃) (algebraMap 𝕎 𝕃 w) = y}
  have hT : IsOpen T := by
    refine isOpen_coinduced.2 (isOpen_iSup_iff.2 fun k => isOpen_coinduced.2 ?_)
    refine isOpen_iff_mem_nhds.2 fun x ⟨w, hw⟩ =>
      (Ideal.hasBasis_nhds_adic _ x).mem_iff.2 ⟨k, trivial, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hy
    obtain ⟨z, rfl⟩ := hy
    have e : IsLocalization.mk' 𝕃 (x + z * (p : 𝕎) ^ k)
        (⟨(p : 𝕎) ^ k, k, rfl⟩ : Submonoid.powers (p : 𝕎)) =
        IsLocalization.mk' 𝕃 x (⟨(p : 𝕎) ^ k, k, rfl⟩ : Submonoid.powers (p : 𝕎)) +
          algebraMap 𝕎 𝕃 z := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, add_mul, IsLocalization.mk'_spec, map_add, map_mul]
    refine ⟨w + z, ?_⟩
    change _ = Submodule.mkQ _ (IsLocalization.mk' 𝕃 (x + z * (p : 𝕎) ^ k) _)
    rw [e, map_add, map_add, map_add]
    exact congrArg (· + _) hw
  let _ : TopologicalSpace (AdicCompletion 𝕀 𝕃) := BDeRhamPlus.canonicalTopology O p
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  have hc : Continuous[BDeRhamPlus.canonicalTopology O p, BDeRhamPlus.canonicalStageTopology O p n]
      (fun x : BDeRhamPlus O p => (x : AdicCompletion 𝕀 𝕃).val n) :=
    (continuous_apply n).comp continuous_induced_dom
  exact hT.preimage hc

/-- `Fil^1 B_dR⁺ = ker θ` is not open for the canonical topology when `O[1/p] ≠ 0`: the canonical
topology is strictly coarser than the valuation topology of `B_dR⁺`, for which `Fil^1` is open.
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem not_isOpen_fil_one_canonicalTopology [Nontrivial (Localization.Away (p : O))] :
    ¬IsOpen[BDeRhamPlus.canonicalTopology O p] (BDeRhamPlus.fil O p 1 : Set (BDeRhamPlus O p)) := by
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  intro h
  obtain ⟨n, hn⟩ := ((tendsto_pow_canonicalTopology O p).eventually_mem
    (h.mem_nhds (zero_mem _))).exists
  change AdicCompletion.evalₐ 𝕀 1 ((p : AdicCompletion 𝕀 𝕃) ^ n) = 0 at hn
  rw [map_pow, map_natCast, ← map_natCast (Ideal.Quotient.mk (𝕀 ^ 1)), ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, pow_one, RingHom.mem_ker, map_pow, map_natCast] at hn
  have hu := IsLocalization.Away.algebraMap_isUnit (p : O) (S := Localization.Away (p : O))
  rw [map_natCast] at hu
  exact (hu.pow n).ne_zero hn

set_option quotPrecheck false in
local notation "𝕊" => Submonoid.closure (AdicCompletion.of 𝕀 𝕃 '' {a | 𝕀 = Ideal.span {a}})
set_option quotPrecheck false in
local notation "𝔹" => Localization (M := BDeRhamPlus O p) 𝕊

/-- For every denominator `s`, `b ↦ b/s` is continuous from `B_dR⁺` to `B_dR` (false for the
topology coinduced from `B_dR⁺ ⊆ B_dR` alone, in which `B_dR⁺` is open).
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem continuous_mk_canonicalTopology (s : 𝕊) :
    Continuous[BDeRhamPlus.canonicalTopology O p, BDeRham.canonicalTopology O p]
      (fun b : BDeRhamPlus O p => (Localization.mk (M := BDeRhamPlus O p) b s : 𝔹)) := by
  let _ := BDeRhamPlus.canonicalTopology O p
  exact continuous_le_rng (le_iSup (fun s : 𝕊 => AddGroupTopology.coinduced
    (fun b : BDeRhamPlus O p => (Localization.mk (M := BDeRhamPlus O p) b s : 𝔹))) s)
      (AddGroupTopology.coinduced_continuous _)

/-- `B_dR⁺ → B_dR` is continuous for the canonical topologies.
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem continuous_algebraMap_canonicalTopology :
    Continuous[BDeRhamPlus.canonicalTopology O p, BDeRham.canonicalTopology O p]
      (algebraMap (BDeRhamPlus O p) 𝔹) := by
  let _ : TopologicalSpace (BDeRhamPlus O p) := BDeRhamPlus.canonicalTopology O p
  let _ : TopologicalSpace 𝔹 := BDeRham.canonicalTopology O p
  exact (continuous_mk_canonicalTopology O p 1).congr fun b => Localization.mk_one_eq_algebraMap b

/-- `B_dR` is a topological additive group for the canonical topology. For the inductive limit of the
bare topological spaces `s⁻¹ B_dR⁺` addition is not continuous when `O = O_C`.
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem isTopologicalAddGroup_canonicalTopology :
    @IsTopologicalAddGroup 𝔹 (BDeRham.canonicalTopology O p) _ :=
  AddGroupTopology.toIsTopologicalAddGroup _

/-- The universal property of the inductive limit: an additive map `f` from `B_dR` to a topological
group is continuous if and only if `b ↦ f(b/s)` is continuous on `B_dR⁺` for every denominator `s`.
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem continuous_iff_canonicalTopology {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : 𝔹 →+ A) :
    Continuous[BDeRham.canonicalTopology O p, _] f ↔ ∀ s : 𝕊,
      Continuous[BDeRhamPlus.canonicalTopology O p, _]
        fun b : BDeRhamPlus O p => f (Localization.mk (M := BDeRhamPlus O p) b s) := by
  let _ := BDeRhamPlus.canonicalTopology O p
  let _ := BDeRham.canonicalTopology O p
  refine ⟨fun h s => h.comp (continuous_mk_canonicalTopology O p s), fun h => ?_⟩
  let T : AddGroupTopology 𝔹 :=
    { toTopologicalSpace := .induced f inferInstance
      toIsTopologicalAddGroup := topologicalAddGroup_induced f }
  have hT : (⨆ s : 𝕊, AddGroupTopology.coinduced
      (fun b : BDeRhamPlus O p => (Localization.mk (M := BDeRhamPlus O p) b s : 𝔹))) ≤ T :=
    iSup_le fun s => sInf_le (continuous_iff_coinduced_le.1 (continuous_induced_rng.2 (h s)))
  exact continuous_iff_le_induced.2 hT

/-- For the ring `O` of integers of `ℂ_p`, `{0}` is closed in `B_dR` for the canonical topology.
Catalogue: nt-def-canonical-topology-on-b-dr. -/
theorem isClosed_zero_canonicalTopology (p : ℕ) [Fact p.Prime] :
    IsClosed[BDeRham.canonicalTopology (ComplementaryLemmas.PadicComplexIntegers.Integers p) p]
      ({0} : Set (ComplementaryLemmas.DeRhamTopology.B (ComplementaryLemmas.PadicComplexIntegers.Integers p) p)) :=
  ComplementaryLemmas.DeRhamTopology.isClosed_zero_integers p

end PeriodRingTopology

section LinearTopology

open scoped PowerSeries.WithPiTopology

variable {F R : Type*} [Field F] [TopologicalSpace F] [CommRing R] (ι : LaurentSeries F →+* R)

/-- The constants `F → F[[t]]`, `c ↦ ι(c)`, are continuous for `τ_can` (false for the `t`-adic
topology, which induces the discrete topology on the constants, when `F` is not discrete).
Catalogue: nt-def-the-linear-canonical-topology-on-k-infty-t. -/
theorem continuous_C_linearTopology :
    Continuous[_, LaurentSeries.powerSeriesRange.linearTopology ι]
      (fun c : F => (ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict (PowerSeries.C c)) := by
  let _ : TopologicalSpace (ι.comp (HahnSeries.ofPowerSeries ℤ F)).range :=
    LaurentSeries.powerSeriesRange.linearTopology ι
  let _ : TopologicalSpace (LaurentSeries.powerSeriesRange ι) :=
    LaurentSeries.powerSeriesRange.linearTopology ι
  exact continuous_coinduced_rng.comp PowerSeries.WithPiTopology.continuous_C

/-- The ideal `(t) = t F[[t]]` is not open for `τ_can` when `F` is not discrete and `R ≠ 0`
(it is open for the `t`-adic topology `τ_dR`).
Catalogue: nt-def-the-linear-canonical-topology-on-k-infty-t. -/
theorem not_isOpen_span_t_linearTopology [Nontrivial R] (hF : ¬IsOpen ({0} : Set F)) :
    ¬IsOpen[LaurentSeries.powerSeriesRange.linearTopology ι]
      ((ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict ''
        {f | PowerSeries.constantCoeff f = 0}) := by
  intro h
  have hinj : Function.Injective (ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict :=
    fun f g e => HahnSeries.ofPowerSeries_injective (ι.injective (congrArg Subtype.val e))
  have h' := isOpen_coinduced.1 h
  refine hF ?_
  convert h'.preimage PowerSeries.WithPiTopology.continuous_C using 1
  ext c
  simp only [Set.mem_singleton_iff, Set.mem_preimage]
  constructor
  · rintro rfl
    exact ⟨PowerSeries.C 0, PowerSeries.constantCoeff_C (0 : F), rfl⟩
  · rintro ⟨f, hf, e⟩
    rw [hinj e] at hf
    exact (PowerSeries.constantCoeff_C c).symm.trans hf

/-- Each coefficient map `F[[t]] → F`, `ι(f) ↦ coeff n f`, is continuous for `τ_can` when `R ≠ 0`
(false for the indiscrete topology when `F` is T1 with two points).
Catalogue: nt-def-the-linear-canonical-topology-on-k-infty-t. -/
theorem coeff_continuous_linearTopology [Nontrivial R] (n : ℕ) :
    ∃ c : LaurentSeries.powerSeriesRange ι → F,
      Continuous[LaurentSeries.powerSeriesRange.linearTopology ι, _] c ∧
        ∀ f, c ((ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict f) =
          PowerSeries.coeff n f := by
  have hinj : Function.Injective (ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict :=
    fun f g e => HahnSeries.ofPowerSeries_injective (ι.injective (congrArg Subtype.val e))
  have hsurj := (ι.comp (HahnSeries.ofPowerSeries ℤ F)).rangeRestrict_surjective
  let g := Function.surjInv hsurj
  refine ⟨fun x => PowerSeries.coeff n (g x), ?_, fun f => ?_⟩
  · refine continuous_coinduced_dom.2 ((PowerSeries.WithPiTopology.continuous_coeff F n).congr
      fun f => ?_)
    exact congrArg _ (hinj (Function.surjInv_eq hsurj _)).symm
  · exact congrArg _ (hinj (Function.surjInv_eq hsurj _))

end LinearTopology

end
