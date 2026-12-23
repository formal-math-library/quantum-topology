/-
The quotient of a Cohen-Macaulay local ring by a regular non-unit is Cohen-Macaulay.
-/
import Canon.Lemmas.RingTheory.CohenMacaulay.Defs
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Quotients of Cohen-Macaulay local rings by regular elements

Let `R` be a Noetherian local ring. By the theorem of Rees, a finite module `M` has a regular
sequence of `n` non-units if and only if `Ext^i(k, M) = 0` for `i < n`, where `k` is the residue
field. The long exact sequence of `0 → M → M → M / x M → 0` for an `M`-regular non-unit `x` then
gives a regular sequence of `n` non-units on `M / x M` from one of `n + 1` non-units on `M`.
Since the dimension drops by one, the quotient of a Cohen-Macaulay local ring by a regular
non-unit is Cohen-Macaulay.

* `IsLocalRing.exists_isRegular_quotSMulTop`: the regular sequence on `M / x M`.
* `IsCohenMacaulayLocalRing.quotient_span_singleton`: `R / (x)` is Cohen-Macaulay.
-/

universe v u

open IsLocalRing RingTheory.Sequence CategoryTheory Abelian Pointwise

/-- Over a Noetherian local ring, let the finite module `M` have a regular sequence of non-units
of length `n + 1` and let `x` be an `M`-regular non-unit. Then `M / x M` has a regular sequence
of non-units of length `n`. -/
theorem IsLocalRing.exists_isRegular_quotSMulTop {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] {rs : List R} (hrs : IsRegular M rs)
    (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R) {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) :
    ∃ rs' : List R, rs'.length = rs.length - 1 ∧ (∀ r ∈ rs', r ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) rs' := by
  have hM : Nontrivial M := hrs.nontrivial
  have hQ : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  have hlt : ∀ (L : Type v) [AddCommGroup L] [Module R L] [Module.Finite R L] [Nontrivial L],
      maximalIdeal R • (⊤ : Submodule R L) < ⊤ := fun L _ _ _ _ =>
    lt_top_iff_ne_top.2 (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm
  -- the residue field, as a module
  let N : ModuleCat.{v} R := ModuleCat.of R (Shrink.{v} (R ⧸ maximalIdeal R))
  have hsupp : Module.support R N = PrimeSpectrum.zeroLocus (maximalIdeal R) := by
    rw [(Shrink.linearEquiv R _).support_eq, Module.support_eq_zeroLocus,
      Ideal.annihilator_quotient]
  -- the vanishing of `Ext` into `M`, and hence into `M / x M`
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal R) N hsupp.subset
    (ModuleCat.of R M) (hlt M) rs hmem hrs
  have hext' : ∀ i < rs.length - 1,
      Subsingleton (Ext N (ModuleCat.of R (QuotSMulTop x M)) i) := by
    intro i hi
    have zero1 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext i (by omega))
    have zero2 := AddCommGrpCat.isZero_of_iff_subsingleton.mpr (hext (i + 1) (by omega))
    exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
      ((Ext.covariant_sequence_exact₃' N
        (IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) hreg)) i (i + 1) rfl)
      (zero1.eq_zero_of_src _) (zero2.eq_zero_of_tgt _)
  exact ModuleCat.exists_isRegular_of_exists_subsingleton_ext (maximalIdeal R) (rs.length - 1)
    (ModuleCat.of R (QuotSMulTop x M)) (hlt (QuotSMulTop x M)) N hsupp hext'

/-- **The quotient of a Cohen-Macaulay local ring by a regular non-unit is Cohen-Macaulay.** -/
theorem IsCohenMacaulayLocalRing.quotient_span_singleton {R : Type*} [CommRing R]
    (h : IsCohenMacaulayLocalRing R) {x : R} (hx : ¬ IsUnit x) (hreg : IsSMulRegular R x) :
    IsCohenMacaulayLocalRing (R ⧸ Ideal.span {x}) := by
  obtain ⟨hloc, hnoeth, rs, hrs, hunit, hlen⟩ := h
  have hxm : x ∈ maximalIdeal R := (mem_maximalIdeal x).2 hx
  have hne : Ideal.span {x} ≠ ⊤ := fun h => hx (Ideal.span_singleton_eq_top.1 h)
  have hnt : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.2 hne
  have hloc' : IsLocalRing (R ⧸ Ideal.span {x}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hhom : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  -- a regular sequence on the `R`-module `R / x R`
  obtain ⟨rs', hlen', hmem', hrs'⟩ := IsLocalRing.exists_isRegular_quotSMulTop hrs
    (fun r hr => (mem_maximalIdeal r).2 (hunit r hr)) hxm hreg
  have hxtop : x • (⊤ : Submodule R R) = Ideal.span {x} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  have h1 : IsWeaklyRegular (R ⧸ Ideal.span {x}) rs' :=
    ((Submodule.quotEquivOfEq _ _ hxtop).isWeaklyRegular_congr rs').1 hrs'.toIsWeaklyRegular
  have hmem'' : ∀ r ∈ rs'.map (Ideal.Quotient.mk (Ideal.span {x})),
      r ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
    intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
    exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal a).1 (hmem' a ha) (hu.of_map)
  have h2 : IsRegular (R ⧸ Ideal.span {x}) (rs'.map (Ideal.Quotient.mk (Ideal.span {x}))) :=
    IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ hmem''
      ((isWeaklyRegular_map_algebraMap_iff (R ⧸ Ideal.span {x}) _ rs').2 h1)
  refine ⟨hloc', inferInstance, _, h2, fun r hr => (mem_maximalIdeal r).1 (hmem'' r hr), ?_⟩
  -- the dimension drops by one
  have hdim := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hreg hxm
  rw [← hlen] at hdim
  rw [List.length_map, hlen']
  have hbot : ringKrullDim (R ⧸ Ideal.span {x}) ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1 hbot
  rw [← hd] at hdim ⊢
  have h3 : d + 1 = (rs.length : ℕ∞) := by exact_mod_cast hdim
  have h4 : d = ((rs.length - 1 : ℕ) : ℕ∞) := by
    cases d with
    | top => simp at h3
    | coe d =>
      have : d + 1 = rs.length := by exact_mod_cast h3
      rw [← this]
      simp
  rw [h4]
  rfl
