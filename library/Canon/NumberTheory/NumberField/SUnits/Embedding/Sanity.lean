import Canon.NumberTheory.NumberField.SUnits.Embedding

noncomputable section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain NumberField.InfinitePlace NumberField.mixedEmbedding

namespace NumberField.Place

variable {K : Type*} [Field K] [NumberField K] (S : Set (Place K))

/-- `N a = |N_{K/ℚ}(a)|` at `a = 2`: the norm of `K_ℝ` at the image of `2` is `2^n`,
`n = [K : ℚ]`. -/
theorem mixedEmbedding_norm_two :
    mixedEmbedding.norm (mixedEmbedding K 2) = 2 ^ Module.finrank ℚ K := by
  rw [mixedEmbedding.norm_eq_norm, ← map_ofNat (algebraMap ℚ K) 2, Algebra.norm_algebraMap]
  simp

/-- For an `S`-unit `a`, the norm (`mixedEmbedding.norm`) of the first component of `ι_S(a)`
equals the absolute norm of the fractional ideal given by the second component,
`ι_S(a)₂ = 𝒪a`. -/
theorem norm_sUnitEmbedding_fst (x : sUnits S) :
    mixedEmbedding.norm ((sUnitEmbedding S x).1 : mixedSpace K) =
      ((FractionalIdeal.absNorm ((sUnitEmbedding S x).2 : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
  simp [sUnitEmbedding]

/-- `ι_S` is injective. -/
theorem sUnitEmbedding_injective : Function.Injective (sUnitEmbedding S) := fun x y h =>
  Subtype.ext (Units.ext (mixedEmbedding_injective K (by
    simpa [sUnitEmbedding] using congrArg (fun z => (z.1 : mixedSpace K)) h)))

/-- `−1` is an `S`-unit for every `S`. -/
theorem neg_one_mem_sUnits : (-1 : Kˣ) ∈ sUnits S := fun p _ => by
  rw [normalizedAbs_apply, Units.val_neg, Units.val_one, AbsoluteValue.map_neg, map_one, one_pow]

/-- The degenerate case `ι_S(−1) = (−1, 𝒪)`: the torsion unit `−1` goes to `−1` in `K_ℝ^×` and to
the unit ideal. -/
theorem sUnitEmbedding_neg_one : sUnitEmbedding S ⟨-1, neg_one_mem_sUnits S⟩ = (-1, 1) := by
  refine Prod.ext (Units.ext ?_) ?_
  · show mixedEmbedding K ((-1 : Kˣ) : K) = ((-1 : (mixedSpace K)ˣ) : mixedSpace K)
    rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, map_neg, map_one]
  · show toPrincipalIdeal (𝓞 K) K (-1) = 1
    rw [toPrincipalIdeal_eq_iff, Units.val_neg, Units.val_one, Units.val_one,
      ← FractionalIdeal.spanSingleton_one, FractionalIdeal.spanSingleton_eq_spanSingleton]
    exact ⟨-1, by rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, neg_neg]⟩

/-- `(2, 𝒪) ∉ V_S`: `N 2 = 2^n ≠ 1 = 𝔑𝒪`. -/
theorem two_one_notMem_vGroup :
    (Units.map (mixedEmbedding K).toMonoidHom (Units.mk0 (2 : K) two_ne_zero), 1) ∉ vGroup S := by
  intro h
  have h' : mixedEmbedding.norm (mixedEmbedding K 2) =
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) :=
    (Subgroup.mem_inf.mp h).2
  rw [mixedEmbedding_norm_two, map_one, Rat.cast_one] at h'
  exact (one_lt_pow₀ one_lt_two Module.finrank_pos.ne').ne' h'

/-- `ι_S(a) ∈ V_S` for every `S`-unit `a` whose ideal `𝒪a` lies in `I_S`. -/
theorem sUnitEmbedding_mem_vGroup (x : sUnits S)
    (hx : (sUnitEmbedding S x).2 ∈ sFractionalIdeals S) : sUnitEmbedding S x ∈ vGroup S :=
  Subgroup.mem_inf.mpr ⟨hx, norm_sUnitEmbedding_fst S x⟩

/-- The pair `(u, 𝒪)` of a unit `u` of `𝓞 K`. -/
def unitPair (u : (𝓞 K)ˣ) : (mixedSpace K)ˣ × (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  (Units.map ((mixedEmbedding K).comp (algebraMap (𝓞 K) K)).toMonoidHom u, 1)

/-- `(u, 𝒪) ∈ V_S` for a unit `u` of `𝓞 K`. -/
theorem unitPair_mem_vGroup (u : (𝓞 K)ˣ) : unitPair u ∈ vGroup S :=
  Subgroup.mem_inf.mpr ⟨by
    show (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ sFractionalIdeals S
    exact one_mem _, by
    show mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K u)) =
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)
    rw [map_one, Rat.cast_one]
    exact mixedEmbedding.norm_unit u⟩

open NumberField.Units.dirichletUnitTheorem in
/-- On a unit `u` of `𝓞 K`, `λ(u, 𝒪)` is Mathlib's logarithmic embedding of `u`. -/
theorem sLogEmbedding_unitPair (u : (𝓞 K)ˣ) :
    (sLogEmbedding S ⟨unitPair u, unitPair_mem_vGroup S u⟩).1 =
      Multiplicative.ofAdd (NumberField.Units.logEmbedding K (Additive.ofMul u)) := by
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
  refine congrArg _ (funext fun w => ?_)
  rw [logEmbedding_component]
  show (mult w.1 : ℝ) * Real.log (normAtPlace w.1 (mixedEmbedding K (algebraMap (𝓞 K) K u))) = _
  rw [normAtPlace_apply]

/-- `(−1, 𝒪) ∈ V_S`. -/
theorem neg_one_mem_vGroup :
    ((-1 : (mixedSpace K)ˣ), (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)) ∈ vGroup S :=
  Subgroup.mem_inf.mpr ⟨by
    show (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ sFractionalIdeals S
    exact one_mem _, by
    show mixedEmbedding.norm ((-1 : (mixedSpace K)ˣ) : mixedSpace K) =
      ((FractionalIdeal.absNorm (1 : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)
    rw [Units.val_neg, Units.val_one, map_one, Rat.cast_one,
      mixedEmbedding.norm_eq_of_normAtPlace_eq (fun w => normAtPlace_neg w 1), map_one]⟩

/-- `λ(−1, 𝒪) = 0`: the torsion element `−1` has trivial logarithmic image. -/
theorem sLogEmbedding_neg_one : sLogEmbedding S ⟨_, neg_one_mem_vGroup S⟩ = 1 := by
  refine Prod.ext ?_ (Subtype.ext rfl)
  show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
  refine congrArg _ (funext fun w => ?_)
  show (mult w.1 : ℝ) * Real.log (normAtPlace w.1 ((-1 : (mixedSpace K)ˣ) : mixedSpace K)) = 0
  rw [Units.val_neg, Units.val_one, normAtPlace_neg, map_one, Real.log_one, mul_zero]

/-- `ord_𝔭 x ≥ 0` for an `S`-unit `x` lying in `𝓞 K`. -/
theorem sUnitValuation_nonneg_of_integral (x : sUnits S) (a : 𝓞 K)
    (ha : ((x : Kˣ) : K) = algebraMap (𝓞 K) K a) (v : finitePrimes S) :
    0 ≤ sUnitValuation S (Additive.ofMul x) v := by
  show 0 ≤ -WithZero.log (v.1.valuation K ((x : Kˣ) : K))
  rw [neg_nonneg, WithZero.log_le_iff_le_exp ((v.1.valuation K).ne_zero_iff.mpr (Units.ne_zero _)),
    WithZero.exp_zero, ha]
  exact v.1.valuation_le_one a

/-- The class map sends the basis vector `e_𝔭` to the ideal class of `𝔭`. -/
theorem exponentsToClassGroup_single [Finite (finitePrimes S)] [DecidableEq (finitePrimes S)]
    (v : finitePrimes S) (hv : v.1.asIdeal ∈ (Ideal (𝓞 K))⁰) :
    exponentsToClassGroup S (Pi.single v 1) =
      Additive.ofMul (ClassGroup.mk0 ⟨v.1.asIdeal, hv⟩) := by
  simp [exponentsToClassGroup, Finsupp.linearEquivFunOnFinite_symm_single]

/-- `𝒪^* = K_{S∞} → K_S` is injective (exactness at `𝒪^*`). -/
theorem unitsToSUnits_injective (hS : archimedean K ⊆ S) : Function.Injective (unitsToSUnits hS) :=
  Subgroup.inclusion_injective _

/-- The degenerate case `S = S∞`: no finite prime has its place in `S∞`, so `ℤ^{S∞−S∞} = ℤ^∅`. -/
theorem finitePrimes_archimedean : finitePrimes (archimedean K) = ∅ := by
  simp only [finitePrimes, archimedean]
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro p hp hpv
  obtain ⟨w, hw⟩ := (isInfinitePlace_iff _).1 hp
  have key : w.val ((2 : ℕ) : K) = (FinitePlace.mk v).val ((2 : ℕ) : K) :=
    congrArg (fun f : AbsoluteValue K ℝ => f ((2 : ℕ) : K)) (hw.trans hpv)
  have h1 : w.val ((2 : ℕ) : K) = 2 := by exact_mod_cast w.map_natCast 2
  have h2 : (FinitePlace.mk v).val ((2 : ℕ) : K) ≤ 1 := by
    show (FinitePlace.mk v) ((2 : ℕ) : K) ≤ 1
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
    apply NumberField.HeightOneSpectrum.adicAbv_natCast_le_one
  linarith

variable {S} {ι : Type*} (g : ι → sUnits S)

/-- The unit group output from generators lies in the kernel of the valuation map. -/
theorem sUnitValuation_eq_zero_of_mem_unitGroupOfGenerators {x : Additive (sUnits S)}
    (hx : x ∈ unitGroupOfGenerators g) : sUnitValuation S x = 0 := by
  obtain ⟨m, hm, rfl⟩ := AddSubgroup.mem_map.mp hx
  exact AddMonoidHom.mem_ker.mp hm

/-- The empty family of generators outputs the trivial unit group. -/
theorem unitGroupOfGenerators_empty (g : Empty → sUnits S) : unitGroupOfGenerators g = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨m, -, rfl⟩ := AddSubgroup.mem_map.mp hx
  rw [Subsingleton.elim m 0, map_zero]
  exact zero_mem _

/-- The relation matrix sends the `i`-th basis vector to the valuation vector of `g i`. -/
theorem sUnitRelationMap_single (i : ι) :
    sUnitRelationMap g (Finsupp.single i 1) = sUnitValuation S (Additive.ofMul (g i)) := by
  simp [sUnitRelationMap, Finsupp.linearCombination_single]

/-- Before any draw, `H` is trivial. -/
theorem drawnSubgroup_zero (ρ : ℕ → sUnits S) : drawnSubgroup ρ 0 = ⊥ :=
  Subgroup.closure_eq_bot_iff.mpr fun _ ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)

/-- The `j`-th draw lies in `H` after `n > j` draws. -/
theorem mem_drawnSubgroup (ρ : ℕ → sUnits S) {j n : ℕ} (hj : j < n) : ρ j ∈ drawnSubgroup ρ n :=
  Subgroup.subset_closure ⟨j, hj, rfl⟩

variable (S)

/-- For `H = K_S`, `φ` has the image of the full valuation map, so `coker φ` is the true
cokernel. -/
theorem valuationOn_top_range : (valuationOn S ⊤).range = (sUnitValuation S).range := by
  ext y
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hy
    exact AddMonoidHom.mem_range.mpr ⟨MonoidHom.toAdditive (⊤ : Subgroup (sUnits S)).subtype x, rfl⟩
  · intro hy
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp hy
    exact AddMonoidHom.mem_range.mpr ⟨Additive.ofMul ⟨x.toMul, Subgroup.mem_top _⟩, rfl⟩

variable (H : Subgroup (sUnits S))

/-- `ker φ → 𝒪^*` is injective (exactness at `ker φ`). -/
theorem conjecturedUnitsToUnits_injective : Function.Injective (conjecturedUnitsToUnits S H) := by
  intro x y hxy
  have h1 : ((Additive.toMul x.1 : H) : sUnits S) = (Additive.toMul y.1 : H) :=
    Subtype.ext (congrArg (fun z => ((Additive.toMul z : sUnits (archimedean K)) : Kˣ)) hxy)
  exact Subtype.ext (Additive.toMul.injective (Subtype.ext h1))

/-- The composite `ker φ → 𝒪^* → K_S/H` is zero. -/
theorem unitsToQuotient_conjecturedUnitsToUnits (hS : archimedean K ⊆ S)
    (x : (valuationOn S H).ker) : unitsToQuotient S H hS (conjecturedUnitsToUnits S H x) = 0 := by
  rw [unitsToQuotient, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]
  exact (Additive.toMul x.1).2

/-- The composite `coker φ → Cl 𝒪 → Cl 𝒪/C_S` is zero. -/
theorem classGroupToQuotient_cokernelToClassGroup [Finite (finitePrimes S)]
    (h : ∀ x, exponentsToClassGroup S (sUnitValuation S x) = 0) (y : conjecturedClassGroup S H) :
    classGroupToQuotient S (cokernelToClassGroup S H h y) = 0 := by
  refine QuotientAddGroup.induction_on y fun z => ?_
  rw [classGroupToQuotient, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddMonoidHom.mem_range.mpr ⟨z, rfl⟩

/-- The degenerate case `S = S∞`: `C_{S∞}` is trivial, so `Cl 𝒪 → Cl 𝒪/C_{S∞}` is injective. -/
theorem classGroupToQuotient_archimedean_injective [Finite (finitePrimes (archimedean K))] :
    Function.Injective (classGroupToQuotient (archimedean K)) := by
  have : IsEmpty (finitePrimes (archimedean K)) :=
    Set.isEmpty_coe_sort.mpr finitePrimes_archimedean
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  rw [classGroupToQuotient, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hx
  rw [Subsingleton.elim y 0, map_zero]

/-- The composite `𝒪^* → K_S/H → coker φ` is zero: a unit has `ord_𝔭 = 0` at every finite `𝔭`. -/
theorem quotientToCokernel_unitsToQuotient (hS : archimedean K ⊆ S)
    (u : Additive (sUnits (archimedean K))) :
    quotientToCokernel S H (unitsToQuotient S H hS u) = 0 := by
  have h : sUnitValuation S (MonoidHom.toAdditive (unitsToSUnits hS) u) = 0 := by
    funext v
    obtain ⟨p, -, hpv⟩ := v.2
    have hp : p ∉ archimedean K := fun hp => by
      have hv : v.1 ∈ finitePrimes (archimedean K) := ⟨p, hp, hpv⟩
      rw [finitePrimes_archimedean] at hv
      exact hv
    have h1 := mem_sUnits.mp u.toMul.2 p hp
    rw [normalizedAbs_apply, dif_neg (show ¬IsInfinitePlace p.1 from hp), pow_one, hpv] at h1
    change FinitePlace.mk v.1 (((u.toMul : sUnits (archimedean K)) : Kˣ) : K) = 1 at h1
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_eq_one,
      WithZeroMulInt.toNNReal_eq_one_iff _ _
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.1).ne'] at h1
    show -WithZero.log (v.1.valuation K (((u.toMul : sUnits (archimedean K)) : Kˣ) : K)) = 0
    rw [h1, WithZero.log_one, neg_zero]
  show (QuotientAddGroup.mk (sUnitValuation S (MonoidHom.toAdditive (unitsToSUnits hS) u)) :
    conjecturedClassGroup S H) = 0
  rw [h, QuotientAddGroup.mk_zero]

end NumberField.Place

end
