import Canon.NumberTheory.PAdicHodge.Breuil.Classification
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.WittVector.Compare
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section

open CategoryTheory WithConv TensorProduct

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k]

/-- The `φ_𝔖`-semilinear map `g ↦ f · φ_𝔖(g)` on `𝔖`. -/
abbrev BreuilKisinRing.twistFrobenius (f : BreuilKisinRing p k) :
    BreuilKisinRing p k →ₛₗ[BreuilKisinRing.frobenius p k] BreuilKisinRing p k where
  toFun g := f * BreuilKisinRing.frobenius p k g
  map_add' g h := by rw [map_add, mul_add]
  map_smul' a g := by
    show f * BreuilKisinRing.frobenius p k (a * g) = BreuilKisinRing.frobenius p k a * _
    rw [map_mul, mul_left_comm]

/-- The zero object of `Mod^{φ,tor}_{/𝔖}`. -/
abbrev TorsionBreuilKisinModule.zero (E : Polynomial (WittVector p k)) :
    TorsionBreuilKisinModule p k E where
  carrier := PUnit
  finite := ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  exists_pow_smul_eq_zero := ⟨0, fun _ => Subsingleton.elim _ _⟩
  projectiveDimension_le := by
    have := (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of (BreuilKisinRing p k) PUnit.{u + 1})).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 2 (by norm_num)
  phi := 0
  injective_linearization := fun x y _ => by
    have key : ∀ z : (ModuleCat.extendScalars (BreuilKisinRing.frobenius p k)).obj
        (ModuleCat.of (BreuilKisinRing p k) PUnit.{u + 1}), z = 0 := fun z => by
      refine TensorProduct.induction_on z rfl (fun s m => ?_) fun a b ha hb => ?_
      · rw [Subsingleton.elim m 0]
        exact TensorProduct.tmul_zero _ _
      · rw [ha, hb]
        exact add_zero _
    rw [key x, key y]
  exists_hasEHeightLE := ⟨0, fun m => by
    rw [Subsingleton.elim (Polynomial.aeval _ E ^ 0 • m) 0]
    exact Submodule.zero_mem _⟩

/-- The zero object of `Rep^tor(Γ)`. -/
abbrev PadicIntTorsionRep.zero (Γ : Type) [Group Γ] [TopologicalSpace Γ] :
    PadicIntTorsionRep p Γ := by
  refine ⟨FDRep.of (Representation.trivial ℤ_[p] Γ PUnit), ?_, ?_⟩
  · change Finite PUnit
    infer_instance
  · unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
    exact @continuous_of_const _ _ (_) (_) _ fun _ _ => Subsingleton.elim _ _

/-- The ideal `p𝔖` of `𝔖 = W(𝔽_p)[[u]]`. -/
abbrev BreuilKisinRing.pIdeal : Ideal (BreuilKisinRing p (ZMod p)) :=
  Ideal.span {(p : BreuilKisinRing p (ZMod p))}

/-- The Eisenstein polynomial `E = u - 2` of `K = ℚ_2` over `W(𝔽_2) = ℤ_2`. -/
abbrev BreuilKisinRing.eisensteinTwo : Polynomial (WittVector 2 (ZMod 2)) :=
  Polynomial.X - Polynomial.C 2

open BreuilKisinRing (pIdeal eisensteinTwo)

/-- Reduction of coefficients modulo `2`, `𝔖 = W(𝔽_2)[[u]] → 𝔽_2[[u]]`. -/
abbrev BreuilKisinRing.reduceTwo : BreuilKisinRing 2 (ZMod 2) →+* PowerSeries (ZMod 2) :=
  PowerSeries.map (PadicInt.toZMod.comp (WittVector.equiv 2).toRingHom)

/-- The image of `u^j 𝔖` in `𝔽_2[[u]] = 𝔖/2𝔖`, as an `𝔖`-submodule. -/
abbrev BreuilKisinRing.uPowSubmodule (j : ℕ) :
    Submodule (BreuilKisinRing 2 (ZMod 2)) (BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) :=
  Submodule.map (pIdeal 2).mkQ ((Ideal.span {(PowerSeries.X : PowerSeries (ZMod 2)) ^ j}).comap
    BreuilKisinRing.reduceTwo)

/-- `𝔽_2 = ℤ_2/2ℤ_2 ≅ ZMod 2`. -/
abbrev PadicIntTorsionRep.quotTwoEquiv : ℤ_[2] ⧸ Ideal.span {((2 : ℕ) : ℤ_[2])} ≃+* ZMod 2 :=
  (Ideal.quotEquivOfEq (PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p).symm).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective PadicInt.toZMod))

/-- `𝔽_2` with the trivial action of `G_{ℚ_2}`, an object of `Rep^tor(G_{ℚ_2})`. -/
abbrev PadicIntTorsionRep.trivModTwo : PadicIntTorsionRep 2 Gal(AlgebraicClosure ℚ_[2]/ℚ_[2]) :=
  ⟨FDRep.of (Representation.trivial ℤ_[2] Gal(AlgebraicClosure ℚ_[2]/ℚ_[2])
    (ℤ_[2] ⧸ Ideal.span {((2 : ℕ) : ℤ_[2])})),
    Finite.of_equiv _ PadicIntTorsionRep.quotTwoEquiv.symm.toEquiv, by
      unfold Representation.IsContinuousLinear Representation.IsJointlyContinuous
      exact @continuous_snd _ _ _ (moduleTopology ℤ_[2] _)⟩

/-- The sign character `C_2 → ℚ̄_2^×` of `C_2 = Multiplicative (ZMod 2)`. -/
abbrev PadicIntTorsionRep.signChar : Multiplicative (ZMod 2) →* AlgebraicClosure ℚ_[2] where
  toFun m := (-1) ^ (Multiplicative.toAdd m).val
  map_one' := pow_zero _
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- `x ↦ x(g)` at the generator `g` of `C_2`, on `μ_2(ℚ̄_2) = Alg(ℤ_2[C_2], ℚ̄_2)`. -/
abbrev PadicIntTorsionRep.genValue (w : Additive (WithConv
    (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]] AlgebraicClosure ℚ_[2]))) :
    AlgebraicClosure ℚ_[2] :=
  (Additive.toMul w) (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1)

/-- The sign character `C_2 → ℤ_2^×`. -/
abbrev PadicIntTorsionRep.signCharInt : Multiplicative (ZMod 2) →* ℤ_[2] where
  toFun m := (-1) ^ (Multiplicative.toAdd m).val
  map_one' := pow_zero _
  map_mul' a b := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- `p ≠ 0` in `𝔖 = W(𝔽_p)[[u]]`. -/
theorem BreuilKisinRing.natCast_ne_zero : (p : BreuilKisinRing p (ZMod p)) ≠ 0 := by
  intro h
  have h2 := congrArg (PowerSeries.constantCoeff (R := WittVector p (ZMod p))) h
  rw [map_natCast, map_zero] at h2
  have h3 := congrArg (WittVector.equiv (p := p)) h2
  rw [map_natCast, map_zero] at h3
  exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero h3

/-- `p𝔖` is stable under `φ_𝔖` (`φ_𝔖(p) = p`). -/
theorem BreuilKisinRing.pIdeal_le_comap :
    pIdeal p ≤ (pIdeal p).comap (BreuilKisinRing.frobenius p (ZMod p)) := by
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
  exact Ideal.subset_span rfl

/-- `𝔖/p𝔖` has projective dimension `≤ 1` over `𝔖`, from `0 → 𝔖 --p--> 𝔖 → 𝔖/p𝔖 → 0`. -/
theorem BreuilKisinRing.hasProjectiveDimensionLE :
    HasProjectiveDimensionLE
      (ModuleCat.of (BreuilKisinRing p (ZMod p)) (BreuilKisinRing p (ZMod p) ⧸ pIdeal p)) 1 := by
  let S : ShortComplex (ModuleCat (BreuilKisinRing p (ZMod p))) :=
    ShortComplex.moduleCatMk
      (LinearMap.mulLeft (BreuilKisinRing p (ZMod p)) (p : BreuilKisinRing p (ZMod p)))
      (pIdeal p).mkQ
      (by
        ext
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
          LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
        exact ⟨t, ht.symm⟩
      mono_f := (ModuleCat.mono_iff_injective _).2 fun a b h =>
        mul_left_cancel₀ (M₀ := BreuilKisinRing p (ZMod p)) (b := a) (c := b)
          (BreuilKisinRing.natCast_ne_zero p) h
      epi_g := (ModuleCat.epi_iff_surjective _).2 (Submodule.mkQ_surjective _) }
  have : Projective S.X₁ := (IsProjective.iff_projective (R := BreuilKisinRing p (ZMod p))
    (P := BreuilKisinRing p (ZMod p))).1 inferInstance
  have : Projective S.X₂ := (IsProjective.iff_projective (R := BreuilKisinRing p (ZMod p))
    (P := BreuilKisinRing p (ZMod p))).1 inferInstance
  exact hS.hasProjectiveDimensionLT_X₃ 1 inferInstance inferInstance

/-- `φ_𝔖(u) = u^p`. -/
theorem BreuilKisinRing.frobenius_X_eq_X_pow :
    BreuilKisinRing.frobenius p k PowerSeries.X = PowerSeries.X ^ p := by
  rw [BreuilKisinRing.frobenius, RingHom.comp_apply, PowerSeries.map_X]
  exact PowerSeries.expand_X _ _

/-- `u^j` acts injectively on `𝔽_2[[u]] = 𝔖/2𝔖`: `u^j s = 2t` forces `2 ∣ s`. -/
theorem BreuilKisinRing.X_pow_smul_injective (j : ℕ) :
    Function.Injective fun m : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2 =>
      (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • m := by
  intro a b h
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul, ← mul_sub] at h
  rw [Submodule.Quotient.eq]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h
  refine Ideal.mem_span_singleton'.2 ⟨PowerSeries.mk fun n => PowerSeries.coeff (n + j) c, ?_⟩
  ext n
  have hn := congrArg (PowerSeries.coeff (n + j)) hc
  rw [PowerSeries.coeff_X_pow_mul, ← map_natCast (PowerSeries.C (R := WittVector 2 (ZMod 2))),
    mul_comm, PowerSeries.coeff_C_mul] at hn
  rw [← map_natCast (PowerSeries.C (R := WittVector 2 (ZMod 2))), mul_comm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hn]

/-- `E(u)^j = (u - 2)^j` acts on `𝔽_2[[u]] = 𝔖/2𝔖` as `u^j`. -/
theorem BreuilKisinRing.aeval_eisensteinTwo_pow_smul (j : ℕ)
    (m : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) :
    Polynomial.aeval (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) eisensteinTwo ^ j • m =
      (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • m := by
  have h1 : ∀ m : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2,
      Polynomial.aeval (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) eisensteinTwo • m =
        (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) • m := fun m => by
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_ofNat, sub_smul, sub_eq_self,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton_iff.2 Nat.cast_ofNat.symm))
  induction j generalizing m with
  | zero => rw [pow_zero, pow_zero]
  | succ j ih => rw [pow_succ, pow_succ, mul_smul, mul_smul, h1, ih]

/-- `u^j 𝔖 · 𝔽_2[[u]]` lies in `uPowSubmodule j`. -/
theorem BreuilKisinRing.smul_mem_uPowSubmodule (j : ℕ) {r : BreuilKisinRing 2 (ZMod 2)}
    (hr : r ∈ Ideal.span {PowerSeries.X ^ j}) (m : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) :
    r • m ∈ BreuilKisinRing.uPowSubmodule j := by
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul]
  refine Submodule.mem_map_of_mem (f := (pIdeal 2).mkQ) ?_
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  rw [Ideal.mem_comap, smul_eq_mul, map_mul, map_mul, map_pow, PowerSeries.map_X]
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))

/-- `u^i ∉ u^j 𝔽_2[[u]]` for `i < j`. -/
theorem BreuilKisinRing.mk_X_pow_notMem_uPowSubmodule {i j : ℕ} (hij : i < j) :
    (Submodule.Quotient.mk (PowerSeries.X ^ i) : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) ∉
      BreuilKisinRing.uPowSubmodule j := by
  intro h
  obtain ⟨s, hs, hsm⟩ := Submodule.mem_map.1 h
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hsm
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hsm
  have h2 := congrArg BreuilKisinRing.reduceTwo ht
  have hred : BreuilKisinRing.reduceTwo ((2 : ℕ) : BreuilKisinRing 2 (ZMod 2)) = 0 := by
    rw [map_natCast, ← map_natCast (PowerSeries.C (R := ZMod 2)), ZMod.natCast_self, map_zero]
  rw [map_mul, map_sub, hred, mul_zero, map_pow, PowerSeries.map_X, eq_comm, sub_eq_zero] at h2
  rw [Ideal.mem_comap, h2, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff] at hs
  have := hs i hij
  rw [PowerSeries.coeff_X_pow_self] at this
  exact one_ne_zero this

/-- The value at `g` of a convolution product is the product of the values (`g` is group-like). -/
theorem PadicIntTorsionRep.genValue_add (w w' : Additive (WithConv
    (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]] AlgebraicClosure ℚ_[2]))) :
    PadicIntTorsionRep.genValue (w + w') =
      PadicIntTorsionRep.genValue w * PadicIntTorsionRep.genValue w' := by
  show (Additive.toMul w * Additive.toMul w') _ = _
  simp only [AlgHom.convMul_apply, MonoidAlgebra.isGroupLikeElem_single_one,
    IsGroupLikeElem.comul_eq_tmul_self, Algebra.TensorProduct.lift_tmul]

/-- The unit of `μ_2(ℚ̄_2)` takes the value `1` at `g`. -/
theorem PadicIntTorsionRep.genValue_zero : PadicIntTorsionRep.genValue 0 = 1 := by
  show (1 : WithConv (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]]
    AlgebraicClosure ℚ_[2])) _ = 1
  simp only [AlgHom.convOne_apply, MonoidAlgebra.isGroupLikeElem_single_one,
    IsGroupLikeElem.counit_eq_one, map_one]

/-- `x(g)² = x(g²) = 1`, so `x(g) = ±1`. -/
theorem PadicIntTorsionRep.genValue_eq_one_or (w : Additive (WithConv
    (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]] AlgebraicClosure ℚ_[2]))) :
    PadicIntTorsionRep.genValue w = 1 ∨ PadicIntTorsionRep.genValue w = -1 := by
  refine mul_self_eq_one_iff.1 ?_
  show (Additive.toMul w).ofConv _ * (Additive.toMul w).ofConv _ = 1
  rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one,
    show (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) :
      Multiplicative (ZMod 2)) = 1 from rfl, ← MonoidAlgebra.one_def, map_one]

/-- A `ℤ_2`-algebra map `ℤ_2[C_2] → ℚ̄_2` is determined by its value at `g`. -/
theorem PadicIntTorsionRep.genValue_injective {w w' : Additive (WithConv
    (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]] AlgebraicClosure ℚ_[2]))}
    (h : PadicIntTorsionRep.genValue w = PadicIntTorsionRep.genValue w') : w = w' := by
  have hx : (Additive.toMul w).ofConv = (Additive.toMul w').ofConv := by
    refine MonoidAlgebra.algHom_ext (fun (m : Multiplicative (ZMod 2)) => ?_)
      (Subsingleton.elim _ _)
    obtain rfl | rfl : m = 1 ∨ m = Multiplicative.ofAdd 1 := by revert m; decide
    · rw [← MonoidAlgebra.one_def, map_one, map_one]
    · exact h
  exact congrArg (fun f => Additive.ofMul (toConv f)) hx

/-- The sign character takes the value `-1` at `g`. -/
theorem PadicIntTorsionRep.genValue_signChar :
    PadicIntTorsionRep.genValue (Additive.ofMul (toConv (MonoidAlgebra.lift ℤ_[2]
      (AlgebraicClosure ℚ_[2]) (Multiplicative (ZMod 2)) PadicIntTorsionRep.signChar))) = -1 := by
  show MonoidAlgebra.lift ℤ_[2] _ _ PadicIntTorsionRep.signChar (MonoidAlgebra.single _ 1) = -1
  rw [MonoidAlgebra.lift_single, one_smul]
  exact pow_one _

/-- Every element of `ℤ_2[C_2]` is `a + b g`. -/
theorem PadicIntTorsionRep.exists_eq_single_add_single
    (x : MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))) :
    ∃ a b : ℤ_[2],
      x = MonoidAlgebra.single 1 a + MonoidAlgebra.single (Multiplicative.ofAdd 1) b := by
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    obtain rfl | rfl : m = 1 ∨ m = Multiplicative.ofAdd 1 := by revert m; decide
    · exact ⟨1, 0, by rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_zero, add_zero]⟩
    · exact ⟨0, 1, by rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_zero, zero_add]⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [MonoidAlgebra.single_add, MonoidAlgebra.single_add]; abel⟩
  | smul r x hx =>
    obtain ⟨a, b, rfl⟩ := hx
    exact ⟨r * a, r * b, by rw [smul_add, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single,
      smul_eq_mul, smul_eq_mul]⟩

/-- `ℤ_2[C_2]` has no idempotents but `0` and `1`: for `e = a + b g`, the trivial and the sign
character send `e` to `a + b, a - b ∈ {0, 1}`, and `2` is not a unit of `ℤ_2`. -/
theorem PadicIntTorsionRep.eq_zero_or_eq_one_of_isIdempotentElem
    {e : MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2))} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨a, b, rfl⟩ := PadicIntTorsionRep.exists_eq_single_add_single e
  have hA := IsIdempotentElem.iff_eq_zero_or_one.1
    (he.map (MonoidAlgebra.lift ℤ_[2] ℤ_[2] (Multiplicative (ZMod 2)) 1))
  have hB := IsIdempotentElem.iff_eq_zero_or_one.1 (he.map
    (MonoidAlgebra.lift ℤ_[2] ℤ_[2] (Multiplicative (ZMod 2)) PadicIntTorsionRep.signCharInt))
  simp only [map_add, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul,
    mul_one] at hA hB
  have hg : PadicIntTorsionRep.signCharInt (Multiplicative.ofAdd 1) = -1 := pow_one _
  rw [map_one, hg, mul_one, mul_neg_one, ← sub_eq_add_neg] at hB
  have h2 : ¬ IsUnit (2 : ℤ_[2]) := by
    have := PadicInt.p_nonunit (p := 2)
    rwa [Nat.cast_ofNat] at this
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · left
    have ha : 2 * a = 0 := by linear_combination hA + hB
    have hb : 2 * b = 0 := by linear_combination hA - hB
    rw [(mul_eq_zero.1 ha).resolve_left two_ne_zero, (mul_eq_zero.1 hb).resolve_left two_ne_zero,
      MonoidAlgebra.single_zero, MonoidAlgebra.single_zero, add_zero]
  · exact absurd (IsUnit.of_mul_eq_one a (by linear_combination hA + hB)) h2
  · exact absurd (IsUnit.of_mul_eq_one a (by linear_combination hA + hB)) h2
  · right
    have hb : 2 * b = 0 := by linear_combination hA - hB
    have hb' := (mul_eq_zero.1 hb).resolve_left two_ne_zero
    subst hb'
    rw [add_zero] at hA
    rw [MonoidAlgebra.single_zero, add_zero, hA, ← MonoidAlgebra.one_def]

/-- `μ_2 = Spec ℤ_2[C_2]` is connected: a clopen of `Spec R` is `D(e)` for an idempotent `e`. -/
theorem PadicIntTorsionRep.connectedSpace_primeSpectrum :
    ConnectedSpace (PrimeSpectrum (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))) := by
  have : PreconnectedSpace (PrimeSpectrum (MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)))) := by
    refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    rcases PadicIntTorsionRep.eq_zero_or_eq_one_of_isIdempotentElem he with rfl | rfl
    · left
      rw [PrimeSpectrum.basicOpen_zero, TopologicalSpace.Opens.coe_bot]
    · right
      rw [PrimeSpectrum.basicOpen_one, TopologicalSpace.Opens.coe_top]
  exact { toPreconnectedSpace := this, toNonempty := inferInstance }

/-- The Frobenius `φ̄` of `𝔖/p𝔖 = 𝔽_p[[u]]`, induced by `φ_𝔖`. -/
def BreuilKisinRing.phiQuot : (BreuilKisinRing p (ZMod p) ⧸ pIdeal p)
    →ₛₗ[BreuilKisinRing.frobenius p (ZMod p)] (BreuilKisinRing p (ZMod p) ⧸ pIdeal p) :=
  Submodule.mapQ (pIdeal p) (pIdeal p) (BreuilKisinRing.frobenius p (ZMod p)).toSemilinearMap
    (BreuilKisinRing.pIdeal_le_comap p)

open BreuilKisinRing (phiQuot)

open scoped Classical in
/-- `μ_2(ℚ̄_2) = Alg(ℤ_2[C_2], ℚ̄_2) ≅ ℤ/2`, `x ↦ 0` if `x(g) = 1` and `1` otherwise. -/
def PadicIntTorsionRep.genValueEquiv : Additive (WithConv (MonoidAlgebra ℤ_[2]
    (Multiplicative (ZMod 2)) →ₐ[ℤ_[2]] AlgebraicClosure ℚ_[2])) ≃+ ZMod 2 where
  toFun w := if PadicIntTorsionRep.genValue w = 1 then 0 else 1
  invFun z := if z = 0 then 0 else Additive.ofMul (toConv (MonoidAlgebra.lift ℤ_[2]
    (AlgebraicClosure ℚ_[2]) (Multiplicative (ZMod 2)) PadicIntTorsionRep.signChar))
  left_inv w := by
    dsimp only
    rcases PadicIntTorsionRep.genValue_eq_one_or w with h | h
    · rw [if_pos h, if_pos rfl]
      exact PadicIntTorsionRep.genValue_injective (PadicIntTorsionRep.genValue_zero.trans h.symm)
    · rw [if_neg (by rw [h]; norm_num)]
      exact PadicIntTorsionRep.genValue_injective
        (PadicIntTorsionRep.genValue_signChar.trans h.symm)
  right_inv z := by
    dsimp only
    obtain rfl | rfl : z = 0 ∨ z = 1 := by revert z; decide
    · rw [if_pos rfl, if_pos PadicIntTorsionRep.genValue_zero]
    · rw [if_neg one_ne_zero, if_neg (by rw [PadicIntTorsionRep.genValue_signChar]; norm_num)]
  map_add' w w' := by
    rw [PadicIntTorsionRep.genValue_add]
    rcases PadicIntTorsionRep.genValue_eq_one_or w with h | h <;>
      rcases PadicIntTorsionRep.genValue_eq_one_or w' with h' | h' <;> rw [h, h'] <;> norm_num
    rfl

/-- `φ̄(s mod p) = φ_𝔖(s) mod p`. -/
theorem BreuilKisinRing.phiQuot_mk (s : BreuilKisinRing p (ZMod p)) :
    phiQuot p (Submodule.Quotient.mk s) =
      Submodule.Quotient.mk (BreuilKisinRing.frobenius p (ZMod p) s) := rfl

/-- `φ̄(1) = 1`. -/
theorem BreuilKisinRing.phiQuot_one :
    phiQuot p (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 := by
  rw [BreuilKisinRing.phiQuot_mk, map_one]

open BreuilKisinRing (phiQuot_one)

namespace BreuilKisinRing

variable (E : Polynomial (WittVector p k))

/-- `𝔖` with `φ = E(u)^j φ_𝔖` has `E`-height `≤ j`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem hasEHeightLE_twistFrobenius (j : ℕ) :
    HasEHeightLE E (twistFrobenius p k (Polynomial.aeval PowerSeries.X E ^ j)) j := fun m => by
  have h1 : twistFrobenius p k (Polynomial.aeval PowerSeries.X E ^ j) 1 =
      Polynomial.aeval PowerSeries.X E ^ j := by
    show _ * BreuilKisinRing.frobenius p k 1 = _
    rw [map_one, mul_one]
  have h2 := Submodule.smul_mem (Submodule.span (BreuilKisinRing p k)
    (Set.range (twistFrobenius p k (Polynomial.aeval PowerSeries.X E ^ j)))) m
    (Submodule.subset_span ⟨1, rfl⟩)
  rw [h1, smul_eq_mul, mul_comm] at h2
  rwa [smul_eq_mul]

/-- For `E = u` over `k = 𝔽_p`, `𝔖` with `φ = u^{j+1} φ_𝔖` does NOT have `E`-height `≤ j`: `u^j` is
not in `u^{j+1} 𝔖 ⊇ 𝔖 · φ(𝔖)`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem not_hasEHeightLE_twistFrobenius (j : ℕ) :
    ¬ HasEHeightLE (Polynomial.X : Polynomial (WittVector p (ZMod p)))
      (twistFrobenius p (ZMod p) (Polynomial.aeval (PowerSeries.X : BreuilKisinRing p (ZMod p))
        (Polynomial.X : Polynomial (WittVector p (ZMod p))) ^ (j + 1))) j := by
  intro h
  have h1 := h 1
  rw [smul_eq_mul, mul_one, Polynomial.aeval_X] at h1
  have hle : Submodule.span (BreuilKisinRing p (ZMod p))
      (Set.range (twistFrobenius p (ZMod p) (PowerSeries.X ^ (j + 1)))) ≤
        Ideal.span {(PowerSeries.X : BreuilKisinRing p (ZMod p)) ^ (j + 1)} := by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  have h2 := Ideal.mem_span_singleton.1 (hle h1)
  rw [PowerSeries.X_pow_dvd_iff] at h2
  have h3 := h2 j (Nat.lt_succ_self j)
  rw [PowerSeries.coeff_X_pow_self] at h3
  exact one_ne_zero h3

/-- For `E = u` over `𝔽_p`, `φ = u φ_𝔖` on `𝔖` has `E`-height `≤ 1` but not `≤ 0`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem hasEHeightLE_twist_X_one_and_not_zero :
    HasEHeightLE (Polynomial.X : Polynomial (WittVector p (ZMod p)))
        (twistFrobenius p (ZMod p) (Polynomial.aeval (PowerSeries.X : BreuilKisinRing p (ZMod p))
          (Polynomial.X : Polynomial (WittVector p (ZMod p))) ^ 1)) 1 ∧
      ¬ HasEHeightLE (Polynomial.X : Polynomial (WittVector p (ZMod p)))
        (twistFrobenius p (ZMod p) (Polynomial.aeval (PowerSeries.X : BreuilKisinRing p (ZMod p))
          (Polynomial.X : Polynomial (WittVector p (ZMod p))) ^ 1)) 0 :=
  ⟨hasEHeightLE_twistFrobenius p (ZMod p) _ 1, not_hasEHeightLE_twistFrobenius p 0⟩

/-- `1 ⊗ φ_M` is the adjoint of `φ_M` under Mathlib's extension ⊣ restriction of scalars along
`φ_𝔖`: its transpose `m ↦ (1 ⊗ φ_M)(1 ⊗ m)` is `φ_M`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem homEquiv_linearization_apply {M : Type u} [AddCommGroup M]
    [Module (BreuilKisinRing p k) M] (φM : M →ₛₗ[frobenius p k] M) (m : M) :
    ((ModuleCat.extendRestrictScalarsAdj (frobenius p k)).homEquiv _ _ (linearization φM)).hom m =
      φM m :=
  (rfl : _ = (1 : BreuilKisinRing p k) • φM m).trans (one_smul _ _)

/-- `1 ⊗ φ_𝔖` sends `1 ⊗ u` to `φ_𝔖(u) = u^p`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem linearization_twistFrobenius_one_tmul_X :
    (linearization (twistFrobenius p k 1)).hom
      ((1 : BreuilKisinRing p k) ⊗ₜ (PowerSeries.X : BreuilKisinRing p k)) =
        PowerSeries.X ^ p := by
  refine (rfl : _ = (1 : BreuilKisinRing p k) • twistFrobenius p k 1 PowerSeries.X).trans ?_
  rw [one_smul]
  show 1 * frobenius p k PowerSeries.X = _
  rw [one_mul, frobenius, RingHom.comp_apply, PowerSeries.map_X]
  exact PowerSeries.expand_X _ _

variable {p k} in
/-- `1 ⊗ (f φ_M) = f · (1 ⊗ φ_M)`: the linearisation is `𝔖`-linear in `φ_M`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem linearization_smul {M : Type u} [AddCommGroup M] [Module (BreuilKisinRing p k) M]
    (f : BreuilKisinRing p k) (φM : M →ₛₗ[frobenius p k] M) (x) :
    (linearization (f • φM)).hom x = f • (linearization φM).hom x := by
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero _).trans ((congrArg (f • ·) (map_zero _)).trans (smul_zero f)).symm
  | tmul s m => exact smul_comm (show BreuilKisinRing p k from s) f (φM m)
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((congrArg (f • ·) (map_add _ x y)).trans (smul_add f _ _)).symm)

/-- On `𝔖/p𝔖 = 𝔽_p[[u]]`, `1 ⊗ φ̄ : 𝔖 ⊗_{φ,𝔖} 𝔽_p[[u]] → 𝔽_p[[u]]` is injective: every tensor
is `s ⊗ 1`, sent to `s mod p`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem injective_linearization_phiQuot :
    Function.Injective (linearization (phiQuot p)).hom := by
  let T := (ModuleCat.extendScalars (frobenius p (ZMod p))).obj
    (ModuleCat.of (BreuilKisinRing p (ZMod p)) (BreuilKisinRing p (ZMod p) ⧸ pIdeal p))
  let one : BreuilKisinRing p (ZMod p) ⧸ pIdeal p := Submodule.Quotient.mk 1
  let R' := (ModuleCat.restrictScalars (frobenius p (ZMod p))).obj
    (ModuleCat.of (BreuilKisinRing p (ZMod p)) (BreuilKisinRing p (ZMod p)))
  let tm : BreuilKisinRing p (ZMod p) → T := fun s =>
    TensorProduct.tmul (BreuilKisinRing p (ZMod p)) (M := R')
      (N := BreuilKisinRing p (ZMod p) ⧸ pIdeal p) s one
  have hval : ∀ s : BreuilKisinRing p (ZMod p), (linearization (phiQuot p)).hom (tm s) =
      Submodule.Quotient.mk s := fun s => by
    refine (rfl : _ = s • phiQuot p one).trans ?_
    rw [phiQuot_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have hform : ∀ x : T, ∃ s : BreuilKisinRing p (ZMod p), x = tm s := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
    | tmul s m =>
      obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      refine ⟨frobenius p (ZMod p) t * (show BreuilKisinRing p (ZMod p) from s), ?_⟩
      have hm : (Submodule.Quotient.mk t : BreuilKisinRing p (ZMod p) ⧸ pIdeal p) = t • one := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [hm]
      exact (TensorProduct.smul_tmul t s one).symm
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, (TensorProduct.add_tmul (M := R') a b one).symm⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨s, rfl⟩ := hform x
  rw [hval, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  have hp : (0 : BreuilKisinRing p (ZMod p) ⧸ pIdeal p) =
      (p : BreuilKisinRing p (ZMod p)) • one := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, eq_comm,
      Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span rfl
  have hts : (t * p : BreuilKisinRing p (ZMod p)) =
      frobenius p (ZMod p) (p : BreuilKisinRing p (ZMod p)) * t := by
    rw [map_natCast, mul_comm]
  show tm (t * p) = 0
  rw [hts]
  refine Eq.trans ?_ ((TensorProduct.smul_tmul (M := R')
    (N := BreuilKisinRing p (ZMod p) ⧸ pIdeal p) (p : BreuilKisinRing p (ZMod p)) t one).trans ?_)
  · rfl
  · rw [← hp]
    exact TensorProduct.tmul_zero _ _

/-- On `𝔽_2[[u]] = 𝔖/2𝔖`, `1 ⊗ (u^j φ̄)` is injective.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem injective_linearization_X_pow_smul_phiQuot (j : ℕ) :
    Function.Injective (linearization
      ((PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • phiQuot 2)).hom := fun x y h =>
  injective_linearization_phiQuot 2 <|
    X_pow_smul_injective j <|
      (linearization_smul _ _ x).symm.trans (h.trans (linearization_smul _ _ y))

/-- At `p = 2`, `E = u - 2`, `u^j φ̄` has `E`-height `≤ j` on `𝔽_2[[u]]`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem hasEHeightLE_X_pow_smul_phiQuot (j : ℕ) :
    HasEHeightLE eisensteinTwo ((PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • phiQuot 2) j :=
  fun m => by
    rw [aeval_eisensteinTwo_pow_smul]
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    have h : (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j •
        (Submodule.Quotient.mk t : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) =
          t • ((PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • phiQuot 2)
            (Submodule.Quotient.mk 1) := by
      have e : (Submodule.Quotient.mk t : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) =
          t • Submodule.Quotient.mk 1 := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      rw [e, LinearMap.smul_apply, phiQuot_one]
      exact smul_comm _ _ _
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end BreuilKisinRing

namespace TorsionBreuilKisinModule

/-- `Mod^{φ,tor}_{/𝔖}` is inhabited (by its zero object) at `p = 2`, `k = 𝔽_2`, `E = u`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem nonempty_zero :
    Nonempty (TorsionBreuilKisinModule 2 (ZMod 2) (Polynomial.X : Polynomial (WittVector 2 _))) :=
  ⟨zero 2 (ZMod 2) _⟩

/-- Non-instance: over `k = 𝔽_p`, the free module `𝔖` is not the module of any object of
`Mod^{φ,tor}_{/𝔖}` (it is not killed by a power of `p`), whatever `E`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem isEmpty_linearEquiv_self (E : Polynomial (WittVector p (ZMod p)))
    (M : TorsionBreuilKisinModule p (ZMod p) E) :
    IsEmpty (M.carrier ≃ₗ[BreuilKisinRing p (ZMod p)] BreuilKisinRing p (ZMod p)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨n, hn⟩ := M.exists_pow_smul_eq_zero
  have h := congrArg e (hn (e.symm 1))
  rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at h
  have h2 := congrArg (PowerSeries.constantCoeff (R := WittVector p (ZMod p))) h
  rw [map_pow, map_natCast, map_zero] at h2
  have h3 := congrArg (WittVector.equiv (p := p)) h2
  rw [map_pow, map_natCast, map_zero] at h3
  exact pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h3

/-- For `E = 0` every object of `Mod^{φ,tor}_{/𝔖}` lies in `(Mod /𝔖)`: `E(u)^1 = 0` kills every
cokernel.
Catalogue: nt-def-breuil-module. -/
theorem exists_heightLEOne_of_eq_zero (M : TorsionBreuilKisinModule p k 0) :
    ∃ X : HeightLEOne p k 0, ObjectProperty.FullSubcategory.obj X = M :=
  ⟨⟨M, fun m => by
    rw [map_zero, pow_one, zero_smul]
    exact Submodule.zero_mem _⟩, rfl⟩

namespace HeightLEOne

variable (E : Polynomial (WittVector p k))

/-- The zero object of `(Mod /𝔖)` is connected.
Catalogue: nt-def-connected-objects-of-mod-s. -/
theorem isConnected_zero :
    IsConnected (⟨zero p k E, fun m => by
      rw [Subsingleton.elim (Polynomial.aeval _ E ^ 1 • m) 0]
      exact Submodule.zero_mem _⟩ : HeightLEOne p k E) := fun _ =>
  ⟨0, fun m => by
    rw [Function.iterate_zero_apply, Subsingleton.elim m 0]
    exact Submodule.zero_mem _⟩

/-- A connected object of `(Mod /𝔖)` on which `φ_M` is surjective is zero (connected and étale
objects meet only in `0`), by Nakayama for `u ∈ rad 𝔖`.
Catalogue: nt-def-connected-objects-of-mod-s. -/
theorem subsingleton_of_isConnected_of_surjective (M : HeightLEOne p k E) (hM : M.IsConnected)
    (hφ : Function.Surjective M.obj.phi) : Subsingleton M.obj.carrier := by
  obtain ⟨N, hN⟩ := hM 1
  have hle : (⊤ : Submodule (BreuilKisinRing p k) M.obj.carrier) ≤
      Ideal.span {(PowerSeries.X : BreuilKisinRing p k)} • ⊤ := by
    intro m _
    obtain ⟨m', rfl⟩ := hφ.iterate N m
    have := hN m'
    rwa [pow_one] at this
  have hjac : Ideal.span {(PowerSeries.X : BreuilKisinRing p k)} ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_jacobson_bot.2 fun y => PowerSeries.isUnit_iff_constantCoeff.2 (by
      simp only [map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul,
        PowerSeries.constantCoeff_one, zero_add, isUnit_one])
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top hle hjac
  refine subsingleton_of_forall_eq 0 fun m => ?_
  have hm : m ∈ (⊤ : Submodule (BreuilKisinRing p k) M.obj.carrier) := trivial
  rw [hbot] at hm
  exact (Submodule.mem_bot _).1 hm

end HeightLEOne

end TorsionBreuilKisinModule

namespace TorsionBreuilKisinModule

/-- The étale object `𝔖/p𝔖 = 𝔽_p[[u]]` of `Mod^{φ,tor}_{/𝔖}` over `k = 𝔽_p`, `φ̄` induced by
`φ_𝔖` (`E`-height `0`, any `E`): the Breuil–Kisin module of `ℤ/pℤ`. -/
def modP (E : Polynomial (WittVector p (ZMod p))) : TorsionBreuilKisinModule p (ZMod p) E where
  carrier := BreuilKisinRing p (ZMod p) ⧸ pIdeal p
  exists_pow_smul_eq_zero := ⟨1, fun m => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [pow_one, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)⟩
  projectiveDimension_le := BreuilKisinRing.hasProjectiveDimensionLE p
  phi := phiQuot p
  injective_linearization := BreuilKisinRing.injective_linearization_phiQuot p
  exists_hasEHeightLE := ⟨0, fun m => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [pow_zero, one_smul]
    have h : (Submodule.Quotient.mk t : BreuilKisinRing p (ZMod p) ⧸ pIdeal p) =
        t • phiQuot p (Submodule.Quotient.mk 1) := by
      rw [phiQuot_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩

/-- `𝔖/p𝔖 ≠ 0`: `1 ∉ p𝔖`, since `p` is not a unit of `ℤ_p`. -/
theorem modP_nontrivial (E : Polynomial (WittVector p (ZMod p))) :
    (Submodule.Quotient.mk 1 : (modP p E).carrier) ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  intro h
  have h2 := map_dvd (PowerSeries.constantCoeff (R := WittVector p (ZMod p))) h
  rw [map_natCast, map_one] at h2
  have h3 := map_dvd (WittVector.equiv (p := p)).toRingHom h2
  rw [map_natCast, map_one] at h3
  exact mem_nonunits_iff.1 PadicInt.p_nonunit (isUnit_of_dvd_one h3)

/-- `modTwo = (𝔖/2𝔖 = 𝔽_2[[u]], φ̄)`, an object of `Mod^{φ,tor}_{/𝔖}` at `p = 2`,
`k = 𝔽_2`, `E = u - 2`: the Breuil–Kisin module of `ℤ/2ℤ`. -/
def modTwo : TorsionBreuilKisinModule 2 (ZMod 2) eisensteinTwo := modP 2 eisensteinTwo

/-- `𝔽_2[[u]] ≠ 0`. -/
theorem modTwo_nontrivial : Nontrivial modTwo.carrier :=
  ⟨⟨_, _, modP_nontrivial 2 eisensteinTwo⟩⟩

/-- `𝔽_2[[u]] = 𝔖/2𝔖` with `φ = u^j φ̄` (`φ̄` induced by `φ_𝔖`), an object of
`Mod^{φ,tor}_{/𝔖}` at `p = 2`, `k = 𝔽_2`, `E = u - 2`, of `E`-height `≤ j`; `modTwoTwist 0` has the
`φ` of the witness `modTwo` up to `u^0 • ·`. -/
abbrev modTwoTwist (j : ℕ) : TorsionBreuilKisinModule 2 (ZMod 2) eisensteinTwo where
  carrier := BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2
  exists_pow_smul_eq_zero := (modP 2 eisensteinTwo).exists_pow_smul_eq_zero
  projectiveDimension_le := BreuilKisinRing.hasProjectiveDimensionLE 2
  phi := (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ j • phiQuot 2
  injective_linearization := BreuilKisinRing.injective_linearization_X_pow_smul_phiQuot j
  exists_hasEHeightLE := ⟨j, BreuilKisinRing.hasEHeightLE_X_pow_smul_phiQuot j⟩

/-- `X₁ = (𝔽_2[[u]], u φ̄)` as an object of `(Mod /𝔖)`. -/
abbrev modTwoTwistOne : HeightLEOne 2 (ZMod 2) eisensteinTwo :=
  ⟨modTwoTwist 1, BreuilKisinRing.hasEHeightLE_X_pow_smul_phiQuot 1⟩

/-- The witness `modTwo = (𝔽_2[[u]], φ̄)` as an object of `(Mod /𝔖)` (`φ̄(M)` spans `M`). -/
abbrev modTwoHeightLEOne : HeightLEOne 2 (ZMod 2) eisensteinTwo :=
  ⟨modTwo, fun m => by
    obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    refine Submodule.smul_mem _ _ ?_
    have h : (Submodule.Quotient.mk t : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) =
        t • phiQuot 2 (Submodule.Quotient.mk 1) := by
      rw [phiQuot_one, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩

/-- On `X₁ = (𝔽_2[[u]], u φ̄)`, `φ^n(M) ⊆ uⁿ M`: `φ(uⁿ m) = u · u^{2n} φ̄(m)`.
Catalogue: nt-def-connected-objects-of-mod-s. -/
theorem phi_iterate_modTwoTwist_one (n : ℕ) (m : (modTwoTwist 1).carrier) :
    ∃ m', (⇑(modTwoTwist 1).phi)^[n] m =
      (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ n • m' := by
  induction n generalizing m with
  | zero => exact ⟨m, by rw [Function.iterate_zero_apply, pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨m', hm'⟩ := ih m
    refine ⟨(PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ n • phiQuot 2 m', ?_⟩
    rw [Function.iterate_succ_apply', hm', LinearMap.smul_apply, LinearMap.map_smulₛₗ, map_pow,
      BreuilKisinRing.frobenius_X_eq_X_pow, smul_smul, smul_smul]
    congr 1
    ring

/-- `X₁ = (𝔽_2[[u]], u φ̄)` is a nonzero connected object of `(Mod /𝔖)` (a literal reading,
`φ_M^N = 0` for some `N`, fails here: `φ` is injective).
Catalogue: nt-def-connected-objects-of-mod-s. -/
theorem nontrivial_and_isConnected_modTwoTwistOne :
    Nontrivial modTwoTwistOne.obj.carrier ∧ modTwoTwistOne.IsConnected :=
  ⟨modTwo_nontrivial, fun n => ⟨n, fun m => by
    obtain ⟨m', hm'⟩ := phi_iterate_modTwoTwist_one n m
    rw [hm']
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      Submodule.mem_top⟩⟩

/-- `modTwo = (𝔽_2[[u]], φ̄)` in `(Mod /𝔖)` is not connected: `φ̄^N(1) = 1 ∉ u 𝔽_2[[u]]`.
Catalogue: nt-def-connected-objects-of-mod-s. -/
theorem not_isConnected_modTwoHeightLEOne : ¬ modTwoHeightLEOne.IsConnected := fun h => by
  obtain ⟨N, hN⟩ := h 1
  have h1 := hN (Submodule.Quotient.mk 1)
  change (⇑(phiQuot 2))^[N] (Submodule.Quotient.mk 1) ∈ _ at h1
  rw [Function.iterate_fixed (phiQuot_one 2)] at h1
  have hle : (Ideal.span {(PowerSeries.X : BreuilKisinRing 2 (ZMod 2))} ^ 1 • ⊤ :
      Submodule (BreuilKisinRing 2 (ZMod 2)) (BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2)) ≤
        BreuilKisinRing.uPowSubmodule 1 := Submodule.smul_le.2 fun r hr m _ =>
    BreuilKisinRing.smul_mem_uPowSubmodule 1 (by rwa [Ideal.span_singleton_pow] at hr) m
  exact BreuilKisinRing.mk_X_pow_notMem_uPowSubmodule (i := 0) one_pos
    (by rw [pow_zero]; exact hle h1)

/-- A nonzero object of `(Mod /𝔖)` of `E`-height exactly `1`: `X₁ = (𝔽_2[[u]], u φ̄)` (not of
`E`-height `0`, so `(Mod /𝔖)` taken at height `≤ 0` would miss it).
Catalogue: nt-def-breuil-module. -/
theorem exists_heightLEOne_modTwoTwist_one :
    ∃ X : HeightLEOne 2 (ZMod 2) eisensteinTwo,
      X.obj = modTwoTwist 1 ∧ Nontrivial X.obj.carrier :=
  ⟨modTwoTwistOne, rfl, modTwo_nontrivial⟩

/-- Non-instance: `(𝔽_2[[u]], u² φ̄)` is an object of `Mod^{φ,tor}_{/𝔖}` (of `E`-height `≤ 2`) but
not of `(Mod /𝔖)`: `E(u) · 1 = u ∉ u² 𝔽_2[[u]] ⊇ 𝔖 · φ(M)`.
Catalogue: nt-def-breuil-module. -/
theorem not_exists_heightLEOne_modTwoTwist_two :
    ¬ ∃ X : HeightLEOne 2 (ZMod 2) eisensteinTwo, X.obj = modTwoTwist 2 := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  have h1 := hM (Submodule.Quotient.mk 1)
  change Polynomial.aeval _ eisensteinTwo ^ 1 • (Submodule.Quotient.mk 1 :
    BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) ∈ _ at h1
  rw [BreuilKisinRing.aeval_eisensteinTwo_pow_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    mul_one] at h1
  have hle : Submodule.span (BreuilKisinRing 2 (ZMod 2)) (Set.range (modTwoTwist 2).phi) ≤
      BreuilKisinRing.uPowSubmodule 2 := Submodule.span_le.2 fun _ ⟨m, hm⟩ => hm ▸
    BreuilKisinRing.smul_mem_uPowSubmodule 2 (Ideal.mem_span_singleton_self _) _
  exact BreuilKisinRing.mk_X_pow_notMem_uPowSubmodule (by norm_num : 1 < 2) (hle h1)

/-- Multiplication by `u`, a morphism `X₁ = (𝔽_2[[u]], u φ̄) ⟶ modTwo = (𝔽_2[[u]], φ̄)` of
`Mod^{φ,tor}_{/𝔖}`: `u · (u φ̄(m)) = φ̄(u m) = u² φ̄(m)`.
Catalogue: nt-def-the-category-mod-tor-s. -/
def mulU : Hom 2 (ZMod 2) eisensteinTwo (modTwoTwist 1) modTwo where
  toLinearMap := (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) • LinearMap.id
  map_phi m := by
    change (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) •
        ((PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) ^ 1 • phiQuot 2 m) =
      phiQuot 2 ((PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) • m)
    rw [LinearMap.map_smulₛₗ, BreuilKisinRing.frobenius_X_eq_X_pow, smul_smul]
    congr 1
    ring

/-- `mulU` is nonzero: it sends `1` to `u ≠ 0` in `𝔽_2[[u]]`.
Catalogue: nt-def-the-category-mod-tor-s. -/
theorem mulU_apply_one_ne_zero : mulU.toLinearMap (Submodule.Quotient.mk 1) ≠ 0 := fun h => by
  change (PowerSeries.X : BreuilKisinRing 2 (ZMod 2)) •
    (Submodule.Quotient.mk 1 : BreuilKisinRing 2 (ZMod 2) ⧸ pIdeal 2) = 0 at h
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, ← pow_one PowerSeries.X] at h
  exact BreuilKisinRing.mk_X_pow_notMem_uPowSubmodule (by norm_num : 1 < 2)
    (h ▸ Submodule.zero_mem _)

end TorsionBreuilKisinModule

namespace BreuilKisinModule

variable (E : Polynomial (WittVector p k))

/-- `𝔖` with `φ = E(u)^j φ_𝔖`, an object of `Mod^φ_{/𝔖}` of `E`-height `≤ j`. -/
abbrev twist (j : ℕ) : BreuilKisinModule p k E where
  carrier := BreuilKisinRing p k
  phi := BreuilKisinRing.twistFrobenius p k (Polynomial.aeval PowerSeries.X E ^ j)
  exists_pow_smul_mem := ⟨j, BreuilKisinRing.hasEHeightLE_twistFrobenius p k E j⟩

/-- `𝔖` with `φ = E(u) φ_𝔖` (the object of `μ_{p^∞}`'s shape) lies in `BT^φ_{/𝔖}`.
Catalogue: nt-def-breuil-kisin-module-3. -/
theorem exists_heightLEOne_twist :
    ∃ X : HeightLEOne p k E, ObjectProperty.FullSubcategory.obj X = twist p k E 1 :=
  ⟨⟨twist p k E 1, BreuilKisinRing.hasEHeightLE_twistFrobenius p k E 1⟩, rfl⟩

/-- Non-instance: for `E = u` over `𝔽_p`, `𝔖` with `φ = u² φ_𝔖` (an object of `Mod^φ_{/𝔖}` of
`E`-height 2) is not in `BT^φ_{/𝔖}`.
Catalogue: nt-def-breuil-kisin-module-3. -/
theorem not_exists_heightLEOne_twist_two :
    ¬ ∃ X : HeightLEOne p (ZMod p) Polynomial.X, X.obj = twist p (ZMod p) Polynomial.X 2 := by
  rintro ⟨⟨M, hM⟩, rfl⟩
  exact BreuilKisinRing.not_hasEHeightLE_twistFrobenius p 1 hM

end BreuilKisinModule

namespace PadicIntTorsionRep

/-- The zero representation of `G_{ℚ_p}` is flat: it is `G(ℚ̄_p)` for the trivial group scheme
`Spec ℤ_p`.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem isFlat_zero :
    IsFlat ℤ_[p] (zero p Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) := by
  let x₀ : Additive (WithConv (ℤ_[p] →ₐ[ℤ_[p]] AlgebraicClosure ℚ_[p])) :=
    .ofMul (toConv (Algebra.ofId _ _))
  have hA : ∀ y : Additive (WithConv (ℤ_[p] →ₐ[ℤ_[p]] AlgebraicClosure ℚ_[p])), y = x₀ := fun y =>
    show Additive.ofMul (toConv (Additive.toMul y).ofConv) = x₀ from
      congrArg (fun f => Additive.ofMul (toConv f)) (Subsingleton.elim _ _)
  have hT : ∀ a b : (zero p Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).obj, a = b := fun a b =>
    Subsingleton.elim (α := PUnit) a b
  exact ⟨ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    { toFun := fun _ => 0, invFun := fun _ => x₀, left_inv := fun y => (hA y).symm,
      right_inv := fun _ => hT _ _, map_add' := fun _ _ => hT _ _ }, fun _ _ => hT _ _⟩

/-- The zero representation of `G_{ℚ_p}` is connected: `Spec ℤ_p` is connected.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem isConnected_zero :
    IsConnected ℤ_[p] (zero p Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])) := by
  let x₀ : Additive (WithConv (ℤ_[p] →ₐ[ℤ_[p]] AlgebraicClosure ℚ_[p])) :=
    .ofMul (toConv (Algebra.ofId _ _))
  have hA : ∀ y : Additive (WithConv (ℤ_[p] →ₐ[ℤ_[p]] AlgebraicClosure ℚ_[p])), y = x₀ := fun y =>
    show Additive.ofMul (toConv (Additive.toMul y).ofConv) = x₀ from
      congrArg (fun f => Additive.ofMul (toConv f)) (Subsingleton.elim _ _)
  have hT : ∀ a b : (zero p Gal(AlgebraicClosure ℚ_[p]/ℚ_[p])).obj, a = b := fun a b =>
    Subsingleton.elim (α := PUnit) a b
  exact ⟨ℤ_[p], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    { toFun := fun _ => 0, invFun := fun _ => x₀, left_inv := fun y => (hA y).symm,
      right_inv := fun _ => hT _ _, map_add' := fun _ _ => hT _ _ }, fun _ _ => hT _ _⟩

/-- Connected torsion representations are flat.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem isFlat_of_isConnected {O K Kbar : Type u} [CommRing O] [Field K] [Field Kbar]
    [Algebra O K] [Algebra K Kbar] [Algebra O Kbar] [IsScalarTower O K Kbar]
    (T : PadicIntTorsionRep p Gal(Kbar/K)) (h : IsConnected O T) : IsFlat O T := by
  obtain ⟨A, i1, i2, i3, i4, i5, _, e, he⟩ := h
  exact ⟨A, i1, i2, i3, i4, i5, e, he⟩

/-- `μ_2 = Spec ℤ_2[C_2]`: `𝔽_2` with the trivial action of `G_{ℚ_2}` is a nonzero flat
representation (`μ_2(ℚ̄_2) = {±1} ⊂ ℚ_2`, so `G_{ℚ_2}` acts trivially on it).
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem nontrivial_and_isFlat_trivModTwo :
    Nontrivial trivModTwo.obj ∧ IsFlat ℤ_[2] trivModTwo := by
  refine ⟨quotTwoEquiv.toEquiv.nontrivial, MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    genValueEquiv.trans quotTwoEquiv.symm.toAddEquiv, fun σ x =>
      congrArg (genValueEquiv.trans quotTwoEquiv.symm.toAddEquiv) (genValue_injective ?_)⟩
  show ((σ : AlgebraicClosure ℚ_[2] →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]).restrictScalars ℤ_[2]).comp x
    (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = x (MonoidAlgebra.single _ 1)
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  have h' : x (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = 1 ∨
      x (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = -1 :=
    genValue_eq_one_or (Additive.ofMul (toConv x))
  rcases h' with h | h <;> rw [h]
  · exact map_one _
  · rw [map_neg, map_one]

/-- `μ_2 = Spec ℤ_2[C_2]` is connected (`ℤ_2[C_2]` has no idempotents but `0` and `1`), so `𝔽_2`
with the trivial action of `G_{ℚ_2}` is a nonzero connected representation.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem nontrivial_and_isConnected_trivModTwo :
    Nontrivial trivModTwo.obj ∧ IsConnected ℤ_[2] trivModTwo := by
  refine ⟨quotTwoEquiv.toEquiv.nontrivial, MonoidAlgebra ℤ_[2] (Multiplicative (ZMod 2)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    connectedSpace_primeSpectrum, genValueEquiv.trans quotTwoEquiv.symm.toAddEquiv, fun σ x =>
      congrArg (genValueEquiv.trans quotTwoEquiv.symm.toAddEquiv) (genValue_injective ?_)⟩
  show ((σ : AlgebraicClosure ℚ_[2] →ₐ[ℚ_[2]] AlgebraicClosure ℚ_[2]).restrictScalars ℤ_[2]).comp x
    (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = x (MonoidAlgebra.single _ 1)
  rw [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  rcases genValue_eq_one_or (Additive.ofMul (toConv x)) with h | h <;>
    rw [show x (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = _ from h]
  · exact map_one _
  · rw [map_neg, map_one]

/-- Exclusion: over a field `O`, a connected representation is zero. A finite connected
`O`-algebra `A` is Artinian with one prime, the kernel of the counit, so every `x : A → K̄` is
`a ↦ ε(a)`, and `G(K̄)` is a point.
Catalogue: nt-def-flat-representation-finite-flat-group-scheme-representation. -/
theorem subsingleton_of_isConnected {O K Kbar : Type u} [Field O] [Field K] [Field Kbar]
    [Algebra O K] [Algebra K Kbar] [Algebra O Kbar] [IsScalarTower O K Kbar]
    (T : PadicIntTorsionRep p Gal(Kbar/K)) (h : IsConnected O T) : Subsingleton T.obj := by
  obtain ⟨A, _, _, _, _, _, _, e, -⟩ := h
  have : IsArtinianRing A := IsArtinianRing.of_finite O A
  have : Subsingleton (PrimeSpectrum A) := subsingleton_of_preconnected_totallyDisconnected
  have key : ∀ x : A →ₐ[O] Kbar, x = (Algebra.ofId O Kbar).comp (Bialgebra.counitAlgHom O A) :=
    fun x => by
      have hP : RingHom.ker x = RingHom.ker (Bialgebra.counitAlgHom O A) :=
        congrArg PrimeSpectrum.asIdeal (Subsingleton.elim ⟨RingHom.ker x, RingHom.ker_isPrime _⟩
          ⟨RingHom.ker (Bialgebra.counitAlgHom O A), RingHom.ker_isPrime _⟩)
      ext a
      have ha : a - algebraMap O A (Bialgebra.counitAlgHom O A a) ∈
          RingHom.ker (Bialgebra.counitAlgHom O A) := by
        rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
          sub_self]
      rw [← hP, RingHom.mem_ker, map_sub, AlgHom.commutes, sub_eq_zero] at ha
      rw [ha, AlgHom.comp_apply, Algebra.ofId_apply]
  have hW : ∀ y z : Additive (WithConv (A →ₐ[O] Kbar)), y = z := fun y z =>
    show Additive.ofMul (toConv (Additive.toMul y).ofConv) =
        Additive.ofMul (toConv (Additive.toMul z).ofConv) from
      congrArg (fun f => Additive.ofMul (toConv f)) ((key _).trans (key _).symm)
  exact ⟨fun a b => e.symm.injective (hW _ _)⟩

end PadicIntTorsionRep

