import Canon.NumberTheory.ClassFieldTheory.ReciprocityLaw
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.SetTheory.Cardinal.Finite

universe u v

open FunctionField
open scoped TensorProduct

/-- The Gaussian prime `π = -1 + 2i`, of norm `5`; `π - 1 = (1 + i)^3`, so `π` is primary. -/
abbrev pi5 : GaussianInt := ⟨-1, 2⟩

/-- The ring homomorphism `ℤ[i] → ℤ[i]/(π) = 𝔽_5`, `i ↦ 3`, for `π = -1 + 2i`. -/
def toZMod5 : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨3, by decide⟩

/-- `π = -1 + 2i` lies in the kernel of `ℤ[i] → 𝔽_5`, `i ↦ 3`. -/
theorem toZMod5_pi5 : toZMod5 pi5 = 0 := by
  rw [toZMod5, Zsqrtd.lift_apply_apply]; decide

/-- Multiples of `π = -1 + 2i` map to `0` in `𝔽_5`. -/
theorem toZMod5_eq_zero_of_dvd {x : GaussianInt} (h : pi5 ∣ x) : toZMod5 x = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [map_mul, toZMod5_pi5, zero_mul]

/-- Divisibility in `ℤ[i]` implies divisibility of norms. -/
theorem gaussianInt_norm_dvd_norm {a b : GaussianInt} (h : a ∣ b) : a.norm ∣ b.norm := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.norm, Zsqrtd.norm_mul _ _⟩

/-- `π = -1 + 2i` is a prime of `ℤ[i]` (its norm `5` is prime). -/
theorem prime_pi5 : Prime pi5 := by
  refine irreducible_iff_prime.1 ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have h := Zsqrtd.norm_eq_one_iff.2 hu
    revert h; decide
  · have h5 : a.norm.natAbs * b.norm.natAbs = 5 := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]; decide
    rcases Nat.prime_five.eq_one_or_self_of_dvd _ ⟨_, h5.symm⟩ with h | h
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.1 h)
    · refine Or.inr (Zsqrtd.norm_eq_one_iff.1 ?_)
      rw [h] at h5; omega

/-- `π = -1 + 2i` does not divide `2`. -/
theorem pi5_not_dvd_two : ¬pi5 ∣ 2 := fun h =>
  absurd (toZMod5_eq_zero_of_dvd h) (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide)

/-- `π = -1 + 2i` does not divide `3`. -/
theorem pi5_not_dvd_three : ¬pi5 ∣ 3 := fun h =>
  absurd (toZMod5_eq_zero_of_dvd h) (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide)

/-- `π = -1 + 2i` does not divide `4`. -/
theorem pi5_not_dvd_four : ¬pi5 ∣ 4 := fun h =>
  absurd (toZMod5_eq_zero_of_dvd h) (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide)

/-- `3` is a prime of `ℤ[i]` (`3 ≡ 3 mod 4`). -/
theorem prime_three_gaussianInt : Prime (3 : GaussianInt) := by
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)

/-- The field `ℚ(i) = ℚ(ζ_4)`. -/
abbrev Ks4 : Type := CyclotomicField 4 ℚ

/-- `ℚ(i)` is the fourth cyclotomic extension of `ℚ` (for the default `ℚ`-algebra structure). -/
instance : IsCyclotomicExtension {4} ℚ Ks4 := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  convert CyclotomicField.isCyclotomicExtension 4 ℚ
  all_goals rfl

/-- `ℚ(i)/ℚ` is abelian. -/
instance : IsAbelianGalois ℚ Ks4 :=
  IsCyclotomicExtension.isAbelianGalois (S := {4}) (K := ℚ) (L := Ks4)

/-- `ℚ` has no places over `ℚ`: a valuation subring containing `ℚ` is everything. -/
instance : IsEmpty (Place ℚ ℚ) :=
  ⟨fun A => A.2.1 (eq_top_iff.2 fun x _ => by simpa using A.2.2 x)⟩

/-- The idèle group of `ℚ` over `ℚ` is trivial. -/
instance : Subsingleton (IdeleGroup ℚ ℚ) :=
  ⟨fun _ _ => Units.ext (RestrictedProduct.ext _ _ fun v => isEmptyElim v)⟩

/-- `[ℚ(i) : ℚ] = 2`. -/
theorem finrank_ks4 : Module.finrank ℚ Ks4 = 2 := by
  rw [IsCyclotomicExtension.finrank (n := 4) (L := Ks4)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))]
  decide

/-- A finite abelian extension `L/K` with a `K`-embedding into `Ks` gives an intermediate field of
`K^ab/K` (`K^ab` taken in `Ks`), finite and abelian over `K`, of degree `[L:K]`. -/
theorem exists_intermediateField_maximalAbelianExtension {K L Ks : Type*} [Field K] [Field L]
    [Field Ks] [Algebra K L] [Algebra K Ks] [FiniteDimensional K L] [IsAbelianGalois K L]
    (f : L →ₐ[K] Ks) :
    ∃ (F : IntermediateField K (maximalAbelianExtension K Ks)) (_ : FiniteDimensional K F)
      (_ : IsAbelianGalois K F), Module.finrank K F = Module.finrank K L := by
  let e₁ := AlgEquiv.ofInjectiveField f
  have : FiniteDimensional K f.fieldRange := e₁.toLinearEquiv.finiteDimensional
  have : IsAbelianGalois K f.fieldRange := IsAbelianGalois.of_algHom e₁.symm.toAlgHom
  have h : f.fieldRange ≤ maximalAbelianExtension K Ks :=
    le_iSup_of_le f.fieldRange (le_iSup_of_le inferInstance (le_iSup_of_le inferInstance le_rfl))
  let e := e₁.trans (IntermediateField.restrictAlgEquiv h)
  exact ⟨_, e.toLinearEquiv.finiteDimensional, IsAbelianGalois.of_algHom e.symm.toAlgHom,
    e.toLinearEquiv.finrank_eq.symm⟩

/-- `a^{[F:K]}` is a local norm from `F` at every place, for every idèle `a` of `K`.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
theorem pow_finrank_mem_localNormSubgroup (k K : Type u) [Field k] [Field K] [Algebra k K]
    (F : Type v) [Field F] [Algebra K F] (a : IdeleGroup k K) :
    a ^ Module.finrank K F ∈ IdeleGroup.localNormSubgroup k K F := by
  rw [IdeleGroup.localNormSubgroup, Subgroup.mem_iInf]
  intro w
  rw [Subgroup.mem_comap, MonoidHom.mem_range]
  refine ⟨Units.map (algebraMap w.Completion (w.Completion ⊗[K] F)).toMonoidHom
    (Units.map (RestrictedProduct.evalMonoidHom (fun x : Place k K => x.Completion) w) a), ?_⟩
  ext
  have h := Algebra.norm_algebraMap (S := w.Completion ⊗[K] F) ((a : AdeleRing k K) w)
  rw [Module.finrank_baseChange] at h
  simpa using h

/-- For the trivial extension `F = K` every idèle is a norm: `N(J_K) = J_K`.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
theorem localNormSubgroup_self_eq_top (k K : Type u) [Field k] [Field K] [Algebra k K] :
    IdeleGroup.localNormSubgroup k K K = ⊤ :=
  eq_top_iff.2 fun a _ => by
    simpa using pow_finrank_mem_localNormSubgroup k K K a

/-- A reciprocity law `r` kills the principal idèles `K^×` modulo every finite abelian `F`.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
theorem IsReciprocityLaw.principal_le_ker {k K : Type u} [Field k] [Field K] [Algebra k K]
    {Ks : Type v} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    {r : IdeleGroup k K →* Gal(↥(maximalAbelianExtension K Ks)/K)}
    (h : IsReciprocityLaw k K Ks r) (F : IntermediateField K (maximalAbelianExtension K Ks))
    [FiniteDimensional K F] [IsAbelianGalois K F] :
    IdeleGroup.principal k K ≤ ((AlgEquiv.restrictNormalHom F).comp r).ker :=
  (h F).2 ▸ le_sup_left

/-- When the idèle group of `K` is trivial (no places), no `r` is a reciprocity law as soon as
`K^ab` contains a finite abelian `F ≠ K`: `a ↦ r(a)|_F` cannot be onto `Gal(F/K)`.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
theorem not_isReciprocityLaw_of_subsingleton {k K : Type u} [Field k] [Field K] [Algebra k K]
    [Subsingleton (IdeleGroup k K)] {Ks : Type v} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
    (r : IdeleGroup k K →* Gal(↥(maximalAbelianExtension K Ks)/K))
    (F : IntermediateField K (maximalAbelianExtension K Ks)) [FiniteDimensional K F]
    [IsAbelianGalois K F] (hF : 1 < Module.finrank K F) : ¬IsReciprocityLaw k K Ks r := by
  intro h
  have hall : ∀ σ : Gal(↥F/K), σ = 1 := fun σ => by
    obtain ⟨a, rfl⟩ := (h F).1 σ
    rw [Subsingleton.elim a 1, map_one]
  have : Unique Gal(↥F/K) := ⟨⟨1⟩, hall⟩
  have hc := IsGalois.card_aut_eq_finrank (F := K) (E := F)
  rw [Nat.card_unique] at hc
  omega

/-- No homomorphism `J_ℚ → Gal(ℚ^ab/ℚ)` is a reciprocity law for `ℚ/ℚ`, `ℚ^ab` taken in a
separable closure `Ks` of `ℚ`: there are no places, so `J_ℚ = 1`, but `ℚ^ab` contains a copy `F` of
`ℚ(i)` and `Gal(F/ℚ)` has two elements.
See more: milne-adt, §A, unnumbered, prose after Lemma A.10.
See more: frenkel-lectures-langlands-cft, p. 14, prose.
Catalogue: nt-def-reciprocity-law-class-field-theory. -/
theorem not_isReciprocityLaw_rat_ks4 (Ks : Type v) [Field Ks] [Algebra ℚ Ks] [IsSepClosure ℚ Ks] :
    ∀ r, ¬IsReciprocityLaw ℚ ℚ Ks r := by
  intro r
  have : IsSepClosed Ks := IsSepClosure.sep_closed ℚ
  obtain ⟨F, _, _, hF⟩ :=
    exists_intermediateField_maximalAbelianExtension (IsSepClosed.lift : Ks4 →ₐ[ℚ] Ks)
  exact not_isReciprocityLaw_of_subsingleton r F (by rw [hF, finrank_ks4]; decide)

/-- `⟨3/π⟩ = i` for `π = -1 + 2i`: `3^{(5-1)/4} = 3 ≡ i mod π` (`3 - i = π(-1 - i)`).
Original citation: Milne (2020), Class Field Theory, p. 243.
See more: Sharifi, Algebraic Number Theory, Definition 13.10.2 (n = 4, K = Q(i)).
Catalogue: nt-def-quartic-residue-symbol. -/
theorem quarticResidueSymbol_three_pi5 :
    ((GaussianInt.quarticResidueSymbol 3 pi5 prime_pi5 pi5_not_dvd_two pi5_not_dvd_three :
      GaussianIntˣ) : GaussianInt) = ⟨0, 1⟩ := by
  have he : (pi5.norm.natAbs - 1) / 4 = 1 := by decide
  rw [GaussianInt.quarticResidueSymbol, he,
    if_neg fun h => absurd (toZMod5_eq_zero_of_dvd h)
      (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide),
    if_pos ⟨⟨-1, -1⟩, by decide⟩]
  decide

/-- An example at the primary prime `π = -1 + 2i` and `α = 4`: `⟨4/π⟩ = 1` iff `4` is a
fourth power mod `π`; both fail (`⟨4/π⟩ = -1`, and the fourth powers mod `π` are `0, 1`).
Original citation: Milne (2020), Class Field Theory, p. 243.
See more: Sharifi, Algebraic Number Theory, Definition 13.10.2 (n = 4, K = Q(i)).
Catalogue: nt-def-quartic-residue-symbol. -/
theorem quarticResidueSymbol_four_pi5_eq_one_iff :
    GaussianInt.quarticResidueSymbol 4 pi5 prime_pi5 pi5_not_dvd_two pi5_not_dvd_four = 1 ↔
      ∃ x : GaussianInt, pi5 ∣ x ^ 4 - 4 := by
  have he : (pi5.norm.natAbs - 1) / 4 = 1 := by decide
  refine iff_of_false ?_ ?_
  · rw [GaussianInt.quarticResidueSymbol, he,
      if_neg fun h => absurd (toZMod5_eq_zero_of_dvd h)
        (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide),
      if_neg fun h => absurd (toZMod5_eq_zero_of_dvd h)
        (by rw [toZMod5, Zsqrtd.lift_apply_apply]; decide),
      if_pos ⟨⟨-1, -2⟩, by decide⟩]
    intro h
    exact absurd (congrArg (fun u : rootsOfUnity 4 GaussianInt =>
      ((u : GaussianIntˣ) : GaussianInt)) h) (by decide)
  · rintro ⟨x, hx⟩
    have h := toZMod5_eq_zero_of_dvd hx
    simp only [map_sub, map_pow, map_ofNat] at h
    generalize toZMod5 x = y at h
    revert y; decide

/-- `⟨(1+i)/3⟩ = -i` at the inert prime `3` (`N3 = 9`): `(1+i)^{(9-1)/4} = 2i ≡ -i mod 3`.
Original citation: Milne (2020), Class Field Theory, p. 243.
See more: Sharifi, Algebraic Number Theory, Definition 13.10.2 (n = 4, K = Q(i)).
Catalogue: nt-def-quartic-residue-symbol. -/
theorem quarticResidueSymbol_one_add_i_three :
    ((GaussianInt.quarticResidueSymbol ⟨1, 1⟩ 3 prime_three_gaussianInt
      (fun h => absurd (gaussianInt_norm_dvd_norm h) (by decide))
      (fun h => absurd (gaussianInt_norm_dvd_norm h) (by decide)) :
      GaussianIntˣ) : GaussianInt) = ⟨0, -1⟩ := by
  have he : ((3 : GaussianInt).norm.natAbs - 1) / 4 = 2 := by decide
  rw [GaussianInt.quarticResidueSymbol, he,
    if_neg fun h => absurd (gaussianInt_norm_dvd_norm h) (by decide),
    if_neg fun h => absurd (gaussianInt_norm_dvd_norm h) (by decide),
    if_neg fun h => absurd (gaussianInt_norm_dvd_norm h) (by decide)]
  decide

