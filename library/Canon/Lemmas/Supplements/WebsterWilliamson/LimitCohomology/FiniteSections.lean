import Canon.Lemmas.CategoryTheory.Abelian.ExtExactFunctor
import Canon.Lemmas.Supplements.WebsterWilliamson.LimitCohomology.RepresentedSections
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ConstructibleTowers
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FiniteWeilMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DerivedFunctors
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantConstructible
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex

/-!
# Finite cohomology of the members of constructible complexes

Let `O` be the ring of integers of a finite extension of the field of `ℓ`-adic numbers. The
constructible sheaves of modules over `O / ℓ ^ m` on an algebraic quotient stack have only finitely
many extensions. So the cohomology groups of the members of a constructible complex with
coefficients in `O` are finite.

## Main results

* `WebsterWilliamson.Adic.finite_ext_regular_of_nsmul`: the extensions of the Weil sheaf that
  represents the global sections.
* `WebsterWilliamson.Adic.finite_derivedSections`: the cohomology groups.
-/

open CategoryTheory Limits Opposite Abelian DerivedCategory StatementNotions.WebsterWilliamson

noncomputable section

universe w v u

namespace WebsterWilliamson

open QuotientStack Supplements Supplements.WebsterWilliamson FurtherNotions.WebsterWilliamson

/-- There are finitely many maps between the shifts of two objects, if there are finitely many
extensions. -/
theorem finite_shiftedHom {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [HasExt.{w} A] {X Y : A} (h : ∀ n, Finite (Ext X Y n)) (i : ℤ) :
    Finite ((singleFunctor A 0).obj X ⟶ ((singleFunctor A 0).obj Y)⟦i⟧) := by
  obtain hi | hi := lt_or_ge i 0
  · exact @Finite.of_subsingleton _ (subsingleton_of_forall_eq 0 fun f ↦
      TStructure.t.zero_of_isLE_of_isGE f 0 (-i) (by lia) inferInstance
        (TStructure.t.isGE_shift _ 0 _ _ (add_neg_cancel i)))
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have := h n
    exact .of_equiv _ Ext.homEquiv

/-- The object without its isomorphism is injective, if the object with it is. -/
theorem IsoAlgebra.injective_forget_obj {A : Type u} [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{0} A] {P : A ⥤ A} [P.IsEquivalence] {T : ℤ → A ⥤ A} (z : T 0 ≅ 𝟭 A)
    (s : ∀ {m n : ℤ}, m + 1 = n → (T n ⋙ P ≅ T m)) [∀ n, (T n).PreservesMonomorphisms]
    {I : IsoAlgebra P} (_ : Injective I) : Injective ((IsoAlgebra.forget P).obj I) := by
  have := Abelian.hasFiniteBiproducts (C := A)
  have : AB4OfSize.{0} A := AB4.of_AB5 A
  have : (IsoAlgebra.free z s).PreservesMonomorphisms := ⟨fun i _ ↦ mono_free_map z s i⟩
  exact Injective.injective_of_adjoint (freeAdjunction z s) I

namespace WeilModule

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The underlying sheaf of an injective Weil sheaf is injective. -/
theorem injective_forget_obj {I : WeilModule S F R} (hI : Injective I) :
    Injective ((forget S F R).obj I) := by
  have (n : ℤ) : (frobeniusPower S F R n).PreservesMonomorphisms :=
    have : (frobeniusPower S F R n).IsRightAdjoint := WeightDuality.isRightAdjoint_siteRestriction _
    inferInstance
  exact IsoAlgebra.injective_forget_obj (P := frobeniusSheafPullback S F R)
    (T := frobeniusPower S F R) (frobeniusPowerZero S F R) (frobeniusPowerCompPullback S F R) hI

end WeilModule

namespace Adic

open WeilModule

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {m : ℕ}

instance : PreservesFiniteLimits (restrictScalars S F
    (Ideal.Quotient.mk (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}))) :=
  preservesFiniteLimits_of_natIso (ofReducedRingCompι S F E m)

instance : PreservesFiniteColimits (restrictScalars S F
    (Ideal.Quotient.mk (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}))) :=
  preservesFiniteColimits_of_natIso (ofReducedRingCompι S F E m)

theorem nsmul_id_restrictScalars_obj (V : WeilModule S F (ReducedRing E m)) :
    ℓ ^ m • 𝟙 ((restrictScalars S F (Ideal.Quotient.mk
      (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}))).obj V) = 0 :=
  ((ofReducedRing S F E m).obj V).property

/-- The regular Weil sheaf has no extensions by an injective Weil sheaf of modules over
`O / ℓ ^ m`. -/
theorem ext_regular_eq_zero [HasExt.{w} (WeilModule S F (IntegerRing E))]
    (I : WeilModule S F (ReducedRing E m)) [Injective I] {n : ℕ}
    (x : Ext (regular S F (IntegerRing E)) ((restrictScalars S F (Ideal.Quotient.mk
      (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}))).obj I) (n + 1)) : x = 0 := by
  have := full_restrictScalars S F (φ := Ideal.Quotient.mk
    (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)})) Ideal.Quotient.mk_surjective
  refine ext_eq_zero_of_injective
    (τ := ℓ ^ m • 𝟙 (𝟭 (WeilModule S F (IntegerRing E))))
    (i := restrictScalars S F (Ideal.Quotient.mk (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)})))
    (fun V ↦ ⟨fun h ↦ essImage_restrictScalars S F h, fun ⟨W, ⟨e⟩⟩ ↦
      (reducedSheaf S F E m).prop_of_iso e (nsmul_id_restrictScalars_obj W)⟩)
    (fun V ↦ ?_) ?_ x
  · obtain ⟨P, p, hp, hP⟩ := Towers.exists_epi_mono_prime_smul V
    exact ⟨P, p, hp, mono_pow_smul hP m⟩
  · exact mono_pow_smul (mono_smul_id_obj (first S F _) (mono_smul_regularSystem F E)) m

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- The regular Weil sheaf has finitely many extensions by a constructible Weil sheaf of modules
over `O / ℓ ^ m`. -/
theorem finite_ext_regular [HasExt.{w} (WeilModule S F (ReducedRing E m))]
    {V : WeilModule S F (ReducedRing E m)} (hV : constructibleSheaf S F _ V.obj.a) (n : ℕ) :
    Finite (Ext (regular S F (ReducedRing E m)) V n) := by
  have := HasExt.standard (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ReducedRing E m)))
  obtain ⟨u, hu⟩ := exists_constant_bijective S F (ReducedRing E m)
  have : Finite (ModuleCat.of (ReducedRing E m) (ReducedRing E m)) :=
    inferInstanceAs (Finite (ReducedRing E m))
  have : Finite (Ext _ ((forget S F _).obj V) n) :=
    finite_ext_of_constructibleSheaf (constructibleSheaf_iff.2
      ⟨fun p Z _ hZ ↦ ⟨Set.univ, isOpen_univ, by simpa using hZ.1,
        Weil.isLocallyConstantOn_constantSheaf (.of (ReducedRing E m) (ReducedRing E m)) _⟩,
          Weil.isInverseImage_constantSheaf _⟩) hV n
  exact .of_injective _ (bijective_precomp_mapExtAddHom (forget S F _) hu (fun I hI _ x ↦
    have := injective_forget_obj hI
    x.eq_zero_of_injective) V n).1

/-- The regular Weil sheaf of modules over `O` has finitely many extensions by a constructible Weil
sheaf that `ℓ ^ m` kills. -/
theorem finite_ext_regular_of_nsmul [HasExt.{w} (WeilModule S F (IntegerRing E))]
    {V : WeilModule S F (IntegerRing E)} (hV : ℓ ^ m • 𝟙 V = 0)
    (hV' : constructibleSheaf S F _ V.obj.a) (n : ℕ) :
    Finite (Ext (regular S F (IntegerRing E)) V n) := by
  have := HasExt.standard (WeilModule S F (ReducedRing E m))
  obtain ⟨W, ⟨i⟩⟩ := essImage_restrictScalars S F hV
  obtain ⟨u, hu⟩ := exists_restrictScalars_bijective S F
    (Ideal.Quotient.mk (Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}))
  have := finite_ext_regular (constructibleSheaf_of_restrictSheaf S F Ideal.Quotient.mk_surjective
    ((constructibleSheaf S F _).prop_of_iso ((forget S F _).mapIso i.symm) hV')) n
  have := Finite.of_surjective _ (bijective_precomp_mapExtAddHom (restrictScalars S F _) hu
    (fun I _ _ x ↦ ext_regular_eq_zero I x) W n).2
  exact .of_surjective (fun y ↦ y.comp (Ext.mk₀ i.hom) (add_zero n)) fun x ↦
    ⟨x.comp (Ext.mk₀ i.inv) (add_zero n), by simp⟩

/-- The cohomology of the members of a constructible complex is finite. -/
theorem finite_derivedSections {K : Plus (ModuleSystem S F E)} (hK : constructibleComplex S F E K)
    (m : ℕ) (j : ℤ) : Finite ((derivedSections S F (IntegerRing E) j).obj
      ((WeilModule.member S F _ m).mapDerivedPlus.obj ((adicι S F E).mapDerivedPlus.obj K))) := by
  let _ := HasDerivedCategory.standard (Rep.{1} (IntegerRing E) (Multiplicative ℤ))
  have := hasExt_of_hasDerivedCategory (WeilModule S F (IntegerRing E))
  let P := (singleFunctor _ 0).obj (regular S F (IntegerRing E))
  let M := (adicι S F E).mapDerivedPlus ⋙ (WeilModule.member S F _ m).mapDerivedPlus ⋙ Plus.ι
  have h : constructibleComplex S F E ≤ (Towers.finiteTarget P).inverseImage M := by
    refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
    rintro _ ⟨V, hV, ⟨e⟩⟩
    let T := WeilModule.member S F (IntegerRing E) m
    let i : (singleFunctor _ 0).obj (T.obj ((adicι S F E).obj V)) ≅ M.obj _ :=
      Plus.ι.mapIso (((singlePlusIso T).app _).symm ≪≫
        T.mapDerivedPlus.mapIso ((singlePlusIso (adicι S F E)).app V).symm) ≪≫ M.mapIso e
    refine (Towers.finiteTarget P).prop_of_iso i (Towers.forall_finite_shift_iff.2
      (finite_shiftedHom (finite_ext_regular_of_nsmul (m := m) ?_ ?_)))
    · exact hom_ext (V.property m)
    · exact (isConstructible_iff.1 hV.1).1 (op m)
  obtain ⟨ε, -⟩ := exists_shiftedHom_equiv (G := sections S F (IntegerRing E)) (j := j)
    (forget₂ (Rep.{1} (IntegerRing E) (Multiplicative ℤ)) (ModuleCat.{1} (IntegerRing E)))
    bijective_map_regularElement rfl
  exact @Finite.of_equiv _ _ (Towers.forall_finite_shift_iff.1 (h K hK) j) (ε _).toEquiv

end Adic

end WebsterWilliamson
