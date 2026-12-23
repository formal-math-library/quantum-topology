import Canon.Lemmas.StatementNotions.WebsterWilliamson.Simplicial.EquivariantComplexes
import Canon.Lemmas.WebsterWilliamson.Variety.AdicImages
import Canon.Lemmas.WebsterWilliamson.Variety.EtaleSite

/-!
# Constructible complexes on a variety

Let `X` be a separated scheme of finite type over a finite field, regarded as its quotient by the
trivial group. The constructible complexes of `ℓ`-adic sheaves on this quotient stack are the same
as the objects of the derived category `D^b_c(X, O)`, which are complexes on the étale site of `X`.

## Main definitions

* `WebsterWilliamson.Adic.etaleComplex X E`: the objects of `D^b_c(X, O)`.
* `WebsterWilliamson.Adic.restrictVariety X E`: the restriction to the étale site.
* `WebsterWilliamson.Adic.varietyEquivalence X E F`: the equivalence of triangulated categories.

## Main results

* `WebsterWilliamson.SmallSite.isConstructibleSheaf_iff_exists_iso`
* `WebsterWilliamson.Adic.isEquivalence_restrictVariety`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace WebsterWilliamson.SmallSite

open QuotientStack LisseEtale Adic

variable {R : Type} [CommRing R]

instance {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] :
    (constructibleEtaleSheaf R X).IsClosedUnderIsomorphisms where
  of_iso e h := isStratifiedConstructibleEtale_iff.2 fun Z hZ hZ' ↦
    have ⟨U, hU, hU', h⟩ := isStratifiedConstructibleEtale_iff.1 h Z hZ hZ'
    ⟨U, hU, hU', h.of_iso ((sheafCompose X.smallEtaleTopology
      (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).mapIso e)⟩

variable {k : Type} [Field k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom]

/-- The constructible sheaves on the lisse-étale site of `X` that a number kills are the inverse
images of the constructible sheaves on the étale site. -/
theorem isConstructibleSheaf_iff_exists_iso {V : Sheaf (lisseEtaleTopology (schemeStack X) k)
    (ModuleCat.{0} R)} {a : ℕ} [Finite (R ⧸ Ideal.span {(a : R)})] (hV : a • 𝟙 V = 0) :
    SchemeSite.IsConstructibleSheaf (toTop _ k) (LisseEtale.etale _ k) V ↔
      ∃ W, constructibleEtaleSheaf R X.left W ∧ Nonempty ((ofVariety X R).obj W ≅ V) := by
  have := noetherianSpace (X := X)
  let E := etaleSheafEquivalence X R
  refine ⟨fun h ↦ ?_, fun ⟨W, hW, ⟨e⟩⟩ ↦ ?_⟩
  · have := isIso_counit_app ((isSchemeSite _ k).isCartesian_iff.2 h.2)
    exact ⟨_, constructibleEtaleSheaf_toVariety h,
      ⟨(ofEtaleSite X k R).mapIso (E.unitIso.symm.app _) ≪≫
        asIso ((etaleSiteAdjunction X k R).counit.app V)⟩⟩
  · refine isConstructibleSheaf_of_toVariety (a := (a : R)) (fun p s ↦ ?_)
      ((isSchemeSite _ k).isCartesian_iff.1 ((isCartesian_ofEtaleSite _).of_iso
        ((sheafToPresheaf _ _).mapIso e))) ((constructibleEtaleSheaf R X.left).prop_of_iso
          ((asIso ((varietyAdjunction X R).unit.app W)) ≪≫ (toVariety X R).mapIso e) hW)
    rw [Nat.cast_smul_eq_nsmul]
    exact congr(($hV).hom.app p s)

instance : (schemeStack X).IsAlgebraic where
  exists_group := ⟨_, isAffine_algSpec (.of k k), smooth_algSpec (.of k k),
    ⟨isoAlgSpec (trivialGroupCorepresentableBy k)⟩⟩
  exists_space := ⟨X, inferInstance, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

end WebsterWilliamson.SmallSite

namespace WebsterWilliamson.Adic

open QuotientStack SmallSite

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

variable (X : Scheme.{0}) (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The modules over the projective system of the rings `O / ℓ ^ m` on the étale site of a scheme,
for the ring `O` of integers of `E`. -/
abbrev EtaleModule : Type 1 :=
  PowerSystem (Sheaf X.smallEtaleTopology (ModuleCat.{0} (IntegerRing E))) ℓ

/-- The objects of the derived category `D^b_c(X, O)` of a scheme `X`, for the ring `O` of integers
of `E`: the bounded complexes of modules over the rings `O / ℓ ^ m` on the étale site of `X`, such
that the members of the cohomology are constructible sheaves, and the `m`-th member of the complex
is the derived tensor product of the next one with `O / ℓ ^ m`. -/
def etaleComplex : ObjectProperty (DerivedCategory.Plus (EtaleModule X E)) :=
  adicComplex ℓ (constructibleEtaleSheaf (IntegerRing E) X)

end

variable {k : Type} [Field k] [Fintype k] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
  [IsSeparated X.hom] [QuasiCompact X.hom] [NeZero (ℓ : k)]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E]

omit [NeZero (ℓ : k)] in
variable {X E} in
/-- The constructible sheaves on the lisse-étale site of `X` that a power of `ℓ` kills are the
inverse images of the constructible sheaves on the étale site. -/
theorem constructibleBaseSheaf_iff_exists_iso (m : ℕ) (V : Sheaf (lisseEtaleTopology (schemeStack X)
    k) (ModuleCat.{0} (IntegerRing E))) (hV : ℓ ^ m • 𝟙 V = 0) :
    constructibleBaseSheaf (schemeStack X) (IntegerRing E) V ↔
      ∃ W, constructibleEtaleSheaf (IntegerRing E) X.left W ∧
        Nonempty ((ofVariety X (IntegerRing E)).obj W ≅ V) := by
  have : Finite (IntegerRing E ⧸ Ideal.span {((ℓ ^ m : ℕ) : IntegerRing E)}) := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow]
    exact finite_quotient_span_pow ℓ (IntegerRing E) m
  exact isConstructibleSheaf_iff_exists_iso X hV

instance : (constructibleBaseSheaf (schemeStack X) (IntegerRing E)).IsClosedUnderIsomorphisms :=
  (LisseEtale.isSchemeSite (schemeStack X) k).isClosedUnderIsomorphisms_isConstructibleSheaf

variable {X E} in
/-- The restriction of a constructible complex to the étale site of `X` is constructible. -/
theorem etaleComplex_toVariety {K : DerivedCategory.Plus (BaseModule (schemeStack X) _ ℓ)}
    (hK : constructibleBaseComplex (schemeStack X) E K) : etaleComplex X.left E
      ((mapPowerSystem ℓ (toVariety X (IntegerRing E))).mapDerivedPlus.obj K) :=
  have := noetherianSpace (X := X)
  adicComplex_obj (varietyAdjunction X _) constructibleBaseSheaf_iff_exists_iso
    ((constructibleBaseComplex_eq_adicComplex _ E).le _ hK)

/-- The restriction of constructible complexes on a variety to its étale site. -/
def restrictVariety : (constructibleBaseComplex (schemeStack X) E).FullSubcategory ⥤
    (etaleComplex X.left E).FullSubcategory :=
  (etaleComplex X.left E).lift ((constructibleBaseComplex (schemeStack X) E).ι ⋙
    (mapPowerSystem ℓ (toVariety X (IntegerRing E))).mapDerivedPlus) fun K ↦
      etaleComplex_toVariety K.property

/-- The constructible complexes over a finite field on a variety `X` are the objects of
`D^b_c(X, O)`. -/
instance isEquivalence_restrictVariety : (restrictVariety X E).IsEquivalence := by
  have := noetherianSpace (X := X)
  have key {P : ObjectProperty (DerivedCategory.Plus (BaseModule (schemeStack X) _ ℓ))}
      (h : adicComplex ℓ (constructibleBaseSheaf (schemeStack X) (IntegerRing E)) = P) (h') :
      ((etaleComplex X.left E).lift (P.ι ⋙
        (mapPowerSystem ℓ (toVariety X (IntegerRing E))).mapDerivedPlus) h').IsEquivalence := by
    subst h
    exact isEquivalence_adicComplex_lift (varietyAdjunction X _)
      constructibleBaseSheaf_iff_exists_iso h'
  exact key (constructibleBaseComplex_eq_adicComplex _ E).symm _

instance : (etaleComplex X.left E).IsTriangulated := by
  have := noetherianSpace (X := X)
  have h : (constructibleBaseComplex (schemeStack X) E).inverseImage
      (mapPowerSystem ℓ (ofVariety X (IntegerRing E))).mapDerivedPlus = etaleComplex X.left E := by
    rw [constructibleBaseComplex_eq_adicComplex]
    exact funext fun K ↦ propext (adicComplex_mapDerivedPlus_iff (varietyAdjunction X _)
      constructibleBaseSheaf_iff_exists_iso)
  have : (constructibleBaseComplex (schemeStack X) E).IsClosedUnderIsomorphisms :=
    inferInstanceAs (generatedComplex _).IsClosedUnderIsomorphisms
  exact h ▸ inferInstance

instance : (restrictVariety X E).CommShift ℤ :=
  inferInstanceAs (((etaleComplex X.left E).lift _ _).CommShift ℤ)

instance : (restrictVariety X E).IsTriangulated :=
  inferInstanceAs ((etaleComplex X.left E).lift _ _).IsTriangulated

variable (F : Type) [Field F] [Algebra k F] [IsAlgClosure k F]

/-- The constructible complexes on a variety `X`, regarded as its quotient by the trivial group, are
the objects of `D^b_c(X, O)`. -/
def varietyEquivalence : (constructibleComplex (schemeStack X) F E).FullSubcategory ≌
    (etaleComplex X.left E).FullSubcategory :=
  (extendComplex (schemeStack X) E F).asEquivalence.symm.trans (restrictVariety X E).asEquivalence

instance : (varietyEquivalence X E F).functor.CommShift ℤ :=
  inferInstanceAs (((extendComplex (schemeStack X) E F).inv ⋙ restrictVariety X E).CommShift ℤ)

/-- The equivalence is one of triangulated categories. -/
instance : (varietyEquivalence X E F).functor.IsTriangulated :=
  inferInstanceAs ((extendComplex (schemeStack X) E F).inv ⋙ restrictVariety X E).IsTriangulated

end WebsterWilliamson.Adic
