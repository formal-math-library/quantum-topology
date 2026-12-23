import Canon.Lemmas.WebsterWilliamson.GaloisDescent.DerivedFullyFaithful
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.FrobeniusPeriodic
import Canon.Lemmas.WebsterWilliamson.PowerSystems
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstructibleComplex.ModuleSystem

/-!
# Galois descent for complexes of modules over the quotients by the powers of a prime number

Let `k` be a finite field with algebraic closure `F`. The projective systems of sheaves over `k`
whose `m`-th member `ℓ ^ m` kills are the modules over the projective system of the rings
`R / ℓ ^ m`. Their inverse image is a functor to the Weil systems with the same property. It is
fully faithful on the bounded below derived categories.

## Main definitions

* `WebsterWilliamson.Adic.BaseModule S R ℓ`: the modules over the rings `R / ℓ ^ m`.
* `WebsterWilliamson.Adic.extendModule S F R ℓ`: the functor of the inverse image.

## Main result

* `WebsterWilliamson.Adic.full_and_faithful_extendModule`
-/

open CategoryTheory Limits Opposite FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack LisseEtale Charts

/-- The modules over the projective system of the rings `R / ℓ ^ m` on a quotient stack over `k`:
the projective systems of sheaves of `R`-modules whose `m`-th member `ℓ ^ m` kills. -/
abbrev BaseModule {k : Type} [Field k] (S : QuotientStack k) (R : Type) [CommRing R] (ℓ : ℕ) :
    Type 1 :=
  PowerSystem (Sheaf (lisseEtaleTopology S k) (ModuleCat.{0} R)) ℓ

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {ℓ : ℕ}

variable (S F R ℓ) in
/-- The modules over the projective system of the rings `R / ℓ ^ m`, as Weil systems. -/
abbrev WeilModule : Type 1 :=
  (IsModule ℓ : ObjectProperty (WeilSystem S F R)).FullSubcategory

theorem isModule_toSystem_iff {W : WeilSheaf S F R} : IsModule ℓ ((toSystem S F R).obj W) ↔
    ∀ (P : Chart S F) (s : W.obj.obj (op P)), ℓ ^ P.level • s = 0 := by
  refine ⟨fun h P s ↦ ?_, fun h m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ h (p.unop.toChart m) s)))⟩
  let e := P.toScheme 0 le_rfl
  have hs : W.obj.map e.op (W.obj.map (inv e).op s) = s := by
    rw [← ModuleCat.comp_apply, ← W.obj.map_comp, ← op_comp, IsIso.hom_inv_id, op_id, W.obj.map_id,
      ModuleCat.id_apply]
  have h' : ℓ ^ P.level • W.obj.map (inv e).op s = 0 :=
    congr((($(h P.level)).hom.app (op (P.scheme 0))) (W.obj.map (inv e).op s))
  rw [← hs, ← map_nsmul, h', map_zero]

theorem pow_smul_toSystem_inv_eq_zero (V : WeilModule S F R ℓ) (P : Chart S F)
    (s : ((toSystem S F R).inv.obj V.obj).obj.obj (op P)) : ℓ ^ P.level • s = 0 :=
  isModule_toSystem_iff.1 (ObjectProperty.prop_of_iso _
    ((toSystem S F R).asEquivalence.counitIso.symm.app V.obj) V.property) P s

/-- The module of the functions from the integers to the sections of a module, where the Frobenius
automorphism also translates the integers. -/
def coinducedModule (V : WeilModule S F R ℓ) : WeilModule S F R ℓ :=
  let W := (toSystem S F R).inv.obj V.obj
  ⟨(toSystem S F R).obj (coinduced W), isModule_toSystem_iff.2 fun P s ↦ funext fun i ↦
    pow_smul_toSystem_inv_eq_zero V P ((s : ℤ → W.obj.obj (op P)) i)⟩

theorem exists_mono_coinducedModule (V : WeilModule S F R ℓ) :
    ∃ j : V ⟶ coinducedModule V, Mono j := by
  let e := (toSystem S F R).asEquivalence
  let W := (toSystem S F R).inv.obj V.obj
  have : Mono (toCoinduced W) := by
    have (P : (Chart S F)ᵒᵖ) : Mono ((toCoinduced W).hom.app P) :=
      (ModuleCat.mono_iff_injective _).2 (toCoinduced_injective W P)
    exact (sheafToPresheaf _ _).mono_of_mono_map
      (@NatTrans.mono_of_mono_app _ _ _ _ _ _ (toCoinduced W).hom this)
  have h₁ : Mono (e.counitIso.app V.obj).inv := inferInstance
  have h₂ : Mono ((toSystem S F R).map (toCoinduced W)) := inferInstance
  exact ⟨ObjectProperty.homMk ((e.counitIso.app V.obj).inv ≫ (toSystem S F R).map (toCoinduced W)),
    (ObjectProperty.ι _).mono_of_mono_map (mono_comp' h₁ h₂)⟩

variable [S.IsAlgebraic]

theorem isModule_extend (K : BaseModule S R ℓ) :
    IsModule ℓ ((toWeilSheaf S F R ⋙ toSystem S F R).obj K.obj) :=
  isModule_toSystem_iff.2 fun P s ↦ smul_toWeilSheaf_eq_zero (K.property P.level) s

theorem isPowerSystem_fixedSections (V : WeilModule S F R ℓ) :
    IsPowerSystem ℓ (((toSystem S F R).inv ⋙ fixedSections S F R).obj V.obj) := fun m ↦
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    Subtype.ext (pow_smul_toSystem_inv_eq_zero V (q.unop.extend F m) s.1))))

variable (S F R ℓ)

/-- The inverse image of the modules over the projective system of the rings `R / ℓ ^ m`. -/
def extendModule : BaseModule S R ℓ ⥤ WeilModule S F R ℓ :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toWeilSheaf S F R ⋙ toSystem S F R)
    isModule_extend

/-- The fixed sections of the modules over the projective system of the rings `R / ℓ ^ m`. -/
def fixedModule : WeilModule S F R ℓ ⥤ BaseModule S R ℓ :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (toSystem S F R).inv ⋙ fixedSections S F R)
    isPowerSystem_fixedSections

/-- The inverse image of modules is left adjoint to the fixed sections. -/
def extendModuleAdjunction : extendModule S F R ℓ ⊣ fixedModule S F R ℓ :=
  ((toWeilSheafAdjunction S F R).comp
    (toSystem S F R).asEquivalence.toAdjunction).restrictFullyFaithful
      (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _) (Iso.refl _)

instance : (extendModule S F R ℓ).Full :=
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toWeilSheaf S F R ⋙ toSystem S F R)
    _).Full

instance : (extendModule S F R ℓ).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ toWeilSheaf S F R ⋙ toSystem S F R)
    _).Faithful

instance : (extendModule S F R ℓ).Additive where
  map_add := ObjectProperty.hom_ext _
    (ObjectProperty.ι _ ⋙ toWeilSheaf S F R ⋙ toSystem S F R).map_add

instance : (fixedModule S F R ℓ).Additive :=
  (extendModuleAdjunction S F R ℓ).right_adjoint_additive

instance : PreservesFiniteLimits (extendModule S F R ℓ) :=
  preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (extendModule S F R ℓ) :=
  have : PreservesColimitsOfSize.{0, 0} (extendModule S F R ℓ) :=
    (extendModuleAdjunction S F R ℓ).leftAdjoint_preservesColimits
  PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _

variable {S F R ℓ}

/-- The modules that are acyclic for the Frobenius automorphism. -/
def IsAcyclicModule : ObjectProperty (WeilModule S F R ℓ) :=
  (IsFrobeniusAcyclic S F R).inverseImage (ObjectProperty.ι _ ⋙ (toSystem S F R).inv)

instance : (IsAcyclicModule : ObjectProperty (WeilModule S F R ℓ)).IsClosedUnderQuotients where
  prop_of_epi f _ h := (IsFrobeniusAcyclic S F R).prop_of_epi
    ((ObjectProperty.ι _ ⋙ (toSystem S F R).inv).map f) h

theorem isAcyclicModule_coinducedModule (V : WeilModule S F R ℓ) :
    IsAcyclicModule (coinducedModule V) :=
  (IsFrobeniusAcyclic S F R).prop_of_iso ((toSystem S F R).asEquivalence.unitIso.app _)
    (isFrobeniusAcyclic_coinduced _)

theorem isAcyclicModule_of_injective (I : WeilModule S F R ℓ) [Injective I] :
    IsAcyclicModule I := by
  obtain ⟨j, hj⟩ := exists_mono_coinducedModule I
  have := epi_of_epi_fac (Injective.comp_factorThru (𝟙 I) j)
  exact IsAcyclicModule.prop_of_epi (Injective.factorThru (𝟙 I) j)
    (isAcyclicModule_coinducedModule I)

theorem isAcyclicModule_extendModule [IsAlgClosed F] (hℓ : 0 < ℓ) (K : BaseModule S R ℓ) :
    IsAcyclicModule ((extendModule S F R ℓ).obj K) :=
  (IsFrobeniusAcyclic S F R).prop_of_iso ((toSystem S F R).asEquivalence.unitIso.app _)
    (isFrobeniusAcyclic_toWeilSheaf fun m ↦ ⟨ℓ ^ m, pow_pos hℓ m, K.property m⟩)

/-- The functor of the fixed sections is right exact on the short exact sequences that start in an
acyclic module. -/
theorem epi_fixedModule_map {T : ShortComplex (WeilModule S F R ℓ)} (hT : T.ShortExact)
    (h : IsAcyclicModule T.X₁) : Epi ((fixedModule S F R ℓ).map T.g) :=
  (ObjectProperty.ι _).epi_of_epi_map (epi_fixedSections_map
    (hT.map_of_exact (ObjectProperty.ι _ ⋙ (toSystem S F R).inv)) h)

/-- The inverse image of modules over the projective system of the rings `R / ℓ ^ m` is fully
faithful on the bounded below derived categories. -/
theorem full_and_faithful_extendModule [IsAlgClosed F] (hℓ : 0 < ℓ) :
    (extendModule S F R ℓ).mapDerivedPlus.Full ∧ (extendModule S F R ℓ).mapDerivedPlus.Faithful :=
  (extendModuleAdjunction S F R ℓ).full_and_faithful_mapDerivedPlus IsAcyclicModule
    (fun I _ ↦ isAcyclicModule_of_injective I) (isAcyclicModule_extendModule hℓ)
      fun _ ↦ epi_fixedModule_map

end WebsterWilliamson.Adic
