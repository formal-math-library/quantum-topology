/-
Composition multiplicities of representations of quantum groups in the library's two forms.
-/
import Canon.Bridge.Proofs.Export.Category.GrothendieckClass
import Canon.Lemmas.QuantumGroup.HighestWeight.LengthGrading
import Canon.Lemmas.TensorCat.ModuleSubcategory
import Canon.QuantumGroup.QuantumAffineRestriction

/-!
# Composition multiplicities

`QuantumGroup.Uq.multiplicity` counts the factors of a composition series of a representation that
are isomorphic to a given simple highest weight module, and `Canon.multiplicity` counts the factors
of an object of any abelian category with objects of finite length.  In the category of modules of
finite length the two numbers are equal.

## Main results

* `SharedLemmasB.CompositionCount.multiplicity_eq_chainCount`: the number of factors in the category
  of modules of finite length is the number of factors of a chain of submodules.
* `SharedLemmasB.CompositionCount.uqMultiplicity_eq`: the two notions agree on representations.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe v u

noncomputable section

namespace SharedLemmasB.CompositionCount

variable {A : Type u} [Ring A]

/-- The modules of finite length over a ring, among all modules. -/
def finiteLength (A : Type u) [Ring A] : ObjectProperty (ModuleCat.{v} A) :=
  fun M => IsFiniteLength A M

/-- A submodule of a module of finite length has finite length. -/
theorem isFiniteLength_of_injective {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M →ₗ[A] N) (hf : Function.Injective f) (h : IsFiniteLength A N) :
    IsFiniteLength A M := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 h
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_injective f hf, isArtinian_of_injective f hf⟩

/-- A quotient of a module of finite length has finite length. -/
theorem isFiniteLength_of_surjective {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (f : M →ₗ[A] N) (hf : Function.Surjective f) (h : IsFiniteLength A M) :
    IsFiniteLength A N := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 h
  exact isFiniteLength_iff_isNoetherian_isArtinian.2
    ⟨isNoetherian_of_surjective f (LinearMap.range_eq_top.2 hf), isArtinian_of_surjective M f hf⟩

instance : (finiteLength.{v} A).ContainsZero :=
  ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _, .of_subsingleton⟩

instance : (finiteLength.{v} A).IsClosedUnderSubobjects :=
  ⟨fun f _ h => isFiniteLength_of_injective f.hom ((ModuleCat.mono_iff_injective f).1 ‹_›) h⟩

instance : (finiteLength.{v} A).IsClosedUnderQuotients :=
  ⟨fun f _ h => isFiniteLength_of_surjective f.hom ((ModuleCat.epi_iff_surjective f).1 ‹_›) h⟩

instance : (finiteLength.{v} A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨p⟩
    have h : ∀ j, IsNoetherian A (p.diag.obj ⟨j⟩) ∧ IsArtinian A (p.diag.obj ⟨j⟩) := fun j =>
      isFiniteLength_iff_isNoetherian_isArtinian.1 (p.prop_diag_obj _)
    have := fun j => (h j).1
    have := fun j => (h j).2
    let f : X →ₗ[A] Π j : J, p.diag.obj ⟨j⟩ := LinearMap.pi fun j => (p.π.app ⟨j⟩).hom
    have hf : Function.Injective f := fun x y hxy =>
      Concrete.isLimit_ext _ p.isLimit _ _ fun j => congrFun hxy j.as
    exact isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_injective f hf, isArtinian_of_injective f hf⟩⟩

/-- Finite length passes to submodules and quotients. -/
theorem isSubquotientClosed : ModuleSub.IsSubquotientClosed (finiteLength.{v} A) where
  zero := .of_subsingleton
  sub _ h N := isFiniteLength_of_injective N.subtype N.injective_subtype h
  quot _ h N := isFiniteLength_of_surjective N.mkQ N.mkQ_surjective h

/-- An object of the category of modules of finite length is Artinian and Noetherian. -/
theorem isArtinianObject_and_isNoetherianObject (X : (finiteLength.{v} A).FullSubcategory) :
    IsArtinianObject X ∧ IsNoetherianObject X := by
  rw [← hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject]
  exact ModuleSub.induction_of_isFiniteLength isSubquotientClosed _ (fun X h => .zero X h)
    (fun i p w hi hp hX hZ => .step i p w hi hp hX hZ) X X.property

instance (X : (finiteLength.{v} A).FullSubcategory) : IsArtinianObject X :=
  (isArtinianObject_and_isNoetherianObject X).1

instance (X : (finiteLength.{v} A).FullSubcategory) : IsNoetherianObject X :=
  (isArtinianObject_and_isNoetherianObject X).2

/-- Objects are isomorphic exactly when their modules are. -/
theorem nonempty_iso_iff (X Y : (finiteLength.{v} A).FullSubcategory) :
    Nonempty (X ≅ Y) ↔ Nonempty (X.obj ≃ₗ[A] Y.obj) :=
  ⟨fun ⟨e⟩ => ⟨((finiteLength A).ι.mapIso e).toLinearEquiv⟩,
    fun ⟨e⟩ => ⟨ObjectProperty.isoMk _ e.toModuleIso⟩⟩

/-- The number of factors of an object of the category of modules of finite length that are
isomorphic to `S` is the number of factors isomorphic to `S` of any composition series of
submodules. -/
theorem multiplicity_eq_chainCount (X S : (finiteLength.{v} A).FullSubcategory) [Simple S]
    (s : CompositionSeries (Submodule A X.obj)) (hb : s.head = ⊥) (ht : s.last = ⊤) :
    Canon.multiplicity Unit X (Canon.SimpleClass.mk S) =
      CompositionMultiplicity.chainCount S.obj s := by
  suffices h : ∀ (M : Type v) [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M)
      (s : CompositionSeries (Submodule A M)), s.head = ⊥ → s.last = ⊤ →
      Canon.multiplicity Unit (⟨ModuleCat.of A M, hM⟩ : (finiteLength.{v} A).FullSubcategory)
        (Canon.SimpleClass.mk S) = CompositionMultiplicity.chainCount S.obj s from
    h X.obj X.property s hb ht
  intro M _ _ hM
  induction hM with
  | @of_subsingleton M _ _ _ =>
    intro s _ _
    rw [Canon.multiplicity_of_isZero _ ((ModuleSub.isZero_iff_subsingleton _).2 ‹_›)]
    have : IsEmpty (Fin s.length) := ⟨fun i => (s.step i).lt.ne (Subsingleton.elim _ _)⟩
    exact (Nat.card_of_isEmpty).symm
  | @of_simple_quotient M _ _ N _ hN ih =>
    intro s hb ht
    have hM := IsFiniteLength.of_simple_quotient hN
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hN
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1
      (isFiniteLength_of_surjective N.mkQ N.mkQ_surjective hM)
    obtain ⟨a, hab, hat⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A N
    obtain ⟨b, hbb, hbt⟩ := exists_compositionSeries_of_isNoetherian_isArtinian A (M ⧸ N)
    let Y : (finiteLength.{v} A).FullSubcategory := ⟨ModuleCat.of A M, hM⟩
    let Q := ModuleSub.quotObj isSubquotientClosed Y N
    have hQ : Simple Q := by
      have : IsSimpleModule A Q.obj := ‹IsSimpleModule A (M ⧸ N)›
      exact ModuleSub.simple_of_isSimpleModule isSubquotientClosed _
    have hS : (ShortComplex.mk _ _ (ModuleSub.subι_quotπ isSubquotientClosed Y N)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _
          (ModuleSub.isColimitQuot isSubquotientClosed Y N)
        mono_f := (ModuleSub.mono_iff_injective isSubquotientClosed _).2 N.injective_subtype
        epi_g := (ModuleSub.epi_iff_surjective isSubquotientClosed _).2 N.mkQ_surjective }
    refine (Canon.multiplicity_shortExact _ hS _).trans ?_
    rw [CompositionMultiplicity.chainCount_add N s hb ht a hab hat b hbb hbt]
    refine congrArg₂ (· + ·) (ih a hab hat) ((Canon.multiplicity_simple _ Q _).trans ?_)
    rw [CompositionMultiplicity.chainCount_of_pi (n := 1) (L := fun _ => M ⧸ N)
      (LinearEquiv.funUnique (Fin 1) A (M ⧸ N)).symm b hbb hbt]
    have hiso := Canon.SimpleClass.mk_eq_mk_iff.trans (nonempty_iso_iff Q S)
    by_cases h : Canon.SimpleClass.mk Q = Canon.SimpleClass.mk S
    · rw [if_pos h, Nat.card_eq_one_iff_unique.2]
      exact ⟨inferInstance, ⟨0, hiso.1 h⟩⟩
    · rw [if_neg h]
      have : IsEmpty {j : Fin 1 // Nonempty ((M ⧸ N) ≃ₗ[A] S.obj)} :=
        ⟨fun j => h (hiso.2 j.2)⟩
      exact Nat.card_of_isEmpty.symm

section QuantumGroup

open QuantumGroup

variable {I Λ : Type} [AddCommGroup Λ] {C : CartanDatum I} (q : ℂˣ) (R : LatticeDatum C Λ)

/-- A finite-dimensional representation of a quantum group, as a module of finite length. -/
def ofRep (M : Hopf.FDRep ℂ (Uq ℂ q R)) : (finiteLength.{0} (Uq ℂ q R)).FullSubcategory :=
  ⟨ModuleCat.of _ (RepModule M.ρ),
    have : FiniteDimensional ℂ (RepModule M.ρ) := inferInstanceAs (FiniteDimensional ℂ M.V)
    isFiniteLength_iff_isNoetherian_isArtinian.2
      ⟨isNoetherian_of_tower ℂ inferInstance, isArtinian_of_tower ℂ inferInstance⟩⟩

/-- The simple module `L(λ)` of a quantum group, as a module of finite length. -/
def simple (wt : Λ →+ ℤ) : (finiteLength.{0} (Uq ℂ q R)).FullSubcategory :=
  ⟨ModuleCat.of _ (SimpleModule q R wt),
    have := SimpleModule.isSimpleModule q R wt
    isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨inferInstance, inferInstance⟩⟩

instance (wt : Λ →+ ℤ) : Simple (simple q R wt) :=
  have : IsSimpleModule (Uq ℂ q R) (simple q R wt).obj := SimpleModule.isSimpleModule q R wt
  ModuleSub.simple_of_isSimpleModule isSubquotientClosed _

/-- **The two multiplicities agree.**  The number of factors `L(λ)` of a representation of a quantum
group is the multiplicity of the class of `L(λ)` in the abelian category of modules of finite
length, at every `q`. -/
theorem uqMultiplicity_eq (M : Hopf.FDRep ℂ (Uq ℂ q R)) (wt : Λ →+ ℤ) :
    Uq.multiplicity q R M wt =
      Canon.multiplicity Unit (ofRep q R M) (Canon.SimpleClass.mk (simple q R wt)) :=
  (multiplicity_eq_chainCount (ofRep q R M) (simple q R wt) _
    (Uq.exists_compositionSeries q R M).choose_spec.1
    (Uq.exists_compositionSeries q R M).choose_spec.2).symm

end QuantumGroup

end SharedLemmasB.CompositionCount
