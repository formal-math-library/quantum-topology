import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Maps from the regular sheaf

The hypercohomology over the algebraic closure of a complex of sheaves of modules over the `ℓ`-adic
integers consists of the maps from the regular sheaf.

## Main definitions

* `WebsterWilliamson.RegularCohomology`: the maps from the regular sheaf.
* `WebsterWilliamson.cohomologyFrobenius`: the geometric Frobenius automorphism on them.
* `WebsterWilliamson.regularWeightCohomology`: their part of a given weight.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The translation of the functions on the powers of the Frobenius automorphism. -/
def regularAut : Aut ((Functor.const ℕᵒᵖ).obj (ModuleCat.of ℤ_[ℓ] (ℤ →₀ ℤ_[ℓ]))) :=
  (Functor.const _).mapIso
    (LinearEquiv.toModuleIso (Finsupp.domLCongr (Equiv.addRight (1 : ℤ))))

variable (S) in
/-- The sheaf of the locally constant functions with values in the group ring of the Weil group. Its
maps to a sheaf are the global sections over `F` of the sheaf. -/
def regularSheaf : WeilSheaf S F ℤ_[ℓ] :=
  locallyConstantSheaf F _ (regularAut ℓ) ∅

variable {F ℓ} (K : Type) [Field K] [Algebra ℤ_[ℓ] K]

/-- The maps of some degree from the regular sheaf to a complex, with coefficients in `K`. -/
abbrev RegularCohomology (E : WeilComplex S F ℓ) (j : ℤ) : Type _ :=
  K ⊗[ℤ_[ℓ]] ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf S F ℓ))
    (DerivedCategory.Plus.ι.obj E) j

/-- The geometric Frobenius automorphism on the maps from the regular sheaf. -/
def cohomologyFrobenius (E : WeilComplex S F ℓ) (j : ℤ) : Module.End K (RegularCohomology K E j) :=
  LinearMap.baseChange K (Linear.leftComp ℤ_[ℓ] _
    ((DerivedCategory.singleFunctor _ 0).map (valueEnd F (regularAut ℓ) ∅)))

/-- The composition of the maps from the regular sheaf with a map of complexes. -/
def regularMap {E E' : WeilComplex S F ℓ} (f : E ⟶ E') (j : ℤ) :
    RegularCohomology K E j →ₗ[K] RegularCohomology K E' j :=
  LinearMap.baseChange K
    (Linear.rightComp ℤ_[ℓ] _ ((shiftFunctor _ j).map (DerivedCategory.Plus.ι.map f)))

theorem regularMap_id (E : WeilComplex S F ℓ) (j : ℤ) :
    regularMap K (𝟙 E) j = LinearMap.id := by
  ext
  simp [regularMap]

theorem regularMap_comp {E₁ E₂ E₃ : WeilComplex S F ℓ} (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃)
    (j : ℤ) : regularMap K (f ≫ g) j =
      regularMap K g j ∘ₗ regularMap K f j := by
  ext
  simp [regularMap]

theorem regularMap_add {E E' : WeilComplex S F ℓ} (f g : E ⟶ E') (j : ℤ) :
    regularMap K (f + g) j = regularMap K f j + regularMap K g j := by
  simp only [regularMap, Functor.map_add]
  rw [← LinearMap.baseChange_add]
  congr 1
  ext
  simp

theorem regularMap_comp_frobenius {E E' : WeilComplex S F ℓ} (f : E ⟶ E') (j : ℤ) :
    regularMap K f j ∘ₗ cohomologyFrobenius K E j =
      cohomologyFrobenius K E' j ∘ₗ regularMap K f j := by
  ext
  simp [regularMap, cohomologyFrobenius]

variable [CharZero K]

/-- The part of weight `w` of the maps from the regular sheaf: the sum of the generalised
eigenspaces of the Frobenius automorphism for the Weil numbers of weight `w`. -/
def regularPart (E : WeilComplex S F ℓ) (j w : ℤ) : Submodule K (RegularCohomology K E j) :=
  ⨆ (α : K) (_ : IsWeilNumber (Nat.card k) w α), (cohomologyFrobenius K E j).maxGenEigenspace α

theorem regularMap_mem_regularPart {E E' : WeilComplex S F ℓ} (f : E ⟶ E') {j w : ℤ} :
    ∀ x ∈ regularPart K E j w, regularMap K f j x ∈ regularPart K E' j w := by
  suffices regularPart K E j w ≤
    (regularPart K E' j w).comap (regularMap K f j) from this
  refine iSup₂_le fun α hα x hx ↦ ?_
  refine Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have h : (cohomologyFrobenius K E' j - α • 1) ∘ₗ regularMap K f j =
      regularMap K f j ∘ₗ (cohomologyFrobenius K E j - α • 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, regularMap_comp_frobenius,
      LinearMap.smul_comp, LinearMap.comp_smul]
    rfl
  have := Module.End.commute_pow_left_of_commute h n
  exact ⟨n, (congr($this x)).trans ((congrArg _ hn).trans (map_zero _))⟩

variable (S F ℓ) in
/-- The part of weight `w` of the maps of degree `j` from the regular sheaf, as a functor. -/
def regularWeightCohomology (j w : ℤ) : WeilComplex S F ℓ ⥤ ModuleCat K where
  obj E := .of K (regularPart K E j w)
  map f := ModuleCat.ofHom ((regularMap K f j).restrict
    (regularMap_mem_regularPart K f))
  map_id E := ModuleCat.hom_ext <| LinearMap.ext fun (x : regularPart K E j w) ↦
    Subtype.ext congr($(regularMap_id K E j) x.1)
  map_comp {E _ _} f g := ModuleCat.hom_ext <| LinearMap.ext fun (x : regularPart K E j w) ↦
    Subtype.ext congr($(regularMap_comp K f g j) x.1)

instance (j w : ℤ) : (regularWeightCohomology S F ℓ K j w).Additive where
  map_add {E _ f g} := ModuleCat.hom_ext <| LinearMap.ext fun (x : regularPart K E j w) ↦
    Subtype.ext congr($(regularMap_add K f g j) x.1)

end WebsterWilliamson
