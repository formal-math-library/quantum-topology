/-
Corepresentable functors from a small monoidal category to vector spaces: Yoneda, compact
projectivity, and generation of all functors under small colimits.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.DayConvolution
import Canon.PrTensor.CompactProjective
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Corepresentable functors with values in vector spaces

For a small monoidal category `C` and a field `k`, the linearised corepresentable functor
`PrTensorLemmas.dayCorep k x` sends `y` to the vector space with basis the maps `x ⟶ y`; it
is an object of Mathlib's category `C ⊛⥤ ModuleCat k` of functors with Day convolution.

* Yoneda: maps `dayCorep k x ⟶ G` are the vectors of `G x`, linearly and naturally in `G`.
  Evaluation at `x` preserves colimits, so the corepresentable functors are compact
  projective.
* Generation: every functor is a quotient of a coproduct of corepresentable functors, and in
  a cocomplete abelian category this makes every object a cokernel of a map between such
  coproducts; so the corepresentable functors generate the category under small colimits.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory DayFunctor Opposite

attribute [local instance] preservesColimitsOfSize_tensorRight_moduleCat dayPreadditive dayLinear

variable (k : Type u) [Field k] {C : Type} [Category.{0} C] [MonoidalCategory C]

/-! ### Yoneda -/

/-- The linearised corepresentable functor of an object `x`: it sends `y` to the vector space
with basis the maps `x ⟶ y`. -/
noncomputable def dayCorep (x : C) : C ⊛⥤ ModuleCat.{u} k :=
  .mk
    { obj := fun y => ModuleCat.of k ((x ⟶ y) →₀ k)
      map := fun {y z} g => ModuleCat.ofHom (Finsupp.lmapDomain k k (fun f : x ⟶ y => f ≫ g))
      map_id := by
        intro y
        ext f
        simp
      map_comp := by
        intro y z w g h
        ext f
        simp }

/-- The basis vector of the identity in the value of the corepresentable functor at `x`. -/
noncomputable def corepElt (x : C) : (dayCorep k x).functor.obj x :=
  Finsupp.single (𝟙 x) (1 : k)

variable {k}

/-- The corepresentable functor sends a map `g` to composition with `g` on basis vectors. -/
theorem dayCorep_map_single {x y z : C} (g : y ⟶ z) (f : x ⟶ y) (r : k) :
    ((dayCorep k x).functor.map g).hom (Finsupp.single f r) = Finsupp.single (f ≫ g) r :=
  Finsupp.mapDomain_single

/-- The corepresentable functor sends the basis vector of the identity to the basis vector
of `f` along a map `f`. -/
theorem dayCorep_map_corepElt {x y : C} (f : x ⟶ y) :
    ((dayCorep k x).functor.map f).hom (corepElt k x) = Finsupp.single f (1 : k) := by
  rw [corepElt, dayCorep_map_single, Category.id_comp]

/-- A linear map out of a value of the corepresentable functor is determined by its values
on the basis vectors. -/
theorem dayCorep_obj_hom_ext {x y : C} {M : ModuleCat.{u} k}
    {a b : (dayCorep k x).functor.obj y ⟶ M}
    (h : ∀ f : x ⟶ y, a.hom (Finsupp.single f 1) = b.hom (Finsupp.single f 1)) : a = b :=
  ModuleCat.hom_ext (Finsupp.lhom_ext' fun f => LinearMap.ext_ring (h f))

/-- Yoneda: the map out of the corepresentable functor of `x` that sends the basis vector
of the identity to `v`. -/
noncomputable def dayCorepDesc {x : C} {G : C ⊛⥤ ModuleCat.{u} k} (v : G.functor.obj x) :
    dayCorep k x ⟶ G :=
  .mk
    { app := fun y => ModuleCat.ofHom
        (Finsupp.linearCombination k (fun f : x ⟶ y => (G.functor.map f).hom v))
      naturality := by
        intro y z g
        apply dayCorep_obj_hom_ext
        intro f
        have h1 : ((dayCorep k x).functor.map g).hom (Finsupp.single f (1 : k)) =
            Finsupp.single (f ≫ g) 1 := dayCorep_map_single g f 1
        have h2 : (Finsupp.linearCombination k (fun f : x ⟶ z => (G.functor.map f).hom v))
            (Finsupp.single (f ≫ g) (1 : k)) = (1 : k) • (G.functor.map (f ≫ g)).hom v :=
          Finsupp.linearCombination_single k _ _
        have h3 : (Finsupp.linearCombination k (fun f : x ⟶ y => (G.functor.map f).hom v))
            (Finsupp.single f (1 : k)) = (1 : k) • (G.functor.map f).hom v :=
          Finsupp.linearCombination_single k _ _
        change (Finsupp.linearCombination k (fun f : x ⟶ z => (G.functor.map f).hom v))
            (((dayCorep k x).functor.map g).hom (Finsupp.single f (1 : k))) =
          (G.functor.map g).hom ((Finsupp.linearCombination k
            (fun f : x ⟶ y => (G.functor.map f).hom v)) (Finsupp.single f (1 : k)))
        rw [h1, h2, h3, one_smul, one_smul, CategoryTheory.Functor.map_comp]
        rfl }

/-- The Yoneda map on a basis vector. -/
theorem dayCorepDesc_app_single {x y : C} {G : C ⊛⥤ ModuleCat.{u} k} (v : G.functor.obj x)
    (f : x ⟶ y) (r : k) :
    ((dayCorepDesc v).natTrans.app y).hom (Finsupp.single f r) = r • (G.functor.map f).hom v :=
  Finsupp.linearCombination_single k _ _

/-- The Yoneda map of `v` sends the basis vector of the identity to `v`. -/
theorem dayCorepDesc_app_corepElt {x : C} {G : C ⊛⥤ ModuleCat.{u} k} (v : G.functor.obj x) :
    ((dayCorepDesc v).natTrans.app x).hom (corepElt k x) = v := by
  rw [corepElt, dayCorepDesc_app_single, one_smul, CategoryTheory.Functor.map_id]
  rfl

/-- Naturality of a map of Day functors, on elements. -/
theorem day_naturality_apply {F G : C ⊛⥤ ModuleCat.{u} k} (φ : F ⟶ G) {x y : C} (f : x ⟶ y)
    (a : F.functor.obj x) :
    (φ.natTrans.app y).hom ((F.functor.map f).hom a) =
      (G.functor.map f).hom ((φ.natTrans.app x).hom a) :=
  congrArg (fun m => m.hom a) (φ.natTrans.naturality f)

/-- Yoneda: a map out of the corepresentable functor of `x` is determined by its value on
the basis vector of the identity. -/
theorem dayCorep_hom_ext {x : C} {G : C ⊛⥤ ModuleCat.{u} k} {φ ψ : dayCorep k x ⟶ G}
    (h : (φ.natTrans.app x).hom (corepElt k x) = (ψ.natTrans.app x).hom (corepElt k x)) :
    φ = ψ := by
  apply DayFunctor.hom_ext
  ext y : 2
  apply dayCorep_obj_hom_ext
  intro f
  have h1 := day_naturality_apply φ f (corepElt k x)
  have h2 := day_naturality_apply ψ f (corepElt k x)
  rw [dayCorep_map_corepElt] at h1 h2
  rw [h1, h2, h]

variable (k) in
/-- Yoneda: maps out of the corepresentable functor of `x` are the vectors of the value at
`x`, linearly. -/
noncomputable def dayCorepHomEquiv (x : C) (G : C ⊛⥤ ModuleCat.{u} k) :
    (dayCorep k x ⟶ G) ≃ₗ[k] G.functor.obj x where
  toFun φ := (φ.natTrans.app x).hom (corepElt k x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := dayCorepDesc v
  left_inv _ := dayCorep_hom_ext (dayCorepDesc_app_corepElt _)
  right_inv v := dayCorepDesc_app_corepElt v

variable (k) in
/-- Yoneda: the linear Hom functor out of the corepresentable functor of `x` is evaluation
at `x`. -/
noncomputable def linearCoyonedaDayCorepIso (x : C) :
    (linearCoyoneda k (C ⊛⥤ ModuleCat.{u} k)).obj (op (dayCorep k x)) ≅ dayEval k x :=
  NatIso.ofComponents (fun G => (dayCorepHomEquiv k x G).toModuleIso) (by
    intro G G' g
    ext φ
    rfl)

variable (k) in
/-- The corepresentable functors are compact projective objects. -/
theorem isCompactProjective_dayCorep (x : C) :
    PrTensor.IsCompactProjective k (dayCorep k x) :=
  have := preservesColimitsOfSize_dayEval (k := k) x
  preservesColimits_of_natIso (linearCoyonedaDayCorepIso k x).symm

/-! ### Generation -/

/-- In a cocomplete abelian category in which every object is a quotient of a small coproduct
of members of a family `G`, the smallest class of objects that contains `G` and is closed
under isomorphisms and small colimits contains every object: an object is the cokernel of a
map between two such coproducts. -/
theorem colimitsClosure_eq_top_of_epi_sigma {A : Type (u + 1)} [Category.{u} A] [Abelian A]
    [HasColimitsOfSize.{u, u} A] {ι : Type u} (G : ι → A)
    (h : ∀ X : A, ∃ (S : Type u) (a : S → ι) (π : (∐ fun s => G (a s)) ⟶ X), Epi π) :
    (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  set P := (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) with hP
  have hsig : ∀ (S : Type u) (a : S → ι), P (∐ fun s => G (a s)) := by
    intro S a
    have hc : IsColimit (colimit.cocone (Discrete.functor (fun s : S => G (a s)))) :=
      colimit.isColimit _
    refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete S))
      { diag := Discrete.functor (fun s : S => G (a s))
        ι := (colimit.cocone (Discrete.functor (fun s : S => G (a s)))).ι
        isColimit := hc } (fun j => ?_)
    exact ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ (a j.as))
  have hshape : P.IsClosedUnderColimitsOfShape WalkingParallelPair := by
    have h1 : P.IsClosedUnderColimitsOfShape (ULiftHom.{u} (ULift.{u} WalkingParallelPair)) := by
      rw [hP]
      exact ObjectProperty.instIsClosedUnderColimitsOfShapeColimitsClosure _ _
        (Cat.of (ULiftHom.{u} (ULift.{u} WalkingParallelPair)))
    exact ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
      (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm
  refine top_unique (fun X _ => ?_)
  obtain ⟨S, a, π, hπ⟩ := h X
  obtain ⟨S', a', π', hπ'⟩ := h (kernel π)
  have hc := Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι π) (kernel.condition π))
    (kernelIsKernel π)
  have hc' := isCokernelEpiComp hc π' rfl
  exact P.prop_of_isColimit hc' (fun j => by cases j <;> exact hsig _ _)

variable (k C) in
/-- The category of Day functors with values in vector spaces is abelian. Not a global
instance. -/
@[instance_reducible]
noncomputable def dayAbelian : Abelian (C ⊛⥤ ModuleCat.{u} k) :=
  haveI : HasLimitsOfSize.{0, 0} (C ⊛⥤ ModuleCat.{u} k) :=
    Adjunction.has_limits_of_equivalence (equiv C (ModuleCat.{u} k)).functor
  haveI : (equiv C (ModuleCat.{u} k)).functor.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  abelianOfEquivalence (equiv C (ModuleCat.{u} k)).functor

variable (k C) in
/-- The corepresentable functors generate the category of Day functors with values in
vector spaces under small colimits. -/
theorem colimitsClosure_ofObj_dayCorep_eq_top :
    (ObjectProperty.ofObj (fun x : ULift.{u} C => dayCorep k x.down)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  let := dayAbelian k C
  have := day_hasColimitsOfSize k C
  refine colimitsClosure_eq_top_of_epi_sigma _ (fun X => ?_)
  refine ⟨Σ x : C, X.functor.obj x, fun s => ULift.up s.1,
    Sigma.desc (fun s => dayCorepDesc s.2), ⟨fun {Z} a b hab => ?_⟩⟩
  apply DayFunctor.hom_ext
  ext y w
  have h1 := Sigma.ι (fun s : Σ x : C, X.functor.obj x => dayCorep k s.1) ⟨y, w⟩ ≫= hab
  rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc] at h1
  have h2 := congrArg (fun m => (m.natTrans.app y).hom (corepElt k y)) h1
  dsimp at h2
  rw [dayCorepDesc_app_corepElt] at h2
  exact h2

end PrTensorLemmas
