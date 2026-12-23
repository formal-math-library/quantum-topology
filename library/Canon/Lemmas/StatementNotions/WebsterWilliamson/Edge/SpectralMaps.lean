import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Maps
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Generalised eigenspaces in groups of maps

A family of objects with an endomorphism is given. The endomorphism acts on the groups of maps from
the family to the objects of the derived category. The generalised eigenspaces for the numbers in a
set are a functor of both objects.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.spectralPart Ω t`: the sum of the generalised eigenspaces.
* `StatementNotions.WebsterWilliamson.Edge.spectralFunctor Ω R t a U`: this part of the groups of maps
  from a family of objects to the values of a functor.
* `StatementNotions.WebsterWilliamson.Edge.eigenGroups Ω R a U f`: the same for a single object.
-/

universe w v u

open CategoryTheory DerivedCategory Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {K : Type} [Field K] (Ω : Set K)

section Modules

variable {V V' : Type*} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The sum of the generalised eigenspaces for the numbers in a set. -/
def spectralPart (t : Module.End K V) : Submodule K V :=
  ⨆ α ∈ Ω, t.maxGenEigenspace α

variable {t : Module.End K V} {t' : Module.End K V'}

theorem map_mem_spectralPart {f : V →ₗ[K] V'} (h : ∀ x, f (t x) = t' (f x)) :
    ∀ x ∈ spectralPart Ω t, f x ∈ spectralPart Ω t' := by
  suffices spectralPart Ω t ≤ (spectralPart Ω t').comap f from this
  refine iSup₂_le fun α hα x hx ↦ Submodule.mem_iSup_of_mem α (Submodule.mem_iSup_of_mem hα ?_)
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨n, hn⟩ := hx
  have h' : (t' - α • 1) ∘ₗ f = f ∘ₗ (t - α • 1) := by
    ext x
    simp [h]
  have := Module.End.commute_pow_left_of_commute h' n
  exact ⟨n, congr($this x).trans ((congrArg f hn).trans (map_zero f))⟩

/-- A bijective map that is compatible with the endomorphisms is bijective on the parts. -/
theorem bijective_restrict_spectralPart {f : V →ₗ[K] V'} (h : ∀ x, f (t x) = t' (f x))
    (hf : Function.Bijective f) :
    Function.Bijective (f.restrict (map_mem_spectralPart Ω h)) := by
  let e := LinearEquiv.ofBijective f hf
  refine ⟨fun x y hxy ↦ Subtype.ext (hf.1 (congrArg Subtype.val hxy)), fun y ↦
    ⟨⟨e.symm y, map_mem_spectralPart Ω (f := e.symm.toLinearMap) (t := t') (fun x ↦ ?_) _ y.2⟩,
      Subtype.ext (e.apply_symm_apply _)⟩⟩
  exact e.symm_apply_eq.2 ((congrArg t' (e.apply_symm_apply x).symm).trans (h _).symm)

/-- The same map between the same parts, described in two ways. -/
theorem ofHom_restrict_comp_ofEq {V V' : Type w} [AddCommGroup V] [Module K V] [AddCommGroup V']
    [Module K V'] {p q : Submodule K V} {p' q' : Submodule K V'} (h : p = q) (h' : p' = q')
    {f g : V →ₗ[K] V'} (hf : ∀ x ∈ p, f x ∈ p') (hg : ∀ x ∈ q, g x ∈ q') (e : f = g) :
    ModuleCat.ofHom (f.restrict hf) ≫ (LinearEquiv.ofEq p' q' h').toModuleIso.hom =
      (LinearEquiv.ofEq p q h).toModuleIso.hom ≫ ModuleCat.ofHom (g.restrict hg) := by
  subst h h' e
  rfl

end Modules

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] {R : Type}
  [CommRing R] [Linear R A] [Algebra R K] {J : Type*} [Category* J] {P : J ⥤ A} (t : P ⟶ P) (a : ℤ)

theorem Maps.map_eq_leftComp {X X' : A} (f : X' ⟶ X) (E : DerivedCategory A) (a : ℤ) :
    map (R := R) (K := K) f (𝟙 E) a =
      LinearMap.baseChange K (Linear.leftComp R _ ((singleFunctor A 0).map f)) := by
  ext
  simp [map]

theorem Maps.map_eq_rightComp (X : A) {E E' : DerivedCategory A} (g : E ⟶ E') (a : ℤ) :
    map (R := R) (K := K) (𝟙 X) g a =
      LinearMap.baseChange K (Linear.rightComp R _ ((shiftFunctor _ a).map g)) := by
  ext
  simp [map]

/-- The map of the parts for the numbers in `Ω` of the groups of maps. -/
def spectralMap {j j' : J} (f : j' ⟶ j) {E E' : DerivedCategory A} (g : E ⟶ E') :
    ModuleCat.of K (spectralPart Ω (Maps.map (R := R) (K := K) (t.app j) (𝟙 E) a)) ⟶
      ModuleCat.of K (spectralPart Ω (Maps.map (R := R) (K := K) (t.app j') (𝟙 E') a)) :=
  ModuleCat.ofHom ((Maps.map (P.map f) g a).restrict (map_mem_spectralPart Ω fun x ↦
    Maps.map_comm (t.naturality f) (by simp) x))

theorem spectralMap_id (j : J) (E : DerivedCategory A) :
    spectralMap (R := R) Ω t a (𝟙 j) (𝟙 E) = 𝟙 _ :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change Maps.map (P.map (𝟙 j)) (𝟙 E) a x.1 = x.1
    rw [P.map_id, Maps.map_id]

theorem spectralMap_comp {j j' j'' : J} (f : j' ⟶ j) (f' : j'' ⟶ j') {E E' E'' : DerivedCategory A}
    (g : E ⟶ E') (g' : E' ⟶ E'') : spectralMap (R := R) Ω t a f g ≫ spectralMap Ω t a f' g' =
      spectralMap Ω t a (f' ≫ f) (g ≫ g') :=
  ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change Maps.map (P.map f') g' a (Maps.map (P.map f) g a x.1) = Maps.map (P.map _) _ a x.1
    rw [Maps.map_map, P.map_comp]

theorem isIso_spectralMap {j j' : J} {f : j' ⟶ j} {E E' : DerivedCategory A} {g : E ⟶ E'}
    (h : Function.Bijective fun x : ShiftedHom ((singleFunctor A 0).obj (P.obj j)) E a ↦
      (singleFunctor A 0).map (P.map f) ≫ x ≫ (shiftFunctor _ a).map g) :
    IsIso (spectralMap (R := R) Ω t a f g) := by
  let φ : ShiftedHom ((singleFunctor A 0).obj (P.obj j)) E a →ₗ[R]
      ShiftedHom ((singleFunctor A 0).obj (P.obj j')) E' a :=
    { toFun x := (singleFunctor A 0).map (P.map f) ≫ x ≫ g⟦a⟧'
      map_add' := by simp
      map_smul' := by simp }
  exact (ConcreteCategory.isIso_iff_bijective _).2 (bijective_restrict_spectralPart Ω
    (fun x ↦ Maps.map_comm (t.naturality f) (by simp) x)
      ((LinearEquiv.ofBijective φ h).baseChange R K _ _).bijective)

variable (R) in
/-- The parts for the numbers in `Ω` of the groups of maps from a family with an endomorphism. -/
def spectralMaps : Jᵒᵖ × DerivedCategory A ⥤ ModuleCat.{w} K where
  obj x := .of K (spectralPart Ω (Maps.map (R := R) (K := K) (t.app x.1.unop) (𝟙 x.2) a))
  map f := spectralMap Ω t a f.1.unop f.2
  map_id _ := spectralMap_id Ω t a _ _
  map_comp _ _ := (spectralMap_comp Ω t a _ _ _ _).symm

variable {D : Type*} [Category* D] (U : D ⥤ DerivedCategory A)

variable (R) in
/-- The parts for the numbers in `Ω` of the groups of maps to the values of a functor. -/
def spectralFunctor : Jᵒᵖ ⥤ D ⥤ ModuleCat.{w} K :=
  Functor.curry.obj ((𝟭 _).prod U ⋙ spectralMaps Ω R t a)

section

variable {Ω t a U}

theorem isIso_spectralFunctor_map_app {j j' : J} {f : j' ⟶ j} {X : D}
    (h : Function.Bijective fun x : ShiftedHom ((singleFunctor A 0).obj (P.obj j)) (U.obj X) a ↦
      (singleFunctor A 0).map (P.map f) ≫ x) :
    IsIso (((spectralFunctor Ω R t a U).map f.op).app X) :=
  isIso_spectralMap Ω t a (by simpa using! h)

theorem isIso_spectralFunctor_obj_map {j : J} {X X' : D} {g : X ⟶ X'}
    (h : Function.Bijective fun x : ShiftedHom ((singleFunctor A 0).obj (P.obj j)) (U.obj X) a ↦
      x ≫ (shiftFunctor _ a).map (U.map g)) :
    IsIso (((spectralFunctor Ω R t a U).obj (op j)).map g) :=
  isIso_spectralMap Ω t a (by simpa using! h)

end

section Single

variable {X : A} (f : X ⟶ X)

variable (K R) in
/-- The action of an endomorphism on the groups of maps. -/
abbrev eigenOperator (E : DerivedCategory A) : Module.End K (Maps R K X E a) :=
  LinearMap.baseChange K (Linear.leftComp R (E⟦a⟧) ((singleFunctor A 0).map f))

variable (R) in
/-- The parts for the numbers in `Ω` of the groups of maps from one object with an endomorphism to
the values of a functor. -/
def eigenGroups : D ⥤ ModuleCat.{w} K where
  obj Y := .of K (spectralPart Ω (eigenOperator K R a f (U.obj Y)))
  map {Y Y'} g := ModuleCat.ofHom (LinearMap.restrict
    (LinearMap.baseChange K (Linear.rightComp R _ ((shiftFunctor _ a).map (U.map g))))
      (map_mem_spectralPart Ω fun x ↦ by
        induction x using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul c x => simp))
  map_id Y := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change LinearMap.baseChange K _ x.1 = x.1
    have : Linear.rightComp R ((singleFunctor A 0).obj X) ((shiftFunctor _ a).map (U.map (𝟙 Y))) =
        LinearMap.id := by
      ext
      simp
    rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
  map_comp {Y Y' Y''} g g' := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext <| by
    change LinearMap.baseChange K _ x.1 = LinearMap.baseChange K _ (LinearMap.baseChange K _ x.1)
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    congr 2
    ext
    simp

variable {Ω a U} in
/-- The groups of maps from a member of a family. -/
def spectralFunctorObjIso (j : J) :
    (spectralFunctor Ω R t a U).obj (op j) ≅ eigenGroups Ω R a U (t.app j) :=
  NatIso.ofComponents
    (fun Y ↦ (LinearEquiv.ofEq _ _ (congrArg (spectralPart Ω)
      (Maps.map_eq_leftComp (t.app j) (U.obj Y) a))).toModuleIso)
    fun {Y Y'} g ↦ ofHom_restrict_comp_ofEq _ _ _ _ (by
      change Maps.map (P.map (𝟙 j)) (U.map g) a = _
      rw [P.map_id, Maps.map_eq_rightComp])

end Single

end StatementNotions.WebsterWilliamson.Edge
