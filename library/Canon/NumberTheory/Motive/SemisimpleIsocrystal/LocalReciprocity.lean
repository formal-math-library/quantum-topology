/-
The tensor functor from the representations of a torus to Galois representations.
-/
import Canon.NumberTheory.LocalField.ClassFieldTheory.Existence
import Canon.NumberTheory.Motive.SemisimpleIsocrystal
import Canon.Published2.GroupFunctor.Monoidal
import Mathlib.RepresentationTheory.FDRep

/-!
# Galois representations from the representations of a torus

Let `T` be a torus over `ℚ_p` and `K` a finite extension of `ℚ_p` with a morphism from the
restriction of scalars of `𝔾_m` to `T`.  By local class field theory the inertia group of `K` maps
to the units of `K`, and so to `T(ℚ_p)`.  A finite-dimensional representation of the algebraic group
`T` becomes a representation of the inertia group in this way.

## Main definitions

* `AlgebraicTorus.points T`: a representation of `T` as one of the group of its rational points.
* `AlgebraicTorus.IsDeligneInertiaReciprocity`: the reciprocity map on inertia, in Deligne's
  normalisation.
* `AlgebraicTorus.crystallineFunctorOfReciprocity`: the functor to the Galois representations.
-/

noncomputable section

open CategoryTheory TensorProduct MonoidalCategory
open Published2.GroupFunctor (Rep baseMul baseMul_tmul)

namespace AlgebraicTorus

section Points

variable {F : Type} [Field F] (T : CommAlgCat.{0} F ⥤ CommGrpCat.{0})

/-- The finite-dimensional representations of a commutative group functor `T`. -/
def isFiniteDimensional : ObjectProperty (Rep (T ⋙ forget₂ CommGrpCat GrpCat)) :=
  fun V => FiniteDimensional F V

instance isFiniteDimensional.isMonoidal : (isFiniteDimensional T).IsMonoidal where
  prop_unit := inferInstanceAs (FiniteDimensional F F)
  prop_tensor V W hV hW := by
    have : FiniteDimensional F V := hV
    have : FiniteDimensional F W := hW
    exact inferInstanceAs (FiniteDimensional F (V ⊗[F] W))

variable {T}

/-- The action of the group `T(F)` on a representation of `T`. -/
def pointAction (V : Rep (T ⋙ forget₂ CommGrpCat GrpCat)) :
    Representation F (T.obj (.of F F)) V :=
  ((TensorProduct.lid F V).conjRingEquiv : Module.End F (F ⊗[F] V) →* Module.End F V).comp
    (V.act (.of F F))

theorem pointAction_apply (V : Rep (T ⋙ forget₂ CommGrpCat GrpCat)) (t : T.obj (.of F F)) (v : V) :
    pointAction V t v = TensorProduct.lid F V (V.act (.of F F) t (1 ⊗ₜ v)) := rfl

/-- Morphisms of representations commute with the action of the points. -/
theorem pointAction_hom {V W : Rep (T ⋙ forget₂ CommGrpCat GrpCat)} (f : V ⟶ W)
    (t : T.obj (.of F F)) (v : V) : pointAction W t (f.1 v) = f.1 (pointAction V t v) := by
  have h (x : F ⊗[F] V) : TensorProduct.lid F W (f.1.baseChange F x) =
      f.1 (TensorProduct.lid F V x) := by
    obtain ⟨v, rfl⟩ := (TensorProduct.lid F V).symm.surjective x
    simp
  exact (congrArg (TensorProduct.lid F W) (LinearMap.congr_fun (f.2 (.of F F) t) (1 ⊗ₜ v))).trans
    (h _)

/-- The points act trivially on the unit. -/
theorem pointAction_unit (t : T.obj (.of F F)) (x : F) :
    pointAction (𝟙_ (Rep (T ⋙ forget₂ CommGrpCat GrpCat))) t x = x :=
  (pointAction_apply ..).trans ((TensorProduct.lid_tmul (M := F) x (1 : F)).trans (one_smul F x))

/-- The points act on a tensor product through both factors. -/
theorem pointAction_tensor (V W : Rep (T ⋙ forget₂ CommGrpCat GrpCat)) (t : T.obj (.of F F))
    (v : V) (w : W) : pointAction (Rep.tensorObj V W) t (v ⊗ₜ[F] w : V ⊗[F] W) =
      pointAction V t v ⊗ₜ[F] pointAction W t w := by
  have h (x : F ⊗[F] V) (y : F ⊗[F] W) : TensorProduct.lid F (V ⊗[F] W) (baseMul x y) =
      TensorProduct.lid F V x ⊗ₜ TensorProduct.lid F W y := by
    obtain ⟨v, rfl⟩ := (TensorProduct.lid F V).symm.surjective x
    obtain ⟨w, rfl⟩ := (TensorProduct.lid F W).symm.surjective y
    rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, baseMul_tmul,
      TensorProduct.lid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_mul, one_smul,
      one_smul, one_smul]
  refine Eq.trans (congrArg (TensorProduct.lid F (V ⊗[F] W)) ?_) (h _ _)
  refine Eq.trans (congrArg _ ?_) (Rep.tensorObj_act V W (.of F F) t (1 ⊗ₜ v) (1 ⊗ₜ w))
  exact ((baseMul_tmul (1 : F) (1 : F) v w).trans (congrArg (· ⊗ₜ (v ⊗ₜ[F] w)) (one_mul 1))).symm

variable (T)

/-- The functor from the finite-dimensional representations of `T` to those of the group `T(F)`. -/
def points :
    (isFiniteDimensional T).FullSubcategory ⥤ Action (FGModuleCat F) (T.obj (.of F F)) where
  obj V := have : FiniteDimensional F V.obj := V.property; FDRep.of (pointAction V.obj)
  map {V W} f :=
    have : FiniteDimensional F V.obj := V.property
    have : FiniteDimensional F W.obj := W.property
    ⟨FGModuleCat.ofHom f.hom.1, fun t => ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext fun v => (pointAction_hom f.hom t v).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance points.additive : (points T).Additive where
  map_add := rfl

instance points.linear : (points T).Linear F where
  map_smul _ _ := rfl

instance points.monoidal : (points T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl (FGModuleCat.of F F)) fun t => ObjectProperty.hom_ext _
        (ModuleCat.hom_ext (LinearMap.ext fun x => (pointAction_unit t x).symm))
      μIso := fun V W =>
        have : FiniteDimensional F V.obj := V.property
        have : FiniteDimensional F W.obj := W.property
        Action.mkIso (Iso.refl (FGModuleCat.of F (V.obj ⊗[F] W.obj))) fun t =>
          ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun v w =>
            (pointAction_tensor V.obj W.obj t v w).symm))
      μIso_hom_natural_left _ _ := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl)))
      μIso_hom_natural_right _ _ := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext' fun _ _ => rfl)))
      associativity _ _ _ := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext_threefold fun _ _ _ => rfl)))
      left_unitality V := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext' fun (a : F) (v : V.obj) =>
          (show _ = TensorProduct.lid F V.obj (a ⊗ₜ v) from rfl).trans
            (show TensorProduct.lid F V.obj (a ⊗ₜ v) = _ from rfl))))
      right_unitality V := Action.Hom.ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
        (TensorProduct.ext' fun (v : V.obj) (a : F) =>
          (show _ = TensorProduct.rid F V.obj (v ⊗ₜ a) from rfl).trans
            (show TensorProduct.rid F V.obj (v ⊗ₜ a) = _ from rfl)))) }

end Points

open ValuativeRel IsNonarchimedeanLocalField

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (Ks : Type) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The homomorphism `rec` from the inertia group to the units is the **reciprocity map** of local
class field theory in Deligne's normalisation: `γ` acts on the maximal abelian extension as the
inverse of the Artin symbol of `rec γ`. -/
def IsDeligneInertiaReciprocity (φ : LocalArtinMap K Ks)
    (rec : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ) : Prop :=
  ∀ (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks)
    (x : maximalAbelianExtension K Ks),
    γ (x : Ks) = (((φ.toMonoidHom (Units.map 𝒪[K].subtype.toMonoidHom (rec γ)))⁻¹ x :
      maximalAbelianExtension K Ks) : Ks)

variable {K Ks} [Algebra ℚ_[p] K]

/-- The **tensor functor from the representations of a torus to Galois representations**: on a
finite-dimensional representation of the algebraic group `T`, the element `γ` of the inertia group
of `K` acts as the point `h (rec γ)` of `T(ℚ_p)`, where `h` is the morphism from the restriction of
scalars of `𝔾_m` that a cocharacter of `T` over `K` gives. -/
def crystallineFunctorOfReciprocity {φ : LocalArtinMap K Ks}
    (rec : {r : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ //
      IsDeligneInertiaReciprocity K Ks φ r})
    {T : CommAlgCat.{0} ℚ_[p] ⥤ CommGrpCat.{0}} (h : weilRestrictionGm K ⟶ T) :
    (isFiniteDimensional T).FullSubcategory ⥤
      Action (FGModuleCat ℚ_[p]) (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) :=
  points T ⋙ crystallineFunctor h
    ((Units.map (Algebra.TensorProduct.rid ℚ_[p] ℚ_[p] K).symm.toMonoidHom).comp
      ((Units.map 𝒪[K].subtype.toMonoidHom).comp rec.1.toMonoidHom))

instance crystallineFunctorOfReciprocity.instAdditive {φ : LocalArtinMap K Ks}
    (rec : {r : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ //
      IsDeligneInertiaReciprocity K Ks φ r}) {T : CommAlgCat.{0} ℚ_[p] ⥤ CommGrpCat.{0}}
    (h : weilRestrictionGm K ⟶ T) : (crystallineFunctorOfReciprocity rec h).Additive :=
  inferInstanceAs (points T ⋙ crystallineFunctor h _).Additive

instance crystallineFunctorOfReciprocity.instLinear {φ : LocalArtinMap K Ks}
    (rec : {r : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ //
      IsDeligneInertiaReciprocity K Ks φ r}) {T : CommAlgCat.{0} ℚ_[p] ⥤ CommGrpCat.{0}}
    (h : weilRestrictionGm K ⟶ T) : (crystallineFunctorOfReciprocity rec h).Linear ℚ_[p] :=
  inferInstanceAs ((points T ⋙ crystallineFunctor h _).Linear ℚ_[p])

instance crystallineFunctorOfReciprocity.instMonoidal {φ : LocalArtinMap K Ks}
    (rec : {r : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ //
      IsDeligneInertiaReciprocity K Ks φ r}) {T : CommAlgCat.{0} ℚ_[p] ⥤ CommGrpCat.{0}}
    (h : weilRestrictionGm K ⟶ T) : (crystallineFunctorOfReciprocity rec h).Monoidal :=
  inferInstanceAs (points T ⋙ crystallineFunctor h _).Monoidal

end AlgebraicTorus
