/-
Over modules over commutative rings, functors that commute with the scalars are module
functors.
-/
import Canon.Lemmas.TensorCat.CommModules.Coherence
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor

/-!
# Functors commuting with scalars are module functors

Let a monoidal category `C` act on a category `M`. An endomorphism `e` of the unit object of
`C` gives an endomorphism of every object `m` of `M`, through the unit isomorphism
`𝟙_ C ⊙ₗ m ≅ m` (`leftScalar e m`, and `rightScalar e m` for a right action). For
`C = FGModuleCat S`, with `S` a commutative ring, the endomorphisms of the unit object are the
multiplications by the elements of `S`, so these are the scalars of `S` acting on `M`.

Let `S` be a commutative Noetherian algebra over a field `k` and let `FGModuleCat S` act on
`k`-linear categories `M` and `N`, by actions that are right exact and linear in each
variable. A right exact linear functor `F : M ⥤ N` that commutes with the scalars carries
unique isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)`, natural in the module `c`, that extend the unit
isomorphisms at `c = S` (`exists_leftLineator`): both sides are right exact functors of `c`
and every module is a cokernel of a morphism between finite direct sums of copies of `S`.
Their naturality in `m` and their coherence with the associators and with the middle
associators of bimodule categories are equalities between natural families in `c`, which
hold as soon as they hold at `c = S`.

* `leftLinearOfScalar`, `rightLinearOfScalar`: the resulting module functor structures;
* `bimoduleFunctorOfScalar`: the resulting bimodule functor;
* `homOfScalar`: the resulting 2-morphism between finite bimodule categories over the finite
  tensor categories `commAlg k S` and `commAlg k T`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace TensorCat.CommModules

section Scalar

variable {C : Type*} [Category C] [MonoidalCategory C] {M : Type*} [Category M]

/-- The endomorphism of an object `m` of a category with a left action of a monoidal
category `C` that an endomorphism `e` of the unit object of `C` induces through the unit
isomorphism `𝟙_ C ⊙ₗ m ≅ m`. -/
def leftScalar [MonoidalLeftAction C M] (e : 𝟙_ C ⟶ 𝟙_ C) (m : M) : m ⟶ m :=
  (λₗ m).inv ≫ e ⊵ₗ m ≫ (λₗ m).hom

/-- The endomorphism of an object `m` of a category with a right action of a monoidal
category `C` that an endomorphism `e` of the unit object of `C` induces through the unit
isomorphism `m ⊙ᵣ 𝟙_ C ≅ m`. -/
def rightScalar [MonoidalRightAction C M] (e : 𝟙_ C ⟶ 𝟙_ C) (m : M) : m ⟶ m :=
  (ρᵣ m).inv ≫ m ⊴ᵣ e ≫ (ρᵣ m).hom

end Scalar

section Modules

open TensorProduct

attribute [local instance] moduleOfAlgebraModule isScalarTower_of_algebraModule

variable (S : Type w) [CommRing S]

section

variable {A : Type w} [Ring A] [Algebra S A]

attribute [local instance] rightAction leftAction

end

end Modules

section Left

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} S) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} S) N]

/-- Let the modules over a commutative Noetherian ring `S` act on linear categories `M` and
`N`, by actions that are right exact and linear in the module. For a right exact linear
functor `F : M ⥤ N` that commutes with the scalars of `S` and an object `m`, the unit
isomorphisms `S ⊙ₗ F m ≅ F m ≅ F (S ⊙ₗ m)` extend to an isomorphism `c ⊙ₗ F m ≅ F (c ⊙ₗ m)`
natural in the module `c`. -/
theorem exists_leftLineator
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M))
    (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N))
    {F : M ⥤ N} (hF : IsRightExactLinear k F)
    (hS : ∀ (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) (m : M),
      F.map (leftScalar e m) = leftScalar e (F.obj m)) (m : M) :
    ∃ θ : (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m) ≅
        (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙ F,
      θ.hom.app (𝟙_ (FGModuleCat.{w} S)) = (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv := by
  obtain ⟨hΨa, -, hΨc⟩ := hNl.2 (F.obj m)
  obtain ⟨hΦa, -, hΦc⟩ := (hMl.2 m).comp hF
  have key : ∀ e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S),
      (e ⊵ₗ F.obj m) ≫ (λₗ (F.obj m)).hom =
        (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv ≫ F.map (e ⊵ₗ m) ≫ F.map (λₗ m).hom := by
    intro e
    have h := hS e m
    simp only [leftScalar, Functor.map_comp] at h
    rw [h, Iso.hom_inv_id_assoc]
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_of_commute
    (G := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m))
    (G' := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙ F)
    (φ := (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv) (fun e => by
      change (e ⊵ₗ F.obj m) ≫ (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv =
        ((λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv) ≫ F.map (e ⊵ₗ m)
      rw [reassoc_of% key e]
      simp only [Category.assoc, Iso.map_hom_inv_id, Category.comp_id])
  obtain ⟨θ', hθ'⟩ := FiniteModules.exists_natTrans_of_commute
    (G := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙ F)
    (G' := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m))
    (φ := F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv) (fun e => by
      change F.map (e ⊵ₗ m) ≫ F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv =
        (F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv) ≫ (e ⊵ₗ F.obj m)
      rw [Category.assoc, ← cancel_mono (λₗ (F.obj m)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [key e, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id_assoc])
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · apply FiniteModules.natTrans_ext_of_app_ring
    rw [NatTrans.comp_app, hθ, hθ']
    change ((λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv) ≫ F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv =
      𝟙 (𝟙_ (FGModuleCat.{w} S) ⊙ₗ F.obj m)
    rw [Category.assoc, Iso.map_inv_hom_id_assoc, Iso.hom_inv_id]
  · apply FiniteModules.natTrans_ext_of_app_ring
    rw [NatTrans.comp_app, hθ, hθ']
    change (F.map (λₗ m).hom ≫ (λₗ (F.obj m)).inv) ≫ (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv =
      𝟙 (F.obj (𝟙_ (FGModuleCat.{w} S) ⊙ₗ m))
    rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id]

variable (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M))
  (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N))
  {F : M ⥤ N} (hF : IsRightExactLinear k F)
  (hS : ∀ (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) (m : M),
    F.map (leftScalar e m) = leftScalar e (F.obj m))

/-- The isomorphism `c ⊙ₗ F m ≅ F (c ⊙ₗ m)`, for a right exact linear functor `F` that
commutes with the scalars of a commutative Noetherian ring `S` and a module `c` over `S`: the
natural extension of the unit isomorphisms at `c = S`. -/
noncomputable def leftLineatorIso (c : FGModuleCat.{w} S) (m : M) :
    c ⊙ₗ F.obj m ≅ F.obj (c ⊙ₗ m) :=
  (exists_leftLineator hMl hNl hF hS m).choose.app c

/-- The isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` are natural in the module `c`. -/
theorem leftLineatorIso_naturality_left {c c' : FGModuleCat.{w} S} (f : c ⟶ c') (m : M) :
    f ⊵ₗ F.obj m ≫ (leftLineatorIso hMl hNl hF hS c' m).hom =
      (leftLineatorIso hMl hNl hF hS c m).hom ≫ F.map (f ⊵ₗ m) :=
  (exists_leftLineator hMl hNl hF hS m).choose.hom.naturality f

/-- At the module `S` the isomorphism `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` is the composite of the unit
isomorphisms. -/
theorem leftLineatorIso_unit (m : M) :
    (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) m).hom =
      (λₗ (F.obj m)).hom ≫ F.map (λₗ m).inv :=
  (exists_leftLineator hMl hNl hF hS m).choose_spec

/-- The isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` are natural in the object `m`. -/
theorem leftLineatorIso_naturality_right (c : FGModuleCat.{w} S) {m m' : M} (f : m ⟶ m') :
    c ⊴ₗ F.map f ≫ (leftLineatorIso hMl hNl hF hS c m').hom =
      (leftLineatorIso hMl hNl hF hS c m).hom ≫ F.map (c ⊴ₗ f) := by
  refine eq_of_natural_of_unit
    (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m))
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m' ⋙ F)
    (hNl.2 (F.obj m))
    (fun X => X ⊴ₗ F.map f ≫ (leftLineatorIso hMl hNl hF hS X m').hom)
    (fun X => (leftLineatorIso hMl hNl hF hS X m).hom ≫ F.map (X ⊴ₗ f)) ?_ ?_ ?_ c
  · intro X X' g
    change g ⊵ₗ F.obj m ≫ X' ⊴ₗ F.map f ≫ (leftLineatorIso hMl hNl hF hS X' m').hom =
      (X ⊴ₗ F.map f ≫ (leftLineatorIso hMl hNl hF hS X m').hom) ≫ F.map (g ⊵ₗ m')
    rw [← MonoidalLeftAction.action_exchange_assoc, leftLineatorIso_naturality_left,
      Category.assoc]
  · intro X X' g
    change g ⊵ₗ F.obj m ≫ (leftLineatorIso hMl hNl hF hS X' m).hom ≫ F.map (X' ⊴ₗ f) =
      ((leftLineatorIso hMl hNl hF hS X m).hom ≫ F.map (X ⊴ₗ f)) ≫ F.map (g ⊵ₗ m')
    rw [reassoc_of% leftLineatorIso_naturality_left hMl hNl hF hS g m, Category.assoc,
      ← F.map_comp, ← F.map_comp, MonoidalLeftAction.action_exchange]
  · change 𝟙_ (FGModuleCat.{w} S) ⊴ₗ F.map f ≫
        (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) m').hom =
      (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) m).hom ≫
        F.map (𝟙_ (FGModuleCat.{w} S) ⊴ₗ f)
    rw [leftLineatorIso_unit, leftLineatorIso_unit,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp, MonoidalLeftAction.actionUnitIso_inv_naturality]

/-- The isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` are compatible with the associators of the two
actions. -/
theorem leftLineatorIso_assoc
    (hC : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} S)))
    (c c' : FGModuleCat.{w} S) (m : M) :
    (leftLineatorIso hMl hNl hF hS (c ⊗ c') m).hom ≫ F.map (αₗ c c' m).hom =
      (αₗ c c' (F.obj m)).hom ≫ c ⊴ₗ (leftLineatorIso hMl hNl hF hS c' m).hom ≫
        (leftLineatorIso hMl hNl hF hS c (c' ⊙ₗ m)).hom := by
  refine eq_of_natural_of_unit
    (Φ := (curriedTensor (FGModuleCat.{w} S)).flip.obj c' ⋙
      (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m))
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj (c' ⊙ₗ m) ⋙ F)
    ((hC.2 c').comp (hNl.2 (F.obj m)))
    (fun X => (leftLineatorIso hMl hNl hF hS (X ⊗ c') m).hom ≫ F.map (αₗ X c' m).hom)
    (fun X => (αₗ X c' (F.obj m)).hom ≫ X ⊴ₗ (leftLineatorIso hMl hNl hF hS c' m).hom ≫
      (leftLineatorIso hMl hNl hF hS X (c' ⊙ₗ m)).hom) ?_ ?_ ?_ c
  · intro X X' g
    change (g ▷ c') ⊵ₗ F.obj m ≫ (leftLineatorIso hMl hNl hF hS (X' ⊗ c') m).hom ≫
        F.map (αₗ X' c' m).hom =
      ((leftLineatorIso hMl hNl hF hS (X ⊗ c') m).hom ≫ F.map (αₗ X c' m).hom) ≫
        F.map (g ⊵ₗ (c' ⊙ₗ m))
    rw [reassoc_of% leftLineatorIso_naturality_left hMl hNl hF hS (g ▷ c') m, Category.assoc,
      ← F.map_comp, ← F.map_comp, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro X X' g
    change (g ▷ c') ⊵ₗ F.obj m ≫ (αₗ X' c' (F.obj m)).hom ≫
        X' ⊴ₗ (leftLineatorIso hMl hNl hF hS c' m).hom ≫
          (leftLineatorIso hMl hNl hF hS X' (c' ⊙ₗ m)).hom =
      ((αₗ X c' (F.obj m)).hom ≫ X ⊴ₗ (leftLineatorIso hMl hNl hF hS c' m).hom ≫
        (leftLineatorIso hMl hNl hF hS X (c' ⊙ₗ m)).hom) ≫ F.map (g ⊵ₗ (c' ⊙ₗ m))
    rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalLeftAction.action_exchange_assoc, leftLineatorIso_naturality_left]
  · change (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S) ⊗ c') m).hom ≫
        F.map (αₗ (𝟙_ (FGModuleCat.{w} S)) c' m).hom =
      (αₗ (𝟙_ (FGModuleCat.{w} S)) c' (F.obj m)).hom ≫
        𝟙_ (FGModuleCat.{w} S) ⊴ₗ (leftLineatorIso hMl hNl hF hS c' m).hom ≫
          (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) (c' ⊙ₗ m)).hom
    rw [leftLineatorIso_unit, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
      ← MonoidalLeftAction.leftUnitor_actionHom_assoc,
      reassoc_of% leftLineatorIso_naturality_left hMl hNl hF hS (λ_ c').hom m, ← F.map_comp,
      MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A right exact linear functor that commutes with the scalars of a commutative Noetherian
ring `S` commutes with the left actions of the modules over `S`, through the isomorphisms
`leftLineatorIso`. The actions are assumed right exact and linear in each variable. -/
@[reducible]
noncomputable def leftLinearOfScalar
    (hC : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} S))) :
    F.LeftLinear (FGModuleCat.{w} S) :=
  FiniteModules.leftLinearOfLineator F (leftLineatorIso hMl hNl hF hS)
    (leftLineatorIso_naturality_left hMl hNl hF hS)
    (leftLineatorIso_naturality_right hMl hNl hF hS)
    (leftLineatorIso_assoc hMl hNl hF hS hC)
    (fun m => by
      rw [leftLineatorIso_unit, Category.assoc, Iso.map_inv_hom_id, Category.comp_id])

end Left

section Right

variable {k : Type w} [Field k] {T : Type w} [CommRing T] [Algebra k T] [IsNoetherianRing T]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} T) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalRightAction (FGModuleCat.{w} T) N]

/-- Let the modules over a commutative Noetherian ring `T` act from the right on linear
categories `M` and `N`, by actions that are right exact and linear in the module. For a
right exact linear functor `F : M ⥤ N` that commutes with the scalars of `T` and an object
`m`, the unit isomorphisms `F m ⊙ᵣ T ≅ F m ≅ F (m ⊙ᵣ T)` extend to an isomorphism
`F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` natural in the module `c`. -/
theorem exists_rightLineator
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N))
    {F : M ⥤ N} (hF : IsRightExactLinear k F)
    (hT : ∀ (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T)) (m : M),
      F.map (rightScalar e m) = rightScalar e (F.obj m)) (m : M) :
    ∃ θ : (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (F.obj m) ≅
        (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj m ⋙ F,
      θ.hom.app (𝟙_ (FGModuleCat.{w} T)) = (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv := by
  obtain ⟨hΨa, -, hΨc⟩ := hNr.2 (F.obj m)
  obtain ⟨hΦa, -, hΦc⟩ := (hMr.2 m).comp hF
  have key : ∀ e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T),
      (F.obj m ⊴ᵣ e) ≫ (ρᵣ (F.obj m)).hom =
        (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv ≫ F.map (m ⊴ᵣ e) ≫ F.map (ρᵣ m).hom := by
    intro e
    have h := hT e m
    simp only [rightScalar, Functor.map_comp] at h
    rw [h, Iso.hom_inv_id_assoc]
  obtain ⟨θ, hθ⟩ := FiniteModules.exists_natTrans_of_commute
    (G := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (F.obj m))
    (G' := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj m ⋙ F)
    (φ := (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv) (fun e => by
      change (F.obj m ⊴ᵣ e) ≫ (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv =
        ((ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv) ≫ F.map (m ⊴ᵣ e)
      rw [reassoc_of% key e]
      simp only [Category.assoc, Iso.map_hom_inv_id, Category.comp_id])
  obtain ⟨θ', hθ'⟩ := FiniteModules.exists_natTrans_of_commute
    (G := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj m ⋙ F)
    (G' := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (F.obj m))
    (φ := F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv) (fun e => by
      change F.map (m ⊴ᵣ e) ≫ F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv =
        (F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv) ≫ (F.obj m ⊴ᵣ e)
      rw [Category.assoc, ← cancel_mono (ρᵣ (F.obj m)).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [key e, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id_assoc])
  refine ⟨⟨θ, θ', ?_, ?_⟩, hθ⟩
  · apply FiniteModules.natTrans_ext_of_app_ring
    rw [NatTrans.comp_app, hθ, hθ']
    change ((ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv) ≫ F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv =
      𝟙 (F.obj m ⊙ᵣ 𝟙_ (FGModuleCat.{w} T))
    rw [Category.assoc, Iso.map_inv_hom_id_assoc, Iso.hom_inv_id]
  · apply FiniteModules.natTrans_ext_of_app_ring
    rw [NatTrans.comp_app, hθ, hθ']
    change (F.map (ρᵣ m).hom ≫ (ρᵣ (F.obj m)).inv) ≫ (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv =
      𝟙 (F.obj (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} T)))
    rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.map_hom_inv_id]

variable (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M))
  (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N))
  {F : M ⥤ N} (hF : IsRightExactLinear k F)
  (hT : ∀ (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T)) (m : M),
    F.map (rightScalar e m) = rightScalar e (F.obj m))

/-- The isomorphism `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)`, for a right exact linear functor `F` that
commutes with the scalars of a commutative Noetherian ring `T` and a module `c` over `T`: the
natural extension of the unit isomorphisms at `c = T`. -/
noncomputable def rightLineatorIso (m : M) (c : FGModuleCat.{w} T) :
    F.obj m ⊙ᵣ c ≅ F.obj (m ⊙ᵣ c) :=
  (exists_rightLineator hMr hNr hF hT m).choose.app c

/-- The isomorphisms `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` are natural in the module `c`. -/
theorem rightLineatorIso_naturality_right (m : M) {c c' : FGModuleCat.{w} T} (f : c ⟶ c') :
    F.obj m ⊴ᵣ f ≫ (rightLineatorIso hMr hNr hF hT m c').hom =
      (rightLineatorIso hMr hNr hF hT m c).hom ≫ F.map (m ⊴ᵣ f) :=
  (exists_rightLineator hMr hNr hF hT m).choose.hom.naturality f

/-- At the module `T` the isomorphism `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` is the composite of the unit
isomorphisms. -/
theorem rightLineatorIso_unit (m : M) :
    (rightLineatorIso hMr hNr hF hT m (𝟙_ (FGModuleCat.{w} T))).hom =
      (ρᵣ (F.obj m)).hom ≫ F.map (ρᵣ m).inv :=
  (exists_rightLineator hMr hNr hF hT m).choose_spec

/-- The isomorphisms `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` are natural in the object `m`. -/
theorem rightLineatorIso_naturality_left {m m' : M} (f : m ⟶ m') (c : FGModuleCat.{w} T) :
    F.map f ⊵ᵣ c ≫ (rightLineatorIso hMr hNr hF hT m' c).hom =
      (rightLineatorIso hMr hNr hF hT m c).hom ≫ F.map (f ⊵ᵣ c) := by
  refine eq_of_natural_of_unit
    (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (F.obj m))
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj m' ⋙ F)
    (hNr.2 (F.obj m))
    (fun X => F.map f ⊵ᵣ X ≫ (rightLineatorIso hMr hNr hF hT m' X).hom)
    (fun X => (rightLineatorIso hMr hNr hF hT m X).hom ≫ F.map (f ⊵ᵣ X)) ?_ ?_ ?_ c
  · intro X X' g
    change F.obj m ⊴ᵣ g ≫ F.map f ⊵ᵣ X' ≫ (rightLineatorIso hMr hNr hF hT m' X').hom =
      (F.map f ⊵ᵣ X ≫ (rightLineatorIso hMr hNr hF hT m' X).hom) ≫ F.map (m' ⊴ᵣ g)
    rw [MonoidalRightAction.action_exchange_assoc, rightLineatorIso_naturality_right,
      Category.assoc]
  · intro X X' g
    change F.obj m ⊴ᵣ g ≫ (rightLineatorIso hMr hNr hF hT m X').hom ≫ F.map (f ⊵ᵣ X') =
      ((rightLineatorIso hMr hNr hF hT m X).hom ≫ F.map (f ⊵ᵣ X)) ≫ F.map (m' ⊴ᵣ g)
    rw [reassoc_of% rightLineatorIso_naturality_right hMr hNr hF hT m g, Category.assoc,
      ← F.map_comp, ← F.map_comp, MonoidalRightAction.action_exchange]
  · change F.map f ⊵ᵣ 𝟙_ (FGModuleCat.{w} T) ≫
        (rightLineatorIso hMr hNr hF hT m' (𝟙_ (FGModuleCat.{w} T))).hom =
      (rightLineatorIso hMr hNr hF hT m (𝟙_ (FGModuleCat.{w} T))).hom ≫
        F.map (f ⊵ᵣ 𝟙_ (FGModuleCat.{w} T))
    rw [rightLineatorIso_unit, rightLineatorIso_unit,
      ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, Category.assoc, ← F.map_comp,
      ← F.map_comp, MonoidalRightAction.actionUnitIso_inv_naturality]

/-- The isomorphisms `F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)` are compatible with the associators of the two
actions. -/
theorem rightLineatorIso_assoc
    (hD : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} T)))
    (m : M) (c c' : FGModuleCat.{w} T) :
    (rightLineatorIso hMr hNr hF hT m (c ⊗ c')).hom ≫ F.map (αᵣ m c c').hom =
      (αᵣ (F.obj m) c c').hom ≫ (rightLineatorIso hMr hNr hF hT m c).hom ⊵ᵣ c' ≫
        (rightLineatorIso hMr hNr hF hT (m ⊙ᵣ c) c').hom := by
  refine eq_of_natural_of_unit
    (Φ := (curriedTensor (FGModuleCat.{w} T)).obj c ⋙
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (F.obj m))
    (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj (m ⊙ᵣ c) ⋙ F)
    ((hD.1 c).comp (hNr.2 (F.obj m)))
    (fun X => (rightLineatorIso hMr hNr hF hT m (c ⊗ X)).hom ≫ F.map (αᵣ m c X).hom)
    (fun X => (αᵣ (F.obj m) c X).hom ≫ (rightLineatorIso hMr hNr hF hT m c).hom ⊵ᵣ X ≫
      (rightLineatorIso hMr hNr hF hT (m ⊙ᵣ c) X).hom) ?_ ?_ ?_ c'
  · intro X X' g
    change F.obj m ⊴ᵣ (c ◁ g) ≫ (rightLineatorIso hMr hNr hF hT m (c ⊗ X')).hom ≫
        F.map (αᵣ m c X').hom =
      ((rightLineatorIso hMr hNr hF hT m (c ⊗ X)).hom ≫ F.map (αᵣ m c X).hom) ≫
        F.map ((m ⊙ᵣ c) ⊴ᵣ g)
    rw [reassoc_of% rightLineatorIso_naturality_right hMr hNr hF hT m (c ◁ g), Category.assoc,
      ← F.map_comp, ← F.map_comp, MonoidalRightAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · intro X X' g
    change F.obj m ⊴ᵣ (c ◁ g) ≫ (αᵣ (F.obj m) c X').hom ≫
        (rightLineatorIso hMr hNr hF hT m c).hom ⊵ᵣ X' ≫
          (rightLineatorIso hMr hNr hF hT (m ⊙ᵣ c) X').hom =
      ((αᵣ (F.obj m) c X).hom ≫ (rightLineatorIso hMr hNr hF hT m c).hom ⊵ᵣ X ≫
        (rightLineatorIso hMr hNr hF hT (m ⊙ᵣ c) X).hom) ≫ F.map ((m ⊙ᵣ c) ⊴ᵣ g)
    rw [MonoidalRightAction.whiskerRight_actionHomLeft]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [MonoidalRightAction.action_exchange_assoc, rightLineatorIso_naturality_right]
  · change (rightLineatorIso hMr hNr hF hT m (c ⊗ 𝟙_ (FGModuleCat.{w} T))).hom ≫
        F.map (αᵣ m c (𝟙_ (FGModuleCat.{w} T))).hom =
      (αᵣ (F.obj m) c (𝟙_ (FGModuleCat.{w} T))).hom ≫
        (rightLineatorIso hMr hNr hF hT m c).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} T) ≫
          (rightLineatorIso hMr hNr hF hT (m ⊙ᵣ c) (𝟙_ (FGModuleCat.{w} T))).hom
    rw [rightLineatorIso_unit, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc,
      ← MonoidalRightAction.actionHom_rightUnitor_assoc,
      reassoc_of% rightLineatorIso_naturality_right hMr hNr hF hT m (ρ_ c).hom, ← F.map_comp,
      MonoidalRightAction.actionHom_rightUnitor, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

/-- A right exact linear functor that commutes with the scalars of a commutative Noetherian
ring `T` commutes with the right actions of the modules over `T`, through the isomorphisms
`rightLineatorIso`. The actions are assumed right exact and linear in each variable. -/
@[reducible]
noncomputable def rightLinearOfScalar
    (hD : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} T))) :
    F.RightLinear (FGModuleCat.{w} T) :=
  FiniteModules.rightLinearOfLineator F (rightLineatorIso hMr hNr hF hT)
    (rightLineatorIso_naturality_right hMr hNr hF hT)
    (rightLineatorIso_naturality_left hMr hNr hF hT)
    (rightLineatorIso_assoc hMr hNr hF hT hD)
    (fun m => by
      rw [rightLineatorIso_unit, Category.assoc, Iso.map_inv_hom_id, Category.comp_id])

end Right

section Bimodule

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
  {T : Type w} [CommRing T] [Algebra k T] [IsNoetherianRing T]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} S) M] [MonoidalRightAction (FGModuleCat.{w} T) M]
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} S) N] [MonoidalRightAction (FGModuleCat.{w} T) N]
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) N]

omit [Field k] [Algebra k S] [IsNoetherianRing S] [Algebra k T] [IsNoetherianRing T]
  [Preadditive M] [Linear k M] in
/-- The inverse of the middle associator of a bimodule category is natural in the object
acting from the left. -/
theorem middleAssocIso_inv_naturality_left {c c' : FGModuleCat.{w} S} (g : c ⟶ c') (m : M)
    (d : FGModuleCat.{w} T) :
    g ⊵ₗ (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso c' m d).inv =
      (BimoduleCategory.middleAssocIso c m d).inv ≫ (g ⊵ₗ m) ⊵ᵣ d := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality g (𝟙 m) (𝟙 d)
  simp only [MonoidalLeftAction.actionHom_id, MonoidalRightAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at h
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, h]

variable (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M))
  (hNl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N))
  (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M))
  (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N))
  {F : M ⥤ N} (hF : IsRightExactLinear k F)
  (hS : ∀ (e : 𝟙_ (FGModuleCat.{w} S) ⟶ 𝟙_ (FGModuleCat.{w} S)) (m : M),
    F.map (leftScalar e m) = leftScalar e (F.obj m))
  (hT : ∀ (e : 𝟙_ (FGModuleCat.{w} T) ⟶ 𝟙_ (FGModuleCat.{w} T)) (m : M),
    F.map (rightScalar e m) = rightScalar e (F.obj m))

/-- The isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` and `F m ⊙ᵣ d ≅ F (m ⊙ᵣ d)` of a right exact
linear functor that commutes with the scalars of `S` and of `T` are compatible with the
middle associators of two bimodule categories. -/
theorem leftLineatorIso_middle (c : FGModuleCat.{w} S) (m : M) (d : FGModuleCat.{w} T) :
    c ⊴ₗ (rightLineatorIso hMr hNr hF hT m d).hom ≫
        (leftLineatorIso hMl hNl hF hS c (m ⊙ᵣ d)).hom ≫
          F.map (BimoduleCategory.middleAssocIso c m d).inv =
      (BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫
        (leftLineatorIso hMl hNl hF hS c m).hom ⊵ᵣ d ≫
          (rightLineatorIso hMr hNr hF hT (c ⊙ₗ m) d).hom := by
  refine eq_of_natural_of_unit
    (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (F.obj m ⊙ᵣ d))
    (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙
      (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).obj d ⋙ F)
    (hNl.2 (F.obj m ⊙ᵣ d))
    (fun X => X ⊴ₗ (rightLineatorIso hMr hNr hF hT m d).hom ≫
      (leftLineatorIso hMl hNl hF hS X (m ⊙ᵣ d)).hom ≫
        F.map (BimoduleCategory.middleAssocIso X m d).inv)
    (fun X => (BimoduleCategory.middleAssocIso X (F.obj m) d).inv ≫
      (leftLineatorIso hMl hNl hF hS X m).hom ⊵ᵣ d ≫
        (rightLineatorIso hMr hNr hF hT (X ⊙ₗ m) d).hom) ?_ ?_ ?_ c
  · intro X X' g
    change g ⊵ₗ (F.obj m ⊙ᵣ d) ≫ X' ⊴ₗ (rightLineatorIso hMr hNr hF hT m d).hom ≫
        (leftLineatorIso hMl hNl hF hS X' (m ⊙ᵣ d)).hom ≫
          F.map (BimoduleCategory.middleAssocIso X' m d).inv =
      (X ⊴ₗ (rightLineatorIso hMr hNr hF hT m d).hom ≫
        (leftLineatorIso hMl hNl hF hS X (m ⊙ᵣ d)).hom ≫
          F.map (BimoduleCategory.middleAssocIso X m d).inv) ≫ F.map ((g ⊵ₗ m) ⊵ᵣ d)
    rw [← MonoidalLeftAction.action_exchange_assoc,
      reassoc_of% leftLineatorIso_naturality_left hMl hNl hF hS g (m ⊙ᵣ d), ← F.map_comp,
      middleAssocIso_inv_naturality_left, F.map_comp]
    simp only [Category.assoc]
  · intro X X' g
    change g ⊵ₗ (F.obj m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso X' (F.obj m) d).inv ≫
        (leftLineatorIso hMl hNl hF hS X' m).hom ⊵ᵣ d ≫
          (rightLineatorIso hMr hNr hF hT (X' ⊙ₗ m) d).hom =
      ((BimoduleCategory.middleAssocIso X (F.obj m) d).inv ≫
        (leftLineatorIso hMl hNl hF hS X m).hom ⊵ᵣ d ≫
          (rightLineatorIso hMr hNr hF hT (X ⊙ₗ m) d).hom) ≫ F.map ((g ⊵ₗ m) ⊵ᵣ d)
    rw [reassoc_of% middleAssocIso_inv_naturality_left g (F.obj m) d,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, leftLineatorIso_naturality_left,
      MonoidalRightAction.comp_actionHomLeft_assoc, rightLineatorIso_naturality_left]
    simp only [Category.assoc]
  · change 𝟙_ (FGModuleCat.{w} S) ⊴ₗ (rightLineatorIso hMr hNr hF hT m d).hom ≫
        (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) (m ⊙ᵣ d)).hom ≫
          F.map (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) m d).inv =
      (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) (F.obj m) d).inv ≫
        (leftLineatorIso hMl hNl hF hS (𝟙_ (FGModuleCat.{w} S)) m).hom ⊵ᵣ d ≫
          (rightLineatorIso hMr hNr hF hT (𝟙_ (FGModuleCat.{w} S) ⊙ₗ m) d).hom
    have h1 : (λₗ (m ⊙ᵣ d)).inv ≫
        (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) m d).inv =
          (λₗ m).inv ⊵ᵣ d := by
      have ht := BimoduleCategory.triangle_left (C := FGModuleCat.{w} S) m d
      calc (λₗ (m ⊙ᵣ d)).inv ≫
            (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) m d).inv
          = (λₗ (m ⊙ᵣ d)).inv ≫
              (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) m d).inv ≫
                ((BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) m d).hom ≫
                  (λₗ (m ⊙ᵣ d)).hom) ≫ (λₗ m).inv ⊵ᵣ d := by
            rw [ht, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
        _ = (λₗ m).inv ⊵ᵣ d := by
            simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have h2 : (BimoduleCategory.middleAssocIso (𝟙_ (FGModuleCat.{w} S)) (F.obj m) d).inv ≫
        (λₗ (F.obj m)).hom ⊵ᵣ d = (λₗ (F.obj m ⊙ᵣ d)).hom := by
      rw [Iso.inv_comp_eq, BimoduleCategory.triangle_left]
    rw [leftLineatorIso_unit, leftLineatorIso_unit]
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, ← F.map_comp, h1,
      reassoc_of% h2, rightLineatorIso_naturality_left]

/-- A right exact linear functor between bimodule categories over the modules over
commutative Noetherian rings `S` and `T` that commutes with the scalars of `S` and of `T` is
a bimodule functor, through the isomorphisms `leftLineatorIso` and `rightLineatorIso`. The
actions and the tensor products are assumed right exact and linear in each variable. -/
noncomputable def bimoduleFunctorOfScalar
    (hC : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} S)))
    (hD : IsRightExactBilinear k (curriedTensor (FGModuleCat.{w} T))) :
    BimoduleFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} T) M N :=
  letI := leftLinearOfScalar hMl hNl hF hS hC
  letI := rightLinearOfScalar hMr hNr hF hT hD
  { toFunctor := F
    isRightExactLinear := hF
    middle := FiniteModules.middle_of_lax F (leftLineatorIso_middle hMl hNl hMr hNr hF hS hT) }

end Bimodule

section Cells

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] {T : Type w} [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T]

/-- Between finite bimodule categories over the modules over commutative semisimple algebras
`S` and `T`, a right exact linear functor that commutes with the scalars of `S` and of `T`
is a 2-morphism: it carries unique isomorphisms `c ⊙ₗ F m ≅ F (c ⊙ₗ m)` and
`F m ⊙ᵣ d ≅ F (m ⊙ᵣ d)`, natural in the modules `c` and `d`, that extend the unit
isomorphisms. -/
noncomputable def homOfScalar {M N : FinBimodCat k (commAlg k S) (commAlg k T)}
    (F : M.carrier ⥤ N.carrier) (hF : IsRightExactLinear k F)
    (hS : ∀ (e : 𝟙_ (commAlg k S).carrier ⟶ 𝟙_ (commAlg k S).carrier) (m : M.carrier),
      F.map (leftScalar e m) = leftScalar e (F.obj m))
    (hT : ∀ (e : 𝟙_ (commAlg k T).carrier ⟶ 𝟙_ (commAlg k T).carrier) (m : M.carrier),
      F.map (rightScalar e m) = rightScalar e (F.obj m)) : M ⟶ N :=
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite k T
  letI : MonoidalLeftAction (FGModuleCat.{w} S) M.carrier := M.leftAction
  letI : MonoidalRightAction (FGModuleCat.{w} T) M.carrier := M.rightAction
  letI : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) M.carrier := M.bimodule
  letI : MonoidalLeftAction (FGModuleCat.{w} S) N.carrier := N.leftAction
  letI : MonoidalRightAction (FGModuleCat.{w} T) N.carrier := N.rightAction
  letI : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) N.carrier := N.bimodule
  bimoduleFunctorOfScalar M.leftAction_bilinear N.leftAction_bilinear M.rightAction_bilinear
    N.rightAction_bilinear hF hS hT (commAlg k S).tensor_bilinear (commAlg k T).tensor_bilinear

end Cells

end TensorCat.CommModules
