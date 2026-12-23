/-
The values of a triangulated surface as fixed coloured graphs, naturally in the colours.
-/
import Canon.Lemmas.CategoryTheory.DoubleDualIso
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.FixedNets
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetNaturality
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.VertexReduction

/-!
# States and fixed graphs, naturally in the colours

The space of a triangulated surface closed by discs with colours `Y j` is the space of the fixed
coloured graphs with boundary values the left duals `ᘁY j`.  A morphism `g` of the colours acts
on the graphs by `ᘁg` in front of the vertices.

## Main definitions

* `ShortProofs.TuraevViroExtended.netColours`, `netColourMap`: the boundary values and the
  morphisms in front of the vertices.

## Main results

* `ShortProofs.TuraevViroExtended.exists_range_equiv_fixedNets`: the natural isomorphism.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open TuraevViro TuraevViro.Excision

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F ι : Type t}

/-- The boundary values of the graphs of colours `Y` on the discs: the left duals. -/
def netColours (Y : ι → DrinfeldCenter C) : F ⊕ ι → Option (DrinfeldCenter C) :=
  Sum.elim (fun _ => none) fun j => some (ᘁ(Y j) : DrinfeldCenter C)

/-- The morphisms in front of the vertices: the left mates. -/
def netColourMap {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) :
    ∀ f : F ⊕ ι, discSource (netColours Y' f) ⟶ discSource (netColours Y f) :=
  fun f => match f with
    | .inl _ => 𝟙 (𝟙_ C)
    | .inr j => (DrinfeldCenter.forget C).map
        (leftAdjointMate (C := DrinfeldCenter C) (X := Y j) (Y := Y' j) (g j))

/-- They are morphisms of boundary values. -/
theorem isDiscHom_netColourMap {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) :
    ∀ f : F ⊕ ι, IsDiscHom (netColours Y' f) (netColours Y f) (netColourMap g f)
  | .inl _ => isDiscHom_id none
  | .inr _ => isDiscHom_some _

/-- A colour is the chosen right dual of its left dual. -/
def doubleDual (X : DrinfeldCenter C) :
    (RightRigidCategory.rightDual (ᘁX : DrinfeldCenter C)).rightDual ≅ X :=
  @doubleDualIso (DrinfeldCenter C) _ _ X _ (RightRigidCategory.rightDual _)

/-- The chosen right mate of a left mate. -/
def doubleDualMate {X X' : DrinfeldCenter C} (g : X ⟶ X') :
    (RightRigidCategory.rightDual (ᘁX : DrinfeldCenter C)).rightDual ⟶
      (RightRigidCategory.rightDual (ᘁX' : DrinfeldCenter C)).rightDual :=
  @rightAdjointMate (DrinfeldCenter C) _ _ _ _ (RightRigidCategory.rightDual _)
    (RightRigidCategory.rightDual _) (leftAdjointMate (C := DrinfeldCenter C) (X := X) (Y := X') g)

/-- The morphisms between colours and their double duals. -/
def doubleDualHom (Y : ι → DrinfeldCenter C) :
    ∀ f : F ⊕ ι, DiscHom (Sum.elim (fun _ => none) (fun j => some (Y j : Center C)) f)
      ((netColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) :=
  fun f => match f with
    | .inl _ => PUnit.unit
    | .inr j => (doubleDual (Y j)).inv

/-- The morphisms back. -/
def doubleDualInv (Y : ι → DrinfeldCenter C) :
    ∀ f : F ⊕ ι, DiscHom ((netColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      (Sum.elim (fun _ => none) (fun j => some (Y j : Center C)) f) :=
  fun f => match f with
    | .inl _ => PUnit.unit
    | .inr j => (doubleDual (Y j)).hom

/-- The duals of the left mates. -/
def netDualMap {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) :
    ∀ f : F ⊕ ι, DiscHom ((netColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C))
      ((netColours Y' f).map fun Z => (Zᘁ : DrinfeldCenter C)) :=
  fun f => match f with
    | .inl _ => PUnit.unit
    | .inr j => doubleDualMate (g j)

/-- The morphisms of colours on all 2-cells. -/
def discColourHom {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) :
    ∀ f : F ⊕ ι, DiscHom (Sum.elim (fun _ => none) (fun j => some (Y j : Center C)) f)
      (Sum.elim (fun _ => none) (fun j => some (Y' j : Center C)) f) :=
  fun f => match f with
    | .inl _ => PUnit.unit
    | .inr j => g j

/-- The double duals are natural. -/
theorem doubleDualHom_naturality {Y Y' : ι → DrinfeldCenter C} (g : ∀ j, Y j ⟶ Y' j) :
    ∀ (f : F ⊕ ι) (W : C), discWordMap (discColourHom g f) W ≫ discWordMap (doubleDualHom Y' f) W =
      discWordMap (doubleDualHom Y f) W ≫ discWordMap (netDualMap g f) W
  | .inl _, _ => rfl
  | .inr j, W => by
    have h : doubleDualMate (g j) ≫ (doubleDual (Y' j)).hom = (doubleDual (Y j)).hom ≫ g j :=
      @doubleDualIso_hom_naturality (DrinfeldCenter C) _ _ _ _ _ _ (RightRigidCategory.rightDual _)
        (RightRigidCategory.rightDual _) (g j)
    have h₂ : (doubleDual (Y j)).inv ≫ doubleDualMate (g j) = g j ≫ (doubleDual (Y' j)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h
    have h' := congrArg (fun m => ((DrinfeldCenter.forget C).map m) ▷ W) h₂
    simp only [Functor.map_comp, comp_whiskerRight] at h'
    exact h'.symm

/-- The morphisms to the double duals are invertible. -/
theorem doubleDualHom_comp_doubleDualInv (Y : ι → DrinfeldCenter C) :
    ∀ (f : F ⊕ ι) (W : C), discWordMap (doubleDualHom Y f) W ≫ discWordMap (doubleDualInv Y f) W =
        𝟙 _ ∧
      discWordMap (doubleDualInv Y f) W ≫ discWordMap (doubleDualHom Y f) W = 𝟙 _
  | .inl _, _ => ⟨Category.comp_id _, Category.comp_id _⟩
  | .inr j, W => by
    constructor
    · exact (comp_whiskerRight _ _ W).symm.trans
        ((congrArg (fun m => ((DrinfeldCenter.forget C).map m) ▷ W)
          (doubleDual (Y j)).inv_hom_id).trans (id_whiskerRight _ W))
    · exact (comp_whiskerRight _ _ W).symm.trans
        ((congrArg (fun m => ((DrinfeldCenter.forget C).map m) ▷ W)
          (doubleDual (Y j)).hom_inv_id).trans (id_whiskerRight _ W))

/-- The boundary values leave the same 2-cells ordinary. -/
theorem netColours_eq_none_iff (Y : ι → DrinfeldCenter C) :
    ∀ f : F ⊕ ι, netColours Y f = none ↔ ∃ a, f = Sum.inl a
  | .inl a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  | .inr _ => ⟨fun h => absurd h (Option.some_ne_none _), fun ⟨_, h⟩ => absurd h Sum.inr_ne_inl⟩

end Colours

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The states with discs coloured `Y` as states with discs coloured by double duals. -/
def doubleDualEquiv {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → DrinfeldCenter C) :
    S.space k (fun j => (Y j : Center C)) ≃ₗ[k] extendedStateSpace k C S.toMap S.orientation S.base
      (fun f => (netColours Y f).map fun Z => (Zᘁ : DrinfeldCenter C)) :=
  LinearEquiv.ofLinearMap
    (extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y))
    (extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualInv Y))
    (extendedStateSpaceMap_comp_eq_id k S.toMap S.orientation S.base _ _
      fun f W => (doubleDualHom_comp_doubleDualInv Y f W).2)
    (extendedStateSpaceMap_comp_eq_id k S.toMap S.orientation S.base _ _
      fun f W => (doubleDualHom_comp_doubleDualInv Y f W).1)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [IsSpherical C] [IsFusion k C] in
/-- It is the map of the morphisms to the double duals. -/
theorem doubleDualEquiv_apply {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) (Y : ι → DrinfeldCenter C)
    (x : S.space k fun j => (Y j : Center C)) : doubleDualEquiv k S Y x =
      extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y) x :=
  rfl

/-- **The space of a triangulated surface is that of fixed graphs, naturally in the colours.** -/
theorem exists_range_equiv_fixedNets {n : ℕ} {ι : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    (S : DiscClosure K P v)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    ∃ T : ∀ Y : ι → DrinfeldCenter C,
        LinearMap.range (S.projector k (fun j => (Y j : Center C)) r) ≃ₗ[k]
          fixedNets k S.toMap S.orientation S.base.1 (netColours Y),
      ∀ (Y Y' : ι → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (x : LinearMap.range (S.projector k (fun j => (Y j : Center C)) r))
        (x' : LinearMap.range (S.projector k (fun j => (Y' j : Center C)) r)),
        x'.1 = S.colourMap k (fun j => g j) x.1 →
          (T Y' x').1 = extendedPrecomp (netColourMap g) (T Y x).1 := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let e := fun Y : ι → DrinfeldCenter C =>
    (doubleDualEquiv k S Y).trans (graphMapEquiv k S.toMap S.orientation S.base (netColours Y) r)
  have he : ∀ Y, (LinearMap.range (S.projector k (fun j => (Y j : Center C)) r)).map
      (e Y).toLinearMap = fixedNets k S.toMap S.orientation S.base.1 (netColours Y) := fun Y => by
    let W : K.OrdTriangle ⊕ ι → Option (DrinfeldCenter C) := netColours Y
    have hA : (e Y).toLinearMap ∘ₗ S.projector k (fun j => (Y j : Center C)) r =
        Finset.univ.noncommProd (extendedPlaquette k (C := C) S.toMap S.orientation S.base.1 W)
          (fun p _ q _ _ => commute_extendedPlaquette k S.toMap S.orientation S.base.1 W p q) ∘ₗ
          (e Y).toLinearMap := by
      rw [noncommProd_plaquettes k S.toMap S.orientation S.base.1 W hdim]
      refine LinearMap.ext fun x => ?_
      have h1 := LinearMap.congr_fun
        (extendedStateSpaceMap_comp_cylinder k S.toMap S.orientation S.base (doubleDualHom Y) r) x
      have h2 := LinearMap.congr_fun (weightedMap_comp_cylinder k S.toMap S.orientation S.base W r)
        (extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y) x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.trans_apply,
        doubleDualEquiv_apply, graphMapEquiv_apply] at h1 h2 ⊢
      erw [h1, h2]
      simp [finsum_eq_sum_of_fintype]
      rfl
    rw [← LinearMap.range_comp, hA, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    exact range_noncommProd (extendedPlaquette k (C := C) S.toMap S.orientation S.base.1 W)
      (isIdempotentElem_plaquettes k S.toMap S.orientation S.base.1 W hdim S.base.2)
      fun p q _ => commute_extendedPlaquette k S.toMap S.orientation S.base.1 W p q
  refine ⟨fun Y => ((e Y).submoduleMap _).trans (LinearEquiv.ofEq _ _ (he Y)),
    fun Y Y' g x x' hx => ?_⟩
  show e Y' x'.1 = extendedPrecomp (netColourMap g) (e Y x.1)
  rw [hx]
  have hnat := weightedMap_comp_stateSpaceMap k S.toMap S.orientation S.base (Y := netColours Y)
    (Y' := netColours Y') (netDualMap g) (netColourMap g) r.1
    (fun f W ψ => match f with
      | .inl _ => by
        show ψ ≫ 𝟙 W = 𝟙 (𝟙_ C) ≫ ψ
        exact (Category.comp_id ψ).trans (Category.id_comp ψ).symm
      | .inr j => discAdjunct_comp_discWordMap
          (leftAdjointMate (C := DrinfeldCenter C) (X := Y j) (Y := Y' j) (g j)) ψ)
  have hsq : extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y') ∘ₗ
      S.colourMap k (fun j => (g j : (Y j : Center C) ⟶ Y' j)) =
      extendedStateSpaceMap k S.toMap S.orientation S.base (netDualMap g) ∘ₗ
        extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y) := by
    have hc : S.colourMap k (fun j => (g j : (Y j : Center C) ⟶ Y' j)) =
        extendedStateSpaceMap k S.toMap S.orientation S.base (discColourHom g) := by
      refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
      erw [extendedStateSpaceMap_discLabelIncl, DirectSum.toModule_lof (R := k) l]
      refine congrArg (discLabelIncl k S.toMap S.orientation S.base _ l)
        (congrArg (fun h => discWordMapTensor k S.toMap
        S.orientation S.base.1 h _ y) (funext fun f => ?_))
      cases f <;> rfl
    rw [hc]
    refine discLabelIncl_hom_ext k S.toMap S.orientation S.base _ fun l y => ?_
    simp only [LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl]
    refine congrArg (discLabelIncl k S.toMap S.orientation S.base _ l) ?_
    unfold discWordMapTensor
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp,
      ← PiTensorProduct.map_comp]
    refine congrArg (fun m => PiTensorProduct.map m y) (funext fun f => LinearMap.ext fun ψ => ?_)
    simp only [LinearMap.comp_apply, Linear.rightComp_apply, Category.assoc,
      doubleDualHom_naturality]
  exact ((graphMapEquiv_apply k S.toMap S.orientation S.base (netColours Y') r _).trans
    (congrArg _ (LinearMap.congr_fun hsq x.1))).trans
    (LinearMap.congr_fun hnat
      (extendedStateSpaceMap k S.toMap S.orientation S.base (doubleDualHom Y) x.1))

end ShortProofs.TuraevViroExtended
