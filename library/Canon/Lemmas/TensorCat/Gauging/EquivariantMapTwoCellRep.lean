/-
Transformations compatible with the embedded representations fix the points.
-/
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapRep
import Canon.Lemmas.TensorCat.Gauging.EquivariantMapTwoCell
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantizationFiber

/-!
# Two-morphisms between equivariantizations

A transformation between equivariantized functors that fixes the vectors of the embedded
representations fixes the points of the induced object of the unit object, the delta functions of
the regular representation going to these points.  Hence, for functors of braided `G`-crossed
categories, such monoidal transformations are those of unique transformations of the functors.

* `TensorCat.Equivariant.map_indPoint_comp_app`: the points are fixed.
* `TensorCat.BraidedGCrossed.Hom.existsUnique_hom₂`: full faithfulness on 2-morphisms.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v v' u u'

namespace TensorCat

open Gauging

variable {k : Type w} [Field k] {G : Type w} [Group G] [Fintype G]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

namespace Equivariant

variable {a : GroupAction G C} {a' : GroupAction G D} [∀ g, (a.F g).Additive]
  [∀ g, (a.F g).Linear k]
  {F F' : C ⥤ D} [F.Monoidal] [F'.Monoidal]
  {e : ∀ g : G, a.F g ⋙ F ≅ F ⋙ a'.F g} {e' : ∀ g : G, a.F g ⋙ F' ≅ F' ⋙ a'.F g}
  {hγ : CompatibleWithγ F e} {hγ' : CompatibleWithγ F' e'}
  {β : mapFunctor hγ ⟶ mapFunctor hγ'}
  {ι : Rep.FinDim k G ⥤ Equivariant a} [ι.Monoidal]
  {vec : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}

/-- A transformation of equivariantized functors that fixes the vectors of the embedded
representations fixes the points of the induced object of the unit object. -/
theorem map_indPoint_comp_app (hv : IsRepEmbeddingVia ι vec)
    (hβ : ∀ V x, ε F ≫ F.map (vec V x) ≫ (β.app (ι.obj V)).1 = ε F' ≫ F'.map (vec V x))
    (g : G) :
    ε F ≫ F.map (indPoint a g) ≫ (β.app (ind a (𝟙_ C))).1 = ε F' ≫ F'.map (indPoint a g) := by
  classical
  obtain ⟨-, hbij, heq, -, -⟩ := hv
  let A₀ := (Rep.FinDim.regularAlgebraMon k G).X
  let d : A₀.obj.V := (Pi.single g (1 : k) : G → k)
  let L : A₀.obj.V →ₗ[k] (𝟙_ C ⟶ ⨁ indFamily a (𝟙_ C)) :=
    Fintype.linearCombination k (indPoint a)
  have : Module.Finite k A₀.obj.V := A₀.property
  have hu : IsUnitMultiple (vec A₀) := isUnitMultiple_of_bijective _ (hbij A₀)
  have hvec : IsEquivariantVec a (ι.obj A₀) (fun h => A₀.obj.ρ h) (vec A₀) := fun h x => by
    rw [← cancel_epi (ε (a.F h)), Functor.Monoidal.ε_η_assoc, heq]
  have hL : IsEquivariantVec a (ind a (𝟙_ C)) (fun h => A₀.obj.ρ h) L := fun h f => by
    change (a.F h).map (∑ z, (f : G → k) z • indPoint a z) ≫ indHom a (𝟙_ C) h =
      η (a.F h) ≫ ∑ z, (f : G → k) (h⁻¹ * z) • indPoint a z
    rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun z => ?_
    rw [Functor.map_smul, Linear.smul_comp, map_indPoint_comp_indHom, Linear.comp_smul,
      Equiv.coe_mulLeft, inv_mul_cancel_left]
  obtain ⟨ψ, hψ⟩ := hu.exists_desc L
  let ψ' : ι.obj A₀ ⟶ ind a (𝟙_ C) :=
    ⟨ψ, hvec.isHom hL hu ψ LinearMap.id hψ fun _ _ => rfl⟩
  have hd : vec A₀ d ≫ ψ = indPoint a g := by
    rw [hψ]
    change ∑ z, (Pi.single g (1 : k) : G → k) z • indPoint a z = _
    simp [Pi.single_apply]
  have key : ∀ (b : F.obj (ι.obj A₀).obj ⟶ F'.obj (ι.obj A₀).obj)
      (b' : F.obj (⨁ indFamily a (𝟙_ C)) ⟶ F'.obj (⨁ indFamily a (𝟙_ C))),
      F.map ψ ≫ b' = b ≫ F'.map ψ →
      ε F ≫ F.map (vec A₀ d) ≫ b = ε F' ≫ F'.map (vec A₀ d) →
      ε F ≫ F.map (indPoint a g) ≫ b' = ε F' ≫ F'.map (indPoint a g) := fun b b' h₁ h₂ => by
    rw [← hd, F.map_comp, Category.assoc, h₁, reassoc_of% h₂, F'.map_comp]
  exact key _ _ (congrArg Subtype.val (β.naturality ψ')) (hβ A₀ d)

end Equivariant

namespace BraidedGCrossed.Hom

variable [Preadditive D] [Linear k D] [MonoidalPreadditive C] {S : BraidedGCrossed k G C}
  {S' : BraidedGCrossed k G D} {F F' : Hom S S'}
  {ι : Rep.FinDim k G ⥤ Equivariant S.action} [ι.Monoidal]
  {vec : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ C ⟶ (ι.obj V).obj)}

omit [Fintype G] [HasFiniteBiproducts C] [MonoidalPreadditive C] in
/-- The isomorphisms of a functor of braided `G`-crossed categories are compatible with the
compositions of the actions. -/
theorem compatibleWithγ_η (F : Hom S S') : Equivariant.CompatibleWithγ F.functor F.η :=
  F.η_γ

/-- A monoidal transformation between the functors of equivariantizations that fixes the vectors
of the embedded representations is that of exactly one transformation of the functors. -/
theorem existsUnique_hom₂ (hv : Equivariant.IsRepEmbeddingVia ι vec)
    (β : F.equivariantFunctor ⟶ F'.equivariantFunctor) [NatTrans.IsMonoidal β]
    (hβ : ∀ V x, ε F.functor ≫ F.functor.map (vec V x) ≫ (β.app (ι.obj V)).1 =
      ε F'.functor ≫ F'.functor.map (vec V x)) :
    ∃! τ : Hom₂ F F', ∀ X : Equivariant S.action, (β.app X).1 = τ.app.app X.obj := by
  have : ∀ g, (S.action.F g).Additive := fun g => ⟨fun {_ _ f f'} => S.map_add g f f'⟩
  have : ∀ g, (S.action.F g).Linear k := fun g => ⟨fun f c => S.map_smul g c f⟩
  let β' : Equivariant.mapFunctor F.compatibleWithγ_η ⟶
      Equivariant.mapFunctor F'.compatibleWithγ_η := β
  have : NatTrans.IsMonoidal β' :=
    { unit := NatTrans.IsMonoidal.unit (τ := β)
      tensor := NatTrans.IsMonoidal.tensor (τ := β) }
  obtain ⟨α, ⟨hα, hc, hαβ⟩, -⟩ := Equivariant.existsUnique_mapNatTrans
    (hγ := F.compatibleWithγ_η) (hγ' := F'.compatibleWithγ_η) (β := β')
    (Equivariant.map_indPoint_comp_app (hγ := F.compatibleWithγ_η)
      (hγ' := F'.compatibleWithγ_η) (β := β') hv hβ)
  refine ⟨⟨α, hα, fun g X => (hc g X).symm⟩, fun X => ?_, fun τ hτ => Hom₂.ext ?_⟩
  · change (β'.app X).1 = _
    rw [← hαβ]
    rfl
  · refine Equivariant.natTrans_ext_of_underlying S.action fun Y => ?_
    rw [← hτ Y]
    change (β'.app Y).1 = _
    rw [← hαβ]
    rfl

end BraidedGCrossed.Hom

end TensorCat
