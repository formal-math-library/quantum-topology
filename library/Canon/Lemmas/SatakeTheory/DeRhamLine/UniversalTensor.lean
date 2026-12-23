import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DG.SemifreeTensorLift
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionOperators

/-!
# Universal maps give tensor products

A universal map of the operator category of an action over a field has the tensor products of the
underlying complexes as values.

## Main results

* `SatakeTheory.exists_eq_familyHom`: maps of tuples over the identity are families of maps;
* `SatakeTheory.ActionTuple.IsUniversalMap.exists_tensorIso`.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory

section Family

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {n : FinPtd.{u}}
  {M N : Fin n.card → DGModule R.obj}

/-- Every map of tuples over the identities is a family of maps of dg modules. -/
theorem exists_eq_familyHom (F : (⟨R, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩)
    (hφ : F.algHom = 𝟙 R) (hF : F.indexHom = 𝟙 n) : ∃ g : ∀ a, M a ⟶ N a, F = familyHom g := by
  obtain ⟨φ, α, f⟩ := F
  obtain rfl : φ = 𝟙 R := hφ
  obtain rfl : α = 𝟙 n := hF
  have key : ∀ a, ∃ g : M a ⟶ N a, ∀ x, (f a).toFun x = g.toLinearMap (x a).val := fun a => by
    obtain ⟨g, hmem, hsmul, hd, hg⟩ := (f a).exists_eq_ofSemilinear (ModuleTuple.fibre_id a)
    exact ⟨⟨{ toFun := g, map_add' := map_add g, map_smul' := hsmul }, hmem, hd⟩,
      fun x => congrArg (fun G => G.toFun x) hg⟩
  choose g hg using key
  exact ⟨g, ModuleTuple.Hom.ext rfl rfl fun a x => hg a x⟩

/-- The map of tuples determines the maps of dg modules. -/
theorem familyHom_injective {g h : ∀ a, M a ⟶ N a} (e : familyHom g = familyHom h) : g = h := by
  classical
  refine funext fun a => DGModule.hom_ext fun u => ?_
  induction u using (M a).induction_deg with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | homog m u hu =>
    let x : ∀ b, (M b).Homog := DGModule.slot (fun b => (M b).zeroHomog) a ⟨m, u, hu⟩
    have h' : (g a).toLinearMap (x a).val = (h a).toLinearMap (x a).val :=
      congrArg (fun F : (⟨R, n, M⟩ : ModuleTuple.{u} k) ⟶ ⟨R, n, N⟩ => (F.maps a).toFun x) e
    rwa [show x a = ⟨m, u, hu⟩ from Function.update_self _ _ _] at h'

end Family

namespace ActionTuple

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {X Y : ActionTuple k A}

/-- **The values of a universal map are tensor products** of the underlying complexes. -/
theorem IsUniversalMap.exists_tensorIso {φ : X ⟶ Y} (hφ : IsUniversalMap φ) :
    ∃ e : ∀ j : Fin Y.index.card, (semifreeTensor (𝟙 (groundAlgebra k).obj)
        (fun a => (X.obj a).underlying) (fibre φ.1.indexHom j)).toDGModule ≅
          (Y.obj j).underlying.toDGModule,
      ∀ j x, (e j).hom.toLinearMap ((semifreeTensorMap (𝟙 (groundAlgebra k).obj)
        (fun a => (X.obj a).underlying) (fibre φ.1.indexHom j)).toFun x) =
          (((toComplexes k A).map φ).1.maps j).toFun x := by
  let M : Fin X.index.card → SemifreeModule (groundAlgebra k).obj := fun a => (X.obj a).underlying
  let α : X.index ⟶ FinPtd.of.{u} Y.index.card := φ.1.indexHom
  have key : ∀ j : Fin Y.index.card, ∃ L : (semifreeTensor (𝟙 _) M (fibre α j)).toDGModule ⟶
      (Y.obj j).underlying.toDGModule, ∀ x, L.toLinearMap
        ((semifreeTensorMap (𝟙 _) M (fibre α j)).toFun x) =
          (((toComplexes k A).map φ).1.maps j).toFun x := by
    have hβ := toComplexes_map_indexHom φ
    generalize (toComplexes k A).map φ = F at hβ ⊢
    obtain ⟨⟨ψ, β, f⟩, hψ⟩ := F
    obtain rfl : ψ = 𝟙 _ := hψ
    obtain rfl : β = φ.1.indexHom := hβ
    exact fun j => exists_semifreeTensor_liftAlong (f j)
  choose L hL using key
  obtain ⟨H, ⟨hH, hcomp⟩, -⟩ := hφ (tensorTuple M α) (𝟙 _)
    (X.toComplexesIso.hom ≫ toTensorTuple M α)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₁ : toTensorTuple M α ≫ familyHom L = ((toComplexes k A).map φ).1 :=
    ModuleTuple.Hom.ext (groundAlgebra_hom_ext _ _)
      ((Category.comp_id _).trans (toComplexes_map_indexHom φ).symm) fun j x =>
        (comp_familyHom_maps (toTensorTuple M α) L j x).trans (hL j x)
  have aux : ∀ {X₀ X₁ Y₀ Y₁ T : ModuleTuple.{u} k} (c : X₀ ≅ X₁) (d : Y₀ ≅ Y₁) (φ : X₀ ⟶ Y₀)
      (t : X₁ ⟶ T) (l : T ⟶ Y₁) (H : Y₀ ⟶ T), t ≫ l = c.inv ≫ φ ≫ d.hom → φ ≫ H = c.hom ≫ t →
        φ ≫ H ≫ l = φ ≫ d.hom ∧ t ≫ l ≫ d.inv ≫ H = t := fun c d φ t l H h h' => by
    rw [reassoc_of% h', h, Iso.hom_inv_id_assoc, reassoc_of% h, Iso.hom_inv_id_assoc, h',
      Iso.inv_hom_id_assoc]
    exact ⟨rfl, rfl⟩
  obtain ⟨k₁, k₂⟩ := aux X.toComplexesIso Y.toComplexesIso φ.1 (toTensorTuple M α) (familyHom L) H
    h₁ hcomp
  have h₂ : H ≫ familyHom L = Y.toComplexesIso.hom :=
    (hφ _ (𝟙 _) (φ.1 ≫ Y.toComplexesIso.hom) rfl).unique
      ⟨(congrArg (· ≫ 𝟙 _) hH).trans (Category.comp_id _), k₁⟩ ⟨rfl, rfl⟩
  have h₃ : familyHom L ≫ Y.toComplexesIso.inv ≫ H = 𝟙 (tensorTuple M α) :=
    (existsUnique_toTensorTuple_comp M α (𝟙 _) (toTensorTuple M α) (Category.comp_id _).symm).unique
      ⟨(Category.id_comp _).trans ((Category.id_comp _).trans hH), k₂⟩ ⟨rfl, Category.comp_id _⟩
  obtain ⟨g, hg⟩ := exists_eq_familyHom (Y.toComplexesIso.inv ≫ H) (groundAlgebra_hom_ext _ _) hH
  have h₄ : (fun j => L j ≫ g j) = fun j => 𝟙 _ := familyHom_injective
    ((familyHom_comp L g).symm.trans ((congrArg (familyHom L ≫ ·) hg.symm).trans
      (h₃.trans familyHom_id.symm)))
  have h₅ : (fun j => g j ≫ L j) = fun j => 𝟙 _ := familyHom_injective
    ((familyHom_comp g L).symm.trans ((congrArg (· ≫ familyHom L) hg.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (Y.toComplexesIso.inv ≫ ·) h₂).trans
        (Y.toComplexesIso.inv_hom_id.trans familyHom_id.symm)))))
  exact ⟨fun j => ⟨L j, g j, congrFun h₄ j, congrFun h₅ j⟩, hL⟩

end ActionTuple

end SatakeTheory
