import Canon.Lemmas.InfinityCat.MappingClasses
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.HomSpaceKanComplex
import Canon.Lemmas.SatakeTheory.Unique.Cobar.SplitCone

/-!
# Mapping spaces to objects with a retraction

Let `V : Z ⟶ S` and `L : S ⟶ Z` be functors of quasicategories and `u` a transformation from the
identity of `Z` to `V` followed by `L`.  If `G ⟶ L (V G)` has a retraction, then the mapping spaces
of `Z` to `G` are retracts of those of `S` to `V G`.  So they are discrete if these are.

## Main result

* `SatakeTheory.exists_extension_of_retraction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace SatakeTheory

variable {Z S : SSet.{u}}

/-- The homotopy of a restricted map to a mapping space. -/
theorem cylinder_comp {A B : SSet.{u}} {x y : Z _⦋0⦌} (i : A ⟶ B) (g : B ⟶ Z.mapSpace x y) :
    MappingClass.cylinder (i ≫ g) = i ▷ Δ[1] ≫ MappingClass.cylinder g := by
  rw [MappingClass.cylinder, MappingClass.cylinder,
    BraidedCategory.braiding_naturality_left_assoc, ← mapSpace.arrows_comp]

/-- The homotopy of the image of a map to a mapping space. -/
theorem cylinder_mapSpaceMap {A : SSet.{u}} (F : Z ⟶ S) {x y : Z _⦋0⦌} (g : A ⟶ Z.mapSpace x y) :
    MappingClass.cylinder (g ≫ mapSpaceMap F x y) = MappingClass.cylinder g ≫ F := by
  rw [MappingClass.cylinder, MappingClass.cylinder, arrows_comp_mapSpaceMap, Category.assoc]

/-- **Maps to the mapping spaces of an object with a retraction extend if their images do.** -/
theorem exists_extension_of_retraction [Quasicategory Z] [Quasicategory S] (V : Z ⟶ S) (L : S ⟶ Z)
    (u : Z ⊗ Δ[1] ⟶ Z) (u₀ : ι₀ ≫ u = 𝟙 Z) (u₁ : ι₁ ≫ u = V ≫ L) (X G : Z _⦋0⦌) (τ : Δ[2] ⟶ Z)
    (τ₂ : SSet.stdSimplex.δ 2 ≫ τ = lift (SSet.const G) (𝟙 Δ[1]) ≫ u)
    (τ₁ : SSet.stdSimplex.δ 1 ≫ τ = SSet.const G) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (β : A ⟶ Z.mapSpace X G) (σ : B ⟶ S.mapSpace (V.app _ X) (V.app _ G))
    (h : i ≫ σ = β ≫ mapSpaceMap V X G) : ∃ σ' : B ⟶ Z.mapSpace X G, i ≫ σ' = β := by
  have : KanComplex (Z.mapSpace X G) := SSet.kanComplex_homSpace_of_quasicategory X G
  let T : Z _⦋0⦌ → Z _⦋0⦌ := fun x => L.app _ (V.app _ x)
  -- the transformation at an object, and the retraction, as constant families
  let U (M : SSet.{u}) (x : Z _⦋0⦌) : M ⊗ Δ[1] ⟶ Z :=
    snd M Δ[1] ≫ lift (SSet.const x) (𝟙 Δ[1]) ≫ u
  let R (M : SSet.{u}) : M ⊗ Δ[1] ⟶ Z := snd M Δ[1] ≫ SSet.stdSimplex.δ 0 ≫ τ
  have U₀ : ∀ M x, ι₀ ≫ U M x = SSet.const x := fun M x => by
    rw [show SSet.const x = (SSet.const x ≫ 𝟙 Z : M ⟶ Z) from (Category.comp_id _).symm, ← u₀]
    rfl
  have U₁ : ∀ M x, ι₁ ≫ U M x = SSet.const (T x) := fun M x => by
    rw [show SSet.const (T x) = (SSet.const x ≫ V ≫ L : M ⟶ Z) by rw [const_comp]; rfl, ← u₁]
    rfl
  have R₀ : ∀ M, ι₀ ≫ R M = SSet.const (T G) := fun M => by
    rw [← U₁]
    ext d m
    exact (congrArg (τ.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (congrArg (fun f : Δ[1] ⟶ Z => f.app d (endSimplex d 1)) τ₂)
  have R₁ : ∀ M, ι₁ ≫ R M = SSet.const G := fun M => by
    ext d m
    exact (congrArg (τ.app d) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (congrArg (fun f : Δ[1] ⟶ Z => f.app d (endSimplex d 1)) τ₁)
  have UR : cls (U A G) (U₀ A G) (U₁ A G) ≫ cls (R A) (R₀ A) (R₁ A) = 𝟙 _ := by
    rw [← MapEdge.cls_fst (SSet.const G) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)]
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨snd A Δ[2] ≫ τ, ?_, rfl, ?_⟩
    · rw [whiskerLeft_snd_assoc, τ₂]
    · rw [whiskerLeft_snd_assoc, τ₁, comp_const, comp_const]
  have nat := MapEdge.cls_square (MappingClass.cylinder β ▷ Δ[1] ≫ u) (MappingClass.cylinder β)
    (U A G) (U A X) (MappingClass.cylinder β ≫ V ≫ L) (MappingClass.ι₀_cylinder β)
    (MappingClass.ι₁_cylinder β) (U₀ A G) (U₁ A G) (U₀ A X) (U₁ A X)
    (by rw [← Category.assoc, MappingClass.ι₀_cylinder, const_comp]; rfl)
    (by rw [← Category.assoc, MappingClass.ι₁_cylinder, const_comp]; rfl)
    (by rw [ι₀_comp_assoc, u₀, Category.comp_id])
    (by rw [← comp_whiskerRight_assoc, MappingClass.ι₁_cylinder]; rfl)
    (by rw [← comp_whiskerRight_assoc, MappingClass.ι₀_cylinder]; rfl)
    (by rw [ι₁_comp_assoc, u₁])
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq (cls (U B X) (U₀ B X) (U₁ B X) ≫
    cls (MappingClass.cylinder σ ≫ L)
      (by rw [← Category.assoc, MappingClass.ι₀_cylinder, const_comp] : _ = SSet.const (T X))
      (by rw [← Category.assoc, MappingClass.ι₁_cylinder, const_comp] : _ = SSet.const (T G)))
  obtain ⟨σ', hσ'⟩ := MappingClass.exists_cls_eq (cls c c₀ c₁ ≫ cls (R B) (R₀ B) (R₁ B))
  have hL : i ▷ Δ[1] ≫ MappingClass.cylinder σ ≫ L = MappingClass.cylinder β ≫ V ≫ L := by
    rw [← Category.assoc, ← cylinder_comp, h, cylinder_mapSpaceMap, Category.assoc]
  have E₁ := cls_comp_restrict i hc.symm (f' := SSet.const X) (g' := SSet.const (T X))
    (k' := SSet.const (T G)) (by rw [ι₀_comp_assoc, U₀, comp_const])
    (by rw [ι₁_comp_assoc, U₁, comp_const])
    (by rw [hL, ← Category.assoc, MappingClass.ι₀_cylinder, const_comp]; rfl)
    (by rw [hL, ← Category.assoc, MappingClass.ι₁_cylinder, const_comp]; rfl)
    (by rw [ι₀_comp_assoc, c₀, comp_const]) (by rw [ι₁_comp_assoc, c₁, comp_const])
  have E₂ := cls_comp_restrict i hσ'.symm (f' := SSet.const X) (g' := SSet.const (T G))
    (k' := SSet.const G) (by rw [ι₀_comp_assoc, c₀, comp_const])
    (by rw [ι₁_comp_assoc, c₁, comp_const]) (by rw [ι₀_comp_assoc, R₀, comp_const])
    (by rw [ι₁_comp_assoc, R₁, comp_const])
    (by rw [← cylinder_comp, MappingClass.ι₀_cylinder])
    (by rw [← cylinder_comp, MappingClass.ι₁_cylinder])
  have key : MappingClass.cls (i ≫ σ') = MappingClass.cls β := by
    refine (cls_congr (cylinder_comp i σ') _ _).trans (E₂.symm.trans ?_)
    rw [← E₁, cls_congr hL]
    refine (congrArg (· ≫ _) nat.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) UR).trans (Category.comp_id _)))
  exact SSet.exists_extension_of_homotopy i (MappingClass.cls_eq_cls_iff.1 key).some ⟨σ', rfl⟩

end SatakeTheory

end
