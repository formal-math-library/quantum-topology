/-
The two merged vertices of a slide, as words.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorBranches
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorInsert

/-!
# The merged vertices of a slide

The vertex of a triangle `l P Q` and the vertex of a 2-cell `L La q Lr p Lc` merge along the edge
of `L` in front of the word, and along the edge of `Q` in the middle of it.

## Main results

* `turnList_triangle`: the vertex of a triangle read from another side.
* `TreeShape.merged_comp_associator`: the two merged vertices and the associator.
-/

universe v u t

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t} (A : ι → C)

/-- The vertex of a triangle read from the first side and from the last. -/
theorem turnList_triangle (Q l P : ι) (χ : 𝟙_ C ⟶ listObj A [Q, l, P]) :
    turnList A [Q] [l, P] rfl rfl χ =
      turnEquiv (A Q) (A l ⊗ A P) (χ ≫ A Q ◁ A l ◁ (ρ_ (A P)).hom) ≫ (α_ _ _ _).hom ≫
        A l ◁ A P ◁ (ρ_ (A Q)).inv := by
  have h : χ ≫ (appIso A [Q] [l, P]).hom =
      (χ ≫ A Q ◁ A l ◁ (ρ_ (A P)).hom) ≫ ((ρ_ (A Q)).inv ⊗ₘ A l ◁ (ρ_ (A P)).inv) := by
    simp only [appIso_cons, appIso_nil, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
      tensorHom_def, Category.assoc]
    monoidal
  simp only [turnList_apply, castIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id]
  rw [h, turnEquiv_comp_tensorHom]
  simp only [appIso_cons_inv, appIso_nil_inv, tensorHom_def, Category.assoc]
  congr 1
  monoidal

namespace TreeShape

variable (s : ι → ι) (z : ι → Center C) (v : ∀ i, A i ⟶ (z i).1)
  (e : ∀ i j, A i ⊗ A j ⟶ 𝟙_ C)

/-- **The two merged vertices differ by the associator on the values.** -/
theorem merged_comp_associator (a r c : TreeShape) (P Q x q L l y p w : ι)
    (χ : 𝟙_ C ⟶ listObj A [Q, l, P])
    (ψ : 𝟙_ C ⟶ listObj A (L :: (List.iterate s x (a.len 0) ++
      q :: (List.iterate s y (r.len 0) ++ p :: List.iterate s w (c.len 0))))) :
    (ψ ≫ contractLeg (e L l) (turnList A [Q] [l, P] rfl rfl χ) ▷ _ ≫
        (appIso A [P, Q] _).inv) ≫
      A P ◁ A Q ◁ (branchesIso A _ q _ p _).hom ≫
        nestedValue A s z v e a r c P Q x q y p w ≫
          (α_ (a.block s z x) (r.block s z y) (c.block s z w)).hom.f =
    (ψ ≫ (appIso A (L :: List.iterate s x (a.len 0)) _).hom ≫
        listObj A (L :: List.iterate s x (a.len 0)) ◁
          (contractLeg (bentPairing (e Q q)) χ ▷ _ ≫ (appIso A [l, P] _).inv) ≫
        (appIso A (L :: List.iterate s x (a.len 0)) _).inv) ≫
      A L ◁ ((appIso A (List.iterate s x (a.len 0))
            (l :: P :: (List.iterate s y (r.len 0) ++ p :: List.iterate s w (c.len 0)))).hom ≫
          listObj A (List.iterate s x (a.len 0)) ◁ A l ◁ A P ◁
            (appIso A (List.iterate s y (r.len 0)) (p :: List.iterate s w (c.len 0))).hom) ≫
        besideValue A s z v e a r c L x l P y p w := by
  revert ψ
  set La := List.iterate s x (a.len 0)
  set Lr := List.iterate s y (r.len 0)
  set Lc := List.iterate s w (c.len 0)
  intro ψ
  set δ := χ ≫ A Q ◁ A l ◁ (ρ_ (A P)).hom with hδ
  have key := nestedValue_comp_associator A s z v e a r c P Q x q L l y p w δ
  have h1 : contractLeg (e L l) (turnList A [Q] [l, P] rfl rfl χ) =
      contractLeg (e L l) (turnEquiv (A Q) (A l ⊗ A P) δ ≫ (α_ (A l) (A P) (A Q)).hom) ≫
        A P ◁ (ρ_ (A Q)).inv := by
    rw [turnList_triangle, hδ, ← Category.assoc (turnEquiv _ _ _)]
    dsimp only [contractLeg]
    monoidal
  have h2 : contractLeg (bentPairing (e Q q)) χ =
      contractLeg (bentPairing (e Q q)) δ ≫ A l ◁ (ρ_ (A P)).inv := by
    rw [hδ]
    dsimp only [contractLeg]
    monoidal
  rw [h1, h2]
  set φ := contractLeg (e L l) (turnEquiv (A Q) (A l ⊗ A P) δ ≫ (α_ (A l) (A P) (A Q)).hom)
  set θ := contractLeg (bentPairing (e Q q)) δ
  set N := nestedValue A s z v e a r c P Q x q y p w ≫
    (α_ (a.block s z x) (r.block s z y) (c.block s z w)).hom.f
  set B := besideValue A s z v e a r c L x l P y p w
  have e1 : (φ ≫ A P ◁ (ρ_ (A Q)).inv) ▷ listObj A (La ++ q :: (Lr ++ p :: Lc)) ≫
      (appIso A [P, Q] (La ++ q :: (Lr ++ p :: Lc))).inv ≫
        A P ◁ A Q ◁ (branchesIso A La q Lr p Lc).hom =
      A L ◁ (branchesIso A La q Lr p Lc).hom ≫ φ ▷ _ ≫ (α_ (A P) (A Q) _).hom := by
    rw [whisker_exchange_assoc]
    simp only [appIso_cons_inv, appIso_nil_inv]
    monoidal
  have e2 : (appIso A (L :: La) (q :: (Lr ++ p :: Lc))).hom ≫ listObj A (L :: La) ◁
        ((θ ≫ A l ◁ (ρ_ (A P)).inv) ▷ listObj A (Lr ++ p :: Lc) ≫
          (appIso A [l, P] (Lr ++ p :: Lc)).inv) ≫
        (appIso A (L :: La) (l :: P :: (Lr ++ p :: Lc))).inv ≫
        A L ◁ ((appIso A La (l :: P :: (Lr ++ p :: Lc))).hom ≫
          listObj A La ◁ A l ◁ A P ◁ (appIso A Lr (p :: Lc)).hom) =
      A L ◁ (branchesIso A La q Lr p Lc).hom ≫
        A L ◁ listObj A La ◁ (θ ▷ _ ≫ (α_ (A l) (A P) _).hom) := by
    have h : (θ ≫ A l ◁ (ρ_ (A P)).inv) ▷ listObj A (Lr ++ p :: Lc) ≫
        (appIso A [l, P] (Lr ++ p :: Lc)).inv ≫ A l ◁ A P ◁ (appIso A Lr (p :: Lc)).hom =
        A q ◁ (appIso A Lr (p :: Lc)).hom ≫ θ ▷ _ ≫ (α_ (A l) (A P) _).hom := by
      rw [whisker_exchange_assoc]
      simp only [appIso_cons_inv, appIso_nil_inv]
      monoidal
    have hgen : ∀ {L₀ X X₀ Y Y' Y₀ Z : C} (f : X ⟶ X₀ ⊗ Y) (g : Y ⟶ Y') (f' : Z ≅ X₀ ⊗ Y')
        (g' : Y' ⟶ Y₀),
        (L₀ ◁ f ≫ (α_ L₀ X₀ Y).inv) ≫ (L₀ ⊗ X₀) ◁ g ≫ ((α_ L₀ X₀ Y').hom ≫ L₀ ◁ f'.inv) ≫
          L₀ ◁ (f'.hom ≫ X₀ ◁ g') = L₀ ◁ f ≫ L₀ ◁ X₀ ◁ (g ≫ g') := by
      intro L₀ X X₀ Y Y' Y₀ Z f g f' g'
      simp [← MonoidalCategory.whiskerLeft_comp]
    refine (hgen (appIso A La (q :: (Lr ++ p :: Lc))).hom _
      (appIso A La (l :: P :: (Lr ++ p :: Lc)))
      (A l ◁ A P ◁ (appIso A Lr (p :: Lc)).hom)).trans ?_
    refine (congrArg (fun m => _ ≫ A L ◁ listObj A La ◁ m) ((Category.assoc _ _ _).trans h)).trans ?_
    simp only [branchesIso, Iso.trans_hom, whiskerLeftIso_hom, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
  calc
    _ = ψ ≫ ((φ ≫ A P ◁ (ρ_ (A Q)).inv) ▷ listObj A (La ++ q :: (Lr ++ p :: Lc)) ≫
        (appIso A [P, Q] (La ++ q :: (Lr ++ p :: Lc))).inv ≫
          A P ◁ A Q ◁ (branchesIso A La q Lr p Lc).hom) ≫ N := by
      simp only [Category.assoc]
      rfl
    _ = ψ ≫ A L ◁ (branchesIso A La q Lr p Lc).hom ≫
        (A L ◁ listObj A La ◁ (θ ▷ _ ≫ (α_ (A l) (A P) _).hom) ≫ B) := by
      rw [e1]
      simp only [Category.assoc] at key ⊢
      exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) key)
    _ = _ := by
      rw [← Category.assoc (A L ◁ (branchesIso A La q Lr p Lc).hom), ← e2]
      simp only [Category.assoc]
      rfl

end TreeShape

end ShortProofs.TuraevViroExtended
