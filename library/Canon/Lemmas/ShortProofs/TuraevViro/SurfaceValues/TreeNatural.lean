/-
Naturality of the values of tree spheres in the colours of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso
import Canon.Lemmas.DrinfeldCenter.Pivotal

/-!
# Naturality in the colours of the discs

A morphism of the centre in front of the vertex of a disc acts on the value of a tree sphere by
its dual on the factor of this disc.

## Main definitions

* `TreeShape.blockMap`: a family of morphisms on the products of the colours of the leaves.
* `treeColourMap`, `treeObjectMap`: the duals of morphisms of boundary values.

## Main results

* `evalTree_extendedPrecomp`: the evaluation is natural.
* `treeNetEquiv_comp_treeObjectMap`: so is the space of a sphere with discs.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace TreeShape

variable {ι : Type t} (s : ι → ι) {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {z z' : ι → Center C}

/-- A family of morphisms of the centre between the colours, on the products of the colours of
the leaves. -/
def blockMap (η : ∀ i, z i ⟶ z' i) : ∀ (T : TreeShape) (i : ι),
    T.block s z i ⟶ T.block s z' i
  | nil, _ => 𝟙 _
  | leaf r, i => η i ⊗ₘ r.blockMap η (s i)
  | spike a r, i => a.blockMap η (s i) ⊗ₘ r.blockMap η (s (a.last s (s i)))

/-- A morphism of the centre passes a crossing with a pair. -/
theorem whiskerLeft_hom_crossPair {b b' : Center C} (f : b ⟶ b') {A A' W : C}
    (e : A ⊗ A' ⟶ 𝟙_ C) :
    A ◁ f.f ▷ (A' ⊗ W) ≫ crossPair b' e W = crossPair b e W ≫ f.f ▷ W := by
  have h : A ◁ f.f ≫ (b'.2.β A).inv = (b.2.β A).inv ≫ f.f ▷ A := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, f.comm]
  dsimp only [crossPair]
  calc _ = 𝟙 _ ⊗≫ (A ◁ f.f ≫ (b'.2.β A).inv) ▷ (A' ⊗ W) ⊗≫ b'.1 ◁ e ▷ W ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (b.2.β A).inv ▷ (A' ⊗ W) ⊗≫ (f.f ▷ ((A ⊗ A') ⊗ W) ≫ b'.1 ◁ e ▷ W) ⊗≫ 𝟙 _ := by
      rw [h]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- The value is natural in the colours of the leaves. -/
theorem value_blockMap {B : ι → C} (v : ∀ i, B i ⟶ (z i).1) (e : ∀ i j, B i ⊗ B j ⟶ 𝟙_ C)
    (η : ∀ i, z i ⟶ z' i) : ∀ (T : TreeShape) (n : ℕ) (i : ι) {G : C}
    (g : listObj B (List.iterate s (T.last s i) n) ⟶ G),
    T.value s z v e n i g ≫ (T.blockMap s η i).f ▷ G =
      T.value s z' (fun j => v j ≫ (η j).f) e n i g
  | nil, n, i, G, g => by
    show (g ≫ (λ_ G).inv) ≫ 𝟙 (𝟙_ C) ▷ G = g ≫ (λ_ G).inv
    rw [id_whiskerRight, Category.comp_id]
  | leaf r, n, i, G, g => by
    change listObj B (List.iterate s (r.last s (s i)) n) ⟶ G at g
    show ((v i ⊗ₘ r.value s z v e n (s i) g) ≫ (α_ (z i).1 (r.block s z (s i)).1 G).inv) ≫
        ((η i).f ⊗ₘ (r.blockMap s η (s i)).f) ▷ G =
      ((v i ≫ (η i).f) ⊗ₘ r.value s z' (fun j => v j ≫ (η j).f) e n (s i) g) ≫
        (α_ (z' i).1 (r.block s z' (s i)).1 G).inv
    rw [← value_blockMap v e η r n (s i) g, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) (by monoidal)
  | spike a r, n, i, G, g => by
    change listObj B (List.iterate s (r.last s (s (a.last s (s i)))) n) ⟶ G at g
    show (B i ◁ a.value s z v e (r.len n + 1) (s i)
          (B (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g) ≫
        crossPair (a.block s z (s i)) (e i (a.last s (s i))) _ ≫ (α_ _ _ G).inv) ≫
        ((a.blockMap s η (s i)).f ⊗ₘ (r.blockMap s η (s (a.last s (s i)))).f) ▷ G =
      B i ◁ a.value s z' _ e (r.len n + 1) (s i)
          (B (a.last s (s i)) ◁ r.value s z' _ e n (s (a.last s (s i))) g) ≫
        crossPair (a.block s z' (s i)) (e i (a.last s (s i))) _ ≫ (α_ _ _ G).inv
    have h1 := value_comp_rest s z' (v := fun j => v j ≫ (η j).f) (e := e) a (r.len n + 1) (s i)
      (B (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g)
      (B (a.last s (s i)) ◁ (r.blockMap s η (s (a.last s (s i)))).f ▷ G)
    rw [← value_blockMap v e η r n _ g, MonoidalCategory.whiskerLeft_comp]
    refine Eq.trans ?_ (congrArg (fun m => B i ◁ m ≫ _) h1).symm
    refine Eq.trans ?_ (congrArg (fun m => B i ◁ (m ≫ _) ≫ _) (value_blockMap v e η a
      (r.len n + 1) (s i) (B (a.last s (s i)) ◁ r.value s z v e n (s (a.last s (s i))) g)))
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    have hx := whiskerLeft_hom_crossPair (W := (r.block s z (s (a.last s (s i)))).1 ⊗ G)
      (a.blockMap s η (s i)) (e i (a.last s (s i)))
    have hy : ∀ {W W' : C} (m : W ⟶ W'),
        B i ◁ (a.block s z' (s i)).1 ◁ B (a.last s (s i)) ◁ m ≫
          crossPair (a.block s z' (s i)) (e i (a.last s (s i))) W' =
        crossPair (a.block s z' (s i)) (e i (a.last s (s i))) W ≫
          (a.block s z' (s i)).1 ◁ m := fun {W W'} m => by
      dsimp only [crossPair]
      calc _ = 𝟙 _ ⊗≫ ((B i ⊗ (a.block s z' (s i)).1) ◁ (B (a.last s (s i)) ◁ m) ≫
            ((a.block s z' (s i)).2.β (B i)).inv ▷ (B (a.last s (s i)) ⊗ W')) ⊗≫
            (a.block s z' (s i)).1 ◁ e i (a.last s (s i)) ▷ W' ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ ((a.block s z' (s i)).2.β (B i)).inv ▷ (B (a.last s (s i)) ⊗ W) ⊗≫
            (a.block s z' (s i)).1 ◁ ((B i ⊗ B (a.last s (s i))) ◁ m ≫
              e i (a.last s (s i)) ▷ W') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal
    rw [reassoc_of% (hy ((r.blockMap s η (s (a.last s (s i)))).f ▷ G)), reassoc_of% hx]
    exact congrArg (_ ≫ ·) (by rw [tensorHom_def]; monoidal)

end TreeShape

section Colours

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The dual of a morphism of boundary values, on the colours of the leaves. -/
def treeColourMap {y' y : Option (Center C)} (g : discSource y' ⟶ discSource y)
    (hg : IsDiscHom y' y g) : treeColour y ⟶ treeColour y' :=
  rightAdjointMate (C := DrinfeldCenter C)
    (X := DrinfeldCenter.mk (discSource y') (sourceBraiding y'))
    (Y := DrinfeldCenter.mk (discSource y) (sourceBraiding y))
    (DrinfeldCenter.homMk g fun P => by
      have := hg P
      rw [discCross_eq_sourceBraiding, discCross_eq_sourceBraiding] at this
      exact this)

/-- Its underlying morphism is the dual. -/
theorem treeColourMap_f {y' y : Option (Center C)} (g : discSource y' ⟶ discSource y)
    (hg : IsDiscHom y' y g) : (treeColourMap g hg).f = gᘁ :=
  DrinfeldCenter.forget_map_rightAdjointMate _

/-- A morphism in front of the bent vertex is its dual behind it. -/
theorem mateThrough_comp_rightAdjointMate {A A' y y' : C} (e : A ⊗ A' ⟶ 𝟙_ C) (g : y' ⟶ y)
    (ψ : y ⟶ A') :
    mateThrough (yd := (yᘁ : C)) e ψ ≫ gᘁ = mateThrough (yd := (y'ᘁ : C)) e (g ≫ ψ) := by
  dsimp only [mateThrough]
  calc _ = 𝟙 _ ⊗≫ A ◁ (η_ y (yᘁ : C) ≫ y ◁ gᘁ) ⊗≫ (A ◁ ψ ≫ e) ▷ (y'ᘁ : C) ⊗≫ 𝟙 _ := by
        have hx : (A ◁ ψ ≫ e) ▷ (yᘁ : C) ≫ (λ_ _).hom ≫ gᘁ =
            (A ⊗ y) ◁ gᘁ ≫ (A ◁ ψ ≫ e) ▷ (y'ᘁ : C) ≫ (λ_ _).hom := by
          rw [whisker_exchange_assoc]
          monoidal
        simp only [Category.assoc]
        rw [hx]
        monoidal
    _ = _ := by
      rw [coevaluation_comp_rightAdjointMate]
      monoidal

end Colours

section Natural

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : F → D} {Y Y' : F → Option (Center C)} {f₀ : F} {T : TreeShape}

/-- Other colours of the discs do not matter for a tree sphere. -/
theorem IsTreeSphere.of_ordinary (h : IsTreeSphere M base Y f₀ T) (hY : Y' f₀ = none) :
    IsTreeSphere M base Y' f₀ T :=
  { h with ordinary := hY }

variable [RigidCategory C]

variable (M base f₀ T) in
/-- The duals of morphisms of boundary values, on the products of the colours of the discs. -/
def treeObjectMap (g : ∀ f, discSource (Y' f) ⟶ discSource (Y f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f)) :
    treeObject M base Y f₀ T ⟶ treeObject M base Y' f₀ T :=
  T.blockMap (⇑(M.rot⁻¹ * M.flip))
    (fun i => treeColourMap (g (M.face (M.flip i))) (hg _)) (base f₀)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [PivotalCategoryB C] {o : Orientation M}
  (h : IsTreeSphere M base Y f₀ T) (h' : IsTreeSphere M base Y' f₀ T)

include h h' in
/-- **The evaluation is natural in the colours of the discs.** -/
theorem evalTree_extendedPrecomp (g : ∀ f, discSource (Y' f) ⟶ discSource (Y f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f))
    (hg₀ : g f₀ = eqToHom (congrArg discSource (h'.ordinary.trans h.ordinary.symm)))
    (x : extendedSpace k C M o base Y) :
    evalTree k o h' (extendedPrecomp g x) =
      evalTree k o h x ≫ (DrinfeldCenter.forget C).map (treeObjectMap M base f₀ T g hg) := by
  suffices H : (evalTree k o h').comp (extendedPrecomp g) = (Linear.rightComp k (𝟙_ C)
      ((DrinfeldCenter.forget C).map (treeObjectMap M base f₀ T g hg))).comp (evalTree k o h) from
    LinearMap.congr_fun H x
  refine extendedHom_ext fun X ψ => ?_
  show evalTree k o h' (extendedPrecomp g (extendedMk k M o base Y X ψ)) =
    evalTree k o h (extendedMk k M o base Y X ψ) ≫ _
  rw [extendedPrecomp_mk, evalTree_mk, evalTree_mk]
  unfold evalGraph
  beta_reduce
  rw [hg₀]
  simp only [Category.assoc]
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))).trans ?_
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)).trans
    (((congrArg (_ ≫ ·) (Category.assoc _ _ _)).symm.trans (Category.assoc _ _ _).symm))
  have hl : ∀ i, leafMate M o base Y' X (fun f => g f ≫ ψ f) i =
      leafMate M o base Y X ψ i ≫ (treeColourMap (g (M.face (M.flip i))) (hg _)).f := fun i => by
    rw [treeColourMap_f]
    refine Eq.trans ?_ (mateThrough_comp_rightAdjointMate (pairTo o X i (M.flip i))
      (g (M.face (M.flip i))) _).symm
    exact congrArg (mateThrough _) (Category.assoc _ _ _)
  show wordValue h' _ _ = wordValue h _ _ ≫ (T.blockMap _ _ (base f₀)).f
  rw [show leafMate M o base Y' X (fun f => g f ≫ ψ f) = _ from funext hl]
  unfold wordValue
  simp only [Category.assoc, ← rightUnitor_naturality]
  refine congrArg (_ ≫ ·) ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ _) (T.value_blockMap (⇑(M.rot⁻¹ * M.flip)) _ _ _ 0 (base f₀)
    (G := 𝟙_ C) (𝟙 _)).symm

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]

include h h' in
/-- **The space of a sphere with discs is natural in the colours of the discs.** -/
theorem treeNetEquiv_comp_treeObjectMap
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (g : ∀ f, discSource (Y' f) ⟶ discSource (Y f))
    (hg : ∀ f, IsDiscHom (Y' f) (Y f) (g f))
    (hg₀ : g f₀ = eqToHom (congrArg discSource (h'.ordinary.trans h.ordinary.symm)))
    (x : fixedNets k M o base Y) (y : fixedNets k M o base Y')
    (hy : y.1 = extendedPrecomp g x.1) :
    treeNetEquiv k o h' hdim y = treeNetEquiv k o h hdim x ≫ treeObjectMap M base f₀ T g hg := by
  refine DrinfeldCenter.hom_ext ?_
  rw [Functor.map_comp, ← evalTree_eq_forget_map_treeNetEquiv,
    ← evalTree_eq_forget_map_treeNetEquiv, hy]
  exact evalTree_extendedPrecomp h h' g hg hg₀ x.1

end Natural

end ShortProofs.TuraevViroExtended
