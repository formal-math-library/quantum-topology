/-
Readings of threefold composites tensored with identities.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.Structure

/-!
# Threefold composites tensored with identities

In the opposite tensor product a cell between threefold composites tensored with an identity on
the right reads as the cell at the image of the object, and tensored on the left as its image.

* `FarTopology.Fusion.OppEnd.reads_tensorator_rightVia`,
  `FarTopology.Fusion.OppEnd.reads_tensorator_leftVia`: composites along trivialised factors.
* `FarTopology.Fusion.OppEnd.reads_tensorRightIso3`,
  `FarTopology.Fusion.OppEnd.reads_tensorLeftIso3`: threefold composites.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion.OppEnd

open ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b c : Q}

/-- The comparison of composites of `1 ⊗ g` and `k ⊗ g'` over a trivialised factor. -/
theorem core_readLeft_compVia {z : a ⟶ c} {y : a ⟶ b} {y' : b ⟶ c} {k : c ⟶ c} (ek : k ≅ 𝟙 c)
    (mc : z ≅ y ≫ y') :
    Reads (mc.hom ▷ (𝟙 c ≫ k) ≫ (α_ _ _ _).hom ≫
        y ◁ ((α_ _ _ _).inv ≫ ((ρ_ y').hom ≫ (λ_ y').inv) ▷ k ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv)
      ((whiskerLeftIso z (λ_ k ≪≫ ek) ≪≫ ρ_ z) ≪≫ mc)
      (readComp (ρ_ y) (whiskerLeftIso y' ek ≪≫ ρ_ y')) (𝟙 (y ≫ y')) := by
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ (mc.hom ▷ k ≫ (y ≫ y') ◁ ek.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A 2-morphism next to trivialised factors. -/
theorem core_readRight_map {f g : a ⟶ b} {x x' : a ⟶ a} (φ : x ⟶ x') (i : x ≅ 𝟙 a)
    (i' : x' ≅ 𝟙 a) (h : φ ≫ i'.hom = i.hom) (η : f ⟶ g) :
    Reads (φ ▷ f ≫ x' ◁ η) (whiskerRightIso i f ≪≫ λ_ f) (whiskerRightIso i' g ≪≫ λ_ g) η := by
  simp only [Reads, Iso.trans_hom, whiskerRightIso_hom, ← h]
  calc
    _ = 𝟙 _ ⊗≫ φ ▷ f ⊗≫ (x' ◁ η ≫ i'.hom ▷ g) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

variable {P : Type u₂} [Bicategory.{w₂, v₂} P]

/-- The naturality square at a trivialised 1-morphism. -/
theorem core_naturality_triv {F G : P ⥤ᵖ Q} (η : F ⟶ G) {p : P} {x : p ⟶ p} (e : x ≅ 𝟙 p) :
    (η.naturality x).hom ≫ η.app p ◁ (G.map₂ e.hom ≫ (G.mapId p).hom) =
      (F.map₂ e.hom ≫ (F.mapId p).hom) ▷ η.app p ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  rw [Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    ← η.naturality_naturality_assoc e.hom, η.naturality_id p]

/-- The image of a trivially read identity. -/
theorem core_via_refl (G : P ⥤ᵖ Q) {p : P} {c : Q} {f : G.obj p ⟶ c} :
    whiskerRightIso (G.map₂Iso (Iso.refl (𝟙 p)) ≪≫ G.mapId p) f ≪≫ λ_ f =
      whiskerRightIso (G.mapId p) f ≪≫ λ_ f :=
  congrArg (fun z => whiskerRightIso z f ≪≫ λ_ f)
    (Iso.ext ((congrArg (· ≫ (G.mapId p).hom) (G.map₂_id _)).trans (Category.id_comp _)))

/-- A trivially read identity on the left. -/
theorem core_via_refl_left {o o' : Q} (z : o ⟶ o') :
    whiskerLeftIso z (Iso.refl (𝟙 o')) ≪≫ ρ_ z = ρ_ z :=
  Iso.ext (by simp)

/-- The trivialisation of the image of a composite. -/
theorem core_map_trivComp (G : P ⥤ᵖ Q) {p : P} {x y : p ⟶ p} (e : x ≅ 𝟙 p) (e' : y ≅ 𝟙 p) :
    G.map₂ (e.hom ▷ y ≫ (λ_ y).hom ≫ e'.hom) ≫ (G.mapId p).hom =
      (G.mapComp x y).hom ≫ (G.map₂ e.hom ≫ (G.mapId p).hom) ▷ G.map y ≫ (λ_ _).hom ≫
        G.map₂ e'.hom ≫ (G.mapId p).hom := by
  simp [Pseudofunctor.map₂_whisker_right, Pseudofunctor.map₂_left_unitor]

/-- Identities around a 2-morphism. -/
theorem core_stripIds {o u u' u'' : Q} {p : o ⟶ u} {q : u ⟶ u''} {p' : o ⟶ u'} {q' : u' ⟶ u''}
    (z : p ≫ q ⟶ p' ≫ q') :
    p ◁ 𝟙 q ≫ 𝟙 (p ≫ q) ≫ z ≫ 𝟙 (p' ≫ q') ≫ p' ◁ 𝟙 q' = z := by
  simp

/-- The trivialisations of a threefold identity. -/
theorem core_triv_thrice (o : Q) :
    (λ_ (𝟙 o ≫ 𝟙 o) ≪≫ λ_ (𝟙 o)).hom =
      (Iso.refl (𝟙 o)).hom ▷ (𝟙 o ≫ 𝟙 o) ≫ (λ_ (𝟙 o ≫ 𝟙 o)).hom ≫ (λ_ (𝟙 o)).hom := by
  simp

/-- A reading with a comparison in front of its target. -/
theorem core_reads_trans {f g f' g' g'' : a ⟶ b} {η : f ⟶ g} {ef : f ≅ f'} {eg : g ≅ g'}
    {θ : g' ≅ g''} {η' : f' ⟶ g''} (h : Reads η ef (eg ≪≫ θ) η') :
    Reads η ef eg (η' ≫ θ.inv) := by
  unfold Reads at *
  rw [← Category.assoc, ← h]
  simp

/-- A 2-morphism next to a trivialised factor on the other side. -/
theorem core_readLeft_map₂ {z z' : a ⟶ c} (φ : z ⟶ z') {x x' : c ⟶ c} (ψ : x ⟶ x')
    (i : x ≅ 𝟙 c) (i' : x' ≅ 𝟙 c) (h : ψ ≫ i'.hom = i.hom) :
    Reads (φ ▷ x ≫ z' ◁ ψ) (whiskerLeftIso z i ≪≫ ρ_ z) (whiskerLeftIso z' i' ≪≫ ρ_ z') φ := by
  simp only [Reads, Iso.trans_hom, whiskerLeftIso_hom, ← h]
  calc
    _ = 𝟙 _ ⊗≫ (φ ▷ x ≫ z' ◁ (ψ ≫ i'.hom)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {X X' X'' X₃ Y Y' Y'' Y₃ : LinearModuleEnd k A}

/-- `f ⊗ g` at an object where `f` is an identity. -/
def readLeftVia {f : X ⟶ X} (g : Y ⟶ Y') (m : M)
    (e : f.hom.trans.app (Y'.1.obj m) ≅ 𝟙 (X.1.obj (Y'.1.obj m))) :
    ((tensorAssociator k A).tensorHom f g).hom.trans.app m ≅ X.1.map (g.hom.trans.app m) :=
  whiskerLeftIso (X.1.map (g.hom.trans.app m)) e ≪≫ ρ_ _

/-- Composites of `f ⊗ g` read as composites when `g` is read as an identity. -/
theorem reads_tensorator_rightVia (f : X ⟶ X') (f' : X' ⟶ X'') {g g' : Y ⟶ Y} (m : M)
    (e : g.hom.trans.app m ≅ 𝟙 (Y.1.obj m)) (e' : g'.hom.trans.app m ≅ 𝟙 (Y.1.obj m))
    (e₂ : (g ≫ g').hom.trans.app m ≅ 𝟙 (Y.1.obj m))
    (h : e₂.hom = e.hom ▷ g'.hom.trans.app m ≫ (λ_ _).hom ≫ e'.hom) :
    Reads (cellApp k A (tensorator (tensorAssociator k A).tensor f f' g g').hom m)
      (readComp (readRightVia k A f m e) (readRightVia k A f' m e'))
      (readRightVia k A (f ≫ f') m e₂) (𝟙 _) := by
  have h' : Reads (cellIso k A ((tensorAssociator k A).tensor.mapComp (f ×ₘ g) (f' ×ₘ g')) m).hom
      (readRightVia k A (f ≫ f') m e₂)
      (readComp (readRightVia k A f m e) (readRightVia k A f' m e'))
      (Iso.refl (f.hom.trans.app (Y.1.obj m) ≫ f'.hom.trans.app (Y.1.obj m))).hom := by
    rw [HigherFusion.LinearModuleEnd.cellIso_hom, cellApp_mapComp]
    refine core_readRight_comp (X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
      (X.1.map₂Iso e ≪≫ X.1.mapId _) (X.1.map₂Iso e' ≪≫ X.1.mapId _)
      (X'.1.map₂Iso e' ≪≫ X'.1.mapId _) (X.1.map₂Iso e₂ ≪≫ X.1.mapId _)
      (f.hom.trans.naturality (g'.hom.trans.app m)).hom ?_ ?_
    · exact core_naturality_triv f.hom.trans e'
    · exact (congrArg (fun z => X.1.map₂ z ≫ (X.1.mapId _).hom) h).trans
        (core_map_trivComp X.1.toPseudofunctor e e')
  rw [cellApp_tensorator_hom]
  exact (Reads.inv h')

/-- Composites of `1 ⊗ g` and `f ⊗ g'` read as composites when `f` is read as an identity. -/
theorem reads_tensorator_leftVia (X : LinearModuleEnd k A) {f' : X ⟶ X} (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') (m : M)
    (e : f'.hom.trans.app (Y''.1.obj m) ≅ 𝟙 (X.1.obj (Y''.1.obj m))) :
    Reads (cellApp k A (tensorator (tensorAssociator k A).tensor (𝟙 X) f' g g').hom m)
      (readComp (readLeft k A X g m) (readLeftVia k A g' m e))
      (readLeftVia k A (g ≫ g') m (λ_ _ ≪≫ e) ≪≫
        X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
      (𝟙 (X.1.map (g.hom.trans.app m) ≫ X.1.map (g'.hom.trans.app m))) := by
  have h : Reads (cellIso k A
      ((tensorAssociator k A).tensor.mapComp (𝟙 X ×ₘ g) (f' ×ₘ g')) m).hom
      ((whiskerLeftIso (X.1.map (g.hom.trans.app m ≫ g'.hom.trans.app m)) (λ_ _ ≪≫ e) ≪≫
        ρ_ _) ≪≫ X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
      (readComp (readLeft k A X g m) (readLeftVia k A g' m e))
      (Iso.refl (X.1.map (g.hom.trans.app m) ≫ X.1.map (g'.hom.trans.app m))).hom := by
    rw [HigherFusion.LinearModuleEnd.cellIso_hom, cellApp_mapComp]
    exact core_readLeft_compVia e (X.1.mapComp (g.hom.trans.app m) (g'.hom.trans.app m))
  rw [cellApp_tensorator_hom]
  exact Reads.inv h

variable {U U' Z₁ Z₂ Z₃ Z₄ : LinearModuleEnd k A}

/-- An identity read on the right is read as the identity. -/
theorem readRightVia_refl (f : X ⟶ X') (Y : LinearModuleEnd k A) (m : M) :
    readRightVia k A f m (g := 𝟙 Y) (Iso.refl _) = readRight k A f Y m :=
  core_via_refl X.1.toPseudofunctor

/-- An identity read on the left is read as the identity. -/
theorem readLeftVia_refl (X : LinearModuleEnd k A) (g : Y ⟶ Y') (m : M) :
    readLeftVia k A (f := 𝟙 X) g m (Iso.refl _) = readLeft k A X g m :=
  core_via_refl_left _

/-- **A cell between threefold composites tensored with an identity on the right reads as the
cell.** -/
theorem reads_tensorRightIso3 {x₁ : Z₁ ⟶ Z₂} {x₂ : Z₂ ⟶ Z₃} {x₃ : Z₃ ⟶ Z₄} {y₁ : Z₁ ⟶ U}
    {y₂ : U ⟶ U'} {y₃ : U' ⟶ Z₄} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (Y : LinearModuleEnd k A)
    (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).tensorRightIso3 e Y).hom m)
      (readComp (readRight k A x₁ Y m) (readComp (readRight k A x₂ Y m) (readRight k A x₃ Y m)))
      (readComp (readRight k A y₁ Y m) (readComp (readRight k A y₂ Y m) (readRight k A y₃ Y m)))
      (cellApp k A e.hom (Y.1.obj m)) := by
  let e₂ : ((𝟙 Y : Y ⟶ Y) ≫ 𝟙 Y ≫ 𝟙 Y).hom.trans.app m ≅ 𝟙 (Y.1.obj m) :=
    λ_ (𝟙 (Y.1.obj m) ≫ 𝟙 (Y.1.obj m)) ≪≫ λ_ _
  have ht : ∀ {P₁ P₂ P₃ : LinearModuleEnd k A} (u : P₁ ⟶ P₂) (v : P₂ ⟶ P₃),
      Reads (cellApp k A (tensorator (tensorAssociator k A).tensor u v (𝟙 Y) (𝟙 Y ≫ 𝟙 Y)).hom m)
        (readComp (readRight k A u Y m) (readRightTwice k A v Y m))
        (readRightVia k A (u ≫ v) m e₂) (𝟙 _) := by
    intro P₁ P₂ P₃ u v
    have h := reads_tensorator_rightVia k A u v (g := 𝟙 Y) (g' := 𝟙 Y ≫ 𝟙 Y) m (Iso.refl _)
      (λ_ (𝟙 (Y.1.obj m))) e₂ (core_triv_thrice _)
    rw [readRightVia_refl] at h
    exact h
  have hx : Reads (cellApp k A ((tensorAssociator k A).tensorHomIso e
      (Iso.refl (𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y))).hom m) (readRightVia k A (x₁ ≫ x₂ ≫ x₃) m e₂)
      (readRightVia k A (y₁ ≫ y₂ ≫ y₃) m e₂) (cellApp k A e.hom (Y.1.obj m)) := by
    rw [cellApp_tensorHomIso]
    exact core_readRight_map _ _ _ (by erw [Z₁.1.map₂_id, Category.id_comp]) _
  refine (((reads_tensorator_right k A x₂ x₃ Y m).whiskerLeft).comp ((ht x₁ (x₂ ≫ x₃)).comp
    (hx.comp ((Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor y₁ (y₂ ≫ y₃)
      (𝟙 Y) (𝟙 Y ≫ 𝟙 Y)) m) (η' := Iso.refl _) (ht y₁ (y₂ ≫ y₃))).comp
      (Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor y₂ y₃ (𝟙 Y) (𝟙 Y))
        m) (η' := Iso.refl _) (reads_tensorator_right k A y₂ y₃ Y m)).whiskerLeft)))).of_eq rfl ?_
  exact core_stripIds _

/-- **A cell between threefold composites tensored with an identity on the left reads as its
image.** -/
theorem reads_tensorLeftIso3 (X : LinearModuleEnd k A) {x₁ : Z₁ ⟶ Z₂} {x₂ : Z₂ ⟶ Z₃}
    {x₃ : Z₃ ⟶ Z₄} {y₁ : Z₁ ⟶ U}
    {y₂ : U ⟶ U'} {y₃ : U' ⟶ Z₄} (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) (m : M) :
    Reads (cellApp k A ((tensorAssociator k A).tensorLeftIso3 X e).hom m)
      (readComp (readLeft k A X x₁ m) (readComp (readLeft k A X x₂ m) (readLeft k A X x₃ m)))
      (readComp (readLeft k A X y₁ m) (readComp (readLeft k A X y₂ m) (readLeft k A X y₃ m)))
      (X.1.map (x₁.hom.trans.app m) ◁ (X.1.mapComp (x₂.hom.trans.app m) (x₃.hom.trans.app m)).inv ≫
        (X.1.mapComp (x₁.hom.trans.app m) (x₂.hom.trans.app m ≫ x₃.hom.trans.app m)).inv ≫
        X.1.map₂ (cellApp k A e.hom m) ≫
        (X.1.mapComp (y₁.hom.trans.app m) (y₂.hom.trans.app m ≫ y₃.hom.trans.app m)).hom ≫
        X.1.map (y₁.hom.trans.app m) ◁
          (X.1.mapComp (y₂.hom.trans.app m) (y₃.hom.trans.app m)).hom) := by
  have h₁ : ∀ {P₁ P₂ P₃ : LinearModuleEnd k A} (u : P₁ ⟶ P₂) (v : P₂ ⟶ P₃),
      Reads (cellApp k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X) u v).hom m)
        (readComp (readLeft k A X u m) (readLeft k A X v m))
        (readLeftVia k A (f := 𝟙 X ≫ 𝟙 X) (u ≫ v) m (λ_ (𝟙 (X.1.obj (P₃.1.obj m)))))
        ((X.1.mapComp (u.hom.trans.app m) (v.hom.trans.app m)).inv) := by
    intro P₁ P₂ P₃ u v
    have h := core_reads_trans (reads_tensorator_leftVia k A X (f' := 𝟙 X) u v m (Iso.refl _))
    rw [readLeftVia_refl] at h
    erw [Iso.trans_refl] at h
    exact h.of_eq rfl (Category.id_comp _)
  have h₂ : ∀ {P₁ P₂ P₃ : LinearModuleEnd k A} (u : P₁ ⟶ P₂) (v : P₂ ⟶ P₃),
      Reads (cellApp k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X ≫ 𝟙 X) u v).hom m)
        (readComp (readLeft k A X u m)
          (readLeftVia k A (f := 𝟙 X ≫ 𝟙 X) v m (λ_ (𝟙 (X.1.obj (P₃.1.obj m))))))
        (readLeftVia k A (f := 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (u ≫ v) m
          (λ_ (𝟙 (X.1.obj (P₃.1.obj m)) ≫ 𝟙 _) ≪≫ λ_ _))
        ((X.1.mapComp (u.hom.trans.app m) (v.hom.trans.app m)).inv) := fun u v =>
    (core_reads_trans (reads_tensorator_leftVia k A X (f' := 𝟙 X ≫ 𝟙 X) u v m
      (λ_ (𝟙 _)))).of_eq rfl
      (Category.id_comp _)
  have he : Reads (cellApp k A ((tensorAssociator k A).tensorHomIso
      (Iso.refl (𝟙 X ≫ 𝟙 X ≫ 𝟙 X)) e).hom m)
      (readLeftVia k A (f := 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (x₁ ≫ x₂ ≫ x₃) m
        (λ_ (𝟙 (X.1.obj (Z₄.1.obj m)) ≫ 𝟙 _) ≪≫ λ_ _))
      (readLeftVia k A (f := 𝟙 X ≫ 𝟙 X ≫ 𝟙 X) (y₁ ≫ y₂ ≫ y₃) m
        (λ_ (𝟙 (X.1.obj (Z₄.1.obj m)) ≫ 𝟙 _) ≪≫ λ_ _))
      (X.1.map₂ (cellApp k A e.hom m)) := by
    rw [cellApp_tensorHomIso]
    exact core_readLeft_map₂ _ _ _ _ (Category.id_comp _)
  exact ((h₁ x₂ x₃).whiskerLeft).comp ((h₂ x₁ (x₂ ≫ x₃)).comp (he.comp
    ((Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X ≫ 𝟙 X) y₁
      (y₂ ≫ y₃)) m) (η' := (X.1.mapComp _ _).symm) (h₂ y₁ (y₂ ≫ y₃))).comp
      (Reads.inv (η := cellIso k A (tensorator (tensorAssociator k A).tensor (𝟙 X) (𝟙 X) y₂ y₃) m)
        (η' := (X.1.mapComp _ _).symm) (h₁ y₂ y₃)).whiskerLeft)))

end FarTopology.Fusion.OppEnd

end
