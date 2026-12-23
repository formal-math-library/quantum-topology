/-
Multilinear functors on products of shapes.
-/
import Canon.Lemmas.TensorCat.Suspension.Multi
import Mathlib.CategoryTheory.Products.Basic

/-!
# Two blocks of variables

A multilinear functor on the product of two shapes is crossed when the two orders of extracting
actions in the two blocks differ by the exchange of the target. Slices of a crossed functor
commute with the actions of the other block.

## Main definitions

* `TensorCat.Suspension.ActionShape.prod`: the product of two shapes.
* `TensorCat.Suspension.Multi.left`, `TensorCat.Suspension.Multi.right`: the slices.
* `TensorCat.Suspension.Multi.Crossed`: crossed functors, with
  `TensorCat.Suspension.Multi.leftSlot`, the action of a variable of the second block.
* `TensorCat.Suspension.Multi.comapFst`: substitution in a first block of one variable.
* `TensorCat.Suspension.Multi.flip`: exchange of the blocks.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalRightAction Functor.OplaxRightLinear

open scoped MonoidalRightAction

namespace TensorCat.Suspension

open SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- An action on the first factor of a product. -/
@[reducible]
def fstAction {I : Type u} [Category.{v} I] (J : Type u) [Category.{v} J]
    (a : MonoidalRightAction A I) : MonoidalRightAction A (I × J) where
  actionObj i c := (a.actionObj i.1 c, i.2)
  actionHomLeft f c := (a.actionHomLeft f.1 c, f.2)
  actionHomRight i _ _ g := (a.actionHomRight i.1 g, 𝟙 i.2)
  actionHom f g := (a.actionHom f.1 g, f.2)
  actionAssocIso i c c' := Iso.prod (a.actionAssocIso i.1 c c') (Iso.refl i.2)
  actionUnitIso i := Iso.prod (a.actionUnitIso i.1) (Iso.refl i.2)
  actionHom_def f g := Prod.ext (a.actionHom_def f.1 g) (Category.comp_id _).symm
  actionAssocIso_hom_naturality f g h := Prod.ext (a.actionAssocIso_hom_naturality f.1 g h)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- An action on the second factor of a product. -/
@[reducible]
def sndAction (I : Type u) [Category.{v} I] {J : Type u} [Category.{v} J]
    (a : MonoidalRightAction A J) : MonoidalRightAction A (I × J) where
  actionObj i c := (i.1, a.actionObj i.2 c)
  actionHomLeft f c := (f.1, a.actionHomLeft f.2 c)
  actionHomRight i _ _ g := (𝟙 i.1, a.actionHomRight i.2 g)
  actionHom f g := (f.1, a.actionHom f.2 g)
  actionAssocIso i c c' := Iso.prod (Iso.refl i.1) (a.actionAssocIso i.2 c c')
  actionUnitIso i := Iso.prod (Iso.refl i.1) (a.actionUnitIso i.2)
  actionHom_def f g := Prod.ext (Category.comp_id _).symm (a.actionHom_def f.2 g)
  actionAssocIso_hom_naturality f g h := Prod.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (a.actionAssocIso_hom_naturality f.2 g h)

/-- The product of two shapes. -/
@[reducible]
def ActionShape.prod (Sh₁ Sh₂ : ActionShape.{w, v, u} k A) : ActionShape.{w, v, u} k A where
  I := Sh₁.I × Sh₂.I
  S := Sh₁.S ⊕ Sh₂.S
  act s := match s with
    | .inl s => fstAction Sh₂.I (Sh₁.act s)
    | .inr t => sndAction Sh₁.I (Sh₂.act t)
  rel f g r h :=
    (Sh₁.rel f.1 g.1 r h.1 ∧ f.2 = g.2 ∧ f.2 = h.2) ∨
      (Sh₂.rel f.2 g.2 r h.2 ∧ f.1 = g.1 ∧ f.1 = h.1)

namespace Multi

variable {Sh₁ Sh₂ : ActionShape.{w, v, u} k A}
  {P T T' : SemisimpleModuleCat.{v, u} k A}

/-- The slice of a multilinear functor in the first block. -/
@[simps]
def left (Θ : Multi (Sh₁.prod Sh₂) T) (j : Sh₂.I) : Multi Sh₁ T where
  functor := CategoryTheory.Prod.sectL Sh₁.I j ⋙ Θ.functor
  lin s i c := Θ.lin (.inl s) (i, j) c
  lin_natural s {i i'} f c := Θ.lin_natural (.inl s) (i := (i, j)) (i' := (i', j)) (f, 𝟙 j) c
  lin_naturalA s i _ _ g := Θ.lin_naturalA (.inl s) (i, j) g
  lin_assoc s i c c' := Θ.lin_assoc (.inl s) (i, j) c c'
  lin_unit s i := Θ.lin_unit (.inl s) (i, j)
  map_rel hr := Θ.map_rel (Or.inl ⟨hr, rfl, rfl⟩)

/-- A morphism of the second block gives one of the slices in the first. -/
@[simps]
def leftMap (Θ : Multi (Sh₁.prod Sh₂) T) {j j' : Sh₂.I} (g : j ⟶ j') : Θ.left j ⟶ Θ.left j' where
  nat :=
    { app := fun i => Θ.functor.map (X := (i, j)) (Y := (i, j')) (𝟙 i, g)
      naturality := fun i i' f => by
        change Θ.functor.map (X := (i, j)) (Y := (i', j)) (f, 𝟙 j) ≫ Θ.functor.map _ =
          Θ.functor.map _ ≫ Θ.functor.map (X := (i, j')) (Y := (i', j')) (f, 𝟙 j')
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ (Prod.ext (by simp) (by simp)) }
  comm s i c := by
    have h := Θ.lin_natural (.inl s) (i := (i, j)) (i' := (i, j')) (𝟙 i, g) c
    have h₁ : (Sh₁.act s).actionHomLeft (𝟙 i) c = 𝟙 (Sh₁.obj s i c) :=
      (Sh₁.act s).id_actionHomLeft c i
    exact (congrArg (fun f => Θ.functor.map (X := ((Sh₁.act s).actionObj i c, j))
      (Y := ((Sh₁.act s).actionObj i c, j')) (f, g) ≫ _) h₁.symm).trans h

/-- The slice of a multilinear functor in the second block. -/
@[simps]
def right (Θ : Multi (Sh₁.prod Sh₂) T) (i : Sh₁.I) : Multi Sh₂ T where
  functor := CategoryTheory.Prod.sectR i Sh₂.I ⋙ Θ.functor
  lin t j c := Θ.lin (.inr t) (i, j) c
  lin_natural t {j j'} g c := Θ.lin_natural (.inr t) (i := (i, j)) (i' := (i, j')) (𝟙 i, g) c
  lin_naturalA t j _ _ g := Θ.lin_naturalA (.inr t) (i, j) g
  lin_assoc t j c c' := Θ.lin_assoc (.inr t) (i, j) c c'
  lin_unit t j := Θ.lin_unit (.inr t) (i, j)
  map_rel hr := Θ.map_rel (Or.inr ⟨hr, rfl, rfl⟩)

/-- The slices of a transformation. -/
@[simps]
def leftHom {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (η : Θ ⟶ Θ') (j : Sh₂.I) : Θ.left j ⟶ Θ'.left j where
  nat := Functor.whiskerLeft (CategoryTheory.Prod.sectL Sh₁.I j) η.nat
  comm s i c := η.comm (.inl s) (i, j) c

/-- Exchange of the two blocks. -/
@[simps]
def flip (Θ : Multi (Sh₁.prod Sh₂) T) : Multi (Sh₂.prod Sh₁) T where
  functor := CategoryTheory.Prod.swap Sh₂.I Sh₁.I ⋙ Θ.functor
  lin s i c := match s with
    | .inl t => Θ.lin (.inr t) (i.2, i.1) c
    | .inr s => Θ.lin (.inl s) (i.2, i.1) c
  lin_natural s {i i'} f c := by
    rcases s with t | s
    · exact Θ.lin_natural (.inr t) (i := (i.2, i.1)) (i' := (i'.2, i'.1)) (f.2, f.1) c
    · exact Θ.lin_natural (.inl s) (i := (i.2, i.1)) (i' := (i'.2, i'.1)) (f.2, f.1) c
  lin_naturalA s i _ _ g := by
    rcases s with t | s
    · exact Θ.lin_naturalA (.inr t) (i.2, i.1) g
    · exact Θ.lin_naturalA (.inl s) (i.2, i.1) g
  lin_assoc s i c c' := by
    rcases s with t | s
    · exact Θ.lin_assoc (.inr t) (i.2, i.1) c c'
    · exact Θ.lin_assoc (.inl s) (i.2, i.1) c c'
  lin_unit s i := by
    rcases s with t | s
    · exact Θ.lin_unit (.inr t) (i.2, i.1)
    · exact Θ.lin_unit (.inl s) (i.2, i.1)
  map_rel hr := Θ.map_rel (hr.symm.imp (fun h => h) (fun h => h))

/-- Exchange of the two blocks in a transformation. -/
@[simps]
def flipHom {Θ Θ' : Multi (Sh₁.prod Sh₂) T} (η : Θ ⟶ Θ') : Θ.flip ⟶ Θ'.flip where
  nat := Functor.whiskerLeft (CategoryTheory.Prod.swap Sh₂.I Sh₁.I) η.nat
  comm s i c := by
    rcases s with t | s
    · exact η.comm (.inr t) (i.2, i.1) c
    · exact η.comm (.inl s) (i.2, i.1) c

/-- Exchanging the blocks twice does nothing. -/
def flipFlip (Θ : Multi (Sh₁.prod Sh₂) T) : Θ.flip.flip ≅ Θ :=
  isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Category.comp_id _).trans (by
      exact (Category.id_comp _).symm)) fun s i c => by
    rcases s with s | t
    · change 𝟙 _ ≫ (Θ.lin (.inl s) i c).hom = (Θ.lin (.inl s) i c).hom ≫ 𝟙 _ ⊵ᵣ c
      simp
    · change 𝟙 _ ≫ (Θ.lin (.inr t) i c).hom = (Θ.lin (.inr t) i c).hom ≫ 𝟙 _ ⊵ᵣ c
      simp

section Comap

variable (Ω : Multi ((ActionShape.leaf P).prod Sh₂) T) (Φ : Multi Sh₁ P)

/-- Substitution of a multilinear functor in a first block of one variable. -/
@[simps]
def comapFst : Multi (Sh₁.prod Sh₂) T where
  functor := (Φ.functor.prod (𝟭 Sh₂.I)) ⋙ Ω.functor
  lin s i c := match s with
    | .inl s => (Ω.left i.2).functor.mapIso (Φ.lin s i.1 c) ≪≫
        Ω.lin (.inl ()) (Φ.functor.obj i.1, i.2) c
    | .inr t => Ω.lin (.inr t) (Φ.functor.obj i.1, i.2) c
  lin_natural s {i i'} f c := by
    rcases s with s | t
    · change Ω.functor.map (X := (_, i.2)) (Y := (_, i'.2)) (Φ.functor.map (Sh₁.map s f.1 c), f.2) ≫
          Ω.functor.map (X := (_, i'.2)) (Y := (_, i'.2)) ((Φ.lin s i'.1 c).hom, 𝟙 i'.2) ≫ _ =
        (Ω.functor.map (X := (_, i.2)) (Y := (_, i.2)) ((Φ.lin s i.1 c).hom, 𝟙 i.2) ≫
          (Ω.lin (.inl ()) (Φ.functor.obj i.1, i.2) c).hom) ≫
        Ω.functor.map (X := (_, i.2)) (Y := (_, i'.2)) (Φ.functor.map f.1, f.2) ⊵ᵣ c
      rw [← Functor.map_comp_assoc, Category.assoc, ← Ω.lin_natural, ← Functor.map_comp_assoc]
      exact congrArg (Ω.functor.map · ≫ _)
        (Prod.ext (Φ.lin_natural s f.1 c) ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact Ω.lin_natural (.inr t) (i := (Φ.functor.obj i.1, i.2))
        (i' := (Φ.functor.obj i'.1, i'.2)) (Φ.functor.map f.1, f.2) c
  lin_naturalA s i {c c'} g := by
    rcases s with s | t
    · exact (pushObj (toHom (Ω.left i.2)) Φ).lin_naturalA s i.1 g
    · change Ω.functor.map (X := (_, _)) (Y := (_, _)) (Φ.functor.map (𝟙 i.1), Sh₂.mapA t i.2 g) ≫
          _ = _
      rw [Φ.functor.map_id]
      exact Ω.lin_naturalA (.inr t) (Φ.functor.obj i.1, i.2) g
  lin_assoc s i c c' := by
    rcases s with s | t
    · exact (pushObj (toHom (Ω.left i.2)) Φ).lin_assoc s i.1 c c'
    · change _ = Ω.functor.map (X := (_, _)) (Y := (_, _))
        (Φ.functor.map (𝟙 i.1), (Sh₂.assoc t i.2 c c').hom) ≫ _
      rw [Φ.functor.map_id]
      exact Ω.lin_assoc (.inr t) (Φ.functor.obj i.1, i.2) c c'
  lin_unit s i := by
    rcases s with s | t
    · exact (pushObj (toHom (Ω.left i.2)) Φ).lin_unit s i.1
    · change _ = Ω.functor.map (X := (_, _)) (Y := (_, _))
        (Φ.functor.map (𝟙 i.1), (Sh₂.unit t i.2).hom)
      rw [Φ.functor.map_id]
      exact Ω.lin_unit (.inr t) (Φ.functor.obj i.1, i.2)
  map_rel hr := by
    rcases hr with ⟨h, h₁, h₂⟩ | ⟨h, h₁, h₂⟩
    · exact Ω.map_rel (Or.inl ⟨Φ.map_rel h, h₁, h₂⟩)
    · exact Ω.map_rel (Or.inr ⟨h, congrArg Φ.functor.map h₁, congrArg Φ.functor.map h₂⟩)

end Comap

section Crossed

variable [BraidedCategory A]

/-- The two orders of extracting actions in the two blocks differ by the exchange. -/
def Crossed (Θ : Multi (Sh₁.prod Sh₂) T) : Prop :=
  ∀ (s : Sh₁.S) (t : Sh₂.S) (i : Sh₁.I) (j : Sh₂.I) (c d : A),
    (Θ.lin (.inr t) (Sh₁.obj s i c, j) d).hom ≫ (Θ.lin (.inl s) (i, j) c).hom ⊵ᵣ d ≫
        (swap (Θ.functor.obj (i, j)) c d).hom =
      (Θ.lin (.inl s) (i, Sh₂.obj t j d) c).hom ≫ (Θ.lin (.inr t) (i, j) d).hom ⊵ᵣ c

/-- An action in a variable of the second block is the action of the target on the slices. -/
def leftSlot {Θ : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed) (t : Sh₂.S) (j : Sh₂.I) (d : A) :
    Θ.left (Sh₂.obj t j d) ≅ pushObj (actHom T d) (Θ.left j) :=
  isoMk (NatIso.ofComponents (fun i => Θ.lin (.inr t) (i, j) d) fun {i i'} f => by
      have hn := Θ.lin_natural (.inr t) (i := (i, j)) (i' := (i', j)) (f, 𝟙 j) d
      have h₁ : (Sh₂.act t).actionHomLeft (𝟙 j) d = 𝟙 (Sh₂.obj t j d) :=
        (Sh₂.act t).id_actionHomLeft d j
      exact (congrArg (fun g => Θ.functor.map (X := (i, (Sh₂.act t).actionObj j d))
        (Y := (i', (Sh₂.act t).actionObj j d)) (f, g) ≫ _) h₁.symm).trans hn)
    fun s i c => h s t i j c d

/-- Exchanging the blocks turns the braiding over. -/
theorem Crossed.flip {Θ : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed) :
    letI := reverseBraiding A
    Θ.flip.Crossed := fun t s j i d c => by
  change (Θ.lin (.inl s) (i, Sh₂.obj t j d) c).hom ≫ (Θ.lin (.inr t) (i, j) d).hom ⊵ᵣ c ≫
      (@swap _ _ _ (reverseBraiding A) T.carrier _ _ (Θ.functor.obj (i, j)) d c).hom =
    (Θ.lin (.inr t) (Sh₁.obj s i c, j) d).hom ≫ (Θ.lin (.inl s) (i, j) c).hom ⊵ᵣ d
  rw [swap_reverseBraiding, Iso.symm_hom, ← Category.assoc, ← h s t i j c d]
  simp

/-- A module functor preserves crossed multilinear functors. -/
theorem Crossed.pushObj {Θ : Multi (Sh₁.prod Sh₂) T} (h : Θ.Crossed) (F : T ⟶ T') :
    (Multi.pushObj F Θ).Crossed := fun s t i j c d => by
  change (F.functor.map (Θ.lin (.inr t) (Sh₁.obj s i c, j) d).hom ≫ δᵣ F.functor _ d) ≫
      (F.functor.map (Θ.lin (.inl s) (i, j) c).hom ≫ δᵣ F.functor _ c) ⊵ᵣ d ≫
        (swap (F.functor.obj (Θ.functor.obj (i, j))) c d).hom =
    (F.functor.map (Θ.lin (.inl s) (i, Sh₂.obj t j d) c).hom ≫ δᵣ F.functor _ c) ≫
      (F.functor.map (Θ.lin (.inr t) (i, j) d).hom ≫ δᵣ F.functor _ d) ⊵ᵣ c
  simp only [comp_actionHomLeft, Category.assoc]
  rw [← δᵣ_naturality_left_assoc, ← δᵣ_naturality_left_assoc, ← map_swap,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
    h s t i j c d]

/-- Substitution in the first block preserves crossed multilinear functors. -/
theorem Crossed.comapFst {Ω : Multi ((ActionShape.leaf P).prod Sh₂) T} (h : Ω.Crossed)
    (Φ : Multi Sh₁ P) : (Ω.comapFst Φ).Crossed := fun s t i j c d => by
  have hn := Ω.lin_natural (.inr t) (i := (Φ.functor.obj (Sh₁.obj s i c), j))
    (i' := (Φ.functor.obj i ⊙ᵣ c, j)) ((Φ.lin s i c).hom, 𝟙 j) d
  have h₁ : (Sh₂.act t).actionHomLeft (𝟙 j) d = 𝟙 (Sh₂.obj t j d) :=
    (Sh₂.act t).id_actionHomLeft d j
  have hn' : Ω.functor.map (X := (Φ.functor.obj (Sh₁.obj s i c), Sh₂.obj t j d))
      (Y := (Φ.functor.obj i ⊙ᵣ c, Sh₂.obj t j d)) ((Φ.lin s i c).hom, 𝟙 _) ≫ _ = _ :=
    (congrArg (fun g => Ω.functor.map (X := (Φ.functor.obj (Sh₁.obj s i c), Sh₂.obj t j d))
      (Y := (Φ.functor.obj i ⊙ᵣ c, Sh₂.obj t j d)) ((Φ.lin s i c).hom, g) ≫ _) h₁.symm).trans hn
  change (Ω.lin (.inr t) (Φ.functor.obj (Sh₁.obj s i c), j) d).hom ≫
      (Ω.functor.map (X := (_, _)) (Y := (_, _)) ((Φ.lin s i c).hom, 𝟙 j) ≫
        (Ω.lin (.inl ()) (Φ.functor.obj i, j) c).hom) ⊵ᵣ d ≫ (swap _ c d).hom =
    (Ω.functor.map (X := (_, _)) (Y := (_, _)) ((Φ.lin s i c).hom, 𝟙 _) ≫
      (Ω.lin (.inl ()) (Φ.functor.obj i, Sh₂.obj t j d) c).hom) ≫ _
  rw [comp_actionHomLeft, Category.assoc, ← reassoc_of% hn', h () t (Φ.functor.obj i) j c d]
  exact (Category.assoc _ _ _).symm

end Crossed

end Multi

end TensorCat.Suspension
