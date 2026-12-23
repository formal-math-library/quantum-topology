/-
Strip modules form the dual category with the opposite composition, and fusion is composition.
-/
import Canon.Lemmas.TensorCat.BoundaryStrip.Composition
import Canon.Lemmas.TensorCat.BoundaryStrip.Profunctor
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.TensorCat.OppositeDualCategory

/-!
# Boundary excitations

For a module endofunctor `F` of `M` the profunctor `(b, a) ↦ Hom(b, F a)` carries the strip
action `g ↦ (X ⊴ g) ≫ μ`.

* `TensorCat.BoundaryStrip.homStripEquiv`: morphisms of module endofunctors are the natural
  transformations of these profunctors that commute with the strips.
* `TensorCat.BoundaryStrip.exists_oppositeDualCat`: every linear profunctor with
  finite-dimensional values and a strip action is that of an object of the dual category.
* `TensorCat.BoundaryStrip.fuse`: the pairing `f, g ↦ g ≫ G f` of the profunctors of `F` and `G`
  into that of `G ∘ F`, with its compatibility with the strips, the uniqueness of the strip action
  compatible with it, its universal property, its associativity and its units.
* `TensorCat.BoundaryStrip.isBraidedEquivalent_center_oppositeDualCat`: the centre of `C` is
  braided equivalent to the centre of the dual category.
-/

universe w v u v' u' v₁

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite
  Opposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

noncomputable section

namespace TensorCat.BoundaryStrip

variable {k : Type w} [Field k] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Morphisms

variable (k) in
/-- A natural transformation between two hom profunctors of module endofunctors commutes with the
strips. -/
def IsStripHom {F G : ModuleEnd k C M}
    (η : F.toFunctor ⋙ linearYoneda k M ⟶ G.toFunctor ⋙ linearYoneda k M) : Prop :=
  ∀ (X : C) (a b : M) (g : b ⟶ F.toFunctor.obj a),
    (η.app _).app _ (X ⊴ₗ g ≫ μₗ F.toFunctor X a) =
      X ⊴ₗ ((η.app a).app (op b) g : b ⟶ G.toFunctor.obj a) ≫ μₗ G.toFunctor X a

/-- The profunctor transformation of a morphism of module endofunctors: composing with it. -/
def natOfHom {F G : ModuleEnd k C M} (ν : F ⟶ G) :
    F.toFunctor ⋙ linearYoneda k M ⟶ G.toFunctor ⋙ linearYoneda k M :=
  Functor.whiskerRight (ModuleEnd.natTrans ν) _

/-- Composing with a morphism of module endofunctors commutes with the strips. -/
theorem isStripHom_natOfHom {F G : ModuleEnd k C M} (ν : F ⟶ G) :
    IsStripHom k (natOfHom ν) := fun X a b g => by
  change (X ⊴ₗ g ≫ μₗ F.toFunctor X a) ≫ (ModuleEnd.natTrans ν).app (X ⊙ₗ a) =
    X ⊴ₗ (g ≫ (ModuleEnd.natTrans ν).app a) ≫ μₗ G.toFunctor X a
  rw [actionHomRight_comp, Category.assoc, Category.assoc, ModuleEnd.natTrans_μₗ]

variable [Preadditive C] [Linear k C] [ActionLinear k C M]

/-- **Morphisms of module endofunctors are the morphisms of their strip modules.** -/
def homStripEquiv (F G : ModuleEnd k C M) :
    (F ⟶ G) ≃ { η : F.toFunctor ⋙ linearYoneda k M ⟶ G.toFunctor ⋙ linearYoneda k M //
      IsStripHom k η } where
  toFun ν := ⟨natOfHom ν, isStripHom_natOfHom ν⟩
  invFun η := homOfNat η.1 η.2
  left_inv _ := Subtype.ext (((Functor.FullyFaithful.ofFullyFaithful
    (linearYoneda k M)).whiskeringRight M).preimage_map _)
  right_inv η := Subtype.ext (((Functor.FullyFaithful.ofFullyFaithful
    (linearYoneda k M)).whiskeringRight M).map_preimage η.1)

variable (k C M) in
/-- The same for the dual category with the opposite composition. -/
def oppositeDualHomStripEquiv (F G : oppositeDualCat k C M) :
    (F ⟶ G) ≃ { η : F.unmop.toFunctor ⋙ linearYoneda k M ⟶
      G.unmop.toFunctor ⋙ linearYoneda k M // IsStripHom k η } :=
  (ModuleEnd.mopHomEquiv F G).trans (homStripEquiv F.unmop G.unmop)

/-- **Every strip module is that of an object of the dual category.** -/
theorem exists_oppositeDualCat [RightRigidCategory C] [IsAlgClosed k] [IsFiniteAbelian k M]
    [IsSemisimple M] {P : M ⥤ Mᵒᵖ ⥤ ModuleCat.{v} k} (S : StripAction k C P) [P.Additive]
    [∀ a, (P.obj a).Additive] [∀ (a : M) (b : Mᵒᵖ), Module.Finite k ((P.obj a).obj b)]
    (hP : ∀ (a : M) {b b' : M} (r : k) (f : b ⟶ b'),
      (P.obj a).map (r • f).op = r • (P.obj a).map f.op)
    (hP' : ∀ {a a' : M} (r : k) (f : a ⟶ a') (b : Mᵒᵖ),
      (P.map (r • f)).app b = r • (P.map f).app b) :
    ∃ (F : oppositeDualCat k C M) (e : F.unmop.toFunctor ⋙ linearYoneda k M ≅ P),
      ∀ (X : C) (a b : M) (g : b ⟶ F.unmop.toFunctor.obj a),
        (e.hom.app _).app _ (X ⊴ₗ g ≫ μₗ F.unmop.toFunctor X a) =
          S.σ X a b ((e.hom.app a).app (op b) g) := by
  obtain ⟨F, e, h⟩ := S.exists_moduleEnd hP hP'
  exact ⟨mop F, e, h⟩

end Morphisms

section Fusion

variable (k) in
/-- The fusion pairing `f, g ↦ g ≫ G f` from the profunctors of `F` and `G` to that of `G ∘ F`. -/
def fuse (F G : ModuleEnd k C M) (a b c : M) :
    (b ⟶ F.toFunctor.obj a) →ₗ[k] (c ⟶ G.toFunctor.obj b) →ₗ[k]
      (c ⟶ (G ⊗ F).toFunctor.obj a) :=
  (compMap k G.toFunctor c (F.toFunctor.obj a) b).flip

/-- The pairing on elements. -/
theorem fuse_apply (F G : ModuleEnd k C M) {a b c : M} (f : b ⟶ F.toFunctor.obj a)
    (g : c ⟶ G.toFunctor.obj b) : fuse k F G a b c f g = g ≫ G.toFunctor.map f :=
  rfl

/-- The pairing is balanced over the middle object. -/
theorem fuse_balanced (F G : ModuleEnd k C M) {a b b' c : M} (f : b' ⟶ F.toFunctor.obj a)
    (u : b ⟶ b') (g : c ⟶ G.toFunctor.obj b) :
    fuse k F G a b' c f (g ≫ G.toFunctor.map u) = fuse k F G a b c (u ≫ f) g := by
  change (g ≫ G.toFunctor.map u) ≫ G.toFunctor.map f = g ≫ G.toFunctor.map (u ≫ f)
  simp

/-- The pairing is natural in the two module endofunctors. -/
theorem fuse_natTrans {F F' G G' : ModuleEnd k C M} (α : F ⟶ F') (β : G ⟶ G') {a b c : M}
    (f : b ⟶ F.toFunctor.obj a) (g : c ⟶ G.toFunctor.obj b) :
    fuse k F' G' a b c (f ≫ (ModuleEnd.natTrans α).app a) (g ≫ (ModuleEnd.natTrans β).app b) =
      fuse k F G a b c f g ≫ (ModuleEnd.natTrans (β ⊗ₘ α)).app a := by
  simp only [fuse_apply, ModuleEnd.natTrans_tensorHom, Category.assoc, Functor.map_comp]
  rw [← NatTrans.naturality_assoc (ModuleEnd.natTrans β)]
  exact (Category.assoc _ _ _).symm

/-- The pairing commutes with the strips: a strip on the fused excitation is the fusion of the
two strips. -/
theorem fuse_strip (F G : ModuleEnd k C M) (X : C) {a b c : M} (f : b ⟶ F.toFunctor.obj a)
    (g : c ⟶ G.toFunctor.obj b) :
    X ⊴ₗ fuse k F G a b c f g ≫ μₗ (G ⊗ F).toFunctor X a =
      fuse k F G (X ⊙ₗ a) (X ⊙ₗ b) (X ⊙ₗ c) (X ⊴ₗ f ≫ μₗ F.toFunctor X a)
        (X ⊴ₗ g ≫ μₗ G.toFunctor X b) := by
  rw [ModuleEnd.μₗ_tensorObj]
  change X ⊴ₗ (g ≫ G.toFunctor.map f) ≫ μₗ G.toFunctor X (F.toFunctor.obj a) ≫
      G.toFunctor.map (μₗ F.toFunctor X a) =
    (X ⊴ₗ g ≫ μₗ G.toFunctor X b) ≫ G.toFunctor.map (X ⊴ₗ f ≫ μₗ F.toFunctor X a)
  simp

/-- **A strip action on the fused profunctor compatible with the pairing is that of the
composite.** -/
theorem StripAction.eq_of_compatible (F G : ModuleEnd k C M)
    (S : StripAction k C ((G ⊗ F).toFunctor ⋙ linearYoneda k M))
    (hS : ∀ (X : C) (a b c : M) (f : b ⟶ F.toFunctor.obj a) (g : c ⟶ G.toFunctor.obj b),
      S.σ X a c (fuse k F G a b c f g) =
        fuse k F G _ _ _ (X ⊴ₗ f ≫ μₗ F.toFunctor X a) (X ⊴ₗ g ≫ μₗ G.toFunctor X b))
    (X : C) (a c : M) (x : c ⟶ (G ⊗ F).toFunctor.obj a) :
    S.σ X a c x = X ⊴ₗ x ≫ μₗ (G ⊗ F).toFunctor X a := by
  have hx : fuse k F G a _ c (𝟙 (F.toFunctor.obj a)) x = x := by
    change x ≫ G.toFunctor.map (𝟙 _) = x
    exact (congrArg (x ≫ ·) (G.toFunctor.map_id _)).trans (Category.comp_id x)
  have h := (hS X a _ c (𝟙 (F.toFunctor.obj a)) x).trans
    (fuse_strip F G X (𝟙 (F.toFunctor.obj a)) x).symm
  exact (congrArg (S.σ X a c) hx).symm.trans (h.trans
    (congrArg (fun t => X ⊴ₗ t ≫ μₗ (G ⊗ F).toFunctor X a) hx))

/-- **Fusion is universal**: a balanced family factors through the pairing by exactly one linear
map. -/
theorem existsUnique_fuse_desc (F G : ModuleEnd k C M) {a c : M} {V : Type v₁} [AddCommGroup V]
    [Module k V]
    (β : ∀ b : M, (b ⟶ F.toFunctor.obj a) →ₗ[k] (c ⟶ G.toFunctor.obj b) →ₗ[k] V)
    (hβ : ∀ (b b' : M) (f : b' ⟶ F.toFunctor.obj a) (u : b ⟶ b') (g : c ⟶ G.toFunctor.obj b),
      β b' f (g ≫ G.toFunctor.map u) = β b (u ≫ f) g) :
    ∃! Φ : (c ⟶ (G ⊗ F).toFunctor.obj a) →ₗ[k] V, ∀ b f g, Φ (fuse k F G a b c f g) = β b f g := by
  obtain ⟨Φ, hΦ, huni⟩ := existsUnique_desc_comp_map (k := k) G.toFunctor (b := c)
    (y := F.toFunctor.obj a) (β := fun b => (β b).flip) fun n n' g u f => hβ n n' f u g
  exact ⟨Φ, fun b f g => hΦ b g f, fun Φ' h => huni Φ' fun b g f => h b f g⟩

/-- Fusion is associative. -/
theorem fuse_assoc (F G H : ModuleEnd k C M) {a b c d : M} (f : b ⟶ F.toFunctor.obj a)
    (g : c ⟶ G.toFunctor.obj b) (h : d ⟶ H.toFunctor.obj c) :
    fuse k (G ⊗ F) H a c d (fuse k F G a b c f g) h =
      fuse k F (H ⊗ G) a b d f (fuse k G H b c d g h) ≫
        (ModuleEnd.natTrans (α_ H G F).hom).app a := by
  change h ≫ H.toFunctor.map (g ≫ G.toFunctor.map f) =
    ((h ≫ H.toFunctor.map g) ≫ H.toFunctor.map (G.toFunctor.map f)) ≫
      𝟙 (H.toFunctor.obj (G.toFunctor.obj (F.toFunctor.obj a)))
  simp

/-- The identity functor is a unit for fusion on the left. -/
theorem fuse_unit_left (G : ModuleEnd k C M) {a b c : M} (f : b ⟶ a)
    (g : c ⟶ G.toFunctor.obj b) :
    fuse k (𝟙_ (ModuleEnd k C M)) G a b c f g ≫ (ModuleEnd.natTrans (ρ_ G).hom).app a =
      g ≫ G.toFunctor.map f := by
  change (g ≫ G.toFunctor.map f) ≫ 𝟙 (G.toFunctor.obj a) = g ≫ G.toFunctor.map f
  simp

/-- The identity functor is a unit for fusion on the right. -/
theorem fuse_unit_right (F : ModuleEnd k C M) {a b c : M} (f : b ⟶ F.toFunctor.obj a)
    (g : c ⟶ b) :
    fuse k F (𝟙_ (ModuleEnd k C M)) a b c f g ≫ (ModuleEnd.natTrans (λ_ F).hom).app a =
      g ≫ f := by
  change (g ≫ f) ≫ 𝟙 (F.toFunctor.obj a) = g ≫ f
  simp

end Fusion

section Centre

variable [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFusion k C] [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M]

/-- **Bulk and boundary.** The centre of `C` is braided equivalent to the centre of the dual
category with the opposite composition. -/
theorem isBraidedEquivalent_center_oppositeDualCat (m : M) (hm : ¬ IsZero m) :
    IsBraidedEquivalent k (DrinfeldCenter C) (DrinfeldCenter (oppositeDualCat k C M)) :=
  DoubleCentralizer.isBraidedEquivalent_center_moduleEnd_mop k C M m hm

end Centre

end TensorCat.BoundaryStrip
