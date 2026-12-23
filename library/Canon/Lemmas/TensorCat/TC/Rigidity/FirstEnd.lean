/-
The first end of an arrow module and its free objects.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.SecondEnd

/-!
# The first end of an arrow module

The arrow module of an object `X` of a finite tensor category `C` consists of the triples
`(m₀, m₁, X ⊗ m₀ ⟶ m₁)`.  Its functors `(m₀, m₁, f) ↦ m₀` and `x ↦ (x, X ⊗ x, 𝟙)` are bimodule
functors to and from the regular module category, and every triple is glued from the free triple
`(m₀, X ⊗ m₀, 𝟙)` and the triple `(0, m₁, 0)`.

* `TensorCat.LabelTransport.fstHom`, `TensorCat.LabelTransport.freeHom`: the two functors.
* `TensorCat.LabelTransport.fstFreeTo`: the morphisms from free triples.
* `TensorCat.LabelTransport.isPushout_freeTo`: the gluing.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FusionFieldTheory
open HigherFusion.ArrowModule
open FusionFieldTheory.Coherence (Pairs)
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace TensorCat.LabelTransport

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} (X : C.carrier)

/-- The triples `(x, X ⊗ x, 𝟙)`. -/
def free : C.carrier ⥤ Pairs C.carrier X where
  obj x := Comma.mk x (X ⊗ x) (𝟙 (X ⊗ x))
  map {x y} f := ⟨f, X ◁ f, by
    change X ◁ f ≫ 𝟙 (X ⊗ y) = 𝟙 (X ⊗ x) ≫ X ◁ f
    simp⟩
  map_id _ := CommaMorphism.ext rfl (whiskerLeft_id _ _)
  map_comp _ _ := CommaMorphism.ext rfl (MonoidalCategory.whiskerLeft_comp _ _ _)

attribute [local instance] rightAction

/-- The first end commutes with the action. -/
@[reducible]
def fstRightLinear : (Pairs.fst : Pairs C.carrier X ⥤ C.carrier).RightLinear C.carrier :=
  rightLinearOfLineator _ (fun n c => Iso.refl (n.left ⊗ c))
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun n c c' => by
      change 𝟙 _ ≫ (α_ (Pairs.fst.obj n) c c').inv =
        (α_ (Pairs.fst.obj n) c c').inv ≫ 𝟙 _ ≫ 𝟙 (Pairs.fst.obj n ⊗ c) ▷ c'
      simp)
    (fun n => Category.id_comp _)

/-- The first end, as a bimodule functor. -/
def fstHom : bimodule X ⟶ vectRegular C :=
  @homOfRightLinear k _ C (bimodule X) (vectRegular C) Pairs.fst (fstRightLinear X) (by
    refine ⟨⟨fun {_ _ f g} => rfl⟩, ⟨fun f r => rfl⟩, ⟨fun J _ _ => ?_⟩⟩
    have : HasFiniteColimits C.carrier := by
      obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
      infer_instance
    have : PreservesFiniteColimits (tensorLeft X) := (C.tensor_bilinear.1 X).2.2
    exact inferInstanceAs (PreservesColimitsOfShape J (Comma.fst (tensorLeft X) (𝟭 C.carrier))))

/-- The triples `(x, X ⊗ x, 𝟙)` commute with the action. -/
def freeActIso (x c : C.carrier) : (free X).obj (x ⊗ c) ≅ (free X).obj x ⊙ᵣ c :=
  pairsIso (Iso.refl _) (α_ X x c).symm (by
    change X ◁ 𝟙 (x ⊗ c) ≫ (α_ X x c).inv ≫ 𝟙 (X ⊗ x) ▷ c = 𝟙 (X ⊗ (x ⊗ c)) ≫ (α_ X x c).inv
    simp)

/-- The triples `(x, X ⊗ x, 𝟙)` commute with the action. -/
@[reducible]
def freeRightLinear : (free X).RightLinear C.carrier :=
  rightLinearOfLineator _ (freeActIso X)
    (fun x c c' f => CommaMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm) (by
      change X ◁ (x ◁ f) ≫ (α_ X x c').inv = (α_ X x c).inv ≫ (X ⊗ x) ◁ f
      simp))
    (fun {x x'} f c => CommaMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) (by
      change X ◁ (f ▷ c) ≫ (α_ X x' c).inv = (α_ X x c).inv ≫ (X ◁ f) ▷ c
      simp))
    (fun x c c' => CommaMorphism.ext (by
      change 𝟙 _ ≫ (α_ x c c').inv = (α_ x c c').inv ≫ 𝟙 _ ≫ 𝟙 (x ⊗ c) ▷ c'
      simp) (by
      change (α_ X x (c ⊗ c')).inv ≫ (α_ (X ⊗ x) c c').inv =
        X ◁ (α_ x c c').inv ≫ (α_ X (x ⊗ c) c').inv ≫ (α_ X x c).inv ▷ c'
      monoidal))
    (fun x => CommaMorphism.ext (Category.id_comp _) (by
      change (α_ X x (𝟙_ C.carrier)).inv ≫ (ρ_ (X ⊗ x)).hom = X ◁ (ρ_ x).hom
      monoidal))

/-- The triples `(x, X ⊗ x, 𝟙)`, as a bimodule functor. -/
def freeHom : vectRegular C ⟶ bimodule X :=
  @homOfRightLinear k _ C (vectRegular C) (bimodule X) (free X) (freeRightLinear X) (by
    have : HasFiniteColimits C.carrier := by
      obtain ⟨abC, -⟩ := C.isFiniteAbelian.abelian
      infer_instance
    obtain ⟨ha, hl, hp⟩ := C.tensor_bilinear.1 X
    have hX : PreservesFiniteColimits (tensorLeft X) := hp
    have : PreservesFiniteColimits (free X ⋙ Pairs.fst) :=
      inferInstanceAs (PreservesFiniteColimits (𝟭 C.carrier))
    have : PreservesFiniteColimits (free X ⋙ Pairs.snd) := hX
    exact ⟨⟨fun {_ _ f g} => CommaMorphism.ext rfl (MonoidalPreadditive.whiskerLeft_add ..)⟩,
      ⟨fun f r => CommaMorphism.ext rfl (MonoidalLinear.whiskerLeft_smul ..)⟩,
      preservesFiniteColimits_of_ends (free X)⟩)

/-- The morphism from `(m₀, X ⊗ m₀, 𝟙)` to `(m₀, m₁, f)`. -/
def fstFreeTo : fstHom X ≫ freeHom X ⟶ 𝟙 (bimodule X) :=
  ⟨{ app := fun n : Pairs C.carrier X =>
      show (free X).obj (Pairs.fst.obj n) ⟶ n from ⟨𝟙 n.left, n.hom, by
        change X ◁ 𝟙 n.left ≫ n.hom = 𝟙 (X ⊗ n.left) ≫ n.hom
        simp⟩
     naturality := fun (n m : Pairs C.carrier X) f => CommaMorphism.ext
      ((Category.comp_id _).trans (Category.id_comp _).symm) f.w },
    isBimoduleTransformation_of_right _ fun (n : Pairs C.carrier X) d => by
      refine CommaMorphism.ext ?_ ?_
      · change (𝟙 (n.left ⊗ d) ≫ 𝟙 _) ≫ 𝟙 n.left ▷ d = 𝟙 _ ≫ 𝟙 _
        simp
      · change (X ◁ 𝟙 (n.left ⊗ d) ≫ (α_ X n.left d).inv) ≫ n.hom ▷ d =
          ((α_ X n.left d).inv ≫ n.hom ▷ d) ≫ 𝟙 _
        simp⟩

/-- The inclusion of `(0, X ⊗ x, 0)` in `(x, X ⊗ x, 𝟙)`. -/
def inclToFree (x : C.carrier) : (incl X).obj (X ⊗ x) ⟶ (free X).obj x :=
  ⟨0, 𝟙 (X ⊗ x), by
    change X ◁ (0 : _ ⟶ x) ≫ 𝟙 (X ⊗ x) = 0 ≫ 𝟙 (X ⊗ x)
    simp⟩

/-- The morphism from `(m₀, X ⊗ m₀, 𝟙)` to `(m₀, m₁, f)`. -/
abbrev freeTo (n : Pairs C.carrier X) : (free X).obj n.left ⟶ n :=
  (fstFreeTo X).1.app n

/-- The inclusion of `(0, m₁, 0)` in `(m₀, m₁, f)`. -/
abbrev inclTo (n : Pairs C.carrier X) : (incl X).obj n.right ⟶ n :=
  (sndInclTo X).1.app n

/-- A triple is glued from a free triple and a triple that starts at zero. -/
theorem isPushout_freeTo (n : Pairs C.carrier X) :
    IsPushout (inclToFree X n.left) ((incl X).map n.hom) (freeTo X n) (inclTo X n) where
  w := CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) (by
    change 𝟙 _ ≫ n.hom = n.hom ≫ 𝟙 _
    simp)
  isColimit' := ⟨PushoutCocone.IsColimit.mk _
    (fun s => ⟨s.inl.left, s.inr.right, by
      have h : X ◁ s.inl.left ≫ s.pt.hom = 𝟙 (X ⊗ n.left) ≫ s.inl.right := s.inl.w
      have h' : 𝟙 (X ⊗ n.left) ≫ s.inl.right = n.hom ≫ s.inr.right :=
        congrArg CommaMorphism.right s.condition
      exact h.trans h'⟩)
    (fun s => CommaMorphism.ext (Category.id_comp _) (by
      have h' : 𝟙 (X ⊗ n.left) ≫ s.inl.right = n.hom ≫ s.inr.right :=
        congrArg CommaMorphism.right s.condition
      exact h'.symm.trans (Category.id_comp _)))
    (fun s => CommaMorphism.ext ((isZero_zero C.carrier).eq_of_src _ _) (Category.id_comp _))
    (fun s m h₁ h₂ => CommaMorphism.ext
      ((Category.id_comp _).symm.trans (congrArg CommaMorphism.left h₁))
      ((Category.id_comp _).symm.trans (congrArg CommaMorphism.right h₂)))⟩

end TensorCat.LabelTransport
