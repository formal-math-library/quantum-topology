/-
Representations of the two-element monoid with an idempotent on vector spaces: a tensor
category in the presentable setting with enough compact projectives in which a compact
projective object has no dual.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Presentable.LocallyPresentable
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Projection
import Canon.PrTensor.CompactProjective
import Canon.Lemmas.PrTensor.CompactProjective

/-!
# Vector spaces with an idempotent endomorphism

The monoid `WithZero Unit`, the trivial group with a zero element adjoined, has the two
elements `1` and `0`, and `0 * 0 = 0`; it is not a group. Its representations on vector spaces
over a field `k` (Mathlib's `Action (ModuleCat k) (WithZero Unit)`) are the vector spaces with
an idempotent endomorphism, the action of `0`; the tensor product is the tensor product of
vector spaces with the tensor product of the idempotents.

The category is cocomplete, generated under small colimits by the two lines on which `0`
acts by the identity and by zero, whose linear Hom functors preserve small colimits. The
tensor product preserves small colimits in each variable. A representation on which `0` acts
by zero and which has a dual is zero, so the line on which `0` acts by zero is a compact
projective object without dual.

## Main results

* `PrTensorLemmas.preservesColimits_tensorLeft_action_withZero_unit`,
  `PrTensorLemmas.preservesColimits_tensorRight_action_withZero_unit`: the tensor product preserves
  small colimits in each variable.
* `PrTensorLemmas.isCompactProjective_of_ρ_zero_eq_zero`,
  `PrTensorLemmas.isCompactProjective_of_ρ_zero_eq_id`: a finite-dimensional representation on
  which `0` acts by zero, or by the identity, has a cocontinuous linear Hom functor: this
  functor is a retract of the Hom functor of the underlying vector space
  (`PrTensorLemmas.preservesColimitsOfSize_of_retract`).
* `PrTensorLemmas.nonempty_isColimit_cofan_lineRep`: every representation is a coproduct of
  copies of the two lines `PrTensorLemmas.lineRep`.
* `PrTensorLemmas.hasEnoughCompactProjectives_action_withZero_unit`,
  `PrTensorLemmas.isLocallyPresentable_action_withZero_unit`.
* `PrTensorLemmas.isZero_of_hasRightDual_of_ρ_zero_eq_zero`,
  `PrTensorLemmas.isZero_of_hasLeftDual_of_ρ_zero_eq_zero`,
  `PrTensorLemmas.exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit`: a compact
  projective object without dual.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

/-! ### Retracts of cocontinuous functors -/

/-- A retract of a functor that preserves the colimits of a shape preserves them. -/
theorem preservesColimitsOfShape_of_retract {C D : Type*} [Category C] [Category D]
    {J : Type*} [Category J] {F G : C ⥤ D} (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [PreservesColimitsOfShape J G] : PreservesColimitsOfShape J F := by
  have hir' : ∀ X, i.app X ≫ r.app X = 𝟙 (F.obj X) := fun X => by
    rw [← NatTrans.comp_app, hir, NatTrans.id_app]
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  have hG := isColimitOfPreserves G hc
  let t : Cocone (K ⋙ F) → Cocone (K ⋙ G) := fun s =>
    { pt := s.pt
      ι :=
        { app := fun j => r.app (K.obj j) ≫ s.ι.app j
          naturality := by
            intro j j' φ
            have h1 := s.w φ
            simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
              Functor.const_obj_map, Category.comp_id] at h1 ⊢
            rw [r.naturality_assoc, h1] } }
  exact
    { desc := fun s => i.app c.pt ≫ hG.desc (t s)
      fac := fun s j => by
        have h1 : G.map (c.ι.app j) ≫ hG.desc (t s) = r.app (K.obj j) ≫ s.ι.app j :=
          hG.fac (t s) j
        simp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app]
        rw [i.naturality_assoc, h1, reassoc_of% (hir' (K.obj j))]
      uniq := fun s m hm => by
        have h1 : r.app c.pt ≫ m = hG.desc (t s) := by
          refine hG.uniq (t s) _ fun j => ?_
          have h2 : F.map (c.ι.app j) ≫ m = s.ι.app j := hm j
          simp only [Functor.mapCocone_pt, Functor.mapCocone_ι_app]
          rw [r.naturality_assoc, h2]
        rw [← h1, reassoc_of% (hir' c.pt)] }

/-- A retract of a functor that preserves small colimits preserves them. -/
theorem preservesColimitsOfSize_of_retract {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (i : F ⟶ G) (r : G ⟶ F) (hir : i ≫ r = 𝟙 F)
    [PreservesColimitsOfSize.{u, u} G] : PreservesColimitsOfSize.{u, u} F :=
  ⟨fun {_ _} => preservesColimitsOfShape_of_retract i r hir⟩

/-! ### Coproducts of lines in vector spaces -/

/-- A cocone over a family of vector spaces is a colimit cocone if each space of the family is
spanned by one vector and the legs carry these vectors to a basis of the point. -/
noncomputable def isColimitOfBasis {k : Type u} [Field k] {ι : Type u}
    {F : Discrete ι ⥤ ModuleCat.{u} k} (c : Cocone F) (g : ∀ x : ι, F.obj ⟨x⟩)
    (hg : ∀ (x : ι) (v : F.obj ⟨x⟩), ∃ a : k, v = a • g x) (B : Module.Basis ι k c.pt)
    (hB : ∀ x, (c.ι.app ⟨x⟩).hom (g x) = B x) : IsColimit c where
  desc s := ModuleCat.ofHom (B.constr k fun x => (s.ι.app ⟨x⟩).hom (g x))
  fac s := by
    rintro ⟨x⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨a, rfl⟩ := hg x v
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, map_smul, map_smul, map_smul, hB,
      ModuleCat.hom_ofHom, Module.Basis.constr_basis]
  uniq s m hm := by
    apply ModuleCat.hom_ext
    refine B.ext fun x => ?_
    rw [ModuleCat.hom_ofHom, Module.Basis.constr_basis, ← hB, ← hm ⟨x⟩]
    rfl

/-! ### Representations given by an idempotent -/

section Idempotent

variable {k : Type u} [Field k]

/-- The monoid `WithZero Unit` has the two elements `0` and `1`. -/
theorem withZero_unit_eq_zero_or_eq_one (x : WithZero Unit) : x = 0 ∨ x = 1 := by
  cases x with
  | zero => exact Or.inl rfl
  | coe a => exact Or.inr rfl

variable (k) in
/-- The representation of the monoid `WithZero Unit` on a vector space `V` in which `0` acts by
a given idempotent endomorphism `p` of `V`. -/
def idempotentRep (V : ModuleCat.{u} k) (p : V ⟶ V) (hp : p ≫ p = p) :
    Action (ModuleCat.{u} k) (WithZero Unit) where
  V := V
  ρ :=
    { toFun := fun m => if m = 0 then p else 𝟙 V
      map_one' := if_neg one_ne_zero
      map_mul' := by
        intro x y
        rcases withZero_unit_eq_zero_or_eq_one x with rfl | rfl <;>
          rcases withZero_unit_eq_zero_or_eq_one y with rfl | rfl <;> simp [End.mul_def, hp] }

/-- In the representation given by an idempotent `p`, the element `0` acts by `p`. -/
theorem idempotentRep_ρ_zero (V : ModuleCat.{u} k) (p : V ⟶ V) (hp : p ≫ p = p) :
    (idempotentRep k V p hp).ρ 0 = p :=
  show (if (0 : WithZero Unit) = 0 then p else 𝟙 V) = p from if_pos rfl

/-- The action of `0` on a representation, as an endomorphism of the underlying vector
space. -/
abbrev ρZero (Y : Action (ModuleCat.{u} k) (WithZero Unit)) : Y.V ⟶ Y.V :=
  Y.ρ 0

/-- The action of `0` on a representation is idempotent. -/
theorem ρZero_comp_ρZero (Y : Action (ModuleCat.{u} k) (WithZero Unit)) :
    ρZero Y ≫ ρZero Y = ρZero Y := by
  have h := Y.ρ.map_mul 0 0
  rw [mul_zero] at h
  exact h.symm

/-- A linear map that commutes with the actions of `0` is a morphism of representations. -/
def homMk {X Y : Action (ModuleCat.{u} k) (WithZero Unit)} (g : X.V ⟶ Y.V)
    (hg : X.ρ 0 ≫ g = g ≫ Y.ρ 0) : X ⟶ Y where
  hom := g
  comm m := by
    rcases withZero_unit_eq_zero_or_eq_one m with rfl | rfl
    · exact hg
    · simp

/-- The linear Hom functor out of a finite-dimensional representation `X` preserves small
colimits, if there is a natural family `q` of endomorphisms of the underlying vector spaces
such that `g ≫ q` is a morphism of representations for every linear map `g` out of `X`, and
`q` does not change the morphisms of representations out of `X`: the Hom functor of `X` is
then a retract of the Hom functor of the underlying vector space. -/
theorem isCompactProjective_of_retraction (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [Module.Finite k X.V] (q : ∀ Y : Action (ModuleCat.{u} k) (WithZero Unit), Y.V ⟶ Y.V)
    (hqn : ∀ {Y Y' : Action (ModuleCat.{u} k) (WithZero Unit)} (φ : Y ⟶ Y'),
      φ.hom ≫ q Y' = q Y ≫ φ.hom)
    (hq : ∀ (Y : Action (ModuleCat.{u} k) (WithZero Unit)) (g : X.V ⟶ Y.V),
      X.ρ 0 ≫ g ≫ q Y = (g ≫ q Y) ≫ Y.ρ 0)
    (hq' : ∀ (Y : Action (ModuleCat.{u} k) (WithZero Unit)) (f : X ⟶ Y),
      f.hom ≫ q Y = f.hom) :
    PrTensor.IsCompactProjective k X := by
  have hG : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V)) :=
    preservesColimits_linearCoyoneda_of_finite k X.V
  have hG' : PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) (WithZero Unit) ⋙
      (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V)) := inferInstance
  let i : (linearCoyoneda k (Action (ModuleCat.{u} k) (WithZero Unit))).obj (op X) ⟶
      Action.forget (ModuleCat.{u} k) (WithZero Unit) ⋙
        (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V) :=
    { app := fun Y => ModuleCat.ofHom
        ((Action.forget (ModuleCat.{u} k) (WithZero Unit)).mapLinearMap k (X := X) (Y := Y))
      naturality := fun Y Y' φ => by
        ext f
        rfl }
  let r : Action.forget (ModuleCat.{u} k) (WithZero Unit) ⋙
        (linearCoyoneda k (ModuleCat.{u} k)).obj (op X.V) ⟶
      (linearCoyoneda k (Action (ModuleCat.{u} k) (WithZero Unit))).obj (op X) :=
    { app := fun Y => ModuleCat.ofHom
        { toFun := fun g => homMk (g ≫ q Y) (hq Y g)
          map_add' := fun g g' => by
            apply Action.Hom.ext
            exact Preadditive.add_comp _ _ _ g g' (q Y)
          map_smul' := fun a g => by
            apply Action.Hom.ext
            exact Linear.smul_comp _ _ _ a g (q Y) }
      naturality := fun Y Y' φ => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (g : X.V ⟶ Y.V)
        apply Action.Hom.ext
        change (g ≫ φ.hom) ≫ q Y' = (g ≫ q Y) ≫ φ.hom
        rw [Category.assoc, Category.assoc, hqn φ] }
  have hir : i ≫ r = 𝟙 _ := by
    ext Y : 2
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro (f : X ⟶ Y)
    apply Action.Hom.ext
    exact hq' Y f
  exact preservesColimitsOfSize_of_retract i r hir

/-! ### The two lines -/

variable (k) in
/-- The line on which `0` acts by the identity (`b = true`) or by zero (`b = false`). -/
def lineRep (b : Bool) : Action (ModuleCat.{u} k) (WithZero Unit) :=
  idempotentRep k (ModuleCat.of k k) (if b then 𝟙 _ else 0) (by cases b <;> simp)

/-- The action of `0` on the two lines. -/
theorem lineRep_ρ_zero (b : Bool) :
    (lineRep k b).ρ 0 = if b then 𝟙 (ModuleCat.of k k) else 0 :=
  idempotentRep_ρ_zero _ _ _

/-- A vector `v` of a representation `Y` that the idempotent fixes (`b = true`) or kills
(`b = false`) gives the morphism `1 ↦ v` from the corresponding line to `Y`. -/
def lineRepHom (b : Bool) (Y : Action (ModuleCat.{u} k) (WithZero Unit)) (v : Y.V)
    (hv : (ρZero Y).hom v = if b then v else 0) : lineRep k b ⟶ Y :=
  homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v)) (by
    have h1 : ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v) ≫ Y.ρ 0 =
        ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V ((ρZero Y).hom v)) := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (ρZero Y).hom ((1 : k) • v) = (1 : k) • (ρZero Y).hom v
      rw [map_smul]
    cases b
    · have h2 : ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v) ≫ Y.ρ 0 = 0 := by
        rw [h1, hv, if_neg Bool.false_ne_true, LinearMap.toSpanSingleton_zero]
        rfl
      exact (zero_comp (f := ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v))).trans h2.symm
    · have h2 : ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v) ≫ Y.ρ 0 =
          ModuleCat.ofHom (LinearMap.toSpanSingleton k Y.V v) := by
        rw [h1, hv, if_pos rfl]
      exact (Category.id_comp _).trans h2.symm)

/-- Every representation is a coproduct of copies of the two lines: the line on which `0`
acts by the identity, indexed by a basis of the image of the idempotent, and the line on which
`0` acts by zero, indexed by a basis of its kernel. -/
theorem nonempty_isColimit_cofan_lineRep (Y : Action (ModuleCat.{u} k) (WithZero Unit)) :
    ∃ (ι : Type u) (b : ι → Bool) (c : Cofan (fun x : ι => lineRep k (b x))),
      Nonempty (IsColimit c) ∧ c.pt = Y := by
  set p : Y.V →ₗ[k] Y.V := (ρZero Y).hom with hp_def
  have hp : IsIdempotentElem p := by
    have h1 := congrArg ModuleCat.Hom.hom (ρZero_comp_ρZero Y)
    rw [ModuleCat.hom_comp] at h1
    exact h1
  let B : Module.Basis (Module.Free.ChooseBasisIndex k (LinearMap.range p) ⊕
      Module.Free.ChooseBasisIndex k (LinearMap.ker p)) k Y.V :=
    ((Module.Free.chooseBasis k (LinearMap.range p)).prod
      (Module.Free.chooseBasis k (LinearMap.ker p))).map
      (Submodule.prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hp))
  have hB : ∀ x, p (B x) = if x.isLeft then B x else 0 := by
    rintro (i | j)
    · have h1 : B (Sum.inl i) = (Module.Free.chooseBasis k (LinearMap.range p) i : Y.V) := by
        simp [B]
      rw [Sum.isLeft_inl, if_pos rfl, h1]
      exact (LinearMap.IsIdempotentElem.mem_range_iff hp).mp (Subtype.prop _)
    · have h1 : B (Sum.inr j) = (Module.Free.chooseBasis k (LinearMap.ker p) j : Y.V) := by
        simp [B]
      rw [Sum.isLeft_inr, if_neg Bool.false_ne_true, h1]
      exact LinearMap.mem_ker.mp (Subtype.prop _)
  refine ⟨_, fun x => x.isLeft, Cofan.mk Y fun x => lineRepHom x.isLeft Y (B x) (hB x),
    ⟨?_⟩, rfl⟩
  refine isColimitOfReflects (Action.forget (ModuleCat.{u} k) (WithZero Unit)) ?_
  exact isColimitOfBasis _ (fun _ => (1 : k)) (fun _ (v : k) => ⟨v, (mul_one v).symm⟩) B
    (fun x => one_smul k (B x))

variable (k) in
/-- The smallest class of representations that contains the two lines and is closed under
isomorphisms and small colimits contains every representation. -/
theorem colimitsClosure_ofObj_lineRep_eq_top :
    (ObjectProperty.ofObj (fun b : ULift.{u} Bool => lineRep k b.down)).colimitsClosure
      (fun J : Cat.{u, u} => (J : Type u)) = ⊤ := by
  refine top_unique (fun Y _ => ?_)
  obtain ⟨ι, b, c, ⟨hc⟩, rfl⟩ := nonempty_isColimit_cofan_lineRep Y
  refine ObjectProperty.colimitsClosure.of_colimitPresentation (a := Cat.of (Discrete ι))
    { diag := Discrete.functor (fun x : ι => lineRep k (b x))
      ι := c.ι
      isColimit := hc } (fun j => ?_)
  exact ObjectProperty.colimitsClosure.of_mem _
    (ObjectProperty.ofObj_apply _ (ULift.up (b j.as)))

end Idempotent

/-! ### The tensor category of vector spaces with an idempotent -/

variable (k : Type u) [Field k]

/-- Tensoring on the left with a representation preserves small colimits. -/
theorem preservesColimits_tensorLeft_action_withZero_unit
    (X : Action (ModuleCat.{u} k) (WithZero Unit)) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) := by
  have h1 : PreservesColimitsOfSize.{u, u} (tensorLeft X.V) := inferInstance
  have h2 : PreservesColimitsOfSize.{u, u}
      (Action.forget (ModuleCat.{u} k) (WithZero Unit) ⋙ tensorLeft X.V) := inferInstance
  exact Action.preservesColimitsOfSize_of_preserves _ h2

/-- Tensoring on the right with a representation preserves small colimits. -/
theorem preservesColimits_tensorRight_action_withZero_unit
    (X : Action (ModuleCat.{u} k) (WithZero Unit)) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) := by
  have := preservesColimits_tensorLeft_action_withZero_unit k X
  exact preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- A finite-dimensional representation on which `0` acts by zero has a cocontinuous linear
Hom functor. -/
theorem isCompactProjective_of_ρ_zero_eq_zero (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [Module.Finite k X.V] (h : X.ρ 0 = 0) : PrTensor.IsCompactProjective k X := by
  refine isCompactProjective_of_retraction X (fun Y => 𝟙 Y.V - ρZero Y) (fun {Y Y'} φ => ?_)
    (fun Y g => ?_) (fun Y f => ?_)
  · rw [Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id, Category.id_comp]
    exact congrArg (φ.hom - ·) (φ.comm 0).symm
  · rw [h, zero_comp, Category.assoc, Preadditive.sub_comp, Category.id_comp]
    change 0 = g ≫ (ρZero Y - ρZero Y ≫ ρZero Y)
    rw [ρZero_comp_ρZero, sub_self, comp_zero]
  · have h1 : X.ρ 0 ≫ f.hom = f.hom ≫ ρZero Y := f.comm 0
    rw [h, zero_comp] at h1
    rw [Preadditive.comp_sub, Category.comp_id, ← h1, sub_zero]

/-- A finite-dimensional representation on which `0` acts by the identity has a cocontinuous
linear Hom functor. -/
theorem isCompactProjective_of_ρ_zero_eq_id (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [Module.Finite k X.V] (h : X.ρ 0 = 𝟙 X.V) : PrTensor.IsCompactProjective k X := by
  refine isCompactProjective_of_retraction X (fun Y => ρZero Y)
    (fun {Y Y'} φ => (φ.comm 0).symm) (fun Y g => ?_) (fun Y f => ?_)
  · rw [h, Category.id_comp, Category.assoc]
    change g ≫ ρZero Y = g ≫ ρZero Y ≫ ρZero Y
    rw [ρZero_comp_ρZero]
  · have h1 : X.ρ 0 ≫ f.hom = f.hom ≫ ρZero Y := f.comm 0
    rw [h, Category.id_comp] at h1
    exact h1.symm

/-- The two lines have cocontinuous linear Hom functors. -/
theorem isCompactProjective_lineRep (b : Bool) :
    PrTensor.IsCompactProjective k (lineRep k b) := by
  have : Module.Finite k (lineRep k b).V := Module.Finite.self k
  cases b
  · exact isCompactProjective_of_ρ_zero_eq_zero k _ (lineRep_ρ_zero false)
  · exact isCompactProjective_of_ρ_zero_eq_id k _ (lineRep_ρ_zero true)

/-- The representations of the monoid with the two elements `1` and `0` on vector spaces have
enough compact projectives. -/
theorem hasEnoughCompactProjectives_action_withZero_unit :
    PrTensor.HasEnoughCompactProjectives k (Action (ModuleCat.{u} k) (WithZero Unit)) :=
  ⟨inferInstance, ULift.{u} Bool, fun b => lineRep k b.down,
    fun b => isCompactProjective_lineRep k b.down, colimitsClosure_ofObj_lineRep_eq_top k⟩

/-- The representations of the monoid with the two elements `1` and `0` on vector spaces form
a locally presentable category. -/
theorem isLocallyPresentable_action_withZero_unit :
    IsLocallyPresentable.{u} (Action (ModuleCat.{u} k) (WithZero Unit)) := by
  have := isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k
    (fun b : ULift.{u} Bool => lineRep k b.down)
    (fun b => isCompactProjective_lineRep k b.down) (colimitsClosure_ofObj_lineRep_eq_top k)
  exact ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, this⟩

/-- There is a one-dimensional representation on which `0` acts by zero. -/
theorem exists_action_withZero_unit_ρ_zero_eq_zero :
    ∃ X : Action (ModuleCat.{u} k) (WithZero Unit), X.V = ModuleCat.of k k ∧ X.ρ 0 = 0 :=
  ⟨lineRep k false, rfl, lineRep_ρ_zero false⟩

/-- A representation on which `0` acts by zero and which has a right dual is zero: the
coevaluation is a map out of the unit, on which `0` acts by the identity, so it vanishes. -/
theorem isZero_of_hasRightDual_of_ρ_zero_eq_zero (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [HasRightDual X] (h : X.ρ 0 = 0) : IsZero X := by
  have hη : η_ X Xᘁ = 0 := by
    apply Action.Hom.ext
    have h1 := (η_ X Xᘁ).comm 0
    have h2 : (X ⊗ Xᘁ).ρ 0 = 0 := by
      rw [Action.tensor_ρ, h, MonoidalPreadditive.zero_tensor]
    rw [h2, comp_zero] at h1
    simpa using h1
  have h2 := ExactPairing.evaluation_coevaluation X Xᘁ
  rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h2
  rw [IsZero.iff_id_eq_zero]
  have h3 : 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
  rw [h3, ← h2, zero_comp, comp_zero]

/-- A representation on which `0` acts by zero and which has a left dual is zero. -/
theorem isZero_of_hasLeftDual_of_ρ_zero_eq_zero (X : Action (ModuleCat.{u} k) (WithZero Unit))
    [HasLeftDual X] (h : X.ρ 0 = 0) : IsZero X := by
  have hη : η_ (ᘁX) X = 0 := by
    apply Action.Hom.ext
    have h1 := (η_ (ᘁX) X).comm 0
    have h2 : ((ᘁX) ⊗ X).ρ 0 = 0 := by
      rw [Action.tensor_ρ, h, MonoidalPreadditive.tensor_zero]
    rw [h2, comp_zero] at h1
    simpa using h1
  have h2 := ExactPairing.coevaluation_evaluation (ᘁX) X
  rw [hη, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at h2
  rw [IsZero.iff_id_eq_zero]
  have h3 : 𝟙 X = (ρ_ X).inv ≫ ((ρ_ X).hom ≫ (λ_ X).inv) ≫ (λ_ X).hom := by simp
  rw [h3, ← h2, zero_comp, comp_zero]

/-- In the representations of the monoid with the two elements `1` and `0` on vector spaces
some compact projective object has neither a right dual nor a left dual. -/
theorem exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit :
    ∃ X : Action (ModuleCat.{u} k) (WithZero Unit), PrTensor.IsCompactProjective k X ∧
      IsEmpty (HasRightDual X) ∧ IsEmpty (HasLeftDual X) := by
  have h0 : (lineRep k false).ρ 0 = 0 := lineRep_ρ_zero false
  have hnz : ¬ IsZero (lineRep k false) := by
    intro hz
    have h1 : 𝟙 (lineRep k false) = 0 := (IsZero.iff_id_eq_zero _).mp hz
    have h2 : (1 : k) = 0 :=
      congrArg (fun f : lineRep k false ⟶ lineRep k false => f.hom.hom (1 : k)) h1
    exact one_ne_zero h2
  exact ⟨lineRep k false, isCompactProjective_lineRep k false,
    ⟨fun _ => hnz (isZero_of_hasRightDual_of_ρ_zero_eq_zero k _ h0)⟩,
    ⟨fun _ => hnz (isZero_of_hasLeftDual_of_ρ_zero_eq_zero k _ h0)⟩⟩

end PrTensorLemmas
