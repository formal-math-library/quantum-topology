import Canon.Supergeometry.EuclideanLine.Twist

/-!
# Bordisms over a manifold

The composites, identities and flips of bordisms over a manifold `X`, and the ways to glue a bordism
from itself and the identity of one of its objects.  Maps and disjoint unions of objects over `X`
are those of their identity bordisms.  Every map and disjoint union of bordisms restricts to the
objects.

## Main definitions

* `Supermanifold.LineBordism.Over.Map.ofObject φ`: a map of objects over `X`.
* `Supermanifold.LineBordism.Over.Map.source φ`, `Supermanifold.LineBordism.Over.Map.target φ`: the
  maps of the objects that belong to a map of bordisms over `X`.
* `Supermanifold.LineBordism.Over.Union.ofObject`, `Supermanifold.LineBordism.Over.Union.source w`,
  `Supermanifold.LineBordism.Over.Union.target w`: the same for disjoint unions.
* `Supermanifold.LineBordism.Over.Gluing.reflLeft B`,
  `Supermanifold.LineBordism.Over.Gluing.reflRight B`: a bordism over `X` glued from itself and an
  identity.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.LineBordism

section Refl

variable {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀ Y₁ Y' : LineObject S'} {Y Y₂ : LineObject S}

theorem Map.isFibrewise_comp {S'' : Supermanifold.{u}} {g : Hom S'' S'} {Z₀ Z₁ : LineObject S''}
    {B'' : LineBordism Z₀ Z₁} {B' : LineBordism Y₀ Y₁} {B : LineBordism Y Y₂} {ψ : Map f B' B}
    {φ : Map g B'' B'} (hψ : ψ.IsFibrewise) (hφ : φ.IsFibrewise) : (ψ.comp φ).IsFibrewise :=
  ⟨hψ.1.comp hφ.1, hψ.2.1.comp hφ.2.1, hψ.2.2.comp hφ.2.2⟩

theorem Map.isFibrewise_id (B : LineBordism Y Y₂) : (Map.id B).IsFibrewise :=
  ⟨Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _, Germ.isFibrewise_id _ _⟩

theorem isFibrewise_flip (B : LineBordism Y Y₂) : B.flip.IsFibrewise :=
  ⟨Germ.isFibrewise_flip _ _, Germ.isFibrewise_flip _ _, Germ.isFibrewise_flip _ _⟩

/-- A map of identity bordisms is given by the map of the objects. -/
theorem Map.ofObject_onSource (φ : Map f Y'.refl Y.refl) : ofObject φ.onSource = φ := by
  have h : (ofObject φ.onSource).onFamily = φ.onFamily := by
    refine (congrArg (Germ.comp · (.ofSubset (core_refl Y').subset)) φ.incoming_comp).trans ?_
    exact φ.onFamily.comp_ofSubset_comp_ofSubset (core_refl Y').subset (core_refl Y').superset
  refine Map.ext h rfl (LineObject.Map.ext ?_)
  have e : Y.refl.incoming.comp φ.onSource.germ = Y.refl.incoming.comp φ.onTarget.germ :=
    φ.incoming_comp.trans φ.outgoing_comp.symm
  have k (χ : Germ (range Y'.incl) (range Y.incl)) :
      (Germ.ofSubset (core_refl Y).subset).comp (Y.refl.incoming.comp χ) = χ := by
    refine (Germ.comp_assoc _ _ _).symm.trans ?_
    exact (congrArg (Germ.comp · χ) (Germ.ofSubset_comp_ofSubset (core_refl Y).superset _)).trans
      χ.id_comp
  exact (k _).symm.trans ((congrArg (Germ.comp (.ofSubset (core_refl Y).subset)) e).trans (k _))

theorem Map.toFun_ofObject (φ : LineObject.Map f Y' Y) (x : Y'.refl.core) :
    (ofObject φ).onFamily.toFun x = ⟨(φ.germ.toFun ⟨x.1, (core_refl Y').subset x.2⟩).1,
      (core_refl Y).superset (Subtype.prop _)⟩ :=
  (Germ.toFun_comp _ _ _).trans (Germ.toFun_comp _ _ _)

theorem Map.isUnion_ofObject {Y Z W : LineObject S} {φ : LineObject.Map (.id S) Y W}
    {ψ : LineObject.Map (.id S) Z W} (h : φ.IsUnion ψ) : (ofObject φ).IsUnion (ofObject ψ) := by
  refine ⟨h, h, (congrArg Function.Bijective (funext ?_)).mp
    (((Equiv.setCongr (core_refl W).symm).bijective.comp h).comp
      ((Equiv.setCongr (core_refl Y)).sumCongr (.setCongr (core_refl Z))).bijective)⟩
  rintro (x | x)
  · exact (toFun_ofObject φ x).symm
  · exact (toFun_ofObject ψ x).symm

theorem Map.eq_of_onSource {φ ψ : Map f Y'.refl Y.refl} (h : φ.onSource = ψ.onSource) :
    φ = ψ := by
  rw [← φ.ofObject_onSource, h, ψ.ofObject_onSource]

theorem Map.onTarget_eq (φ : Map f Y'.refl Y.refl) : φ.onTarget = φ.onSource :=
  (congrArg onTarget φ.ofObject_onSource).symm

end Refl

namespace Over

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {S'' S' S : Supermanifold.{u}} {g : Hom S'' S'} {f : Hom S' S}
  {A₀'' A₁'' : LineObject.Over I X S''} {A₀' A₁' A' : LineObject.Over I X S'}
  {A₀ A₁ A C₀ C₁ C D₀ D₁ D : LineObject.Over I X S} {B'' : Over A₀'' A₁''} {B' : Over A₀' A₁'}
  {B : Over A₀ A₁}

theorem Map.toMap_injective : Function.Injective (Map.toMap : Map f B' B → _) := by
  rintro ⟨φ, _, _⟩ ⟨_, _, _⟩ rfl
  rfl

/-- The composite of two maps. -/
def Map.comp (ψ : Map f B' B) (φ : Map g B'' B') : Map (f.comp g) B'' B :=
  ⟨ψ.toMap.comp φ.toMap, LineBordism.Map.isFibrewise_comp ψ.isFibrewise φ.isFibrewise,
    ψ.isOver.comp φ.isOver⟩

/-- The identity. -/
def Map.id (B : Over A₀ A₁) : Map (.id S) B B :=
  ⟨.id _, LineBordism.Map.isFibrewise_id _, Germ.isOver_id _ _⟩

/-- The flip, which changes the sign of odd functions. -/
def flip (B : Over A₀ A₁) : Map (parityHom S) B B :=
  ⟨B.toLineBordism.flip, isFibrewise_flip _, Germ.isOver_flip _ _⟩

theorem isOver_onSource {φ : LineBordism.Map f B'.toLineBordism B.toLineBordism}
    (h : φ.onFamily.IsOver B'.toTarget B.toTarget) : φ.onSource.germ.IsOver A₀'.2 A₀.2 :=
  .of_comp (φ.incoming_comp ▸ h.comp B'.isOver_incoming) B.isOver_incoming

theorem isOver_onTarget {φ : LineBordism.Map f B'.toLineBordism B.toLineBordism}
    (h : φ.onFamily.IsOver B'.toTarget B.toTarget) : φ.onTarget.germ.IsOver A₁'.2 A₁.2 :=
  .of_comp (φ.outgoing_comp ▸ h.comp B'.isOver_outgoing) B.isOver_outgoing

theorem isOver_ofObject {φ : LineObject.Map f A'.1 A.1} (h : φ.germ.IsOver A'.2 A.2) :
    (LineBordism.Map.ofObject φ).onFamily.IsOver A'.2 A.2 :=
  ((Germ.isOver_ofSubset _ (core_refl A.1).superset).comp h).comp
    (Germ.isOver_ofSubset _ (core_refl A'.1).subset)

/-- A map of objects over `X`. -/
def Map.ofObject (φ : LineObject.Map f A'.1 A.1) (h : φ.IsFibrewise) (h' : φ.germ.IsOver A'.2 A.2) :
    Map f (refl A') (refl A) :=
  ⟨.ofObject φ, LineBordism.Map.isFibrewise_ofObject h, isOver_ofObject h'⟩

/-- The map of the incoming objects. -/
def Map.source (φ : Map f B' B) : Map f (refl A₀') (refl A₀) :=
  .ofObject φ.onSource φ.isFibrewise.1 (isOver_onSource φ.isOver)

/-- The map of the outgoing objects. -/
def Map.target (φ : Map f B' B) : Map f (refl A₁') (refl A₁) :=
  .ofObject φ.onTarget φ.isFibrewise.2.1 (isOver_onTarget φ.isOver)

theorem Map.eq_of_onSource {φ ψ : Map f (refl A') (refl A)} (h : φ.onSource = ψ.onSource) : φ = ψ :=
  toMap_injective (LineBordism.Map.eq_of_onSource h)

theorem Map.source_eq (φ : Map f (refl A') (refl A)) : φ.source = φ :=
  eq_of_onSource rfl

theorem Map.target_eq (φ : Map f (refl A') (refl A)) : φ.target = φ :=
  eq_of_onSource φ.toMap.onTarget_eq

/-- A bordism over `X` is glued from the identity of its incoming object and itself. -/
def Gluing.reflLeft (B : Over A₀ A₁) : Gluing (refl A₀) B B :=
  ⟨_, _, isGluing_reflLeft B.toLineBordism,
    B.isOver_incoming.comp (Germ.isOver_ofSubset _ (core_refl A₀.1).subset), Germ.isOver_id _ _⟩

/-- A bordism over `X` is glued from itself and the identity of its outgoing object. -/
def Gluing.reflRight (B : Over A₀ A₁) : Gluing B (refl A₁) B :=
  ⟨_, _, isGluing_reflRight B.toLineBordism, Germ.isOver_id _ _,
    B.isOver_outgoing.comp (Germ.isOver_ofSubset _ (core_refl A₁.1).subset)⟩

/-- A disjoint union of objects over `X`. -/
def Union.ofObject (φ : LineObject.Map (.id S) A.1 D.1) (ψ : LineObject.Map (.id S) C.1 D.1)
    (h : φ.IsUnion ψ) (hφ : φ.germ.IsOver A.2 D.2) (hψ : ψ.germ.IsOver C.2 D.2) :
    Union (refl A) (refl C) (refl D) :=
  ⟨.ofObject φ, .ofObject ψ, LineBordism.Map.isUnion_ofObject h, isOver_ofObject hφ,
    isOver_ofObject hψ⟩

variable {C' : Over C₀ C₁} {D' : Over D₀ D₁}

/-- The disjoint union of the incoming objects. -/
def Union.source (w : Union B C' D') : Union (refl A₀) (refl C₀) (refl D₀) :=
  .ofObject _ _ w.isUnion.1 (isOver_onSource w.isOver_left) (isOver_onSource w.isOver_right)

/-- The disjoint union of the outgoing objects. -/
def Union.target (w : Union B C' D') : Union (refl A₁) (refl C₁) (refl D₁) :=
  .ofObject _ _ w.isUnion.2.1 (isOver_onTarget w.isOver_left) (isOver_onTarget w.isOver_right)

theorem Union.ext {w w' : Union B C' D'} (h : w.left = w'.left) (h' : w.right = w'.right) :
    w = w' := by
  cases w
  cases w'
  subst h h'
  rfl

theorem Union.source_eq (w : Union (refl A) (refl C) (refl D)) : w.source = w :=
  Union.ext (LineBordism.Map.eq_of_onSource rfl) (LineBordism.Map.eq_of_onSource rfl)

theorem Union.target_eq (w : Union (refl A) (refl C) (refl D)) : w.target = w :=
  Union.ext (LineBordism.Map.eq_of_onSource w.left.onTarget_eq)
    (LineBordism.Map.eq_of_onSource w.right.onTarget_eq)

theorem Gluing.eq_reflLeft {g : Gluing (refl A₀) B B} (h : g.second = .id _) : g = reflLeft B := by
  obtain ⟨k, l, hg, hk, hl⟩ := g
  subst h
  have e : k = (reflLeft B).first := (k.comp_ofSubset_comp_ofSubset (core_refl A₀.1).subset
    (core_refl A₀.1).superset).symm.trans (congrArg (Germ.comp · _) hg.2.1.1)
  subst e
  rfl

theorem Gluing.eq_reflRight {g : Gluing B (refl A₁) B} (h : g.first = .id _) : g = reflRight B := by
  obtain ⟨k, l, hg, hk, hl⟩ := g
  subst h
  have e : l = (reflRight B).second := (l.comp_ofSubset_comp_ofSubset (core_refl A₁.1).subset
    (core_refl A₁.1).superset).symm.trans (congrArg (Germ.comp · _) hg.2.1.2.1)
  subst e
  rfl

end Over

end Supermanifold.LineBordism

end
