import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Transformations
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Diagrams of cocones as cocones of diagrams

A diagram of cocones on a surface with values in `E` is a cocone with values in the diagrams in
`E`, formed at each index separately.

## Main definitions

* `Canon.DiscCocone.ofDiagram`
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u uM uE vE uJ vJ

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {M : Type uM}
  [TopologicalSpace M] {o : SurfaceOrientation M} {E : Type uE} [Category.{vE} E] [Preadditive E]
  [Linear k E] {J : Type uJ} [Category.{vJ} J] (F : J ⥤ DiscCoconeCat k A E o)

namespace DiscCocone

/-- The values of a diagram of cocones at a number of discs, as a diagram. -/
def valueDiagram (r : ℕ) : J ⥤ FundamentalGroupoid (DiscEmbeddings o r) ⥤ (Fin r → A) ⥤ E where
  obj j := (F.obj j).cocone.value r
  map t := (F.map t).app r
  map_id j := by rw [F.map_id]; rfl
  map_comp s t := by rw [F.map_comp]; rfl

/-- The diagrams of values of a diagram of cocones. -/
abbrev diagramValue : DiscValue A (J ⥤ E) o :=
  fun r => (valueDiagram F r).flip ⋙ flipFunctor _ _ _

/-- Renumbering of diagrams of values. -/
def diagramRelabel {r : ℕ} (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ diagramValue F r ⋙
      (Functor.whiskeringLeft _ _ (J ⥤ E)).obj (DiscTuple.relabel A τ) ≅ diagramValue F r :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => NatIso.ofComponents (fun j => (((F.obj j).cocone.relabel τ).app e).app X)
        fun t => (NatTrans.congr_app (NatTrans.congr_app ((F.map t).relabel_comm τ) e) X).symm)
      fun f => by
        ext j
        exact ((((F.obj j).cocone.relabel τ).hom.app e).naturality f))
    fun p => by
      ext X j
      exact NatTrans.congr_app (((F.obj j).cocone.relabel τ).hom.naturality p) X

/-- Splitting of diagrams of values. -/
def diagramFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ diagramValue F (r + 2) ≅
      diagramValue F (r + 1) ⋙ (Functor.whiskeringLeft _ _ (J ⥤ E)).obj (DiscTuple.merge A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => NatIso.ofComponents (fun j => (((F.obj j).cocone.fuse r).app e).app X)
        fun t => (NatTrans.congr_app (NatTrans.congr_app ((F.map t).fuse_comm r) e) X).symm)
      fun f => by
        ext j
        exact ((((F.obj j).cocone.fuse r).hom.app e).naturality f))
    fun p => by
      ext X j
      exact NatTrans.congr_app (((F.obj j).cocone.fuse r).hom.naturality p) X

/-- Forgetting in diagrams of values. -/
def diagramUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ diagramValue F r ≅
      diagramValue F (r + 1) ⋙ (Functor.whiskeringLeft _ _ (J ⥤ E)).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents
      (fun X => NatIso.ofComponents (fun j => (((F.obj j).cocone.unit r).app e).app X)
        fun t => (NatTrans.congr_app (NatTrans.congr_app ((F.map t).unit_comm r) e) X).symm)
      fun f => by
        ext j
        exact ((((F.obj j).cocone.unit r).hom.app e).naturality f))
    fun p => by
      ext X j
      exact NatTrans.congr_app (((F.obj j).cocone.unit r).hom.naturality p) X

variable {r : ℕ}

/-- An isomorphism of diagrams of values has a given component at an index. -/
structure HasComponent {P Q : J ⥤ E} (f : P ≅ Q) (j : J) (g : P.obj j ≅ Q.obj j) : Prop where
  /-- The component is the given one. -/
  eq : f.hom.app j = g.hom

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Preadditive E] in
theorem HasComponent.trans {P Q R : J ⥤ E} {f : P ≅ Q} {g : Q ≅ R} {j : J}
    {f' : P.obj j ≅ Q.obj j} {g' : Q.obj j ≅ R.obj j} (hf : HasComponent f j f')
    (hg : HasComponent g j g') : HasComponent (f ≪≫ g) j (f' ≪≫ g') :=
  ⟨by simp [hf.eq, hg.eq]⟩

namespace HasComponent

variable {F} {j : J} {e e' : DiscEmbeddings o r} {X X' : Fin r → A}

theorem cast {he : e = e'} {hX : X = X'} :
    HasComponent (DiscValue.cast (diagramValue F) he hX) j
      ((F.obj j).cocone.value.cast he hX) := by
  subst he hX
  exact ⟨rfl⟩

theorem mapIso {f : X ≅ X'} : HasComponent (DiscValue.mapIso (diagramValue F) e f) j
    ((F.obj j).cocone.value.mapIso e f) :=
  ⟨rfl⟩

theorem motion {s : ℕ} {m : DiscMotion s r} {x y : DiscEmbeddings o s}
    {hx : (m.config 0).precomp e = x} {hy : (m.config 1).precomp e = y} {T : Fin s → A} :
    HasComponent (DiscValue.transportMotion (diagramValue F) m e hx hy T) j
      ((F.obj j).cocone.value.transportMotion m e hx hy T) :=
  ⟨rfl⟩

theorem relabel {τ : Equiv.Perm (Fin r)} :
    HasComponent (DiscValue.relabelAt (diagramRelabel F τ) e X) j
      (DiscValue.relabelAt ((F.obj j).cocone.relabel τ) e X) :=
  ⟨rfl⟩

theorem fuse {d : DiscEmbeddings o (r + 1)} {T : Fin (r + 2) → A} :
    HasComponent (DiscValue.fuseAt (diagramFuse F) d T) j
      (DiscValue.fuseAt (F.obj j).cocone.fuse d T) :=
  ⟨rfl⟩

theorem unit {d : DiscEmbeddings o (r + 1)} : HasComponent
    (DiscValue.unitAt (diagramUnit F) d X) j (DiscValue.unitAt (F.obj j).cocone.unit d X) :=
  ⟨rfl⟩

end HasComponent

omit [Preadditive E] in
theorem eq_of_hasComponent {P Q : J ⥤ E} {f f' : P ≅ Q}
    (g g' : ∀ j, P.obj j ≅ Q.obj j) (hg : ∀ j, g j = g' j)
    (h : ∀ j, HasComponent f j (g j)) (h' : ∀ j, HasComponent f' j (g' j)) : f = f' :=
  Iso.ext (NatTrans.ext (funext fun j =>
    (h j).eq.trans ((congrArg Iso.hom (hg j)).trans (h' j).eq.symm)))

/-- A diagram of cocones, as a cocone with values in diagrams. -/
def ofDiagram : DiscCocone k A (J ⥤ E) o where
  value := diagramValue F
  relabel := diagramRelabel F
  fuse := diagramFuse F
  unit := diagramUnit F
  preservesColimits e X i := preservesColimits_of_evaluation _ fun j =>
    (F.obj j).cocone.preservesColimits e X i
  additive e X i :=
    { map_add := fun {a b f g} => by
        ext j
        have := (F.obj j).cocone.additive e X i
        exact Functor.map_add (DiscTuple.update X i ⋙ ((F.obj j).cocone.value _).obj ⟨e⟩) }
  linear e X i :=
    { map_smul := fun {a b} f c => by
        ext j
        have := (F.obj j).cocone.additive e X i
        have := (F.obj j).cocone.linear e X i
        exact Functor.map_smul (R := k)
          (F := DiscTuple.update X i ⋙ ((F.obj j).cocone.value _).obj ⟨e⟩) c f }
  relabel_one e X := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.relabel_one e X)
    (fun _ => .relabel)
    fun _ => .cast
  relabel_mul τ τ' e X := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.relabel_mul τ τ' e X)
    (fun _ => .relabel)
    fun _ => .trans .cast (.trans .relabel .relabel)
  fuse_relabel τ e X := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_relabel τ e X)
    (fun _ => .trans .relabel .fuse)
    fun _ => .trans .cast (.trans .fuse (.trans .cast .relabel))
  unit_relabel τ e X := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.unit_relabel τ e X)
    (fun _ => .trans .relabel .unit)
    fun _ => .trans .cast (.trans .unit (.trans .cast .relabel))
  fuse_fuse e a b c d T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_fuse e a b c d T)
    (fun _ => .trans .fuse (.trans .cast (.trans .relabel .fuse)))
    fun _ => .trans .cast (.trans .relabel (.trans .fuse (.trans .cast (.trans .relabel
      (.trans .fuse (.trans .cast .relabel))))))
  unit_unit e T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.unit_unit e T)
    (fun _ => .trans .unit .unit)
    fun _ => .trans .cast (.trans .unit (.trans .unit (.trans .cast .relabel)))
  fuse_unit e a b T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_unit e a b T)
    (fun _ => .trans .fuse (.trans .unit (.trans .cast .relabel)))
    fun _ => .trans .cast (.trans .relabel (.trans .unit (.trans .cast (.trans .relabel .fuse))))
  fuse_assoc e a b c T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_assoc e a b c T)
    (fun _ => .trans .fuse (.trans .fuse .mapIso))
    fun _ => .trans .motion (.trans .cast (.trans .relabel (.trans .fuse
      (.trans .cast (.trans .relabel .fuse)))))
  fuse_unit_left e a T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_unit_left e a T)
    (fun _ => .trans .unit (.trans .fuse .mapIso))
    fun _ => .motion
  fuse_unit_right e a T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_unit_right e a T)
    (fun _ => .trans .unit (.trans .cast (.trans .relabel (.trans .fuse .mapIso))))
    fun _ => .motion
  fuse_braiding e a b T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.fuse_braiding e a b T)
    (fun _ => .trans .fuse .mapIso)
    fun _ => .trans .motion (.trans .cast (.trans .relabel .fuse))
  turn_twist e a T := eq_of_hasComponent _ _ (fun j => (F.obj j).cocone.turn_twist e a T)
    (fun _ => .motion)
    fun _ => .mapIso

end DiscCocone

end Canon

end
