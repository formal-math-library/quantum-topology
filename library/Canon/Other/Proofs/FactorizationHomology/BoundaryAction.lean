import Canon.Other.Proofs.Category.CocontinuousLinear
import Canon.Other.Proofs.FactorizationHomology.Balanced
import Canon.Other.Proofs.FactorizationHomology.MarkedInterval
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The action of the coefficients at the marked interval, and the moduli algebra

The coefficient category acts on a cocone on a surface with a marked interval, such as the surface
of a gluing pattern, by putting a labelled disc at the marked interval and pushing the other discs
away from it. The moduli algebra is the
algebra of internal endomorphisms of the distinguished object for this action.
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe w v u vE uE uS

namespace DiscTuple

variable (A : Type u) [Category.{v} A]

/-- An entry put before a tuple. -/
def prepend (r : ℕ) : A ⥤ (Fin r → A) ⥤ (Fin (r + 1) → A) where
  obj a :=
    { obj := fun X => Fin.cons a X
      map := fun {_ _} f i => Fin.cases (𝟙 a) (fun j => f j) i
      map_id := fun X => by funext i; induction i using Fin.cases <;> rfl
      map_comp := fun f g => by
        funext i
        induction i using Fin.cases with
        | zero => exact (Category.comp_id _).symm
        | succ i => rfl }
  map {a b} f :=
    { app := fun X i => Fin.cases f (fun j => 𝟙 (X j)) i
      naturality := fun X Y g => by
        funext i
        induction i using Fin.cases with
        | zero => exact (Category.id_comp f).trans (Category.comp_id f).symm
        | succ i => exact (Category.comp_id (g i)).trans (Category.id_comp (g i)).symm }
  map_id a := by ext X i; induction i using Fin.cases <;> rfl
  map_comp f g := by
    ext X i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (Category.comp_id _).symm

omit [Category.{v} A] in
theorem cons_fixFirst {r : ℕ} (a : A) (τ : Equiv.Perm (Fin r)) (X : Fin r → A) :
    (Fin.cons a (X ∘ τ) : Fin (r + 1) → A) = Fin.cons a X ∘ fixFirst τ :=
  funext (Fin.cases rfl fun i => by simp)

end DiscTuple

/-- The marked interval of the surface of a gluing pattern: the marked disc at the interval on the
right of all places and the push of the surface off it upwards, which keeps the left half of the
disc off the right half.


-/
def GluingPattern.markedInterval {n : ℕ} (P : GluingPattern n) : MarkedInterval P.orientation :=
  ⟨P.markedPush, P.markedPush_halves_ne, P.markedPush_push_ne⟩

namespace MarkedInterval

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {S : Type uS}
  [TopologicalSpace S] {o : SurfaceOrientation S}

section Comparison

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]

/-- An isomorphism of disc cocones, natural in the acting object `a`, from `σ` followed by `F a` to
`σ` with the marked disc, labelled `a`, adjoined to the family pushed away from it: natural in the
labels and in isotopies, and compatible with renumbering, splitting and forgetting. -/
structure JoinCoconeIso (I : MarkedInterval o) (σ : DiscCocone k A E o) (F : A ⥤ E ⥤ E) where
  /-- `F` on the value at a family of discs puts the marked disc next to the family pushed away. -/
  comparison : ∀ r,
    F ⋙ Functor.whiskeringRight (Fin r → A) E E ⋙
        (Functor.whiskeringLeft _ _ _).obj (σ.value r) ≅
      DiscTuple.prepend A r ⋙ Functor.whiskeringLeft _ _ E ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (FundamentalGroupoid.map (I.join r) ⋙ σ.value (r + 1))
  comparison_relabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o r)
    (a : A) (X : Fin r → A),
    (F.obj a).mapIso (DiscValue.relabelAt (σ.relabel τ) e X) ≪≫
        (((comparison r).app a).app ⟨e⟩).app X =
      (((comparison r).app a).app ⟨(DiscConfiguration.relabel τ).precomp e⟩).app (X ∘ τ) ≪≫
        σ.value.cast (I.join_relabel τ e) (DiscTuple.cons_fixFirst A a τ X) ≪≫
        DiscValue.relabelAt (σ.relabel (fixFirst τ)) _ (Fin.cons a X)
  comparison_fuse : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a b c : A)
    (T : Fin r → A),
    (F.obj a).mapIso (DiscValue.fuseAt σ.fuse e (Fin.cons b (Fin.cons c T))) ≪≫
        (((comparison (r + 1)).app a).app ⟨e⟩).app (Fin.cons (b ⊗ c) T) =
      (((comparison (r + 2)).app a).app ⟨(DiscConfiguration.pair r).precomp e⟩).app
          (Fin.cons b (Fin.cons c T)) ≪≫
        σ.value.cast (I.join_pair e)
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
          (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (σ.relabel (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt σ.fuse _ _ ≪≫
        σ.value.cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (b ⊗ c) T))
  comparison_unit : ∀ {r : ℕ} (e : DiscEmbeddings o (r + 1)) (a : A) (X : Fin r → A),
    (F.obj a).mapIso (DiscValue.unitAt σ.unit e X) ≪≫
        (((comparison (r + 1)).app a).app ⟨e⟩).app (Fin.cons (𝟙_ A) X) =
      (((comparison r).app a).app ⟨(DiscConfiguration.drop r).precomp e⟩).app X ≪≫
        σ.value.cast (I.join_drop e) rfl ≪≫
        DiscValue.unitAt σ.unit _ (Fin.cons a X) ≪≫
        σ.value.cast rfl (X' := Fin.cons a (Fin.cons (𝟙_ A) X) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons a (Fin.cons (𝟙_ A) X))

namespace JoinCoconeIso

variable {I : MarkedInterval o} {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E}
  (T : JoinCoconeIso I σ act)

/-- The comparison at one family of discs. -/
def comparisonAt {r : ℕ} (e : DiscEmbeddings o r) (a : A) (X : Fin r → A) :
    (act.obj a).obj (σ.value.obj e X) ≅
      σ.value.obj (I.join r e) (Fin.cons a X) :=
  (((T.comparison r).app a).app ⟨e⟩).app X

/-- An object acting on the distinguished object is the marked disc labelled by it. -/
def markedValue (a : A) : (act.obj a).obj σ.distinguished ≅
    σ.value.obj I.disc (Fin.cons a Fin.elim0) :=
  T.comparisonAt _ a _ ≪≫ σ.value.cast (I.join_zero_discs _) rfl

/-- The unit acts trivially on the distinguished object. -/
def unitIso : (act.obj (𝟙_ A)).obj σ.distinguished ≅ σ.distinguished :=
  T.markedValue (𝟙_ A) ≪≫ (DiscValue.unitAt σ.unit I.disc Fin.elim0).symm ≪≫
    σ.value.cast (DiscEmbeddings.ext fun i => i.elim0) rfl

/-- Acting by `a` and then by `b` on the value at a family of discs is acting by `a ⊗ b`: the disc
of `a` slides down from above the marked disc to the left half of it, beside the family. -/
def assocIso {r : ℕ} (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    (act.obj b).obj ((act.obj a).obj (σ.value.obj e X)) ≅
      (act.obj (a ⊗ b)).obj (σ.value.obj e X) :=
  (act.obj b).mapIso (T.comparisonAt e a X) ≪≫
    T.comparisonAt _ b _ ≪≫
    (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons b (Fin.cons a X))).symm ≪≫
    σ.value.cast rfl (DiscTuple.cons_swapFirst a b X).symm ≪≫
    (σ.value.transport (I.motionAt e) _).symm ≪≫
    DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b X)) ≪≫
    (T.comparisonAt e (a ⊗ b) X).symm

/-- Acting by `a` and then by `b` on the distinguished object is acting by `a ⊗ b`: the disc of `a`
slides down, from above the marked disc to the left half of it. -/
def tensorIso (a b : A) :
    (act.obj b).obj ((act.obj a).obj σ.distinguished) ≅
      (act.obj (a ⊗ b)).obj σ.distinguished :=
  (act.obj b).mapIso (T.markedValue a) ≪≫
    T.comparisonAt I.disc b _ ≪≫
    (DiscValue.relabelAt (σ.relabel (swapFirst 0)) _ (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
    σ.value.cast rfl (DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
    (σ.value.transport I.motion _).symm ≪≫
    DiscValue.fuseAt σ.fuse I.disc (Fin.cons a (Fin.cons b Fin.elim0)) ≪≫
    (T.markedValue (a ⊗ b)).symm

end JoinCoconeIso

end Comparison

section Action

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] {σ : DiscCocone k A E o}

attribute [local instance] endofunctorMonoidalCategory

/-- The action of the coefficients on a cocone on an oriented surface by a marked interval, such as
that of a gluing pattern: a module structure, that is a monoidal functor to the endofunctors with
composition, linear and preserving colimits in each variable, which takes the value at a family of
discs to the value at the family pushed off the marking together with the marked disc, labelled by
the acting object. Its associativity isomorphism at a family of discs slides the disc of the first
object down beside that of the second and fuses the two, and its unit forgets an empty disc.


-/
structure BoundaryAction (I : MarkedInterval o) (σ : DiscCocone k A E o) where
  /-- The functor by which an object acts. -/
  act : A ⥤ E ⥤ E
  /-- It is linear and preserves colimits in each variable. -/
  colinear : IsCocontinuousBilinear k act
  /-- The action puts the marked disc next to a family pushed away. -/
  insertion : JoinCoconeIso I σ act
  /-- The module structure. -/
  monoidal : act.Monoidal
  μ_value : ∀ {r : ℕ} (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A),
    (Functor.LaxMonoidal.μ act a b).app (σ.value.obj e X) = (insertion.assocIso e a b X).hom
  ε_distinguished :
    (Functor.LaxMonoidal.ε act).app σ.distinguished = insertion.unitIso.inv

namespace BoundaryAction

variable {I : MarkedInterval o} (T : BoundaryAction I σ)

/-- With `ev`, the algebra `B` represents the maps to the distinguished object from an object
acting on it, its unit is evaluated as the identity, and its product as one evaluation after the
other, the left factor first.


-/
def IsEvaluation (B : Mon A)
    (ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished) : Prop :=
  (∀ c : A, Function.Bijective fun f : c ⟶ B.X => (T.act.map f).app σ.distinguished ≫ ev) ∧
    (T.act.map η[B.X]).app σ.distinguished ≫ ev = T.insertion.unitIso.hom ∧
    (T.act.map μ[B.X]).app σ.distinguished ≫ ev =
      (T.insertion.tensorIso B.X B.X).inv ≫ (T.act.obj B.X).map ev ≫ ev

/-- An algebra `B` is the moduli algebra, the algebra of internal endomorphisms of the distinguished
object: with an evaluation it represents the maps to the distinguished object from an object acting
on it, its unit is evaluated as the identity, and its product as one evaluation after the other.


-/
def IsModuliAlgebra (B : Mon A) : Prop :=
  ∃ ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished, T.IsEvaluation B ev

end BoundaryAction

end Action

end MarkedInterval

end Canon

end
