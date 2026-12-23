import Canon.Other.Proofs.Category.CoendAlgebra
import Canon.Other.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.FactorizationHomology.PunctureInterval

/-!
# The quantum moment map of a punctured surface

On a surface with a puncture, carrying a disc once round the puncture is an automorphism of its
action on the distinguished object. Evaluated against the dual it gives a map from the coend algebra
to the moduli algebra of the punctured surface, its quantum moment map.

## Main definitions

* `Canon.MarkedInterval.JoinCoconeIso.loopIso`: the loop of the marked disc round a puncture.
* `Canon.MarkedInterval.JoinCoconeIso.momentComponent`: its component at an object.
* `Canon.MarkedInterval.BoundaryAction.IsQuantumMomentMap`: the quantum moment map.
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon.MarkedInterval

universe w v u uE vE uS

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1}

namespace JoinCoconeIso

variable {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {act : A ⥤ E ⥤ E} (T : JoinCoconeIso d.punctureInterval σ act)

/-- The loop of the marked disc round the puncture, as an automorphism of its action on the value at
a family of discs. -/
def loopIso {r : ℕ}
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a : A) (X : Fin r → A) : (act.obj a).obj (σ.value.obj e X) ≅ (act.obj a).obj (σ.value.obj e X) :=
  T.comparisonAt e a X ≪≫ σ.value.transport (d.punctureLoop e) (Fin.cons a X) ≪≫
    (T.comparisonAt e a X).symm

/-- The component at `V` of the quantum moment map, after `Vᘁ` and then `V` have acted at the
distinguished object: carry `V` once anticlockwise round the puncture, fuse the two and contract
them. -/
def momentComponent (V : A) [HasRightDual V] :
    (act.obj V).obj ((act.obj (Vᘁ : A)).obj σ.distinguished) ⟶ σ.distinguished :=
  (act.obj V).map (T.markedValue (Vᘁ : A)).hom ≫
    (T.loopIso d.punctureInterval.disc V (Fin.cons (Vᘁ : A) Fin.elim0)).hom ≫
    (act.obj V).map (T.markedValue (Vᘁ : A)).inv ≫
    (T.tensorIso (Vᘁ : A) V).hom ≫
    (act.map (ExactPairing.evaluation V (Vᘁ : A))).app σ.distinguished ≫
    T.unitIso.hom

end JoinCoconeIso

namespace BoundaryAction

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}

/-- An algebra map from the coend algebra to an algebra `B` is the quantum moment map of a
punctured surface: `B` is its moduli algebra and, evaluated on the distinguished object, the pair
of `V` lets `Vᘁ` act and then `V`, carries `V` once anticlockwise round the puncture, and contracts
the two.


-/
def IsQuantumMomentMap (T : d.punctureInterval.BoundaryAction σ) (B : Mon A) (F : CoendAlgebra A)
    (f : F.toMon ⟶ B) : Prop :=
  ∃ ev : (T.act.obj B.X).obj σ.distinguished ⟶ σ.distinguished, T.IsEvaluation B ev ∧
    ∀ (V : A) [HasRightDual V], (T.act.map (F.ι V ≫ f.hom)).app σ.distinguished ≫ ev =
      (T.insertion.tensorIso (Vᘁ : A) V).inv ≫ T.insertion.momentComponent V

end BoundaryAction

end Canon.MarkedInterval

end
