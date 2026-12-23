import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.IdleRoots
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.StepSigns

/-!
# Idle chains with roots and chosen roots

A family of idle chains with natural roots of square one is, where the chains have chosen roots with
the same property, the family of these.

## Main results

* `SatakeTheory.nonempty_pointChains`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι restrictPointsLift)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel (chainsOver)

namespace SatakeTheory

/-- Morphisms with an identity below lift identities. -/
theorem isHomLift_id_of_map_eq {A B C : Type*} [Category* A] [Category* B] [Category* C] {p : A ⥤ B}
    (q : B ⥤ C) {a b : A} {φ : a ⟶ b} {e : p.obj a = p.obj b} (h : p.map φ = eqToHom e) {R : C}
    (ha : (p ⋙ q).obj a = R) (hb : (p ⋙ q).obj b = R) : (p ⋙ q).IsHomLift (𝟙 R) φ :=
  IsHomLift.of_fac' _ _ _ ha hb ((congrArg q.map h).trans (by simp [eqToHom_map]))

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {ρ : FactorisationOperation.{u + 1}}
  (hG : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}, (A ⟶ B) → IsInputPart ρ B.operation →
    G A → G B) {Z : ClassicalPrestack k} (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory)

/-- The points whose chain has a property. -/
@[reducible] def pointsWith : ClassicalPrestack k :=
  restrictPoints Z (fun z => G (K.obj z).1.chain) fun f => chain_of_hom hL hG (K.map f)

/-- They are points. -/
@[reducible] def pointsWithι : (pointsWith hL hG K).toBasedCategory ⥤ᵇ Z.toBasedCategory :=
  restrictPointsι Z (fun z => G (K.obj z).1.chain) fun f => chain_of_hom hL hG (K.map f)

/-- Their chains. -/
@[reducible]
def pointChains : (pointsWith hL hG K).toBasedCategory ⥤ᵇ (chainsWith hG).toBasedCategory :=
  restrictPointsLift (X := chainsOver k H X ρ) (hP := fun {_ b} φ => hG φ.1 (.inl b.2))
    ((pointsWithι hL hG K).comp (K.comp (forgetRoots (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) chainBase_exists_lift chainBase_existsUnique_factor
        ρ))) fun z => z.property

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  (hκ : κ ⋙ RootedChainPoint.toChain k H X = G.ι)
  [Subsingleton (RootSet ρ)] [Nonempty (RootSet ρ)]

include hH in
/-- **Idle chains with roots of square one** are those with the chosen roots. -/
theorem nonempty_pointChains (a : IdleRoots (K.toFunctor ⋙ Functor.Fiber.fiberInclusion))
    (b : IdleRoots (((pointChains hL hG K).toFunctor ⋙ chainWith hG) ⋙ κ)) :
    Nonempty ((pointsWithι hL hG K).comp K ⟶ (pointChains hL hG K).comp (addRoots hL hG hκ)) := by
  let ι := pointsWithι hL hG K
  let T := (pointChains hL hG K).toFunctor ⋙ chainWith hG
  let a' : IdleRoots ((ι.comp K).toFunctor ⋙ Functor.Fiber.fiberInclusion) :=
    ⟨fun z => a.generators (ι.obj z), fun φ => a.isMap (ι.map φ)⟩
  have h₁ (y : (localFibre hL ρ).obj) : Subsingleton (RootSet y.1.chain.operation) := by
    rw [show y.1.chain.operation = ρ from y.2]
    infer_instance
  have h₂ (y : (localFibre hL ρ).obj) : Nonempty (RootSet y.1.chain.operation) := by
    rw [show y.1.chain.operation = ρ from y.2]
    infer_instance
  obtain ⟨β, hβ⟩ := a'.exists_natTrans hH b (fun z => h₁ _)
    (fun z => h₁ ((addRoots hL hG hκ).obj ((pointChains hL hG K).obj z)))
    (fun z => h₂ ((addRoots hL hG hκ).obj ((pointChains hL hG K).obj z)))
    (Functor.whiskerLeft T (eqToHom hκ.symm))
  have hβ' (z) : (RootedChainPoint.toChain k H X).map (β.app z) =
      eqToHom (congrArg (fun F => F.obj (T.obj z)) hκ.symm) :=
    (congrArg (fun α => α.app z) hβ).trans (eqToHom_app _ _)
  exact ⟨{ app z := ⟨β.app z, isHomLift_id_of_map_eq (chainBase k H X ⋙ CategoryTheory.Prod.fst _ _)
             (hβ' z) (K.obj z.obj).2
               ((addRoots hL hG hκ).obj ((pointChains hL hG K).obj z)).2⟩
           naturality _ _ φ := Functor.Fiber.hom_ext (β.naturality φ)
           isHomLift' z := IsHomLift.of_fac' _ _ _ (((pointsWithι hL hG K).comp K).w_obj z)
             (((pointChains hL hG K).comp (addRoots hL hG hκ)).w_obj z)
               ((congrArg (chainBase k H X ⋙ CategoryTheory.Prod.snd _ _).map (hβ' z)).trans
                 ((eqToHom_map _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
                   (eqToHom_trans _ _)).symm)) }⟩

end SatakeTheory

end
