import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ReductiveModuleSquare
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourComparisons

/-!
# The square of colours that act in turn

Colours that go to one colour act on the module in turn.  The chains of this operation are the pairs
of a chain by which the one colour acts, and of a chain of the colours on the disc of its label with
the same first and last bundle.  If the one colour is kept, objects correspond along two opposite
sides of this square of operations.

## Main results

* `SatakeTheory.MainEquivalence.isObjectPullback_of_isEquivalence`: squares of operations with
  opposite sides along which objects correspond.
* `SatakeTheory.MainEquivalence.objectsCorrespond_of_reductive`: objects correspond below positions
  that are kept.
* `SatakeTheory.MainEquivalence.isObjectPullback_joined`: the square of colours that act in turn.
-/

universe u v

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  LanglandsStatement.HeckeActionOperad
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq)

noncomputable section

namespace SatakeTheory.MainEquivalence

section General

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {x y u' v' : B} {e : x ⟶ y} {f : x ⟶ u'} {e' : u' ⟶ v'} {f' : y ⟶ v'}

/-- **Squares of operations with opposite sides along which objects correspond** are pullbacks of
objects. -/
theorem isObjectPullback_of_isEquivalence (hsq : f ≫ e' = e ≫ f')
    (he : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac e) R)).IsEquivalence)
    (he' : ∀ R : CommAlgCat.{u} k, IsReduced R → (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (operationTransport p hlift hfac e') R)).IsEquivalence) :
    IsObjectPullback p e f e' f' where
  exists_obj {R} hR U Y V ψu ψy hu hy := by
    have := he R hR
    have := he' R hR
    obtain ⟨A, φy, hφy⟩ := exists_source_of_essSurj hlift hfac e
      (IsHomLift.domain_eq p (Prod.mkHom f' (𝟙 R) : (y, R) ⟶ (v', R)) ψy)
    obtain ⟨φu, ⟨hφu, h⟩, -⟩ := existsUnique_lift_of_fullyFaithful hlift hfac f e' ψu (φy ≫ ψy) hu
      (hsq ▸ isHomLift_comp_mkHom φy ψy hφy hy)
    exact ⟨A, φu, φy, hφu, hφy, h⟩
  existsUnique_hom {R} hR A A' U Y V φu φy ψu ψy m n hφu hφy hψu hψy h hm hn h' := by
    have := he R hR
    have := he' R hR
    obtain ⟨c, ⟨hc, hcn⟩, hu⟩ := existsUnique_lift_of_fullyFaithful hlift hfac (𝟙 x) e φy n hφy
      ((Category.id_comp e).symm ▸ hn)
    refine ⟨c, ⟨hc, ?_, hcn⟩, fun c' h => hu c' ⟨h.1, h.2.2⟩⟩
    refine (existsUnique_lift_of_fullyFaithful hlift hfac f e' ψu (m ≫ ψu) hψu
      (isHomLift_comp_mkHom m ψu hm hψu)).unique
        ⟨Category.id_comp f ▸ isHomLift_comp_mkHom c φu hc hφu, ?_⟩ ⟨hm, rfl⟩
    rw [Category.assoc, h, ← Category.assoc, hcn, h']

end General

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH

/-- **Objects correspond below kept positions** for a connected reductive group. -/
theorem objectsCorrespond_of_reductive (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) {g : b ⟶ z} {w : a ⟶ z}
    (r : Fin (toFinPtd.obj z).card)
    (hbelow : ∀ d, InfinityCat.positionMap toFinPtd g d = some r → HeckeSteps.IsKeptPosition h d)
    (f : (⟨a, z, w, r⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩) (hpre : f.pre = h)
    (hpost : f.post = 𝟙 z) : ObjectsCorrespond χ hχ hG f := by
  have hL := (leftFibrations_chains (X := X) hH).1
  exact objectsCorrespond_below χ hχ (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (invertible_runDet_chainPoint (X := X) hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h)
    (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h') hG h r hbelow f hpre hpost

/-- **The chains by which colours act in turn** are the chains by which their product acts, with a
chain of the colours on the disc of its label. -/
theorem isObjectPullback_joined {C : FactorisationOperad.{u + 1}} {n : ℕ}
    (s : C ⟶ (heckeObject n).points) :
    IsObjectPullback (HeckeChain.toBase χ hχ) (ModuleOperation.toOperation.map (toOneStep s))
      (toJoined s) (toOutput (joinedColours s).hom (joinedColours s).root)
      (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl) := by
  let h := PlainOperator.toHecke.map (PlainOperator.besideModule.map s)
  have hothers : ∀ d', d' ≠ Fin.castAdd _ (0 : Fin 1) → HeckeSteps.IsKeptPosition h d' := by
    intro d' hd
    induction d' using Fin.addCases with
    | left a => exact absurd (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a 0)) hd
    | right b =>
      obtain rfl := Subsingleton.elim (α := Fin 1) b (Fin.last _)
      exact (HeckeSteps.isKeptPosition_module h).2
        ⟨fun _ => rfl, fun a => Fin.elim0 a, Function.bijective_id⟩
  by_cases hk : HeckeSteps.IsKeptPosition h (Fin.castAdd _ (0 : Fin 1))
  · have hG := (leftFibrations_chains (X := X) hH).2 L χ hχ
    have hall : ∀ d', HeckeSteps.IsKeptPosition h d' := fun d' => by
      by_cases hd : d' = Fin.castAdd _ (0 : Fin 1)
      · exact hd ▸ hk
      · exact hothers d' hd
    exact isObjectPullback_of_isEquivalence (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG)
      (Operation.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
      (objectsCorrespond_of_reductive hH χ hχ hG h _ (fun d _ => hall d) _ rfl rfl)
      (objectsCorrespond_of_reductive hH χ hχ hG h _ (fun d _ => hall d) _ rfl rfl)
  · exact isObjectPullback_module_of_reductive hH χ hχ h (heckeMap n) (Fin.castAdd _ (0 : Fin 1))
      (toActingColour (heckeMap n) (i := (0 : Fin 1)) rfl).map_root hk (fun d' _ => hothers d')
      _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl

end SatakeTheory.MainEquivalence

end
