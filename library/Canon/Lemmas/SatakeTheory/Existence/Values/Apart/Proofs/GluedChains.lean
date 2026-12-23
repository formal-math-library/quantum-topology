import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.FirstLabels

/-!
# Chains with a frame from their parts

Chains with a frame over the parts of the inputs of an operation without order, whose labelled
points are those of one tuple that are disjoint for different clusters, come from a chain with a
frame over the operation.

## Main results

* `SatakeTheory.LocalHecke.exists_hom_of_parts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (colour heckeInputs labelMap labelMap_comp
  labelMap_id Label)

namespace SatakeTheory.LocalHecke

open Factorisation (IsInputPart)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {ρ : FactorisationOperation.{u + 1}} (hρ : IsParallel ρ)

omit [IsAlgClosed k] [CharZero k] in
/-- Maps over a map of operations and an identity of algebras. -/
theorem isMapOver_of_isHomLift {C : Type (u + 1)} [Category.{u} C]
    {p : C ⥤ OperationWithAlgebra k} {σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    {R : CommAlgCat.{u} k} {a b : C} {m : a ⟶ b}
    (h : p.IsHomLift ((f, 𝟙 R) : ((ρ, R) : OperationWithAlgebra k) ⟶ (σ, R)) m) :
    IsMapOver p f m := by
  let w : ((ρ, R) : OperationWithAlgebra k) ⟶ (σ, R) := (f, 𝟙 R)
  have ha := IsHomLift.domain_eq p w m
  have hb := IsHomLift.codomain_eq p w m
  exact ⟨congrArg Prod.fst ha, congrArg Prod.fst hb,
    (congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm,
    (IsHomLift.fac' p w m).trans (Prod.ext (by simp [w]) (by simp [w]))⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The points of a chain over an operation. -/
theorem point_labelMap_eqToHom (b : (localFibre hL ρ).obj) (i : Label b.1.chain.operation) :
    (labelledPoints hL ρ).point (labelMap (eqToHom b.2.symm) i) b = b.1.chain.points i := by
  obtain ⟨B, rfl⟩ := b
  exact congrArg B.chain.points ((congrArg (labelMap _) (labelMap_id i)).trans (labelMap_id i))

variable {σ : heckeInputs ρ → FactorisationOperation.{u + 1}} {f : ∀ a, ρ ⟶ σ a}
  (hf : ∀ a, IsInputPart (f a) a.1) {R : CommAlgCat.{u} k}

include hL hH hρ hf in
/-- **Chains over the parts with the points of one disjoint tuple** come from one chain. -/
theorem exists_chain_of_disjoint (Y : ∀ a, Functor.Fiber (RootedChainPoint.toBase k H X) (σ a, R))
    (hY : Factorisation.HasPointsOfTuple R f Y) :
    ∃ (b : (localFibre hL ρ).obj) (_ : (localFibre hL ρ).p.obj b = R) (m : ∀ a, b.1 ⟶ (Y a).1),
      ∀ a, IsMapOver (RootedChainPoint.toBase k H X) (f a) (m a) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have := Factorisation.essSurj_partsFunctor hρ.not_precedes f hf R
    (exists_isHomLift_of_leftFibrations hL)
    (fun {_ _} φ _ => existsUnique_factor_of_leftFibrations hL φ)
    (invertible_runDet_chainPoint (X := X) hH) (fun {_ _} g {_ _} h => exists_runPushMap hH g h)
    (fun Q {_ _ _} h => RunMul.exists_bijective_runCompositeMap hH Q h)
    (fun Q {_ _ _ _ _ _} h₁₂ h h₂₃ h' {_ _ _ _ _ _} =>
      RunMul.isRunComposite_assoc hH Q h₁₂ h h₂₃ h')
    (fun Q {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap Q hH h h')
  obtain ⟨A, ⟨i⟩⟩ := this.mem_essImage ⟨Y, hY⟩
  have hlift := exists_isHomLift_of_leftFibrations hL
  let ψ (a) : Factorisation.transportObj hlift (Factorisation.partMap f R a) A ⟶ Y a := i.hom.hom a
  refine ⟨⟨A.1, congrArg Prod.fst A.2⟩, congrArg Prod.snd A.2, fun a =>
    Factorisation.transportMap hlift (Factorisation.partMap f R a) A ≫ (ψ a).1, fun a =>
      isMapOver_of_isHomLift (R := R) ?_⟩
  have := Factorisation.isHomLift_transportMap hlift (Factorisation.partMap f R a) A
  have := (ψ a).2
  exact IsHomLift.comp_lift_id_right (RootedChainPoint.toBase k H X) (Factorisation.partMap f R a)
    _ _

include hH hf in
/-- **Chains with a frame over the parts with the points of one disjoint tuple** come from one. -/
theorem exists_hom_of_parts (hσ : ∀ a, IsParallel (σ a)) (y : ∀ a, (firstChains hL (hσ a)).obj)
    (e : ∀ a, (firstChains hL (hσ a)).p.obj (y a) = R) {x : Label ρ → (testScheme R ⟶ X)}
    (hx : IsClusterDisjoint X (colour ρ) x)
    (hy : ∀ a i, (firstLabels hL (hσ a)).point i (y a) ≍ x (labelMap (f a) i)) :
    ∃ (b : (firstChains hL hρ).obj) (e' : R = (firstChains hL hρ).p.obj b)
      (g : ∀ a, y a ⟶ (firstTransport hL hρ (hσ a) (f a)).obj b), ∀ a,
        (firstChains hL (hσ a)).p.map (g a) = eqToHom (((e a).trans e').trans
          ((firstTransport hL hρ (hσ a) (f a)).w_obj b).symm) := by
  let Y (a) : Functor.Fiber (RootedChainPoint.toBase k H X) (σ a, R) :=
    ⟨(y a).1.1, Prod.ext (y a).1.2 (e a)⟩
  have hY : Factorisation.HasPointsOfTuple R f Y := ⟨x, hx, fun a i => by
    refine eq_of_heq ((heq_of_eq (point_labelMap_eqToHom hL (y a).1 i).symm).trans
      ((hy a _).trans (HEq.trans ?_ (testHom_eqToHom_comp_heq (e a).symm _).symm)))
    exact heq_of_eq (congrArg x (labelMap_comp _ i).symm)⟩
  obtain ⟨b, hb, m, hm⟩ := exists_chain_of_disjoint hL hH hρ hf Y hY
  have hlift := exists_isHomLift_of_leftFibrations hL
  have hfac := fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c)
  choose χ hχ _ using fun a => IsMapOver.existsUnique_factor hfac (g := 𝟙 _) (hm a)
    ((isMapOver_transportHom hlift (f a) b).congr (Category.comp_id (f a)).symm)
  choose h₁ h₂ h₃ h₄ using fun a => (hχ a).1
  let T (a) := (localTransport hL (f a)).obj b
  let ψ (a) : (y a).1 ⟶ T a := ⟨χ a, IsHomLift.of_fac' _ _ _ (y a).1.2 (T a).2 ((congrArg Prod.fst
    (h₄ a)).trans rfl)⟩
  obtain ⟨s, hs⟩ := (bijective_firstFramesMap hL hρ hσ hf b).2 fun a =>
    (firstFrames hL (hσ a)).map (ψ a) (y a).2
  exact ⟨⟨b, s⟩, hb.symm, fun a => CategoryOfElements.homMk (y a)
    ⟨T a, (firstFramesMap hL hρ (hσ a) (f a)).app b s⟩ (ψ a) (congrFun hs a).symm, fun a =>
      congrArg Prod.snd (h₄ a)⟩

end SatakeTheory.LocalHecke

end
