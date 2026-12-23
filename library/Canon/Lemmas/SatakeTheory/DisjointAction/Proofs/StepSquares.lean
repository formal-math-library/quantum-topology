import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptCorrespond
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.SquareKinds
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ReductiveModuleSquare
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.SegalLocal.Proofs.ColourPullback
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.Pushes
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.SquaresFamily

/-!
# Chains of a reductive group under a step

Let the first of two operators of Hecke actions be a step.  For a connected reductive group on a
smooth projective curve, chains correspond along the transports at all positions under an output of
the second operator but one, whose square of operations is a pullback of chains.

## Main results

* `SatakeTheory.DisjointAction.hasChangedPosition_of_isStep`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.DisjointAction

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

include hH in
/-- **Chains of a connected reductive group under a step**: they correspond along the transports at
all positions but one, whose square of operations is a pullback of chains. -/
theorem hasChangedPosition_of_isStep
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {σ : ComposableArrows HeckeActionOperad.{u + 1} 2}
    (hstep : HeckeSteps.IsStep (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))))
    (c : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 2)).card) :
    HasChangedPosition (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) c := by
  have := quasicategory_moduleBase k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hL := (leftFibrations_chains (X := X) hH).1
  have hinv := invertible_runDet_chainPoint (X := X) hH
  have hpush : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D : RootSet A.operation} {E : RootSet B.operation} (h : RootSet.IsComap f.operation D E),
      ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet E,
        Submodule.span B.algebra (Set.range p) = ⊤ ∧
          ∀ x y, ChainPoint.IsRunPushed f h x y ↔ y = p x :=
    fun {_ _} f {_ _} h => exists_runPushMap hH f h
  have hcomp : ∀ {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
      {D₁ D₂ D₃ : RootSet A.operation} {E₁ E₂ E₃ : RootSet B.operation}
      (h₁ : RootSet.IsComap f.operation D₁ E₁) (h₂ : RootSet.IsComap f.operation D₂ E₂)
      (h₃ : RootSet.IsComap f.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ a₂ a₃ b₁ b₂ b₃},
      ChainPoint.IsRunPushed f h₁ a₁ b₁ → ChainPoint.IsRunPushed f h₂ a₂ b₂ →
        ChainPoint.IsRunPushed f h₃ a₃ b₃ → A.IsRunComposite h a₁ a₂ a₃ →
          B.IsRunComposite h' b₁ b₂ b₃ :=
    fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH f h₁ h₂ h₃ h h'
  let E {ρ τ : Operation HeckeActionOperad.toFinPtd.{u + 1}} (f : ρ ⟶ τ) : Prop :=
    AreObjectsEquivalent (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) f
  have kept : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ b) (_ : g = 𝟙 b)
      (r : Fin (HeckeActionOperad.toFinPtd.obj b).card), HeckeSteps.IsKeptPosition h r →
      ∀ f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g, r⟩,
        f.pre = h → f.post = 𝟙 b → E f := by
    intro a b h g hg r hr f
    subst hg
    exact objectsCorrespond_kept χ hχ (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp hG h r hr f
  have below : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z) (w : a ⟶ z)
      (_ : h ≫ g = w) (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
      (∀ d, positionMap HeckeActionOperad.toFinPtd g d = some r → HeckeSteps.IsKeptPosition h d) →
      ∀ f : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩,
        f.pre = h → f.post = 𝟙 z → E f := by
    intro a b z h g w hw r hr f
    subst hw
    exact objectsCorrespond_below χ hχ (exists_isHomLift_of_leftFibrations hL)
      (existsUnique_factor_of_leftFibrations hL) hinv hpush
      (fun P _ _ _ h => RunMul.exists_runCompositeMap hH P h) hcomp hG h r hr f
  have square : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z) (w : a ⟶ z)
      (g' : b ⟶ b) (_ : h ≫ g = w) (_ : g' = 𝟙 b)
      (d : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (r : Fin (HeckeActionOperad.toFinPtd.obj z).card),
      positionMap HeckeActionOperad.toFinPtd g d = some r → ¬ HeckeSteps.IsKeptPosition h d →
      (∀ d', positionMap HeckeActionOperad.toFinPtd g d' = some r → d' ≠ d →
        HeckeSteps.IsKeptPosition h d') →
      ∀ (e : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩)
        (f : (⟨a, z, w, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g', d⟩)
        (f' : (⟨b, z, g, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g', d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g → IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f' := by
    intro a b z h g w g' hw hg' d r hd hk hothers e f e' f' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈
    subst hw hg'
    exact isObjectPullback_changedPosition χ hχ
      (fun h g d c hd _ hothers e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂' =>
        isObjectPullback_colour_of_swap hH hd hothers he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
          fun P {_ _ _} h h' {_ _ _} => RunMul.isRunComposite_swap P hH h h')
      (fun h g d hd hk hothers e f e' f' =>
        isObjectPullback_module_of_reductive hH χ hχ h g d hd hk hothers e f e' f')
      h g d r hd hk hothers e f e' f' p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈
  have push : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ b) (_ : g = 𝟙 b)
      (r : Fin (HeckeActionOperad.toFinPtd.obj b).card)
      (f : (⟨a, b, h, r⟩ : Operation HeckeActionOperad.toFinPtd.{u + 1}) ⟶ ⟨b, b, g, r⟩),
      f.pre = h → f.post = 𝟙 b → Prestack.IsUniversallyLeftAdjointable
        (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ)
          (exists_isHomLift_of_leftFibrations hG)
            (existsUnique_factor_of_leftFibrations hG) f)) := by
    intro a b h g hg r f h₁ h₂
    have e := (ComposableArrows.mk₁ h).map_id 1
    obtain rfl := hg.trans e.symm
    rw [show f = (SubOperation.toOperation (ComposableArrows.mk₁ h)).map (pushHom r) from
      Operation.Hom.ext h₁ (h₂.trans e.symm)]
    exact isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG (ComposableArrows.mk₁ h) r
  let K (i : Fin (middlePart (σ := σ) c).leaves.card) : Prop :=
    HeckeSteps.IsKeptPosition (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) (leafPosition (c := c) i)
  have hleaf : ∀ i, K i → E ((SubOperation.toOperation σ).map (leafPush (c := c) i)) :=
    fun i hi => kept _ _ (σ.map_id 1) _ hi _ rfl (σ.map_id 1)
  by_cases hex : ∃ i, ¬ K i
  · obtain ⟨i₀, hi₀⟩ := hex
    refine Or.inr ⟨i₀, fun i hi => hleaf i ?_, ?_, ?_⟩
    · by_contra h
      exact hi (((middlePart c).leaves.orderEmbOfFin rfl).injective
        (hstep.eq_of_not_isKeptPosition h hi₀))
    · exact square _ _ _ _ (SubOperation.map_map _ _) (σ.map_id 1) (leafPosition i₀) c
        (map_leafPosition i₀) hi₀
        (fun d' _ hne => by
          by_contra hd
          exact hne (hstep.eq_of_not_isKeptPosition hd hi₀)) _ _ _ _
        rfl (σ.map_id 2) (σ.map_id 0) rfl rfl (σ.map_id 1) (σ.map_id 1) rfl
    · exact push _ _ (σ.map_id 1) _ _ rfl (σ.map_id 1)
  · simp only [not_exists, Classical.not_not] at hex
    refine Or.inl ⟨below _ _ _ (SubOperation.map_map _ _) c (fun d hd => ?_) _ rfl (σ.map_id 2),
      fun i => hleaf i (hex i)⟩
    obtain ⟨i, hi⟩ : ∃ i, (middlePart c).leaves.orderEmbOfFin rfl i = d := by
      have h : d ∈ Set.range ((middlePart c).leaves.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact SubOperation.mem_leaves.2 hd
      exact h
    exact hi ▸ hex i

end SatakeTheory.DisjointAction

end
