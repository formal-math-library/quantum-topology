import Canon.Lemmas.LanglandsTheory.Family.Proofs.InitialFromUniversalValues
import Canon.Lemmas.LanglandsTheory.Hecke.CompositeLifts
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.CoreSquare
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EquivalenceTransport
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.LeafSquares
import Canon.Lemmas.LanglandsTheory.Hecke.TensorBaseChangeOne

/-!
# Families of sheaves from squares of operations

Let the points over operations and animated algebras be the chains of objects of a category over
the reduced quotients.  Sheaves on them form a coCartesian fibration over the operators when
transport of objects along pushes of outputs is universally left adjointable and, for first
operators of a class that generates all of them, objects correspond along the transports at all
positions under an output but one, whose square of operations is a pullback of objects.

## Main results

* `SatakeTheory.DisjointAction.HasChangedPosition`: the property of a pair of operators at an output.
* `SatakeTheory.DisjointAction.isCoCartesianFibration_of_squares`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

noncomputable section

namespace SatakeTheory.DisjointAction

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- Over reduced algebras objects correspond along a map of operations. -/
def AreObjectsEquivalent {ρ σ : Operation π} (f : ρ ⟶ σ) : Prop :=
  ∀ R : CommAlgCat.{u} k, IsReduced R →
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport p hlift hfac f) R)).IsEquivalence

variable [CharZero k]

/-- Over an output of two operators objects correspond along the transports of all positions but
one, which has a pullback of objects and a universally left adjointable transport. -/
def HasChangedPosition {σ : ComposableArrows O 2} (d : Fin (π.obj (σ.obj 2)).card) : Prop :=
  (AreObjectsEquivalent hlift hfac ((SubOperation.toOperation σ).map (initialPush d)) ∧
      ∀ i, AreObjectsEquivalent hlift hfac
        ((SubOperation.toOperation σ).map (leafPush (c := d) i))) ∨
    ∃ i₀ : Fin (middlePart (σ := σ) d).leaves.card,
      (∀ i, i ≠ i₀ → AreObjectsEquivalent hlift hfac
        ((SubOperation.toOperation σ).map (leafPush (c := d) i))) ∧
      IsObjectPullback p ((SubOperation.toOperation σ).map (initialPush d))
        ((SubOperation.toOperation σ).map (toLeafStart i₀))
        ((SubOperation.toOperation σ).map (leafPush i₀))
        ((SubOperation.toOperation σ).map (toLeafEnd i₀)) ∧
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport p hlift hfac ((SubOperation.toOperation σ).map (leafPush i₀))))

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]

include hc hW in
/-- **Base change of tensor products at a changed position.** -/
theorem exists_isTensorBaseChange {σ : ComposableArrows O 2} (d : Fin (π.obj (σ.obj 2)).card)
    (h : HasChangedPosition hlift hfac d) :
    ∃ (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (initialPush (σ := σ) d))
      (S : Fin (middlePart (σ := σ) d).leaves.card → PartSquare T),
        (∀ i, (S i).left = leafStart i) ∧ (∀ i, (S i).right = leafEnd i) ∧
          (partsChange T S).IsTensorBaseChange (isCoCartesianFamily_moduleFamilyProj (k := k)) := by
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFibration_moduleFamilyProj k).1
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨T, S, hl, hr, -, hS⟩ := exists_leafSquares hlift hfac hc hW (σ := σ) d
  have key : ∀ {x₁ y₁ x₂ y₂ : SubOperation π σ} (a₁ : x₁ ⟶ y₁) (a₂ : x₂ ⟶ y₂), x₂ = x₁ → y₂ = y₁ →
      ∀ M : (∀ {ρ τ : Operation π}, (ρ ⟶ τ) → Prop), M ((SubOperation.toOperation σ).map a₁) →
        M ((SubOperation.toOperation σ).map a₂) := by
    intro x₁ y₁ x₂ y₂ a₁ a₂ hx hy M h
    subst hx hy
    rwa [Subsingleton.elim (α := SubOperation.Hom _ _) a₂ a₁]
  have hleaf : ∀ i, AreObjectsEquivalent hlift hfac
      ((SubOperation.toOperation σ).map (leafPush (c := d) i)) →
      (sectionsFunctor (moduleFamilyProj k)
        ((partsChange (dgTransport T) fun i => dgPartSquare (S i)).push i)
        ((partsChange (dgTransport T) fun i => dgPartSquare (S i)).push_over i)).IsEquivalence :=
    fun i hi => isEquivalence_pullFunctor_of_fibre hlift hfac hc hW
      (key (leafPush i) _ (hl i) (hr i) (fun f => AreObjectsEquivalent hlift hfac f) hi) _
  refine ⟨dgTransport T, fun i => dgPartSquare (S i), hl, hr, ?_⟩
  obtain ⟨h₁, h₂⟩ | ⟨i₀, h₁, h₂, h₃⟩ := h
  · exact ChangeFamily.isTensorBaseChange_of_isEquivalence
      (isEquivalence_pullFunctor_of_fibre hlift hfac hc hW h₁ (dgTransport T))
      fun i => hleaf i (h₂ i)
  · refine ChangeFamily.isTensorBaseChange_of_one i₀ (fun i hi => hleaf i (h₁ i hi)) ?_
    obtain ⟨-, e₂, -, φ, hφ₁, hφ₂, hφ₃, hφ⟩ := hS i₀ h₂
    exact keepsTensor_dgPartSquare hW T S i₀ φ hφ₁ hφ₂ hφ₃ hφ
      (e₂.isUniversallyLeftAdjointable _ _ _ _ (key (leafPush i₀) _ (hl i₀) (hr i₀)
        (fun f => Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
          (operationTransport p hlift hfac f))) h₃))

omit [Quasicategory (DGAlgebra k)] [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
include hc hW in
/-- **Sheaves on the points form a coCartesian fibration** over the operators, from universal left
adjointability of the pushes and changed positions under a generating class of operators. -/
theorem isCoCartesianFibration_of_squares
    (hpush : ∀ (σ : ComposableArrows O 1) (i : Fin (π.obj (σ.obj 1)).card),
      Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap
        (operationTransport p hlift hfac ((SubOperation.toOperation σ).map (pushHom i)))))
    (G : MorphismProperty O) (gen : ∀ ⦃a b : O⦄ (f : a ⟶ b), G.multiplicativeClosure f)
    (hsq : ∀ σ : ComposableArrows O 2, G (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) →
      ∀ d : Fin (π.obj (σ.obj 2)).card, HasChangedPosition hlift hfac d) :
    IsCoCartesianFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have hp : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have hpart := hasPartitionExtensions_moduleFamilyProj k
  have hW' := leftFibrations_dgLift hW
  refine CompositeLifts.isCoCartesianFibration_of_generators
    (innerFibration_proj_of_leftFibration _ _ hW' hp hpart)
    (L := fun e => IsUniversalEdge _ _ (moduleFamilyProj k) e)
    (fun e he => fillsHornsOverEdge_of_isInitialEdge hp
      (extendsFromSpines_of_leftFibration hW' hp hpart)
      (isInitialEdge_of_isBoxInitial hW' hp hpart e fun d =>
        isBoxInitial_of_isUniversalValue hW' e.2.2 d (he d)))
    (fun x f hf => ?_) G gen fun t a b f hf ht h₂ h₀ => ?_
  · obtain ⟨s, hs, h₁, hu⟩ := exists_edge_isUniversalValue hp hW' hpart
      (hasUniversalPushes_of_transports hlift hfac hc hW (hpush f)) x hf.symm
    exact ⟨⟨f, s, hs⟩, h₁, rfl, fun d => hu d (𝟙 _) fun i => ⟨i, rfl⟩⟩
  · have key : ∀ F : ComposableArrows O 1, F = ComposableArrows.mk₁ f →
        G (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
      rintro _ rfl
      exact hf
    refine isUniversalEdge_composite hW' t h₀ fun d => ?_
    obtain ⟨T, S, hl, hr, hS⟩ := exists_isTensorBaseChange hlift hfac hc hW d (hsq t.1 (key _ ht) d)
    exact isUniversalValue_initialPush_of_edge _ hW' t h₂ d S hl hr hS

end SatakeTheory.DisjointAction

end
