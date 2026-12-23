import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.Lemmas.SatakeTheory.Existence.Framed.ConstantElements
import Canon.Lemmas.SatakeTheory.Existence.Framed.KeptFrames
import Canon.Lemmas.SatakeTheory.Existence.Middle.ConstantClasses
import Canon.Lemmas.SatakeTheory.Existence.Middle.Transport

/-!
# Chains of modifications with an extra datum

A space over the local Hecke spaces is a datum on the chains of modifications when its points move
along maps of chains and are the same for a chain and for a part with all steps and labels.  An
example is an optional frame, a section of the first bundle of a chain over an operation whose
output is of Hecke kind with one cluster.

## Main definitions and results

* `SatakeTheory.IsChainDatum g`: data on the chains.
* `SatakeTheory.framedSpace`: the local Hecke spaces with an optional frame.
* `SatakeTheory.isChainDatum_framedSpace`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement ClassicalLanglands CartesianMonoidalCategory SSet

noncomputable section

namespace SatakeTheory

/-- The paths of a homotopy over one edge lie over this edge. -/
theorem edge_homotopyEdge_of_snd {K : SSet.{u}} {C : Type u} [Category.{0} C] {a b : C} {f : a ⟶ b}
    {h : K ⊗ Δ[1] ⟶ nerve C} (hh : h = snd _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (y : K _⦋0⦌) : (homotopyEdge h y).edge = ComposableArrows.mk₁ f := by
  have h₀ : (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge : (Δ[1] : SSet.{u}) ⟶ _).app _
      (SSet.yonedaEquiv (𝟙 Δ[1])) = (nerve.edgeMk f).edge := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hh (op ⦋1⦌)) _).trans h₀

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Data on the chains**: spaces over the local Hecke spaces whose points move along maps of
chains and are the same for a chain and for a part with all steps and labels. -/
structure IsChainDatum {M : SSet.{u + 1}} (g : M ⟶ (automorphicPoints k H X).left) : Prop where
  /-- Points move along maps of chains. -/
  leftFibrations : SSet.leftFibrations g
  /-- The space is constant along maps of operations that keep steps and labels. -/
  isConstantAlong ⦃K : SSet.{u + 1}⦄ (t : K ⊗ Δ[1] ⟶ (automorphicPoints k H X).left)
    (b : K ⟶ animatedAlgebras k) :
    (∀ y : K _⦋0⦌, KeepsFrames ((homotopyEdge (t ≫ automorphicPoints.toOperation k H X)
      y).edge : ComposableArrows FactorisationOperation.{u + 1} 1).hom) →
    t ≫ automorphicPoints.toAlgebras k H X = fst _ _ ≫ b → IsConstantAlong g t

/-- Data are constant over maps of operations that keep steps and labels. -/
theorem IsChainDatum.isConstantOver {M : SSet.{u + 1}} {g : M ⟶ (automorphicPoints k H X).left}
    (hg : IsChainDatum g) {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ} (hf : KeepsFrames f) :
    IsConstantOver (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) g f :=
  fun _ t b hω hb => hg.isConstantAlong t b (fun y => by
    rw [edge_homotopyEdge_of_snd hω y]
    exact hf) hb

variable (k H X) in
/-- No datum. -/
theorem isChainDatum_id : IsChainDatum (𝟙 (automorphicPoints k H X).left) where
  leftFibrations := MorphismProperty.rlp_of_isIso _ (𝟙 _)
  isConstantAlong K t _ _ _ := ⟨K, 𝟙 K, t, by
    rw [id_whiskerRight]
    exact IsPullback.id_vert t⟩

variable (k H X) in
/-- **The local Hecke spaces with an optional frame** of the first bundle. -/
abbrev framedSpace : Over (automorphicPoints k H X).left :=
  nerveElements (automorphicPoints.toChains k H X) (startFrames k H X)

variable (k H X) in
/-- **An optional frame is a datum on the chains.** -/
theorem isChainDatum_framedSpace : IsChainDatum (framedSpace k H X).hom := by
  refine ⟨leftFibrations_elementsOver _ _, fun K t b ht hb =>
    isConstantAlong_nerveElements fun y => ?_⟩
  let z := (homotopyEdge t y).edge
  let c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 :=
    (automorphicPoints.toChains k H X).app _ z
  let P : ComposableArrows (OperationWithAlgebra k) 1 → Prop := fun d =>
    KeepsFrames d.hom.1 ∧ IsIso d.hom.2
  have h₂ : ((automorphicPoints k H X).hom.app _ z).2 = (animatedAlgebras k).σ 0 (b.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hb (op ⦋1⦌)) _).trans
      (NatTrans.naturality_apply b (SimplexCategory.σ 0).op y)
  have hP : P ((reducedChains (k := k)).app _ ((automorphicPoints k H X).hom.app _ z)) := by
    refine ⟨ht y, ?_⟩
    have e := NatTrans.naturality_apply (animatedAlgebras.reducedPiZero k) (SimplexCategory.σ 0).op
      (b.app _ y)
    exact (congrArg (fun d : ComposableArrows (CommAlgCat.{u} k) 1 => IsIso d.hom)
      ((congrArg ((animatedAlgebras.reducedPiZero k).app _) h₂).trans e)).mpr (isIso_hom_σ _)
  have hc : KeepsFrames c.hom.chain.operation ∧ IsIso c.hom.chain.map :=
    (congrArg P (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := reducedChains (k := k))
        (g := nerveMap (RootedChainPoint.toBase k H X))) _) z)).mp hP
  have := hc.2
  have hbij := bijective_pushFrame c.hom.chain hc.1
  refine ⟨fun v v' h => ?_, fun v => ?_⟩
  · exact ULift.ext _ _ (hbij.1 (congrArg ULift.down h))
  · obtain ⟨v', hv'⟩ := hbij.2 v.down
    exact ⟨⟨v'⟩, ULift.ext _ _ hv'⟩

end SatakeTheory

end
