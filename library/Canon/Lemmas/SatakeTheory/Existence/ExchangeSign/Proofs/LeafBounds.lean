import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.StepValueBounds
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.MemberValues
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.SectionBounds

/-!
# Bounds at steps from bounds for the members

A crystal on the local Hecke space of one point is bounded by positions when it vanishes above
`-⟨2ρ, l⟩` at the field points of shape `l` of the Grassmannian.  A section over two steps whose
members are bounded by positions has bounded leaves.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions and results

* `SatakeTheory.HasPositionBound`: the bound for a crystal;
* `SatakeTheory.hasLeafBound_of_members`: the bound at two steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet DerivedGeometry
  DerivedGeometry.Koszul InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsStatement.FactorisationOperation LanglandsTheory LanglandsTheory.UnitAssociative
open LanglandsTheory.Translations (stepsOperation)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (T : HopfAlgebra.BorelTorus k H Λ)

/-- A crystal on the local Hecke space of one point vanishes above `-⟨2ρ, l⟩` at the points over
fields that have the shape of a dominant `l` after an extension. -/
def HasPositionBound [IsProper X.hom] (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) : Prop :=
  ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (_ : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (_ : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (_ : ClassicalPrestack.classicalPointAt y ⟶ c)
    (_ : IsField ((grassmannianGerbe k H X 0).p.obj c)) {l : Λ →+ ℤ} (_ : T.IsDominant l)
    (_ : HasPositionShape c.obj T l) {n : ℤ} (_ : -(l T.twoRho) < n),
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n

variable [IsSmoothProjectiveCurve X.hom] {T}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
  {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
  {hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
    pairSteps.{u + 1} s}
  {t : ∀ i : Fin 2, partPoints (spaceOperations k H X) (inertChain.{u} i) ⟶ moduleFamily k}
  {ht : ∀ i, IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) (inertChain i) (t i)}

include hL in
/-- **A section over two steps whose members are bounded by positions has bounded leaves.** -/
theorem hasLeafBound_of_members
    (hst : ∀ i, (localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩ =
      (localHeckeSheaves k H X).δ 1 ⟨inertChain i, t i, ht i⟩)
    (hinert : ∀ i (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map (t i))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map (t i))).maps j).IsQuasiIsoAt c)
    {M : Fin 2 → (localHeckeSheaves k H X) _⦋0⦌}
    (htM : ∀ i, (localHeckeSheaves k H X).δ 0 ⟨inertChain i, t i, ht i⟩ = M i)
    {hM : ∀ i, (M i).1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hbound : ∀ i, HasPositionBound T (M i) (hM i)) : HasLeafBound T hs := by
  intro P R hRf hP Y Y' hY y hy hiso i G hstep l hl hshape c hc n hn
  let V := grassmannianGerbe k H X 0
  have hG : G.obj.point.chain.algebra = Y'.chain.algebra := hstep.algebra_eq
  let φ := (RootedChainPoint.Hom.chain y).map
  -- the step over the algebra of the point
  obtain ⟨G', ψ, hψ⟩ := V.exists_lift G (eqToHom hG ≫ φ : V.p.obj G ⟶ Y.chain.algebra)
  have hG' : G'.obj.point.chain.algebra = Y.chain.algebra :=
    @IsHomLift.codomain_eq _ _ _ _ V.p _ _ _ _ _ ψ hψ
  have hψm : ψ.hom.hom.chain.map = (eqToHom hG ≫ φ) ≫ eqToHom hG'.symm :=
    (@IsHomLift.fac' _ _ _ _ V.p _ _ _ _ _ ψ hψ).trans (Category.id_comp _)
  have hf : (RootedChainPoint.toBase k H X).IsHomLift
      (Prod.mkHom (𝟙 (identity (FactorisationColour.whole 0 true))) φ) ψ.hom.hom := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext G.obj.operation_eq hG)
      (Prod.ext G'.obj.operation_eq hG') (Prod.ext ?_ ?_)
    · refine ψ.hom.operation_eq.trans ?_
      simp
      rfl
    · refine hψm.trans ?_
      simp
      rfl
  have hstep' : IsStep i Y G'.obj.point := hstep.baseChange (exists_isHomLift_of_leftFibrations hL)
    (@existsUnique_factor_of_leftFibrations _ _ _ _ _ hL) φ hy hf
  -- a point of the Grassmannian over the algebra of the point of the steps
  obtain ⟨A, hA, hA', -⟩ := exists_chain_of_spacePoint P.val
  obtain rfl : A = Y := congrArg (fun c : ComposableArrows _ 0 => c.obj 0) (hA.symm.trans hY)
  obtain ⟨z, hz, hzd, hzc⟩ := exists_grassmannianPoint X (algebrasOf P.val) G' (hG'.trans hA')
  have hzR := hz.trans hP
  obtain ⟨θ, -, -⟩ := V.existsUnique_factor ψ (𝟙 G)
    (eqToHom hG' ≫ inv φ ≫ eqToHom hG.symm) <| by
      rw [show V.p.map ψ = (eqToHom hG ≫ φ) ≫ eqToHom hG'.symm from hψm, V.p.map_id]
      have key : ∀ {A B C D : CommAlgCat.{u} k} (e : A = B) (f : B ⟶ C) [IsIso f] (e' : D = C),
          ((eqToHom e ≫ f) ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ inv f ≫ eqToHom e.symm = 𝟙 A := by
        intro A B C D e f _ e'
        subst e e'
        simp
      exact key hG φ hG'
  have hfield : IsField (V.p.obj G') := hzc ▸ isField_classicalPointAt hRf hzR
  have hfield' : IsField (V.p.obj G) :=
    ((CommAlgCat.algEquivOfIso (eqToIso hG ≪≫ asIso φ ≪≫ eqToIso hG'.symm)).toMulEquiv).isField
      hfield
  have hval := hbound i hRf hzR (eqToHom hzc ≫ θ) hfield' hl hshape hn
  have hcard : 0 < (vertexTuple (Prestack.sectionValue _
      (grassmannianRestriction (M i) (hM i)) z)).index.card := by
    change 0 < (tupleOf _).index.card
    rw [tupleOf_sectionValue]
    exact (Prestack.exists_valueTuple_eq (grassmannianRestriction (M i) (hM i))
      hzR).choose_spec ▸ Nat.one_pos
  refine (iff_of_isStep_of_member (Pr := fun v a => ((vertexTuple v).obj a).HomologyVanishes n)
    i hs (hst i) (htM i) (hinert i) (fun e _ _ hi hq _ =>
      homologyVanishes_iff_of_isQuasiIsoAt (levelEdgeMap e) hi hq n) P hY hz
    (by rw [hzd]; exact hstep') c hc ⟨0, hcard⟩).2 (LanglandsTheory.homologyVanishes_level_iff.2 ?_)
  rw [← tupleOf_sectionValue] at hval
  exact hval _

end SatakeTheory

end
