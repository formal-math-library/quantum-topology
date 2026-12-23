import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionAttained
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OneStepTransport
import Canon.Lemmas.RingTheory.CommonExtension
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.LeafBounds
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Proofs.RationalModel

/-!
# Perverse crystals are bounded by positions

A crystal on the local Hecke space of one point that is perverse on the Grassmannian of one point
and on the affine Grassmannian at every rational point vanishes above `-⟨2ρ, l⟩` at the points of
position `l`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.forall_homologyVanishes_of_isAt`: the bound at rational points;
* `SatakeTheory.hasPositionBound_of_isPerverse`: the bound at all points;
* `SatakeTheory.hasLeafBound_of_hasPositionBound`: the bound at two steps.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat CommDGAlgCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsTheory.UnitAssociative

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} (hH : HopfAlgebra.IsReductive k H)
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

include hH

/-- **Vanishing at the charts of the affine Grassmannian at a rational point bounds the values at
the points of a position there.** -/
theorem forall_homologyVanishes_of_isAt (hl : P.IsDominant l)
    {x : testScheme (CommAlgCat.of k k) ⟶ X}
    (hF : fibreRestriction M hM x ∈ perverseCoconnective (grassmannianGerbeAt x))
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c)) (hx : RootedGrassmannianPoint.IsAt x c)
    (hs : HasPositionShape c.obj P l) {n : ℤ} (hn : -(l P.twoRho) < n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨A, b, φ, d, hd, _, _, hfin, hdim, hφ, hb, hsb⟩ := exists_positionModel_at hH hl x
  obtain ⟨S, z, ψ, χ, hS, hz, hψ⟩ := exists_fieldDGPoint hb
  have hv := forall_homologyVanishes_of_model (fibreRestriction M hM x) 0
    (fun d z hz n hn => hF d z hz n (by simpa [excludedDegrees] using hn)) hfin hdim hS hz (φ ≫ ψ)
    (by rw [(grassmannianGerbeAt x).p.map_comp]; exact hψ.comp hφ) (n := n) (by omega)
  let z' := (Prestack.dgPointsMap
    (ClassicalPrestack.deRhamMap (grassmannianGerbeAt.inclusion (H := H) x))).app _ z
  have hz' : (Prestack.dgPoints.algebra _).app _ z' = algebraVertex S :=
    (algebra_dgPointsMap _ z).trans hz
  have hv' := (valueVanishes_fibreRestriction_iff M hM x z n).1 (by
    unfold ValueVanishes
    rwa [tupleOf_sectionValue])
  unfold ValueVanishes at hv'
  rw [tupleOf_sectionValue] at hv'
  obtain ⟨Ω, _, _, _, f, f', -⟩ := hb.exists_common_extension (k := k) hc
  refine forall_homologyVanishes_of_common_label hH M hM hS hR hz' hy
    (eqToHom (classicalPointAt_dgPointsMap (grassmannianGerbeAt.inclusion x) z) ≫ χ.hom) m Ω f f'
    (fun i j => ?_) hsb hs hv'
  rw [b.property i, hx j]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ x) ((PuncturedDiscData.testHom_comp _ _).symm.trans
    ((congrArg LanglandsStatement.testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _))).trans
      (PuncturedDiscData.testHom_comp _ _)))

/-- **A crystal that is perverse on the Grassmannian and at every rational point is bounded by
positions.** -/
theorem hasPositionBound_of_isPerverse (hperverse : IsShiftedPerverse M hM)
    (hF : ∀ x, fibreRestriction M hM x ∈ perverseCoconnective (grassmannianGerbeAt x)) :
    HasPositionBound P M hM := by
  intro R hR y hy c m hc l hl hs n hn
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x c
  · obtain ⟨x, hx⟩ := hx
    exact forall_homologyVanishes_of_isAt hH hl (hF x) hR hy m hc hx hs hn
  obtain ⟨N, hN, hperv⟩ := hperverse
  refine forall_homologyVanishes_of_position hH hl M hM 1 (fun d z hz j hj => ?_) hR hy m hc
    (fun x h => hx ⟨x, h⟩) hs (by omega)
  have h := (valueVanishes_iff_of_isShift _ (perverseShift 0) hN z (j - 1)).1
    (hperv.2 d z hz (j - 1) (by simp only [excludedDegrees, Set.mem_ofPred_eq]; omega))
  rwa [show j - 1 - perverseShift 0 = j by simp [perverseShift]] at h

/-- **The bound at two steps whose members are bounded by positions.**  The members are the ends of
universal edges over the inert maps to the steps. -/
theorem hasLeafBound_of_hasPositionBound
    {s : partPoints (spaceOperations k H X) pairSteps.{u + 1} ⟶ moduleFamily k}
    {hs : IsCorrespondenceSection (spaceOperations k H X) (spaceAlgebras k H X)
      (moduleFamilyProj k) pairSteps.{u + 1} s}
    {e : Fin 2 → (localHeckeSheaves k H X) _⦋1⦌} (he : ∀ i, (e i).1 = inertChain.{u} i)
    (hse : ∀ i, (localHeckeSheaves k H X).δ 1 ⟨pairSteps.{u + 1}, s, hs⟩ =
      (localHeckeSheaves k H X).δ 1 (e i))
    (hu : ∀ i, IsUniversalEdge (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k)
      (e i))
    {M : Fin 2 → (localHeckeSheaves k H X) _⦋0⦌}
    (heM : ∀ i, (localHeckeSheaves k H X).δ 0 (e i) = M i)
    {hM : ∀ i, (M i).1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}
    (hbound : ∀ i, HasPositionBound P (M i) (hM i)) : HasLeafBound P hs := by
  have key : ∀ i, ∃ t ht, e i = ⟨inertChain.{u} i, t, ht⟩ := fun i => by
    obtain ⟨⟨σ, t⟩, hσ⟩ : ∃ y, e i = y := ⟨_, rfl⟩
    obtain rfl : σ = _ := (congrArg Sigma.fst hσ).symm.trans (he i)
    exact ⟨t.1, t.2, hσ⟩
  choose t ht het using key
  obtain rfl := funext het
  refine hasLeafBound_of_members (leftFibrations_chains (X := X) hH).1 hse (fun i a ha c j hc => ?_)
    heM hbound
  exact isQuasiIsoAt_moveEdge_of_uniqueInputs hH (σ := inertChain.{u} i) (r := (0 : Fin 1))
    (fun _ _ hp hq => ((stepInert_index_eq_some.{u} i).1 hp).trans
      ((stepInert_index_eq_some.{u} i).1 hq).symm) (ht i) (hu i (0 : Fin 1)) a ha hc

end SatakeTheory

end
