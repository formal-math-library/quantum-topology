import Canon.Lemmas.MainEquivalence.MovingSteps.StageGenerators
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TurnPath

/-!
# Generators for one step at a moving point

A cocharacter glues trivial bundles at a step of multiplicity one, at a point of a curve over any
algebra.  The relative determinant of this step has a generator.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.5.

## Main results

* `SatakeTheory.exists_bijective_smul_runDet`: runs at one point.
* `SatakeTheory.SpacedSteps.nonempty_runGenerators_stepAt`: one step.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H)
include hH

/-- **The relative determinant of a run at one point has a generator**, if the bundles before and
after it have bases of adjoint sections in which agreeing sections have coordinates that differ by
powers of a coordinate at the point. -/
theorem exists_bijective_smul_runDet {A : ChainPoint.{u, w} X (hopfGroup k H)}
    {D : RootSet A.operation} (hone : (A.discOn D.labels).points.card = 1)
    {ϖ : functionsFunctor.obj (A.discOn D.labels)}
    (hϖ : A.graphsSumIdeal D.labels = Ideal.span {ϖ}) {d : ℕ}
    (hd : Module.finrank k (adjointComodule k H) = d)
    (e₀ : Module.Basis (Fin d) (functionsFunctor.obj (A.discOn D.labels))
      (A.SectionsOn D.labels D.before))
    (e₁ : Module.Basis (Fin d) (functionsFunctor.obj (A.discOn D.labels))
      (A.SectionsOn D.labels D.after)) {w : Fin d → ℤ} (hw : ∑ i, w i = 0) {A' : Type u}
    [CommRing A'] {ρ : functionsFunctor.obj (A.discOn D.labels) →+* A'} {z : A'ˣ} (hz : ρ ϖ = z)
    (hΓ : ∀ p, p ∈ A.agreeing D.agreesOff_before_after ↔ ∀ i,
      ρ (e₀.repr p.1 i) * (z ^ w i : A'ˣ) = ρ (e₁.repr p.2 i)) :
    ∃ ω : A.RunDet D, Function.Bijective fun r : A.algebra => r • ω := by
  obtain ⟨π, hπ, -⟩ := LanglandsTheory.exists_retraction_disc (D := A.discOn D.labels)
    (discOn_punctured A) hone
  obtain ⟨e, he⟩ := exists_isStage_agreeing hH A D.agreesOff_before_after
  let M := e + ∑ i, (w i).natAbs
  have hM (i : Fin d) : 0 ≤ (M : ℤ) + w i := by
    have h : (w i).natAbs ≤ M := (Finset.single_le_sum (f := fun i => (w i).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    omega
  have hK := (he M (Nat.le_add_right _ _)).1
  rw [hone, mul_one, hd] at hK
  have hA := eq_zero_of_mem_agreeing hH A D.agreesOff_before_after
  exact exists_bijective_smul_of_coordinates hA.1 hA.2
    (exists_stage_le_agreeing hH A D.agreesOff_before_after)
    (LanglandsTheory.GraphUnion.exists_graphsUnionIdeal_pow_le A _)
    (exists_stage_le_lattice hH A D.agreesOff_before_after) hK e₀ e₁ hw hM hϖ π
    (fun s hs => Ideal.mem_span_singleton.1 (hϖ.le ((hπ s).1 hs))) hz hΓ

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  (l : Λ →+ ℤ)

namespace SpacedSteps

variable {K R : CommAlgCat.{u} k} (p : ChartedPoint K X)

/-- **The relative determinant of a run of multiplicity one** at the only label has a generator. -/
theorem exists_bijective_smul_runDet (A : SpacedSteps.{u, w} p.value) {D : RootSet A.operation}
    {j : Label A.operation} (hj : ∀ i, i = j)
    (hD : setMultiplicity A.multiplicity D.carrier j = 1) :
    ∃ ω : (A.chain p T l).RunDet D,
      Function.Bijective fun r : (A.chain p T l).algebra => r • ω := by
  obtain ⟨d, b, χ, -, hb, hsum, -, -⟩ := exists_basis_weightSpace_adjointComodule hH T l
  let v := A.units p
  let N := D.before.offPoints D.labels
  have hN : D.before ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have hN' : D.after ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun b hb j hj _ =>
    ⟨b, by_contra fun h => hb ⟨fun h' => h'.resolve_right h, Or.inl⟩, hj⟩⟩
  have hNO : N ≤ D.after.offPoints D.labels :=
    ⟨subset_rfl, fun _ hj _ => hN.1 (N.punctured_subset hj), fun i hi j hj hn =>
      hN.1 (N.punctured_subset (hN'.2.2 i (fun h => hi h.symm) j hj hn))⟩
  have hjD : j ∈ D.labels := D.labels_nonempty.elim fun i hi => hj i ▸ hi
  have hone : ((A.chain p T l).discOn D.labels).points.card = 1 :=
    Finset.card_eq_one.2 ⟨A.points p j, Finset.ext fun q => (ChainNode.mem_pointsAt _).trans
      ⟨fun ⟨i, _, h⟩ => Finset.mem_singleton.2 (h.symm.trans (congrArg (A.points p) (hj i))),
        fun h => ⟨j, hjD, (Finset.mem_singleton.1 h).symm⟩⟩⟩
  have hz := v.map_eq_unit_div_unit hN hN' hNO
    (A.unit_before_mul_inv_unit_after p hj hD hN rfl hjD)
  have hΓ := v.mem_agreeing_iff T l b hb D.agreesOff_before_after
  exact SatakeTheory.exists_bijective_smul_runDet hH hone (A.graphsSumIdeal_eq_span p T l D hj)
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin d)) (v.frame T l b D.labels D.before)
    (v.frame T l b D.labels D.after) (w := fun i => -l (χ i))
    (by rw [Finset.sum_neg_distrib, hsum, neg_zero]) hz
    fun p => (hΓ p).trans (forall_congr' fun i => mul_zpow_eq_iff _ _ _ _ _)

/-- Generators for all runs, if they are of multiplicity one at the only label. -/
theorem nonempty_runGenerators (A : SpacedSteps.{u, w} p.value) {j : Label A.operation}
    (hj : ∀ i, i = j)
    (hA : ∀ D : RootSet A.operation, setMultiplicity A.multiplicity D.carrier j = 1) :
    Nonempty (RunGenerators (A.chain p T l)) := by
  choose γ hγ using fun D => exists_bijective_smul_runDet hH T l p A hj (hA D)
  exact (exists_runGenerators hH (A.chain p T l) (fun D _ => γ D) fun D _ => hγ D).nonempty

/-- **The relative determinant of one step has a generator** over any algebra. -/
theorem nonempty_runGenerators_stepAt (a : Fin 2) (σ : K ⟶ R) :
    Nonempty (RunGenerators ((stepAt.{u, w} a σ).chain p T l)) :=
  nonempty_runGenerators hH T l p (stepAt a σ) (j := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) setMultiplicity_step

end SpacedSteps

end SatakeTheory

end
