import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.DiscUnits

/-!
# Turns on relative determinants

An automorphism of a chain of spaced steps by units on the discs acts on the relative determinant of
a run at one label by an even power of the value of the units at the steps, when the run has
multiplicity one.  Half the exponent has the parity of the pairing of the cocharacter with `2ρ`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.5.

## Main definitions

* `SatakeTheory.SpacedSteps.HasValue`: units with a given value at the steps.

## Main results

* `SatakeTheory.SpacedSteps.exists_isRunPushed_turn`: the action on relative determinants.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  FactorisationOperation LanglandsSpectral
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.SpacedSteps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {K : CommAlgCat.{u} k}
  [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (p : ChartedPoint K X)
  (A : SpacedSteps.{u, w} p.value)

/-- Units on the discs with a given value at the steps. -/
def HasValue (w : DiscUnits (A.disjoint_points p)) (c : A.algebraˣ) : Prop :=
  ∀ n j, (w.unit n : NodeFunctions (A.points p) n) -
    (n.disc (A.points p)).baseHom (c : A.algebra) ∈ Ideal.span {(A.functions p).fn j n}

/-- The difference of inverses is a multiple of the difference. -/
theorem val_inv_sub_val_inv {B : Type*} [CommRing B] (a b : Bˣ) :
    (a⁻¹ : Bˣ).val - (b⁻¹ : Bˣ).val = -(a⁻¹ * b⁻¹ : Bˣ).val * (a.val - b.val) := by
  rw [neg_mul, mul_sub, Units.val_mul, mul_right_comm, Units.inv_mul, one_mul, mul_assoc,
    Units.inv_mul, mul_one, neg_sub]

variable {p A} in
/-- The inverse units have the inverse value. -/
theorem HasValue.inv {w : DiscUnits (A.disjoint_points p)} {c : A.algebraˣ}
    (h : A.HasValue p w c) : A.HasValue p w⁻¹ c⁻¹ := fun n j => by
  have e := val_inv_sub_val_inv (w.unit n)
    (Units.map (n.disc (A.points p)).baseHom.toMonoidHom c)
  rw [← map_inv] at e
  exact e.symm ▸ Ideal.mul_mem_left _ _ (h n j)

/-- The coordinate less its value at a place away from the steps has the difference of the values of
the coordinate as value. -/
theorem hasValue_awayUnits {σ : K ⟶ A.algebra}
    (h : ∀ j, IsUnit ((A.place j).hom p.value - σ.hom p.value)) {c : A.algebraˣ}
    (hc : ∀ j, (c : A.algebra) = (A.place j).hom p.value - σ.hom p.value) :
    A.HasValue p (A.awayUnits p σ h) c := fun n j => by
  have e : ((A.awayUnits p σ h).unit n).val - (n.disc (A.points p)).baseHom (c : A.algebra) =
      (A.functions p).fn j n := by
    refine (congrArg (fun r => ((A.awayUnits p σ h).unit n).val - (n.disc (A.points p)).baseHom r)
      (hc j)).trans ?_
    rw [map_sub, ← A.curveValue_points p j p.coordinate]
    exact sub_sub_sub_cancel_right (curveValue (discCurvePoint (n.disc (A.points p)))
      (le_preimage_discCurvePoint (le_preimage_of_mem_disc (A.top_le_points p) n)) p.coordinate) _
      ((n.disc (A.points p)).baseHom (σ.hom p.value))
  exact e ▸ Ideal.mem_span_singleton_self _

/-- Where a run of multiplicity one is punctured the units before and after it differ by the
coordinate less its value. -/
theorem unit_before_mul_inv_unit_after {D : RootSet A.operation} {j : Label A.operation}
    (hj : ∀ i, i = j) (hD : setMultiplicity A.multiplicity D.carrier j = 1)
    {N : ChainNode A.operation} (hN : D.before ≤ N) (h : N.inputs = D.before.inputs)
    (hp : j ∈ N.punctured) :
    ((A.units p).unit D.before N * ((A.units p).unit D.after N)⁻¹ :
        (NodeFunctions (A.points p) N)ˣ).val =
      (functionsFunctor.map (ChainNode.discHom (A.disjoint_points p) hN)).hom
        ((A.functions p).fn j D.before) := by
  have h₁ : (A.units p).unit D.after N = (unitOrOne ((A.functions p).fn j N))⁻¹ := by
    refine (Finset.prod_eq_single j (fun i _ hi => (hi (hj i)).elim)
      fun h => (h (Finset.mem_univ j)).elim).trans ?_
    have h₂ : setMultiplicity A.multiplicity N.inputs j -
        setMultiplicity A.multiplicity D.after.inputs j = -1 := by
      have e : setMultiplicity A.multiplicity D.after.inputs j =
          setMultiplicity A.multiplicity D.before.inputs j +
            setMultiplicity A.multiplicity D.carrier j :=
        finsum_mem_union (Set.disjoint_left.2 fun a ha => ha.1) (Set.toFinite _) (Set.toFinite _)
      rw [h, e, hD]
      ring
    exact (congrArg (unitOrOne ((A.functions p).fn j N) ^ ·) h₂).trans (zpow_neg_one _)
  rw [A.unit_eq_one p h.symm, h₁, inv_inv, one_mul, (A.functions p).map_fn]
  exact val_unitOrOne ((A.functions p).isUnit_fn j N fun _ => hp)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- The coordinate less its value generates the ideal of the points at one label. -/
theorem graphsSumIdeal_eq_span (T : BorelTorus k H Λ) (l : Λ →+ ℤ) (D : RootSet A.operation)
    {j : Label A.operation} (hj : ∀ i, i = j) : (A.chain p T l).graphsSumIdeal D.labels =
      Ideal.span {(A.functions p).fn j D.before} := by
  obtain ⟨i, hi⟩ := D.labels_nonempty
  obtain rfl := hj i
  have hone : ((A.chain p T l).discOn D.labels).points = {A.points p i} := by
    refine Finset.ext fun q => (ChainNode.mem_pointsAt _).trans (Iff.trans ⟨?_, fun hq =>
      ⟨i, hi, hq.symm⟩⟩ Finset.mem_singleton.symm)
    rintro ⟨i', -, rfl⟩
    exact congrArg (A.points p) (hj i')
  exact graphsFunctionsIdeal_eq_span_coordinate (discOn_punctured _)
    (congrArg Finset.card hone) (hone.ge (Finset.mem_singleton_self _)) p.isAffineOpen
    (A.top_le_points p i) (le_preimage_discCurvePoint
      (le_preimage_of_mem_disc (A.top_le_points p) D.before)) p.isCoordinate

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **An automorphism by units acts on relative determinants** by an even power of their value. -/
theorem exists_isRunPushed_turn (hH : IsReductive k H) (T : BorelTorus k H Λ) (l : Λ →+ ℤ) :
    ∃ m : ℤ, (2 : ℤ) ∣ m - l T.twoRho ∧
      ∀ {K : CommAlgCat.{u} k} (p : ChartedPoint K X) (A : SpacedSteps.{u, w} p.value)
        (w : DiscUnits (A.disjoint_points p)) {c : A.algebraˣ} (_ : A.HasValue p w c)
        {D : RootSet A.operation} (h : RootSet.IsComap (𝟙 A.operation) D D) (j : Label A.operation)
        (_ : ∀ i, i = j) (_ : setMultiplicity A.multiplicity D.carrier j = 1)
        (ω : (A.chain p T l).RunDet D), ChainPoint.IsRunPushed (turn p T l w) h ω
          ((show (A.chain p T l).algebra from (c ^ (2 * m) : A.algebraˣ).val) • ω) := by
  obtain ⟨m, hm, key⟩ := exists_isRunPushed_cocharacter.{u, w} (X := X) hH T l
  refine ⟨m, hm, fun {K} p A w {c} hc {D} h j hj hD ω => ?_⟩
  let N := D.before.offPoints D.labels
  have hN : D.before ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have hN' : D.after ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun b hb j hj _ =>
    ⟨b, by_contra fun h => hb ⟨fun h' => h'.resolve_right h, Or.inl⟩, hj⟩⟩
  have hjD : j ∈ D.labels := D.labels_nonempty.elim fun i hi => hj i ▸ hi
  have e := key (A.units p) (hp := (Hom.id A).points_eq p) (w.carries (A.units p)) h
    (fun i _ i' _ => (hj i).trans (hj i').symm) hN hN' subset_rfl
    (A.graphsSumIdeal_eq_span p T l D hj)
    (A.unit_before_mul_inv_unit_after p hj hD hN rfl hjD) (hc D.before j) ω
  unfold turn
  unfold SpacedSteps.chain at *
  with_reducible exact e

end SatakeTheory.SpacedSteps
