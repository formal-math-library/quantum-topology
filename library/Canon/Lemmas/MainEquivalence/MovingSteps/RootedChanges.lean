import Canon.Lemmas.MainEquivalence.MovingSteps.ChartJoins
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.JoinedGenerators

/-!
# Joins of two steps with roots, in two charts

Coordinates less their values in two charts of a curve differ by units, so the chains of two steps
and of their joins have maps between the charts.  When the factors of the generators of relative
determinants for the steps are squares, so are those for the joins: their roots are those of the
steps, and at the second step also a power of the ratio of the differences of the values.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `SatakeTheory.SpacedSteps.exists_scalars_joinAt`: roots of factors for a join from its steps.
* `SatakeTheory.SpacedSteps.isScaledAt_joinChange`: the factors of the steps of a join.
* `SatakeTheory.SpacedSteps.exists_scalars_joinChange`: the joins with roots in two charts.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry LanglandsStatement FactorisationOperation FactorisationOperad
  HopfAlgebra
open SatakeTheory.RunGenerators

namespace SatakeTheory.SpacedSteps

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {K K' R R' : CommAlgCat.{u} k} {p : ChartedPoint K X} {q : ChartedPoint K' X}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {T : BorelTorus k H Λ} {l : Λ →+ ℤ} (hH : IsReductive k H)
  {τ : Fin 2 → (K ⟶ R)} {hτ : IsPair p.value τ}

include hH in
/-- Roots of the factors of generators for a join come from those at its steps. -/
theorem exists_scalars_joinAt {C : ChainPoint.{u, w} X (hopfGroup k H)} {g : RunGenerators C}
    {i : Fin 2} {gj : RunGenerators ((joinAt.{u, w} hτ i).chain p T l)}
    (f : ChainPoint.Hom C ((joinAt hτ i).chain p T l)) {s : Fin 2 → Rˣ}
    (hs : ∀ a, IsScaledAt g gj f (RootSet.comap (joinToStep i a) (stepRun a)) ((s a).val ^ 2)) :
    ∃ S : Scalars g gj f, ∀ D, S.scalar D = (fun t : Set (Fin 2) => ∏ᶠ a ∈ t, s a) D.carrier := by
  let P (t : Set (Fin 2)) : Rˣ := ∏ᶠ a ∈ t, s a
  have hP {D₁ D₂ D₃ : RootSet (partAt (join.{w} i) (0 : Fin 1))} (h : RootSet.IsSplit D₁ D₂ D₃) :
      P D₃.carrier = P D₁.carrier * P D₂.carrier :=
    h.union_eq ▸ finprod_mem_union h.disjoint (Set.toFinite _) (Set.toFinite _)
  refine ⟨scalarsOf (fun D => P D.carrier) hP fun D => isScaledAt_of_subsingleton hH
    (c := fun D => show R from (P D.carrier).val ^ 2) (fun h => ?_) (fun D hD => ?_) D,
    fun _ => rfl⟩
  · exact (congrArg (fun x : Rˣ => x.val ^ 2) (hP h)).trans (mul_pow _ _ _)
  · obtain ⟨a, rfl⟩ := exists_eq_comap_stepRun hD
    have e : P (RootSet.comap (joinToStep i a) (stepRun a)).carrier = s a :=
      (congrArg P (carrier_comap_joinToStep i a _)).trans finprod_mem_singleton
    exact e ▸ hs a

variable {τ' : Fin 2 → (K' ⟶ R')} {hτ' : IsPair q.value τ'} {φ : R ⟶ R'}
  {h : ∀ a, testHom (τ' a) ≫ q.point = testHom φ ≫ testHom (τ a) ≫ p.point}
  (G : JoinedGenerators.{u, u + 1} p T l hτ) (G' : JoinedGenerators.{u, u + 1} q T l hτ') {m : ℤ}
  (hm : ∀ (A : SpacedSteps.{u, u + 1} q.value) (w : DiscUnits (A.disjoint_points q))
    {c : A.algebraˣ} (_ : A.HasValue q w c) {D : RootSet A.operation}
    (h : RootSet.IsComap (𝟙 A.operation) D D) (j : Label A.operation) (_ : ∀ i, i = j)
    (_ : setMultiplicity A.multiplicity D.carrier j = 1) (ω : (A.chain q T l).RunDet D),
    ChainPoint.IsRunPushed (turn q T l w) h ω
      ((show (A.chain q T l).algebra from (c ^ (2 * m) : A.algebraˣ).val) • ω))
  {c : R'ˣ} (hc : (τ' 0).hom q.value - (τ' 1).hom q.value =
    φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) * c)
  (hφ : φ.hom ((τ 0).hom p.value - (τ 1).hom p.value) ∈ nonZeroDivisors R') {r : Fin 2 → R'ˣ}
  (hr : ∀ a D, IsScaledAt (G.step a) (G'.step a) ((stepChange φ a (h a)).chain T l) D
    ((r a).val ^ 2))

include hH hm hc hφ hr

/-- **The factors at the steps of a join in two charts.** -/
theorem isScaledAt_joinChange (i a : Fin 2) :
    IsScaledAt (G.join i) (G'.join i) ((joinChange φ hτ hτ' h i).chain T l)
      (RootSet.comap (joinToStep i a) (stepRun a))
      ((r a * if i = a then 1 else c ^ m : R'ˣ).val ^ 2) := by
  obtain ⟨v, hv, e⟩ := exists_joinChange_comp_joinToStepAt φ hτ hτ' h T l hc hφ i a
  refine isScaledAt_comap_stepRun q T l hH (G'.isKept_toStep i) _ ?_
  rw [e]
  obtain ⟨s, hs⟩ := exists_scalars_turn hH T l hm (j := (0 : Fin 1))
    (fun _ => Subsingleton.elim (α := Fin 1) _ _) setMultiplicity_step hv (G'.step a)
  have h₁ := ((isScaledAt_comp_iff hH (G.isKept_toStep i a _)).2 (hr a _)).comp hH
    (s.isScaledAt (stepRun a))
  have h₂ : (r a * if i = a then 1 else c ^ m : R'ˣ).val ^ 2 =
      (r a).val ^ 2 * ((if i = a then 1 else c) ^ m : R'ˣ).val ^ 2 := by
    rw [ite_pow, one_zpow, Units.val_mul, mul_pow]
  exact (congrArg (fun x : R' => IsScaledAt (G.join i) (G'.step a) _ (stepRun a) x)
    (h₂.trans (congrArg (fun y : R'ˣ => (r a).val ^ 2 * y.val ^ 2) (hs (stepRun a)).symm))).mpr h₁

/-- **Joins of two steps with roots, in two charts.** -/
theorem exists_scalars_joinChange :
    ∃ (J : ∀ i, Scalars (G.join i) (G'.join i) ((joinChange φ hτ hτ' h i).chain T l))
      (t : Scalars G.two G'.two ((twoChange φ hτ hτ' h).chain T l)),
      (∀ i, RunGenerators.hom hH (J i) ≫ RunGenerators.hom hH (G'.isKept_toTwo i).scalars =
        RunGenerators.hom hH (G.isKept_toTwo i).scalars ≫ RunGenerators.hom hH t) ∧
      ∀ i a, (J i).scalar (RootSet.comap (joinToStep i a) (stepRun a)) =
        r a * if i = a then 1 else c ^ m := by
  let s (i a : Fin 2) : R'ˣ := r a * if i = a then 1 else c ^ m
  choose J hJ using fun i => exists_scalars_joinAt hH (gj := G'.join i) _ (s := s i)
    (isScaledAt_joinChange hH G G' hm hc hφ hr i)
  have hJ₀ (i : Fin 2) (D : RootSet (partAt (𝟙 (single twoLabels.{u + 1})) (0 : Fin 1))) :
      (J i).scalar (RootSet.comap (joinToTwo i) D) = r 0 * r 1 * c ^ m := by
    refine (hJ i _).trans ((congrArg (fun t : Set (Fin 2) => ∏ᶠ a ∈ t, s i a)
      (carrier_comap_joinToTwo i D)).trans ?_)
    rw [finprod_mem_univ, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib, Fin.prod_univ_two,
      Fin.prod_univ_two]
    fin_cases i <;> simp
  refine ⟨J, scalarsOf (fun _ => r 0 * r 1 * c ^ m) (fun h => (not_isSplit_of_card rfl h).elim)
    fun D => ?_, fun i => hom_comp_eq hH _ _ _ _ (joinChange_comp_joinToTwoAt φ hτ hτ' h T l i)
      fun D => ?_, fun i a => ?_⟩
  · refine (isScaledAt_comp_iff hH (G.isKept_toTwo 0 _)).1 ?_
    rw [← joinChange_comp_joinToTwoAt]
    refine (congrArg (fun x : R' => IsScaledAt (G.join 0) G'.two _ D x) ?_).mpr
      (((J 0).isScaledAt (RootSet.comap (joinToTwo 0) D)).comp hH (G'.isKept_toTwo 0 D))
    exact (congrArg (fun x : R'ˣ => x.val ^ 2) (hJ₀ 0 D).symm).trans (mul_one _).symm
  · exact ((mul_one _).trans (hJ₀ i D)).trans ((one_mul _).symm.trans
      (congrArg (· * (r 0 * r 1 * c ^ m)) (map_one (Units.map φ.hom.toRingHom.toMonoidHom)).symm))
  · exact (hJ i _).trans ((congrArg (fun t : Set (Fin 2) => ∏ᶠ a ∈ t, s i a)
      (carrier_comap_joinToStep i a _)).trans finprod_mem_singleton)

end SatakeTheory.SpacedSteps
