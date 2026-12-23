import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.TurnScalar

/-!
# The exponents of turns on relative determinants

An automorphism of a chain of spaced steps by units acts on the relative determinant of a run by an
even power of the value of the units.  The exponent is the sum of the squares of the values of the
cocharacter at the roots, so it is not zero when one of these values is not zero.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.5.

## Main results

* `SatakeTheory.isRunPushed_of_basis`: cocharacters, with the exponent from a basis of weight vectors.
* `SatakeTheory.SpacedSteps.exists_isRunPushed_turn_of_ne_zero`: the exponent is not zero.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The value of a cocharacter at a unit acts on the relative determinant of a run** by the power
of the value of the unit whose exponent is the sum of the squares of the cocharacter at the weights
of a basis of the Lie algebra. -/
theorem isRunPushed_of_basis (hH : IsReductive k H) {T : BorelTorus k H Λ} {l : Λ →+ ℤ} {d : ℕ}
    (b : Module.Basis (Fin d) k (adjointComodule k H)) {χ : Fin d → Λ} {m : ℤ}
    (hb : ∀ i, b i ∈ FDComod.weightSpace T.torus (adjointComodule k H) (χ i))
    (hsum : ∑ i, l (χ i) = 0) (hsq : ∑ i, l (χ i) ^ 2 = 2 * m)
    {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
    {hx : IsClusterDisjoint X (colour ρ) x} (v : NodeUnits hx)
    {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)}
    {a : ∀ n : ChainNode ρ, (NodeFunctions x n)ˣ}
    (ha : NodeUnits.Carries v v (𝟙 ρ) (𝟙 R) hp a) {D : RootSet ρ}
    (h : RootSet.IsComap (𝟙 ρ) D D) (hD : D.labels.Subsingleton) {N : ChainNode ρ}
    (hN : D.before ≤ N) (hN' : D.after ≤ N) (hL : D.labels ⊆ N.support)
    {ϖ : NodeFunctions x D.before} (hϖ : (v.chain T l).graphsSumIdeal D.labels = Ideal.span {ϖ})
    (hv : (v.unit D.before N * (v.unit D.after N)⁻¹ : (NodeFunctions x N)ˣ).val =
      (functionsFunctor.map (ChainNode.discHom hx hN)).hom ϖ)
    {c : Rˣ} (hc : (a D.before : NodeFunctions x D.before) - (D.before.disc x).baseHom c ∈
      Ideal.span {ϖ}) (ω : (v.chain T l).RunDet D) :
    ChainPoint.IsRunPushed (NodeUnits.hom T l ha) h ω
      ((show (v.chain T l).algebra from (c ^ (2 * m) : Rˣ).val) • ω) := by
  let A := v.chain T l
  obtain ⟨p, -, hp'⟩ := LanglandsTheory.exists_runPushMap hH (NodeUnits.hom T l ha) h
  have hω := (hp' ω (p ω)).2 rfl
  suffices hpω : p ω = (show A.algebra from (c ^ (2 * m) : Rˣ).val) • ω from hpω ▸ hω
  -- the disc has one point
  have hone : (A.discOn D.labels).points.card = 1 := by
    obtain ⟨j, hj⟩ := D.labels_nonempty
    refine Finset.card_eq_one.2 ⟨x j, Finset.ext fun q =>
      (ChainNode.mem_pointsAt _).trans (Iff.trans ⟨?_, fun hq => ⟨j, hj, hq.symm⟩⟩
        Finset.mem_singleton.symm)⟩
    rintro ⟨i, hi, rfl⟩
    exact congrArg x (hD hi hj)
  -- restriction to the punctured disc
  let O := D.after.offPoints D.labels
  let f : A.discOn D.labels ⟶ O.disc x :=
    ChainNode.discHom hx (D.after.around_le_offPoints D.labels)
  have hf := LanglandsTheory.coordinate_properties (f := f) (discOn_punctured A) rfl hϖ
  have hNO : N ≤ O := by
    refine ⟨hL, fun j hj _ => hN.1 (N.punctured_subset hj), fun i hi j hj hn => ?_⟩
    exact hN.1 (N.punctured_subset (hN'.2.2 i (fun h => hi h.symm) j hj
      (hn.imp fun _ hi => ⟨hL hi.1, hi.2⟩)))
  have ha' : a D.after = a D.before := by
    have e₁ := ha.apply_eq_of_le (hN.trans hNO)
    have e₂ := ha.apply_eq_of_le (hN'.trans hNO)
    exact Units.ext (hf.2.1 (congrArg Units.val (e₂.symm.trans e₁)))
  have hz := v.map_eq_unit_div_unit hN hN' hNO hv
  have hΓ := v.mem_agreeing_iff T l b hb D.agreesOff_before_after
  have h₀ := v.repr_pushSections T l b hb ha (L := D.labels) (n := D.before) h.before_le_lift rfl
  have h₁ := v.repr_pushSections T l b hb ha (L := D.labels) (n := D.after) h.after_le_lift ha'
  have hw : ∑ i, -l (χ i) = 0 := by rw [Finset.sum_neg_distrib, hsum, neg_zero]
  have hw' : ∑ i, (-l (χ i)) ^ 2 = 2 * m := by simp only [neg_sq, hsq]
  have key := eq_zpow_smul_of_isRunPushed hH (g := NodeUnits.hom T l ha) (fun _ => rfl) h hone hϖ
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin d)) (v.frame T l b D.labels D.before)
    (v.frame T l b D.labels D.after) hw hz
    (fun p => (hΓ p).trans (forall_congr' fun i => mul_zpow_eq_iff _ _ _ _ _)) h₀ h₁ hc hω
  rw [hw'] at key
  exact key

/-- **An automorphism by units acts on relative determinants** by an even power of their value. The
exponent is not zero when the cocharacter is not zero at some root. -/
theorem SpacedSteps.exists_isRunPushed_turn_of_ne_zero (hH : IsReductive k H) (T : BorelTorus k H Λ)
    (l : Λ →+ ℤ)
    (hl : ∃ χ, FDComod.weightSpace T.torus (adjointComodule k H) χ ≠ ⊥ ∧ l χ ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧
      ∀ {K : CommAlgCat.{u} k} (p : ChartedPoint K X) (A : SpacedSteps.{u, w} p.value)
        (w : DiscUnits (A.disjoint_points p)) {c : A.algebraˣ} (_ : A.HasValue p w c)
        {D : RootSet A.operation} (h : RootSet.IsComap (𝟙 A.operation) D D) (j : Label A.operation)
        (_ : ∀ i, i = j) (_ : setMultiplicity A.multiplicity D.carrier j = 1)
        (ω : (A.chain p T l).RunDet D), ChainPoint.IsRunPushed (turn p T l w) h ω
          ((show (A.chain p T l).algebra from (c ^ (2 * m) : A.algebraˣ).val) • ω) := by
  obtain ⟨d, b, χ, m, hb, hsum, hsq, -⟩ := exists_basis_weightSpace_adjointComodule hH T l
  refine ⟨m, ?_, fun {K} p A w {c} hc {D} h j hj hD ω => ?_⟩
  · rintro rfl
    obtain ⟨χ₀, h₀, h₁⟩ := hl
    refine h₀ (eq_bot_iff.2 fun v hv => ?_)
    refine ((FDComod.iSupIndep_weightSpace T.torus (adjointComodule k H)) χ₀).le_bot ⟨hv, ?_⟩
    have hv' : v ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
    refine Submodule.span_le.2 ?_ hv'
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem (χ i) (Submodule.mem_iSup_of_mem ?_ (hb i))
    rintro rfl
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (l (χ i))).1
      (hsq.trans (mul_zero 2)) i (Finset.mem_univ i)
    exact h₁ (pow_eq_zero_iff two_ne_zero |>.1 this)
  let N := D.before.offPoints D.labels
  have hN : D.before ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun _ ha => absurd Iff.rfl ha⟩
  have hN' : D.after ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun b hb j hj _ =>
    ⟨b, by_contra fun h => hb ⟨fun h' => h'.resolve_right h, Or.inl⟩, hj⟩⟩
  have hjD : j ∈ D.labels := D.labels_nonempty.elim fun i hi => hj i ▸ hi
  have e := isRunPushed_of_basis hH b hb hsum hsq (A.units p) (hp := (Hom.id A).points_eq p)
    (w.carries (A.units p)) h (fun i _ i' _ => (hj i).trans (hj i').symm) hN hN' subset_rfl
    (A.graphsSumIdeal_eq_span p T l D hj)
    (A.unit_before_mul_inv_unit_after p hj hD hN rfl hjD) (hc D.before j) ω
  unfold turn
  unfold SpacedSteps.chain at *
  with_reducible exact e

end SatakeTheory
