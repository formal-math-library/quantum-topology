import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.AdjointWeights
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.RunScalar
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.UnitFrames

/-!
# Cocharacters on the relative determinant of a run

Let a cocharacter `l` glue trivial bundles, so that the bundles before and after a run at one label
differ by its value at a generator `ϖ` of the ideal of the point.  Then its value at a unit acts on
the relative determinant of the run by an even power of the value of the unit at the point.  Half
the exponent is the sum of the squares of the values of `l` at the positive roots, so it has the
parity of the value of `l` at their sum.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.5.

## Main results

* `SatakeTheory.exists_isRunPushed_cocharacter`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

namespace NodeUnits

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {hx : IsClusterDisjoint X (colour ρ) x} (v : NodeUnits hx)

/-- Units of equal nodes are equal. -/
theorem mapUnit_unit_of_eq {m m' n n' : ChainNode ρ} (e : m = n) (e' : m' = n')
    (g : m'.disc x ⟶ n'.disc x) (hg : g.map = 𝟙 R) : mapUnit g (v.unit m m') = v.unit n n' := by
  subst e e'
  obtain rfl : g = 𝟙 _ := PuncturedDiscData.Hom.ext hg
  refine Units.ext ?_
  change (functionsFunctor.map (𝟙 (m'.disc x))).hom _ = _
  rw [functionsFunctor.map_id]
  rfl

variable {v} {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)}
  {a : ∀ n : ChainNode ρ, (NodeFunctions x n)ˣ}

/-- Units that carry a cocycle to itself restrict to each other. -/
theorem Carries.apply_eq_of_le (ha : Carries v v (𝟙 ρ) (𝟙 R) hp a) {n n' : ChainNode ρ}
    (h : n ≤ n') : a n' = mapUnit (ChainNode.discHom hx h) (a n) := by
  have e := ha h
  rw [v.mapUnit_unit_of_eq (ChainNode.lift_id n) (ChainNode.lift_id n') _ rfl, mul_comm] at e
  exact mul_right_cancel e

variable (v) in
/-- The ratio of the units of two nodes restricts. -/
theorem unit_div_unit {m m' n n' : ChainNode ρ} (h : m ≤ n) (h' : m' ≤ n) (hn : n ≤ n') :
    v.unit m n' * (v.unit m' n')⁻¹ =
      mapUnit (ChainNode.discHom hx hn) (v.unit m n * (v.unit m' n)⁻¹) := by
  rw [← v.unit_mul h hn, ← v.unit_mul h' hn, mul_inv, map_mul, map_inv, mul_mul_mul_comm,
    mul_inv_cancel, mul_one]

variable (v) in
/-- A function that restricts to the ratio of the units of two nodes does so further on. -/
theorem map_eq_unit_div_unit {m m' n n' : ChainNode ρ} (h : m ≤ n) (h' : m' ≤ n) (hn : n ≤ n')
    {ϖ : NodeFunctions x m} (hϖ : (v.unit m n * (v.unit m' n)⁻¹ : (NodeFunctions x n)ˣ).val =
      (functionsFunctor.map (ChainNode.discHom hx h)).hom ϖ) :
    (functionsFunctor.map (ChainNode.discHom hx (h.trans hn))).hom ϖ =
      (v.unit m n' * (v.unit m' n')⁻¹ : (NodeFunctions x n')ˣ).val := by
  have e : ChainNode.discHom hx h ≫ ChainNode.discHom hx hn = ChainNode.discHom hx (h.trans hn) :=
    PuncturedDiscData.Hom.ext (Category.id_comp _)
  rw [v.unit_div_unit h h' hn, ← e, functionsFunctor.map_comp]
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, ← hϖ]
  rfl

end NodeUnits

/-- Coordinates that differ by powers of two units differ by those of their ratio. -/
theorem mul_zpow_eq_iff {A : Type*} [CommRing A] (a b : A) (u u' : Aˣ) (n : ℤ) :
    a * (u ^ n : Aˣ).val = b * (u' ^ n : Aˣ).val ↔ a * ((u * u'⁻¹) ^ n : Aˣ).val = b := by
  rw [mul_zpow, inv_zpow, Units.val_mul, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **The value of a cocharacter at a unit acts on the relative determinant of a run** at one label
by an even power of the value of the unit at the point, with half the exponent of the parity of the
pairing with `2ρ`, when the cocharacter glues the bundles before and after the run at a generator of
the ideal of the point. -/
theorem exists_isRunPushed_cocharacter (hH : IsReductive k H) (T : BorelTorus k H Λ) (l : Λ →+ ℤ) :
    ∃ m : ℤ, (2 : ℤ) ∣ m - l T.twoRho ∧
      ∀ {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
        {hx : IsClusterDisjoint X (colour ρ) x} (v : NodeUnits hx)
        {hp : ∀ i, x i = testHom (𝟙 R) ≫ x (labelMap (𝟙 ρ) i)}
        {a : ∀ n : ChainNode ρ, (NodeFunctions x n)ˣ}
        (ha : NodeUnits.Carries v v (𝟙 ρ) (𝟙 R) hp a) {D : RootSet ρ}
        (h : RootSet.IsComap (𝟙 ρ) D D), D.labels.Subsingleton →
        ∀ {N : ChainNode ρ} (hN : D.before ≤ N), D.after ≤ N → D.labels ⊆ N.support →
        ∀ {ϖ : NodeFunctions x D.before}, (v.chain T l).graphsSumIdeal D.labels = Ideal.span {ϖ} →
          (v.unit D.before N * (v.unit D.after N)⁻¹ : (NodeFunctions x N)ˣ).val =
            (functionsFunctor.map (ChainNode.discHom hx hN)).hom ϖ →
        ∀ {c : Rˣ}, (a D.before : NodeFunctions x D.before) - (D.before.disc x).baseHom c ∈
          Ideal.span {ϖ} →
        ∀ ω : (v.chain T l).RunDet D, ChainPoint.IsRunPushed (NodeUnits.hom T l ha) h ω
          ((show (v.chain T l).algebra from (c ^ (2 * m) : Rˣ).val) • ω) := by
  obtain ⟨d, b, χ, m, hb, hsum, hsq, hm⟩ := exists_basis_weightSpace_adjointComodule hH T l
  refine ⟨m, hm, ?_⟩
  intro ρ R x hx v hp a ha D h hD N hN hN' hL ϖ hϖ hv c hc ω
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

end SatakeTheory
