/-
Spaces of residual fields without differential are the cohomological ones.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualBasis
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Spaces of residual fields without differential

A space of residual fields has in each form degree at least as many coordinates as the dimension
of the cohomology of the manifold relative to its `A`-part, so the cohomological spaces are the
smallest ones.  Equality in all degrees means that the differential is zero, and then the space
comes from a gauge fixing and dual bases of the two cohomologies: the classes of its forms are
these bases and its propagator is that of the gauge fixing.

## Main results

* `QuantisationTheory.BVBFV.finrank_cohomologyA_le_card`: cohomology is the lower bound.
* `QuantisationTheory.BVBFV.forall_finrank_eq_card_iff`: the smallest spaces have no differential.
* `QuantisationTheory.BVBFV.exists_equiv_ofBases`: without differential the space is cohomological.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- A unit vector at a coordinate of degree `q` is homogeneous. -/
theorem isHomogeneous_single {q : ℕ} {r : W.Res} (hr : W.deg r = q) :
    IsHomogeneous W q (Pi.single r 1) := fun _ hs =>
  Pi.single_eq_of_ne (fun e => hs ((congrArg W.deg e).trans hr)) _

/-- The homogeneous coefficient vectors of degree `q`, as functions on the coordinates of that
degree. -/
def cycleCoefficients (q : ℕ) : cycles W q →ₗ[ℝ] ({r : W.Res // W.deg r = q} → ℝ) where
  toFun a r := a.1 r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cycleCoefficients_injective (q : ℕ) : Function.Injective (cycleCoefficients W q) :=
  fun a b h => Subtype.ext <| funext fun r => by
    by_cases hr : W.deg r = q
    · exact congrFun h ⟨r, hr⟩
    · rw [a.2.1 r hr, b.2.1 r hr]

/-- There are no more independent cycles of degree `q` than coordinates of that degree. -/
theorem finrank_cycles_le_card (q : ℕ) :
    finrank ℝ (cycles W q) ≤ Fintype.card {r : W.Res // W.deg r = q} :=
  (LinearMap.finrank_le_finrank_of_injective (cycleCoefficients_injective W q)).trans
    (finrank_fintype_fun_eq_card ℝ).le

/-- **Cohomology is the lower bound**: a space of residual fields has in each degree at least as
many coordinates as `H^q(M, ∂₁M)` has dimensions. -/
theorem finrank_cohomologyA_le_card (q : ℕ) :
    finrank ℝ (P.cohomologyA q) ≤ Fintype.card {r : W.Res // W.deg r = q} :=
  (LinearMap.finrank_le_finrank_of_surjective (surjective_classA_cycleForm W q)).trans
    (finrank_cycles_le_card W q)

section ZeroDifferential

variable {W}

/-- Without differential every homogeneous vector is a cycle. -/
theorem mem_cycles_of_differential_eq_zero (h : ∀ r s, W.differential r s = 0) {q : ℕ}
    {a : W.Res → ℝ} (ha : IsHomogeneous W q a) : a ∈ cycles W q :=
  ⟨ha, funext fun s => by simp [differentialA_apply, h]⟩

/-- Without differential only the zero cycle has an exact form. -/
theorem injective_classA_cycleForm (h : ∀ r s, W.differential r s = 0) (q : ℕ) :
    Function.Injective (P.classA q ∘ₗ cycleForm W q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨c, hc⟩ := W.exists_primitive q a.1 (cycleForm W q a) a.2.1
    (fun x w => formA_apply W q a.1 x w) ha
  refine Subtype.ext (funext fun s => ?_)
  rw [← hc s]
  exact Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (h r s)

/-- The cycle of a coordinate of degree `q`. -/
def coordinateCycle (h : ∀ r s, W.differential r s = 0) (q : ℕ)
    (r : {r : W.Res // W.deg r = q}) : cycles W q :=
  ⟨Pi.single r.1 1, mem_cycles_of_differential_eq_zero h (isHomogeneous_single W r.2)⟩

/-- **Without differential the classes of the forms of one degree are a basis** of
`H^q(M, ∂₁M)`. -/
def classBasisA (h : ∀ r s, W.differential r s = 0) (q : ℕ) :
    Basis {r : W.Res // W.deg r = q} ℝ (P.cohomologyA q) :=
  (Pi.basisFun ℝ {r : W.Res // W.deg r = q}).map <|
    (LinearEquiv.ofBijective (cycleCoefficients W q) ⟨cycleCoefficients_injective W q, fun v =>
      ⟨⟨fun r => if hr : W.deg r = q then v ⟨r, hr⟩ else 0,
        mem_cycles_of_differential_eq_zero h fun _ hr => dif_neg hr⟩,
        funext fun r => dif_pos r.2⟩⟩).symm.trans <|
      LinearEquiv.ofBijective (P.classA q ∘ₗ cycleForm W q)
        ⟨injective_classA_cycleForm h q, surjective_classA_cycleForm W q⟩

theorem classBasisA_apply (h : ∀ r s, W.differential r s = 0) (q : ℕ)
    (r : {r : W.Res // W.deg r = q}) :
    classBasisA h q r = P.classA q (cycleForm W q (coordinateCycle h q r)) := by
  have key : ∀ v a, cycleCoefficients W q a = v →
      ((LinearEquiv.ofBijective (cycleCoefficients W q) ⟨cycleCoefficients_injective W q,
        fun v => ⟨⟨fun r => if hr : W.deg r = q then v ⟨r, hr⟩ else 0,
          mem_cycles_of_differential_eq_zero h fun _ hr => dif_neg hr⟩,
          funext fun r => dif_pos r.2⟩⟩).symm v) = a := fun v a e =>
    (LinearEquiv.symm_apply_eq _).2 e.symm
  rw [classBasisA, Basis.map_apply, LinearEquiv.trans_apply,
    key _ (coordinateCycle h q r) (funext fun s => ?_)]
  · rfl
  · simp [cycleCoefficients, coordinateCycle, Pi.single_apply, Subtype.ext_iff]

end ZeroDifferential

/-- Without differential the numbers of coordinates are the dimensions of the cohomology. -/
theorem finrank_cohomologyA_eq_card (h : ∀ r s, W.differential r s = 0) (q : ℕ) :
    finrank ℝ (P.cohomologyA q) = Fintype.card {r : W.Res // W.deg r = q} :=
  finrank_eq_card_basis (classBasisA h q)

/-- **The smallest spaces are those without differential.** -/
theorem forall_finrank_eq_card_iff :
    (∀ q, finrank ℝ (P.cohomologyA q) = Fintype.card {r : W.Res // W.deg r = q}) ↔
      ∀ r s, W.differential r s = 0 := by
  refine ⟨fun h r s => ?_, finrank_cohomologyA_eq_card W⟩
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (surjective_classA_cycleForm W (W.deg r))
  have hfin : finrank ℝ (cycles W (W.deg r)) =
      finrank ℝ ({t : W.Res // W.deg t = W.deg r} → ℝ) := by
    rw [finrank_fintype_fun_eq_card]
    exact le_antisymm (finrank_cycles_le_card W _) ((h _).symm.le.trans hle)
  obtain ⟨a, ha⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
    (cycleCoefficients_injective W _)) (Pi.single ⟨r, rfl⟩ 1)
  have hsingle : a.1 = Pi.single r 1 := funext fun t => by
    by_cases ht : W.deg t = W.deg r
    · refine (congrFun ha ⟨t, ht⟩).trans ?_
      simp [Pi.single_apply, Subtype.ext_iff]
    · rw [a.2.1 t ht, Pi.single_eq_of_ne fun e : t = r => ht (e ▸ rfl)]
  have := congrFun a.2.2 s
  simpa [differentialA_apply, hsingle, Pi.single_apply, Finset.sum_ite_eq'] using this

section Converse

variable {W} (h : ∀ r s, W.differential r s = 0)

include h

/-- Without differential every vector is killed by the transposed differential. -/
theorem differentialB_eq_zero (b : W.Res → ℝ) : differentialB W b = 0 :=
  funext fun r => by simp [differentialB_apply, h]

/-- The closed form of the dual coordinate `r`, of degree `q = d - deg r`. -/
def coordinateCocycle (q : ℕ) (r : {r : W.Res // n + 1 - W.deg r = q}) : P.closedB q :=
  ⟨formB W q (Pi.single r.1 1), LinearMap.mem_ker.2 <|
    extDeriv_formB_eq_zero W q (differentialB_eq_zero h _) fun _ hs =>
      Pi.single_eq_of_ne (fun e => hs ((congrArg (fun t => n + 1 - W.deg t) e).trans r.2)) _⟩

/-- The two families of classes are dual. -/
theorem classPairing_coordinate {p q : ℕ} (hp : p ≤ n + 1) (hq : n + 1 - p = q)
    (i : {r : W.Res // n + 1 - W.deg r = q}) (j : {r : W.Res // W.deg r = p}) :
    classPairing P p q (P.classB q (coordinateCocycle h q i)) (classBasisA h p j) =
      if i.1 = j.1 then 1 else 0 := by
  subst hq
  rw [classBasisA_apply, classPairing_apply]
  refine (wedgeIntegral_form W hp (Pi.single j.1 1) (Pi.single i.1 1)
    (isHomogeneous_single W j.2)).trans ?_
  simp [Pi.single_apply, eq_comm]

omit h in
/-- The coordinates of form degree `d - q` are those whose dual form has degree `q`. -/
def complementEquiv {q : ℕ} (hq : q ≤ n + 1) :
    {r : W.Res // W.deg r = n + 1 - q} ≃ {r : W.Res // n + 1 - W.deg r = q} :=
  Equiv.subtypeEquivRight fun r => by have := W.deg_le r; omega

/-- **Without differential the classes of the dual forms of one degree are a basis** of
`H^q(M, ∂₂M)`. -/
theorem exists_classBasisB (q : ℕ) :
    ∃ β : Basis {r : W.Res // n + 1 - W.deg r = q} ℝ (P.cohomologyB q),
      ∀ i, β i = P.classB q (coordinateCocycle h q i) := by
  by_cases hq : q ≤ n + 1
  · obtain ⟨β, hβ⟩ := exists_basis_of_dual (classPairing P (n + 1 - q) q)
      ((classBasisA h (n + 1 - q)).reindex (complementEquiv hq))
      (v := fun i => P.classB q (coordinateCocycle h q i))
      (fun i j => by
        rw [Basis.reindex_apply, classPairing_coordinate h (Nat.sub_le _ _) (by omega)]
        by_cases e : i = j
        · subst e; simp [complementEquiv]
        · rw [if_neg e, if_neg]
          exact fun e' => e (Subtype.ext e'))
      fun y hy => eq_zero_of_classPairing_right P (p := n + 1 - q) (by omega) y fun x => by
        rw [hy]; rfl
    exact ⟨β, congrFun hβ⟩
  · have := subsingleton_cohomologyB P (q := q) (not_le.1 hq)
    have : IsEmpty {r : W.Res // n + 1 - W.deg r = q} :=
      ⟨fun r => hq (r.2 ▸ Nat.sub_le _ _)⟩
    exact ⟨Basis.empty _, fun i => isEmptyElim i⟩

omit h

/-- The form of a unit vector is the representative. -/
theorem formA_single (q : ℕ) (r : W.Res) : formA W q (Pi.single r 1) = chiTerm W q r := by
  simp [formA, Pi.single_apply, Finset.sum_ite_eq']

/-- The dual form of a unit vector is the dual representative. -/
theorem formB_single (q : ℕ) (r : W.Res) :
    formB W q (Pi.single r 1) = chiDualTerm W q r := by
  simp [formB, Pi.single_apply, Finset.sum_ite_eq']

/-- The value of a product on pairs of points does not see how the degrees are read. -/
theorem crossValue_single {p q N : ℕ} (r : W.Res) (hp : W.deg r = p)
    (hq : n + 1 - W.deg r = q) (x y : P.M)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue ((formA W p (Pi.single r 1)).1 x) ((formB W q (Pi.single r 1)).1 y) w =
      crossValue ((W.chi r).1 x) ((W.chiDual r).1 y) w := by
  subst hp hq
  rw [formA_single, formB_single, chiTerm, dif_pos rfl, chiDualTerm, dif_pos rfl]

end Converse

/-- **A space of residual fields without differential is cohomological**: it is, up to the order
of the coordinates, the space of a gauge fixing and dual bases of the two cohomologies, with the
same degrees, forms and propagator. -/
theorem exists_equiv_ofBases (h : ∀ r s, W.differential r s = 0) :
    ∃ (gf : GaugeFixing P) (c : ResidualBases gf) (e : (ResidualSpace.ofBases c).Res ≃ W.Res),
      (ResidualSpace.ofBases c).propagator = W.propagator ∧
      (∀ t, W.deg (e t) = (ResidualSpace.ofBases c).deg t) ∧
      (∀ t q, chiTerm (ResidualSpace.ofBases c) q t = chiTerm W q (e t)) ∧
      ∀ t q, chiDualTerm (ResidualSpace.ofBases c) q t = chiDualTerm W q (e t) := by
  choose β hβ using exists_classBasisB h
  let repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p := fun p =>
    (classBasisA h p).constr ℝ fun r => cycleForm W p (coordinateCycle h p r)
  let repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p := fun p =>
    (β p).constr ℝ (coordinateCocycle h p)
  let m : Fin (n + 2) → ℕ := fun p => Fintype.card {r : W.Res // W.deg r = p}
  let num : ∀ p : Fin (n + 2), {r : W.Res // W.deg r = p} ≃ Fin (m p) :=
    fun p => Fintype.equivFin _
  let flipDeg : ∀ p : Fin (n + 2),
      {r : W.Res // W.deg r = p} ≃ {r : W.Res // n + 1 - W.deg r = n + 1 - p} := fun p =>
    Equiv.subtypeEquivRight fun r => by have := W.deg_le r; have := p.2; omega
  let eA : ∀ p : Fin (n + 2), Basis (Fin (m p)) ℝ (P.cohomologyA p) := fun p =>
    (classBasisA h p).reindex (num p)
  let eB : ∀ p : Fin (n + 2), Basis (Fin (m p)) ℝ (P.cohomologyB (n + 1 - p)) := fun p =>
    (β (n + 1 - p)).reindex ((flipDeg p).symm.trans (num p))
  have hA : ∀ (p : Fin (n + 2)) i, repA _ (eA p i) =
      cycleForm W p (coordinateCycle h p ((num p).symm i)) := fun p i => by
    simp only [repA, eA, Basis.reindex_apply, Basis.constr_basis]
  have hB : ∀ (p : Fin (n + 2)) i, repB _ (eB p i) =
      coordinateCocycle h _ (flipDeg p ((num p).symm i)) := fun p i => by
    simp only [repB, eB, Basis.reindex_apply, Basis.constr_basis]
    rfl
  have hdual : ∀ p i j, P.wedgeIntegral (repB _ (eB p i)).1.1 (repA _ (eA p j)).1.1 =
      if i = j then 1 else 0 := fun p i j => by
    rw [hA, hB]
    refine (wedgeIntegral_form W (Nat.lt_succ_iff.1 p.2) (Pi.single ((num p).symm j).1 1)
      (Pi.single ((num p).symm i).1 1) (isHomogeneous_single W ((num p).symm j).2)).trans ?_
    by_cases e : i = j
    · subst e; simp [Pi.single_apply]
    · have : ((num p).symm j).1 ≠ ((num p).symm i).1 := fun e' =>
        e ((num p).symm.injective (Subtype.ext e'.symm))
      simp [Pi.single_apply, e, this]
  let sigma : (Σ p : Fin (n + 2), Fin (m p)) ≃ W.Res :=
    (Equiv.sigmaCongrRight fun p => (num p).symm).trans <|
      (Equiv.sigmaCongrRight fun p => Equiv.subtypeEquivRight
        (q := fun r => (⟨W.deg r, Nat.lt_succ_of_le (W.deg_le r)⟩ : Fin (n + 2)) = p) fun r =>
          ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩).trans <|
        Equiv.sigmaFiberEquiv _
  have hsigma : ∀ t, sigma t = ((num t.1).symm t.2).1 := fun _ => rfl
  let gf : GaugeFixing P :=
    { repA := repA
      classA_repA := fun p => LinearMap.congr_fun ((classBasisA h p).ext
        (f₁ := P.classA p ∘ₗ repA p) (f₂ := LinearMap.id) fun r => by
          simp only [repA, LinearMap.comp_apply, Basis.constr_basis, LinearMap.id_apply]
          exact (classBasisA_apply h p r).symm)
      repB := repB
      classB_repB := fun p => LinearMap.congr_fun ((β p).ext
        (f₁ := P.classB p ∘ₗ repB p) (f₂ := LinearMap.id) fun r => by
          simp only [repB, LinearMap.comp_apply, Basis.constr_basis, LinearMap.id_apply]
          exact (hβ p r).symm)
      propagator := W.propagator
      isPropagator := ⟨W.smooth_propagator, W.propagator_aPart, W.propagator_bPart,
        ⟨m, eA, eB, hdual, fun x hx w => by
          rw [W.extDeriv_propagator x hx w]
          simp only [Finset.mul_sum]
          rw [← Fintype.sum_sigma', ← sigma.sum_comp]
          refine Finset.sum_congr rfl fun t _ => ?_
          have e : W.deg (sigma t) = (t.1 : ℕ) := ((num t.1).symm t.2).2
          rw [hA, hB]
          refine (congrArg (fun d : ℕ => (-1 : ℝ) ^ (n + (n + 1) * d) * _) e).trans ?_
          exact congrArg _ (crossValue_single (sigma t) e (by rw [e]) x.1 x.2 w).symm⟩,
        W.propagator_sphere⟩ }
  refine ⟨gf, { rank := m, basisA := eA, basisB := eB, duality := hdual }, sigma, rfl,
    fun t => ((num t.1).symm t.2).2, fun t q => ?_, fun t q => ?_⟩
  · have e : W.deg (sigma t) = (t.1 : ℕ) := ((num t.1).symm t.2).2
    refine Eq.trans ?_ (formA_single q (sigma t))
    by_cases ht : (t.1 : ℕ) = q
    · subst ht
      exact (dif_pos rfl).trans (congrArg Subtype.val (hA t.1 t.2))
    · rw [formA_single, chiTerm, chiTerm, dif_neg ((e.symm ▸ ht : W.deg (sigma t) ≠ q))]
      exact dif_neg ht
  · have e : W.deg (sigma t) = (t.1 : ℕ) := ((num t.1).symm t.2).2
    refine Eq.trans ?_ (formB_single q (sigma t))
    by_cases ht : n + 1 - (t.1 : ℕ) = q
    · subst ht
      exact (dif_pos rfl).trans (congrArg Subtype.val (hB t.1 t.2))
    · rw [formB_single, chiDualTerm, chiDualTerm,
        dif_neg ((e.symm ▸ ht : n + 1 - W.deg (sigma t) ≠ q))]
      exact dif_neg ht

end QuantisationTheory.BVBFV
