/-
On a manifold with boundary constants are changes of data.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.BoundaryPairing.TwoFieldValue
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.ChangePath
import Canon.Lemmas.QuantisationTheory.BVBFV.Changes.SimpleSeries
import Canon.Lemmas.QuantisationTheory.BVBFV.DiscSpace.InteriorForms
import Canon.Lemmas.QuantisationTheory.BVBFV.FramingGroup

/-!
# Constants as changes of data

On a boundary with points there is a form with integral one, so the identity is a simple operator
without fields and without derivative, and multiplication by a series in `ħ` that starts with one is
a change of data for a constant boundary operator.

## Main results

* `QuantisationTheory.BVBFV.isSimpleSeries_one`: the identity is a simple operator.
* `QuantisationTheory.BVBFV.areJoined_series_smul`: **constants as changes of data.**
-/

open Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- A sum over the divisions with nothing in the first part has one term. -/
theorem splitSum_of_nil {W : GradedSpace} {R : Type*} [CommRing R]
    {Φ : List W.Point → List W.Point → R} (h : ∀ x S T, Φ (x :: S) T = 0) (l : List W.Point) :
    splitSum Φ l = Φ [] l := by
  induction l generalizing Φ with
  | nil => simp
  | cons x l ih =>
    rw [splitSum_cons, ih fun y S T => h x (y :: S) T, h, zero_add, ih fun y S T => ?_]
    · simp [GradedSpace.listDegree]
    · rw [h, mul_zero]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N]

/-- A smooth form may be cut off at an open and closed part. -/
theorem exists_sideForm_eq {s : Set N} (hs : IsClopen s) {p : ℕ}
    {κ : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin p]→L[ℝ] ℝ} (hκ : Manifold.IsSmoothForm (𝓡 n) κ) :
    ∃ κ' ∈ sideForms n N s p, ∀ y ∈ s, κ' y = κ y := by
  obtain ⟨κ', hκ', heq, hzero⟩ := Manifold.BoundaryKernel.exists_isSmoothForm_eq_outside
    (η := κ) hs.compl.1 hs.compl.2 Subset.rfl fun x _ => hκ.contDiffWithinAt x
  exact ⟨κ', ⟨hκ', fun y hy => (hzero y).resolve_right fun h => h.1 hy⟩,
    fun y hy => (heq y fun h => h hy).1⟩

/-- **A form with integral one** on a part with points. -/
theorem exists_sideForm_integral_eq_one (oN : Manifold.Orientation (𝓡 n) N) {s : Set N}
    (hs : IsClopen s) (hne : s.Nonempty) :
    ∃ γ : SideForm n N s, Manifold.integral (𝓡 n) oN γ.2.1 = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, ha⟩ := AcyclicPair.exists_form_ne_zero (show 0 ≤ n by omega)
  obtain ⟨κ, hκ, hκx⟩ := Manifold.exists_isSmoothForm_apply_eq x a
  obtain ⟨β, hβ, hβκ⟩ := exists_sideForm_eq hs hκ
  obtain ⟨γ₀, h⟩ := exists_formPairing_eq_one oN (Nat.add_zero n) ⟨β, hβ⟩ fun h0 => ha <| by
    rw [← hκx, ← hβκ x hx]
    exact congrFun h0 x
  obtain ⟨γ, hγ, hγ₀⟩ := exists_sideForm_eq hs γ₀.2.1
  refine ⟨⟨n + 0, _, wedgeForms_mem_sideForms ⟨γ, hγ⟩ hβ.1⟩,
    (congrArg (Manifold.integral (𝓡 n) oN) (funext fun y => ?_)).trans h⟩
  by_cases hy : y ∈ s
  · simp only [Manifold.wedgeForms, hγ₀ y hy]
    rfl
  · exact (Manifold.BoundaryKernel.wedgeForms_eq_zero_right (hβ.2 y hy)).trans
      (Manifold.BoundaryKernel.wedgeForms_eq_zero_right (hβ.2 y hy)).symm

variable {ι ρ : Type} {deg : ρ → ℕ} {P : PolarisedManifold n}

/-- Letters can only be taken out of words. -/
theorem ne_nil_of_mem_lettersOut_left {R : Type} [Ring R] {inA : Bool} {Is : List (List ι)}
    {d : List (List ι) × List ι × R} (h : d ∈ lettersOut R n inA Is) : d.1 ≠ [] := by
  cases Is with
  | nil => exact absurd h List.not_mem_nil
  | cons I Is =>
    rcases List.mem_append.1 h with h | h
    all_goals
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
      exact List.cons_ne_nil _ _

/-- **The identity is a simple operator** if the boundary has points: it multiplies by the integral
of a form. -/
theorem isSimpleSeries_one [Nonempty P.N] (hn : n ≠ 0) :
    IsSimpleSeries (1 : StateOperator P ι deg) := by
  obtain ⟨inA, hne⟩ : ∃ inA : Bool, (bif inA then P.aPart else P.aPartᶜ).Nonempty := by
    obtain ⟨y⟩ := ‹Nonempty P.N›
    by_cases hy : y ∈ P.aPart
    · exact ⟨true, y, hy⟩
    · exact ⟨false, y, hy⟩
  have hs : IsClopen (bif inA then P.aPart else P.aPartᶜ) := by
    cases inA
    · exact P.isClopen_aPart.compl
    · exact P.isClopen_aPart
  obtain ⟨γ, hγ⟩ := exists_sideForm_integral_eq_one P.boundaryOrientation hs hne
  let M : List (List ι) → SideForm n P.N (bif inA then P.aPart else P.aPartᶜ) := fun Is =>
    if Is = [] then γ else ⟨0, 0⟩
  have hop : ∀ (F : OrderedStates P ι deg) l,
      simpleOperator P.boundaryOrientation inA [] M F.1 l = F.1 l := fun F l => by
    obtain ⟨⟨hF, -, -⟩, -⟩ := F.2
    rw [simpleOperator_eq_splitSum, splitSum_of_nil fun x S T => ?_]
    · have hsign : fieldSign (sideGraded γ).1
          ([] : List (compositeSpace n P.N ι ρ P.aPart deg).Point) = 1 := by
        simp [fieldSign, formParity]
      have hval : collapsedValue P.boundaryOrientation inA [] (sideGraded γ).2 F.1 l =
          ((Manifold.integral (𝓡 n) P.boundaryOrientation γ.2.1 : ℝ) : ℂ) • F.1 l :=
        dif_neg fun h => h rfl
      rw [divisionTerm_of_onPart hn (fun x hx => absurd hx List.not_mem_nil), List.map_nil,
        show M [] = γ from if_pos rfl, collapsedSeries, productForm_nil, hsign, hval, hγ]
      simp [lettersOut]
    · by_cases hS : OnPart inA (x :: S)
      · have h0 : ∀ J : List ι, ∀ Is : List (List ι), Is ≠ [] → collapsedSeries
            P.boundaryOrientation inA J (sideGraded (M Is)) F.1 (x :: S) T = 0 := fun J Is hIs => by
          rw [show M Is = ⟨0, 0⟩ from if_neg hIs]
          exact collapsedSeries_zero hF J 0 _ _
        rw [divisionTerm_of_onPart hn hS, h0 _ ((x :: S).map fieldWord) (List.cons_ne_nil _ _),
          zero_add, if_pos rfl]
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
        rw [h0 _ _ (ne_nil_of_mem_lettersOut_left hd), mul_zero]
      · exact if_neg hS
  refine ⟨Unit, fun _ => 1, fun _ => inA, fun _ => [], fun _ => M, fun F l e =>
    ⟨toFinite _, ?_⟩⟩
  rw [finsum_eq_sum_of_fintype]
  simp [hop]

/-- The rate at which the series `1 + t x` changes, for a series `x` without constant term, has no
constant term. -/
theorem coeff_rate {x : LaurentSeries ℂ} (hx : ∀ e ≤ 0, x.coeff e = 0) (t : ℝ) :
    (1 + HahnSeries.C (t : ℂ) * x ≠ 0) ∧
      ∀ e ≤ 0, (x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹).coeff e = 0 := by
  have hmem : 1 + HahnSeries.C (t : ℂ) * x ∈ framingConstants := by
    refine ⟨fun e he => ?_, Or.inl ?_⟩
    · rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hx e he.le,
        smul_zero, add_zero, HahnSeries.coeff_one, if_neg he.ne]
    · rw [HahnSeries.coeff_add, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, hx 0 le_rfl,
        smul_zero, add_zero, HahnSeries.coeff_one, if_pos rfl]
  refine ⟨(ne_zero_and_order_eq_zero hmem).1, fun e he => ?_⟩
  rw [FieldTheoryResults.BVBFV.coeff_mul_eq_sum_Icc (a₀ := 1) (e₀ := 0) (fun i hi => hx i (by omega))
    (inv_mem_framingConstants hmem).1, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : Module.End R M) (x : M)

theorem commutator_scalar (c : R) : (A * c • 1 - c • 1 * A) x = 0 := by
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self, LinearMap.zero_apply]

theorem apply_zero_sub_scalar (c y : R) :
    A 0 - (-c • (1 : Module.End R M)) (y • x) = (c * y) • x := by
  rw [map_zero, zero_sub, LinearMap.smul_apply, Module.End.one_apply, neg_smul, neg_neg, smul_smul]

end Modules

variable {D Ω₀ : StateOperator P ι deg} {φ : OrderedStates P ι deg}

/-- **Constants that start with one are changes of data** for a constant boundary operator, if the
boundary has points. -/
theorem areJoined_series_smul [Nonempty P.N] (hn : n ≠ 0) (hΩ : RaisesOrder Ω₀)
    (hφ : (D + Ω₀) φ = 0) {w : LaurentSeries ℂ} (hw : ∀ e < 0, w.coeff e = 0)
    (hw₀ : w.coeff 0 = 1) : AreJoined ⊤ D Ω₀ Ω₀ φ (w • φ) := by
  set x := w - 1 with hx
  have hx₀ : ∀ e ≤ 0, x.coeff e = 0 := fun e he => by
    rcases he.lt_or_eq with he | rfl
    · rw [hx, HahnSeries.coeff_sub, hw e he, HahnSeries.coeff_one, if_neg he.ne, sub_zero]
    · rw [hx, HahnSeries.coeff_sub, hw₀, HahnSeries.coeff_one, if_pos rfl, sub_self]
  obtain ⟨c, hc⟩ := φ.2.2
  have hc' : HasOrderAtLeast listWeight (2 * x.order + c) (x • φ).1 :=
    VanishesBelow.series_smul hc x
  have hval : ∀ (t : ℝ) l e, ((((1 : LaurentSeries ℂ) + HahnSeries.C (t : ℂ) * x) •
      φ).1 l).coeff e = (φ.1 l).coeff e + t * ((x • φ).1 l).coeff e := fun t l e => by
    rw [← coeff_smul_state (t : ℂ) (x • φ) l e, smul_smul]
    show ((1 + HahnSeries.C (t : ℂ) * x) * φ.1 l).coeff e = _
    rw [add_mul, one_mul, HahnSeries.coeff_add]
    rfl
  refine ⟨fun _ => Ω₀, fun t => -(x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹) • 1,
    fun t => ((1 : LaurentSeries ℂ) + HahnSeries.C (t : ℂ) * x) • φ, fun _ => 0,
    min c (2 * x.order + c), ⟨fun t _ => ⟨?_, fun m F hF l hl => ?_, hΩ, ?_, fun F l e => ?_⟩,
      fun t _ => ⟨?_, fun _ _ => rfl, fun l e => ?_⟩⟩, fun t _ => ⟨fun l e he => ?_, trivial⟩, rfl,
    rfl, by simp, by simp [hx]⟩
  · exact SMulMemClass.smul_mem _
      (NonUnitalAlgebra.subset_adjoin _ (Or.inr (isSimpleSeries_one hn)))
  · simp [hF l hl]
  · intro d F hF l e he
    refine (QuantisationTheory.BVBFV.coeff_mul_eq_sum_Icc _ (F.1 l) e 1 0 (fun a ha => ?_) fun a ha =>
      hF l _ (by omega)).trans (by simp)
    rw [HahnSeries.coeff_neg, (coeff_rate hx₀ t).2 a (by omega), neg_zero]
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rw [show (Ω₀ * -(x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹) • 1 -
      -(x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹) • 1 * Ω₀) F = 0 from commutator_scalar _ _ _]
    rfl
  · rw [map_smul, hφ, smul_zero]
  · simp only [hval]
    refine (((hasDerivAt_id t).ofReal_comp.mul_const _).const_add _).hasDerivWithinAt.congr_deriv ?_
    have h := apply_zero_sub_scalar (D + Ω₀) φ (x * (1 + HahnSeries.C (t : ℂ) * x)⁻¹)
      (1 + HahnSeries.C (t : ℂ) * x)
    rw [inv_mul_cancel_right₀ (coeff_rate hx₀ t).1] at h
    rw [Complex.ofReal_one, one_mul]
    exact congrArg (fun F : OrderedStates P ι deg => (F.1 l).coeff e) h.symm
  · rw [hval, hc l e (he.trans_le (min_le_left _ _)), hc' l e (he.trans_le (min_le_right _ _)),
      mul_zero, add_zero]

end QuantisationTheory.BVBFV
