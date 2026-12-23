/-
Forms on the complex of a space of residual fields, with test coordinates.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.LeafShift.MasterForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.ExactSpace
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualSquareOnTests

/-!
# Forms on one complex with test coordinates

Between two spaces of residual fields on one complex the duality of the representatives is not
kept, but the forms still carry the differential of the complex and differ from the propagator by
forms smooth at all pairs with the conditions on the parts.  The master equation needs no more:
with test coordinates added, the master operator of the space and the derivation by the
differential kill the state of such forms.

## Main definitions

* `QuantisationTheory.BVBFV.IsComplexForms`: forms on the complex of a space.
* `QuantisationTheory.BVBFV.complexTests`: the forms with test coordinates.

## Main results

* `QuantisationTheory.BVBFV.coeff_master_complexTests_add_derivation_eq_zero`.
* `QuantisationTheory.BVBFV.feynmanState_complexTests_dead`.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W : ResidualSpace P)

/-- **Forms on the complex of a space**: smooth, with the conditions on the parts, carrying the
differential of the complex, with a propagator for their kernel that differs from that of the
space by a smooth form with the conditions. -/
structure IsComplexForms (η : P.PairForm n)
    (χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
    (χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ) :
    Prop where
  /-- The change of the propagator. -/
  isRegular_sub : IsRegular P univ (η - W.propagator)
  /-- The representatives of the `A`-fields. -/
  chi_mem : ∀ r, χ r ∈
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r)
  /-- The representatives of the `B`-fields. -/
  chiDual_mem : ∀ r, χd r ∈
    Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r)
  /-- The differential of the forms of the `A`-fields. -/
  extDeriv_chi : ∀ r x (w : Fin (W.deg r + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (χ r) x w =
      ∑ s, W.differential r s * wedgeValue [⟨W.deg s, χ s x⟩] w
  /-- The differential of the forms of the `B`-fields. -/
  extDeriv_chiDual : ∀ s x (w : Fin (n + 1 - W.deg s + 1) → EuclideanSpace ℝ (Fin (n + 1))),
    Manifold.extDeriv (𝓡∂ (n + 1)) (χd s) x w =
      ∑ r, (-1) ^ (n + 1 + W.deg r) * W.differential r s *
        wedgeValue [⟨n + 1 - W.deg r, χd r x⟩] w
  /-- The kernel of the forms. -/
  extDeriv_eta : ∀ x : P.M × P.M, x.1 ≠ x.2 →
    ∀ w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)),
      Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) η x w =
        ∑ r, (-1) ^ (n + (n + 1) * W.deg r) * crossValue (χ r x.1) (χd r x.2) w

variable {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ)
  (η : P.PairForm n)
  (χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ)
  (χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ)

/-- The representatives on the side of the `A`-fields with those of the test coordinates. -/
def complexChi : ∀ r : (withTests W inA hp β).Res,
    (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin ((withTests W inA hp β).deg r)]→L[ℝ] ℝ
  | Sum.inl r => χ r
  | Sum.inr te => probeChi inA β te

/-- The representatives on the side of the `B`-fields with those of the test coordinates. -/
def complexChiDual : ∀ r : (withTests W inA hp β).Res, (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - (withTests W inA hp β).deg r)]→L[ℝ] ℝ
  | Sum.inl r => χd r
  | Sum.inr te => probeChiDual inA hp β te

/-- **The forms with test coordinates**, on the variables of the space with test coordinates. -/
abbrev complexTests : GaugeData n P.M P.N :=
  (withTests W inA hp β).withForms η (complexChi W inA hp β χ) (complexChiDual W inA hp β χd)

variable {W} {inA} {hp} {β} {η} {χ} {χd}
  (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))

namespace IsComplexForms

variable (h : IsComplexForms W η χ χd)

include h


/-- The propagator is smooth on the blown-up pairs. -/
theorem smooth_eta : IsSmoothOnTwoPoints P η := by
  simpa using isSmoothOnTwoPointsIn_univ_iff.1
    (h.isRegular_sub.isAdmissible.smooth.add (isSmoothOnTwoPointsIn_univ_iff.2 W.smooth_propagator))

include hβ in
/-- **The forms with test coordinates have what Stokes' theorem uses.** -/
theorem isStokesGaugeData_complexTests :
    IsStokesGaugeData P (complexTests W inA hp β η χ χd) where
  incl_eq := rfl
  isClopen_aPart := P.isClopen_aPart
  smooth_eta := h.smooth_eta
  smooth_chi
    | Sum.inl r => (h.chi_mem r).1
    | Sum.inr te => isSmoothForm_chi_withTests W (hp := hp) hβ (Sum.inr te)
  smooth_chiDual
    | Sum.inl r => (h.chiDual_mem r).1
    | Sum.inr te => isSmoothForm_chiDual_withTests W (hp := hp) hβ (Sum.inr te)
  deg_le := (isStokesGaugeData_withTests W (inA := inA) (hp := hp) hβ).deg_le
  extDeriv_eta x hx w := by
    refine (h.extDeriv_eta x hx w).trans (Eq.symm ((Fintype.sum_sum_type _).trans ?_))
    refine (add_eq_left).2 (Finset.sum_eq_zero fun te _ => mul_eq_zero_of_right _ ?_)
    show crossValue (probeChi inA β te x.1) (probeChiDual inA hp β te x.2) w = 0
    cases hA : inA te.1
    · rw [probeChiDual_eq_zero hA]
      exact wedgeValue_eq_zero_of_mem (q := n + 1 - probeDegree n p inA te)
        (List.mem_cons_of_mem _ (List.mem_singleton.2
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w
    · rw [probeChi_eq_zero hA]
      exact wedgeValue_eq_zero_of_mem (q := probeDegree n p inA te)
        (List.mem_cons.2 (Or.inl
          (congrArg (Sigma.mk _) (ContinuousAlternatingMap.ext fun _ => rfl)))) w

include hβ in
/-- **They vanish on their parts of the boundary.** -/
theorem isBoundaryAdapted_complexTests
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) :
    IsBoundaryAdapted P (complexTests W inA hp β η χ χd) where
  eta_fst z hz x hx u w := by
    have hsub : (η - W.propagator) (P.incl z, x)
        (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0 :=
      (vanishesOnParts_iff.1 h.isRegular_sub.vanishes).1 z hz x hx (mem_univ _) _ fun i =>
        Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
          BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) (u i)
    exact (sub_eq_zero.1 hsub).trans (W.propagator_aPart z hz x hx u w)
  eta_snd z hz x hx u w := by
    have hsub : (η - W.propagator) (x, P.incl z)
        (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0 :=
      (vanishesOnParts_iff.1 h.isRegular_sub.vanishes).2 z hz x hx (mem_univ _) _ fun i =>
        Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
          BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) (u i)
    exact (sub_eq_zero.1 hsub).trans (W.propagator_bPart z hz x hx u w)
  chi_eq_zero
    | Sum.inl r, z, hz, v => DFunLike.congr_fun ((h.chi_mem r).2 z hz) v
    | Sum.inr te, z, hz, v =>
      (isBoundaryAdapted_withTests W (hp := hp) hβ hβ0).chi_eq_zero (Sum.inr te) z hz v
  chiDual_eq_zero
    | Sum.inl r, z, hz, v => DFunLike.congr_fun ((h.chiDual_mem r).2 z hz) v
    | Sum.inr te, z, hz, v =>
      (isBoundaryAdapted_withTests W (hp := hp) hβ hβ0).chiDual_eq_zero (Sum.inr te) z hz v

/-- The master operator is that of the space with test coordinates. -/
theorem masterOperator_complexTests {ι : Type} [Fintype ι] (V : Interaction n P.M ι)
    (F : List ((withTests W inA hp β).variables ι).Point → StateRing) :
    masterOperator V (complexTests W inA hp β η χ χd) P.boundaryOrientation F =
      masterOperator V (withTests W inA hp β) P.boundaryOrientation F := by
  refine (masterOperator_withForms_eq (G := withTests W inA hp β) η (complexChi W inA hp β χ)
    (complexChiDual W inA hp β χd) P.boundaryOrientation F).trans ?_
  refine masterOperator_withEta_of_negligible (G := withTests W inA hp β) (η := W.propagator)
    (η' := η) rfl W.smooth_propagator h.smooth_eta (fun y => ?_) P.boundaryOrientation F
  have hs := h.isRegular_sub.mem_pairForms
  have hb := fun z => Manifold.mfderiv_apply_zero_eq_zero
    (P.smooth_incl.mdifferentiableAt (x := z) (by simp)) BoundarylessManifold.isInteriorPoint
    (isBoundaryPoint_incl P z)
  exact isNegligibleAt_of_boundaryConditions h.isRegular_sub.smooth.isSmoothForm
    (fun z hz x u w => (hs (P.incl z, x) (mem_univ _)).2.1 ⟨z, hz, rfl⟩ _ fun i => hb z (u i))
    (fun z hz x u w => (hs (x, P.incl z) (mem_univ _)).2.2 ⟨z, hz, rfl⟩ _ fun i => hb z (u i)) y

/-- The images of a coordinate of the complex share out the differential of its form. -/
theorem sum_wedgeValue_residualDifferential {ι : Type} (b : Bool) (j : ι) (s : W.Res) (v : ℝ)
    (x : P.M) {q : ℕ} (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (((residualDifferential W ι).apply ⟨Sum.inl (b, j, s), v⟩).map fun z =>
        wedgeValue [residualForm (G := W.gaugeData.withForms η χ χd) (l := [z]) 0 x] u).sum =
      ((((W.gaugeData.variables ι).degree (Sum.inl (b, j, s))).negOnePow : ℤ) : ℝ) *
        wedgeValue [(match b with
          | true => ⟨W.deg s + 1, Manifold.extDeriv (𝓡∂ (n + 1)) (fun y => v • χ s y) x⟩
          | false => ⟨n + 1 - W.deg s + 1,
              Manifold.extDeriv (𝓡∂ (n + 1)) (fun y => v • χd s y) x⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u := by
  cases b <;> simp only [GradedMap.apply, residualDifferential, List.map_map, Function.comp_def] <;>
    rw [Finset.sum_map_toList]
  · by_cases hq : q = n + 1 - W.deg s + 1
    · subst hq
      refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_singleton_apply _ u).trans
        ((DFunLike.congr_fun (congrFun (Manifold.extDeriv_smul v (χd s)) x) u).trans
          (congrArg (v * ·) (h.extDeriv_chiDual s x u))))).symm
      simp only [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans (Finset.sum_filter_of_ne fun r _ hne => ?_)
      · refine (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] (q := n + 1 - W.deg r) _
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ from χd r x)
          u).trans ?_
        show (_ * v : ℝ) * _ = _
        simp only [List.nil_append]
        ring
      · by_contra h'
        exact hne (by simp [W.differential_eq_zero r s (Ne.symm h')])
    · rw [wedgeValue_of_degree_ne _ (by simpa [degreeSum] using Ne.symm hq), mul_zero]
      refine Finset.sum_eq_zero fun r hr => wedgeValue_of_degree_ne _ ?_ u
      show n + 1 - W.deg r + 0 ≠ q
      have := (Finset.mem_filter.1 hr).2
      have := W.deg_le s
      omega
  · by_cases hq : q = W.deg s + 1
    · subst hq
      refine Eq.trans ?_ (congrArg (_ * ·) ((wedgeValue_singleton_apply _ u).trans
        ((DFunLike.congr_fun (congrFun (Manifold.extDeriv_smul v (χ s)) x) u).trans
          (congrArg (v * ·) (h.extDeriv_chi s x u))))).symm
      simp only [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans (Finset.sum_filter_of_ne fun r _ hne => ?_)
      · refine (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (n + 1))) [] [] (q := W.deg r) _
          (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (W.deg r)]→L[ℝ] ℝ from χ r x) u).trans ?_
        show (_ * v : ℝ) * _ = _
        simp only [List.nil_append]
        ring
      · by_contra h'
        exact hne (by simp [W.differential_eq_zero s r h'])
    · rw [wedgeValue_of_degree_ne _ (by simpa [degreeSum] using Ne.symm hq), mul_zero]
      refine Finset.sum_eq_zero fun r hr => wedgeValue_of_degree_ne _ ?_ u
      show W.deg r + 0 ≠ q
      have := (Finset.mem_filter.1 hr).2
      omega

end IsComplexForms

/-- The forms of the test coordinates are those of the space with test coordinates. -/
theorem residualForm_complexTests_inr {ι : Type}
    {l : List ((withTests W inA hp β).variables ι).Point} {a : Fin l.length} {b : Bool} {j : ι}
    {te : T × Bool} {v : ℝ} (hl : l.get a = ⟨Sum.inl (b, j, Sum.inr te), v⟩) (x : P.M) :
    residualForm (G := complexTests W inA hp β η χ χd) a x =
      residualForm (G := withTests W inA hp β) a x := by
  unfold residualForm
  rw [hl]
  cases b <;> rfl

/-- The forms of the coordinates of the complex are those of the forms. -/
theorem residualForm_complexTests_includeResidual {ι : Type} (z : (W.gaugeData.variables ι).Point)
    (x : P.M) :
    residualForm (G := complexTests W inA hp β η χ χd)
        (l := [includeResidual W inA hp β z]) 0 x =
      residualForm (G := W.gaugeData.withForms η χ χd) (l := [z]) 0 x := by
  obtain ⟨⟨_ | _, j, r⟩ | c, v⟩ := z <;> rfl

/-- The variables have their degrees in the space with test coordinates. -/
theorem variableFormDegree_complexTests {ι : Type}
    (i : CompositeIndex ι (withTests W inA hp β).Res) :
    variableFormDegree (complexTests W inA hp β η χ χd) i =
      variableFormDegree (withTests W inA hp β) i := by
  rcases i with ⟨_ | _, _, _⟩ | _ <;> rfl

/-- **A dead test coordinate kills the state.** -/
theorem feynmanState_complexTests_dead {ι : Type} (V : Interaction n P.M ι)
    {l : List ((withTests W inA hp β).variables ι).Point} {i : ι} {te : T × Bool}
    (hl : ∃ x ∈ l, x.1 = Sum.inl (inA te.1, i, Sum.inr te)) :
    feynmanState V (complexTests W inA hp β η χ χd) P.orientation P.boundaryOrientation l = 0 := by
  obtain ⟨x, hx, hx1⟩ := hl
  obtain ⟨a, rfl⟩ := List.get_of_mem hx
  refine feynmanState_eq_zero_of_residualForm_eq_zero _ _ a (by rw [hx1]; rfl) fun z => ?_
  unfold residualForm
  revert hx1
  rcases l.get a with ⟨(⟨b, j, r⟩ | s), v⟩ <;> intro hx1 <;> cases hx1
  cases hA : inA te.1
  · show (show ℝ from v) • probeChiDual inA hp β te z = 0
    rw [probeChiDual_eq_zero hA]
    exact smul_zero _
  · show (show ℝ from v) • probeChi inA β te z = 0
    rw [probeChi_eq_zero hA]
    exact smul_zero _

namespace IsComplexForms

variable (h : IsComplexForms W η χ χd)

include h hβ in
/-- **The images of every variable share out the differential of its field.** -/
theorem carriesDifferentialSum_complexTests {ι : Type}
    (l : List ((withTests W inA hp β).variables ι).Point) (a : Fin l.length) :
    CarriesDifferentialSum (G := complexTests W inA hp β η χ χd) a
      ((testsDifferential W inA hp β ι).apply (l.get a)) := by
  obtain ⟨hcomp, hres⟩ := carriesDifferentialSum_testsDifferential W (hp := hp) hβ l a
  obtain ⟨⟨i, v⟩, hl⟩ : ∃ x₀, l.get a = x₀ := ⟨_, rfl⟩
  refine ⟨hcomp, fun hb => ⟨fun z hz => ⟨((hres hb).1 z hz).1, ?_,
    ((hres hb).1 z hz).2.2⟩, fun x w => ?_⟩⟩
  · exact (variableFormDegree_complexTests z.1).trans (((hres hb).1 z hz).2.1.trans
      (congrArg (· + 1) (variableFormDegree_complexTests (l.get a).1).symm))
  rcases i with ⟨b, j, s | te⟩ | c
  · rw [← wedgeValue_singleton_apply _ w]
    revert w
    suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        (((testsDifferential W inA hp β ι).apply (l.get a)).map fun z =>
          wedgeValue [residualForm (G := complexTests W inA hp β η χ χd) (l := [z]) 0 x] u).sum =
        (((((withTests W inA hp β).variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
          wedgeValue [(⟨variableFormDegree (complexTests W inA hp β η χ χd) (l.get a).1 + 1,
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin
                (variableFormDegree (complexTests W inA hp β η χ χd) (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1))
                (residualFieldForm (G := complexTests W inA hp β η χ χd) a) x)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
    intro q u
    rw [(congrArg (testsDifferential W inA hp β ι).apply hl).trans
      (apply_testsDifferential_inl W inA hp β b j s v), List.map_map]
    cases b
    · rw [sigma_extDeriv_residualFieldForm (G := complexTests W inA hp β η χ χd) hb
        (q := n + 1 - W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • χd s y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      refine Eq.trans ?_ (h.sum_wedgeValue_residualDifferential false j s v x u)
      exact congrArg List.sum (List.map_congr_left fun z _ =>
        congrArg (fun f => wedgeValue [f] u) (residualForm_complexTests_includeResidual z x))
    · rw [sigma_extDeriv_residualFieldForm (G := complexTests W inA hp β η χ χd) hb
        (q := W.deg s) (by rw [hl]; rfl)
        (fun y => (show ℝ from v) • χ s y)
        (fun y => by unfold residualForm; rw [hl]; rfl) x, hl]
      refine Eq.trans ?_ (h.sum_wedgeValue_residualDifferential true j s v x u)
      exact congrArg List.sum (List.map_congr_left fun z _ =>
        congrArg (fun f => wedgeValue [f] u) (residualForm_complexTests_includeResidual z x))
  · rw [← wedgeValue_singleton_apply _ w]
    revert w
    suffices key : ∀ (q : ℕ) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        (((testsDifferential W inA hp β ι).apply (l.get a)).map fun z =>
          wedgeValue [residualForm (G := complexTests W inA hp β η χ χd) (l := [z]) 0 x] u).sum =
        (((((withTests W inA hp β).variables ι).degree (l.get a).1).negOnePow : ℤ) : ℝ) *
          wedgeValue [(⟨variableFormDegree (complexTests W inA hp β η χ χd) (l.get a).1 + 1,
            (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin
                (variableFormDegree (complexTests W inA hp β η χ χd) (l.get a).1 + 1)]→L[ℝ] ℝ from
              Manifold.extDeriv (𝓡∂ (n + 1))
                (residualFieldForm (G := complexTests W inA hp β η χ χd) a) x)⟩ :
            HomForm (EuclideanSpace ℝ (Fin (n + 1))))] u from fun w => key _ w
    intro q u
    rw [sigma_extDeriv_residualFieldForm (G := complexTests W inA hp β η χ χd) hb
      (q := variableFormDegree (withTests W inA hp β) (l.get a).1)
      (variableFormDegree_complexTests _) (residualFieldForm (G := withTests W inA hp β) a)
      (fun y => (residualForm_complexTests_inr hl y).trans (sigma_residualFieldForm hb y).symm) x]
    have hlist : ∀ z ∈ (testsDifferential W inA hp β ι).apply (l.get a),
        residualForm (G := complexTests W inA hp β η χ χd) (l := [z]) 0 x =
          residualForm (G := withTests W inA hp β) (l := [z]) 0 x := by
      intro z hz
      rw [hl] at hz
      obtain ⟨t, _ | _⟩ := te
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
        simp only [testsDifferential] at he
        split at he
        · obtain rfl := List.mem_singleton.1 he
          exact residualForm_complexTests_inr (a := 0) rfl x
        · exact absurd he List.not_mem_nil
      · exact absurd hz List.not_mem_nil
    refine (congrArg List.sum (List.map_congr_left fun z hz =>
      congrArg (fun f => wedgeValue [f] u) (hlist z hz))).trans ?_
    by_cases hq : q = variableFormDegree (withTests W inA hp β) (l.get a).1 + 1
    · subst hq
      exact ((hres hb).2 x u).trans (congrArg (_ * ·) (wedgeValue_singleton_apply _ u).symm)
    · rw [wedgeValue_of_degree_ne _ (by simpa [degreeSum] using Ne.symm hq), mul_zero]
      refine List.sum_eq_zero fun c hc => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hc
      refine wedgeValue_of_degree_ne _ ?_ u
      show (residualForm (G := withTests W inA hp β) (l := [z]) 0 x).1 + 0 ≠ q
      rw [residualForm_degree (G := withTests W inA hp β) (l := [z]) (a := 0)
        ((hres hb).1 z hz).block.2 x]
      show variableFormDegree (withTests W inA hp β) z.1 + 0 ≠ q
      rw [((hres hb).1 z hz).2.1]
      exact fun h' => hq h'.symm
  · exact absurd (hl ▸ hb) (Option.some_ne_none _)

include h hβ in
/-- **The master equation.** -/
theorem coeff_master_complexTests_add_derivation_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V (W.gaugeData.withForms η χ χd))
    (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
      Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0) (K : ℕ)
    (l : List ((withTests W inA hp β).variables ι).Point) :
    PowerSeries.coeff K (masterOperator V (withTests W inA hp β) P.boundaryOrientation
        (feynmanState V (complexTests W inA hp β η χ χd) P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation (testsDifferential W inA hp β ι)
          (feynmanState V (complexTests W inA hp β η χ χd) P.orientation P.boundaryOrientation)
          l) = 0 := by
  have hh : HiddenFacesVanish V (complexTests W inA hp β η χ χd) :=
    (hiddenFacesVanish_boundaryData_iff _).1
      ((hiddenFacesVanish_boundaryData_iff (W.gaugeData.withForms η χ χd)).2 hhidden)
  rw [← h.masterOperator_complexTests (χ := χ) (χd := χd) V]
  exact coeff_masterOperator_add_derivation_eq_zero (h.isStokesGaugeData_complexTests hβ)
    (h.isBoundaryAdapted_complexTests hβ hβ0) hcme hV hh (testsDifferential W inA hp β ι)
    (h.carriesDifferentialSum_complexTests hβ) K l

end IsComplexForms

end QuantisationTheory.BVBFV

end
