import Canon.Lemmas.Reidemeister.Smooth.Generic
import Canon.Lemmas.Reidemeister.Smooth.PlaneDet
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve
import Canon.Lemmas.Tangle.Defects

section

/-
Generic families of plane curves at admissible points: the generic properties in explicit form.
-/

/-!
# Generic families at admissible points

The structure `Reidemeister.Smooth.GenericJetsOn c P` states the generic properties of a family
`c` of plane curves as conditions on systems of equations in jets, at the families of parameter
points singled out by a predicate `P`.  This file turns them into statements about the curves, in
the setting in which they are used for curves that are not closed or carry points at which
nothing is known: a property `Q` of parameter points (the admissible points), a relation `R`
between them (two parameter points that give the same point of the underlying space curves), and
the hypothesis `Reidemeister.Smooth.AdmitsPts P u Q R` that `P` holds at the time `u` for every
family of admissible points none of which is related to a later one.

## Main definitions

* `Reidemeister.Smooth.SeparatedPts R A`: no point of the family `A` is related by `R` to a
  later point of the family.
* `Reidemeister.Smooth.AdmitsPts P u Q R`: the predicate `P` holds at the time `u` for the
  separated families of points with the property `Q`.

## Main results

For a family `c` with `GenericJetsOn c P` and `AdmitsPts P u Q R`, at the time `u` and at
admissible points:

* `GenericJetsOn.injective_fderiv_cuspMap`, `GenericJetsOn.planeDet_cusp_ne_zero`,
  `GenericJetsOn.ne_of_deriv_eq_zero`: a zero of the velocity is a nondegenerate zero of
  `Reidemeister.Smooth.cuspMap`, the cusp is ordinary, and no other branch passes through it;
* `GenericJetsOn.injective_fderiv_tangencyMap`, `GenericJetsOn.injective_fderiv_tripleMap`:
  tangencies and triple points are nondegenerate zeros of `Reidemeister.Smooth.tangencyMap` and
  `Reidemeister.Smooth.tripleMap`;
* `GenericJetsOn.planeDet_ne_zero_of_triple`, `GenericJetsOn.ne_of_triple`: the branches through
  a triple point are pairwise transversal, and there are no quadruple points;
* `GenericJetsOn.transversal_of_deriv_eq_zero`, `GenericJetsOn.no_triple_of_deriv_eq_zero`,
  `GenericJetsOn.rel_of_two_tangencies`, `GenericJetsOn.no_triple_of_tangency`,
  `GenericJetsOn.rel_of_two_triples`: at most one event happens at a time, for a relation `R`
  that is symmetric and transitive and relates only points with the same image.
-/

open scoped ContDiff
open Diagram (planeDet)

namespace Reidemeister.Smooth

variable {ι : Type*}

section Points

variable {R : ι × ℝ → ι × ℝ → Prop} {Q : ι × ℝ → Prop}
  {P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop} {u : ℝ}

/-- No point of the family `A` of parameter points is related by `R` to a later point of the
family. -/
def SeparatedPts (R : ι × ℝ → ι × ℝ → Prop) {k : ℕ} (A : Fin k → ι × ℝ) : Prop :=
  ∀ l l', l < l' → ¬ R (A l) (A l')

/-- A family with a first point is separated exactly when the first point is related to no other
point and the other points form a separated family. -/
theorem separatedPts_cons {k : ℕ} (a : ι × ℝ) (A : Fin k → ι × ℝ) :
    SeparatedPts R (Matrix.vecCons a A) ↔ (∀ l, ¬ R a (A l)) ∧ SeparatedPts R A := by
  constructor
  · intro h
    refine ⟨fun l => ?_, fun l l' hl => ?_⟩
    · simpa using h 0 l.succ (Fin.succ_pos l)
    · simpa using h l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl)
  · rintro ⟨h1, h2⟩ l l' hl
    induction l using Fin.cases with
    | zero =>
      induction l' using Fin.cases with
      | zero => exact absurd hl (lt_irrefl _)
      | succ j => simpa using h1 j
    | succ i =>
      induction l' using Fin.cases with
      | zero => exact absurd hl (Fin.not_lt_zero _)
      | succ j => simpa using h2 i j (Fin.succ_lt_succ_iff.1 hl)

/-- The empty family is separated. -/
theorem separatedPts_empty (A : Fin 0 → ι × ℝ) : SeparatedPts R A := fun l => l.elim0

/-- Two separated families, no point of the first related to a point of the second, form a
separated family. -/
theorem separatedPts_append {k₁ k₂ : ℕ} {A : Fin k₁ → ι × ℝ} {B : Fin k₂ → ι × ℝ}
    (hA : SeparatedPts R A) (hB : SeparatedPts R B) (hAB : ∀ l l', ¬ R (A l) (B l')) :
    SeparatedPts R (Fin.append A B) := by
  intro l l' hl
  induction l using Fin.addCases with
  | left l =>
    induction l' using Fin.addCases with
    | left l' =>
      rw [Fin.append_left, Fin.append_left]
      have h1 : (Fin.castAdd k₂ l : ℕ) < (Fin.castAdd k₂ l' : ℕ) := hl
      simp only [Fin.val_castAdd] at h1
      exact hA l l' h1
    | right l' =>
      rw [Fin.append_left, Fin.append_right]
      exact hAB l l'
  | right l =>
    induction l' using Fin.addCases with
    | left l' =>
      exfalso
      have h1 : (Fin.natAdd k₁ l : ℕ) < (Fin.castAdd k₂ l' : ℕ) := hl
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
    | right l' =>
      rw [Fin.append_right, Fin.append_right]
      have h1 : (Fin.natAdd k₁ l : ℕ) < (Fin.natAdd k₁ l' : ℕ) := hl
      simp only [Fin.val_natAdd] at h1
      exact hB l l' (by omega)

/-- The predicate `P` on families of parameter points holds at the time `u` for every family of
points with the property `Q` none of which is related by `R` to a later one. -/
def AdmitsPts (P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop) (u : ℝ) (Q : ι × ℝ → Prop)
    (R : ι × ℝ → ι × ℝ → Prop) : Prop :=
  ∀ (k : ℕ) (A : Fin k → ι × ℝ), (∀ l, Q (A l)) → SeparatedPts R A →
    P k (fun l => (A l).1) (u, fun l => (A l).2)

/-- The predicate holds for the concatenation of two admissible families, no point of the first
related to a point of the second. -/
theorem AdmitsPts.append (hP : AdmitsPts P u Q R) {k₁ k₂ : ℕ} {A : Fin k₁ → ι × ℝ}
    {B : Fin k₂ → ι × ℝ} (hA : ∀ l, Q (A l)) (hB : ∀ l, Q (B l)) (hAs : SeparatedPts R A)
    (hBs : SeparatedPts R B) (hAB : ∀ l l', ¬ R (A l) (B l')) :
    P (k₁ + k₂) (Fin.append (fun l => (A l).1) (fun l => (B l).1))
      (u, Fin.append (fun l => (A l).2) (fun l => (B l).2)) := by
  have e1 : Fin.append (fun l => (A l).1) (fun l => (B l).1) =
      fun l => (Fin.append A B l).1 := by
    funext l
    induction l using Fin.addCases <;> simp
  have e2 : Fin.append (fun l => (A l).2) (fun l => (B l).2) =
      fun l => (Fin.append A B l).2 := by
    funext l
    induction l using Fin.addCases <;> simp
  rw [e1, e2]
  refine hP _ _ (fun l => ?_) (separatedPts_append hAs hBs hAB)
  induction l using Fin.addCases with
  | left l => rw [Fin.append_left]; exact hA l
  | right l => rw [Fin.append_right]; exact hB l

/-- The predicate holds for a single admissible point. -/
theorem AdmitsPts.one (hP : AdmitsPts P u Q R) {a : ι × ℝ} (ha : Q a) :
    P 1 (fun _ => a.1) (u, fun _ => a.2) :=
  hP 1 (fun _ => a) (fun _ => ha)
    (fun l l' hl => absurd hl (by rw [Subsingleton.elim l l']; exact lt_irrefl _))

/-- A single point is a separated family. -/
theorem separatedPts_one (A : Fin 1 → ι × ℝ) : SeparatedPts R A :=
  fun l l' hl => absurd hl (by rw [Subsingleton.elim l l']; exact lt_irrefl _)

end Points

section Fields

variable {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
  {P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop} {u : ℝ} {Q : ι × ℝ → Prop}
  {R : ι × ℝ → ι × ℝ → Prop}

/-- The linear map `(u, t) ↦ (u, fun _ => t)` from a time and a parameter to a time and a family
of one parameter. -/
noncomputable def timeParamsOne : ℝ × ℝ →L[ℝ] ℝ × (Fin 1 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The value of `timeParamsOne`. -/
theorem timeParamsOne_apply (z : ℝ × ℝ) : timeParamsOne z = (z.1, fun _ => z.2) :=
  rfl

/-- The map `timeParamsOne` is injective. -/
theorem injective_timeParamsOne : Function.Injective timeParamsOne := by
  intro z z' h
  rw [timeParamsOne_apply, timeParamsOne_apply] at h
  exact Prod.ext (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2 0)

/-- **Cusps are nondegenerate.**  In a family generic at the admissible points, a zero of the
velocity at an admissible point is a nondegenerate zero of the velocity as a function of the
time and the parameter. -/
theorem GenericJetsOn.injective_fderiv_cuspMap (h : GenericJetsOn c P)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hP : AdmitsPts P u Q R) {a : ι × ℝ}
    (ha : Q a) (h0 : deriv (c u a.1) a.2 = 0) :
    Function.Injective (fderiv ℝ (cuspMap fun v t => c v a.1 t) (u, a.2)) := by
  have hinj := h.cusp (fun _ => a.1) (u, fun _ => a.2) (hP.one ha)
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0)
  refine injective_fderiv_of_forall_eq (g := fun x => cuspSys (jets c (fun _ => a.1) x))
    (ContinuousLinearMap.id ℝ _) timeParamsOne Function.injective_id injective_timeParamsOne
    (u, a.2) ?_ ?_ ?_
  · exact (cuspSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsOne_apply]
    simp [cuspMap, cuspSys, jetCoord_apply, jets_apply_one]
  · rw [timeParamsOne_apply]
    exact hinj

/-- **Cusps are ordinary.**  In a family generic at the admissible points, where the velocity
vanishes at an admissible point, the acceleration and the third derivative are linearly
independent. -/
theorem GenericJetsOn.planeDet_cusp_ne_zero (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a : ι × ℝ} (ha : Q a) (h0 : deriv (c u a.1) a.2 = 0) :
    planeDet (iteratedDeriv 2 (c u a.1) a.2) (iteratedDeriv 3 (c u a.1) a.2) ≠ 0 := by
  have hflat := h.flat (fun _ => a.1) (u, fun _ => a.2) (hP.one ha)
  have h1 : jets c (fun _ : Fin 1 => a.1) (u, fun _ => a.2) 0 1 = 0 := by
    rw [jets_apply_one]
    exact h0
  have hacc : iteratedDeriv 2 (c u a.1) a.2 ≠ 0 := by
    intro h2
    apply hflat
    rw [flatSys, ContinuousLinearMap.prod_apply, jetCoord_apply, jetCoord_apply, h1]
    exact Prod.ext rfl h2
  intro hdet
  refine h.cuspDet (fun _ => a.1) (u, fun _ => a.2) (hP.one ha) (fun r => Or.inl hacc) ?_
  rw [detSystem_eq_zero_iff]
  exact ⟨by rw [cuspSys, jetCoord_apply, h1], fun r => hdet⟩

/-- **No branch through a cusp.**  In a family generic at the admissible points, an admissible
point where the velocity vanishes has an image different from that of every admissible point
not related to it. -/
theorem GenericJetsOn.ne_of_deriv_eq_zero (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b : ι × ℝ} (ha : Q a) (hb : Q b) (hab : ¬ R a b) (h0 : deriv (c u a.1) a.2 = 0) :
    c u a.1 a.2 ≠ c u b.1 b.2 := by
  intro h1
  refine h.cuspBranch (fun l => (![a, b] l).1) (u, fun l => (![a, b] l).2)
    (hP 2 ![a, b] (by simp [Fin.forall_fin_succ, ha, hb])
      (by simp [separatedPts_cons, separatedPts_empty, hab])) ?_
  simp only [cuspBranchSys, ContinuousLinearMap.prod_apply, sub_apply,
    jetCoord_apply, jets_apply_zero, jets_apply_one]
  simp [h0, h1]

/-- **Tangencies are nondegenerate.**  In a family generic at the admissible points, two
admissible points, the first not related to the second, with the same image and linearly
dependent velocities, not both zero, form a nondegenerate zero of the tangency map. -/
theorem GenericJetsOn.injective_fderiv_tangencyMap (h : GenericJetsOn c P)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hP : AdmitsPts P u Q R)
    {a b : ι × ℝ} (ha : Q a) (hb : Q b) (hab : ¬ R a b) (heq : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0)
    (hdet : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0) :
    Function.Injective (fderiv ℝ
      (tangencyMap planeDetL (fun v t => c v a.1 t) (fun v t => c v b.1 t)) (u, a.2, b.2)) := by
  have hinj := h.tangency ![a.1, b.1] (u, ![a.2, b.2])
    (by
      have h2 := hP 2 ![a, b] (by simp [Fin.forall_fin_succ, ha, hb])
        (by simp [separatedPts_cons, separatedPts_empty, hab])
      have e1 : (fun l => (![a, b] l).1) = ![a.1, b.1] := by
        funext l
        fin_cases l <;> rfl
      have e2 : (fun l => (![a, b] l).2) = ![a.2, b.2] := by
        funext l
        fin_cases l <;> rfl
      rwa [e1, e2] at h2)
    (fun r => by simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv)
    (by
      rw [detSystem_eq_zero_iff]
      refine ⟨?_, fun r => ?_⟩
      · simp [doubleSys, jetCoord_apply, jets_apply_zero, heq]
      · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet)
  let T : EuclideanSpace ℝ (Fin 2) × (Fin 1 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 1 → ℝ)).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 1 → ℝ)))
  have hT : Function.Injective T := by
    intro y y' hy
    have h1 : y.1 = y'.1 := (Prod.mk.inj hy).1
    have h2 : y.2 0 = y'.2 0 := (Prod.mk.inj hy).2
    refine Prod.ext h1 (funext fun r => ?_)
    rw [Subsingleton.elim r 0]
    exact h2
  refine injective_fderiv_of_forall_eq
    (g := fun x => detSystem doubleSys tanA tanB (jets c ![a.1, b.1] x)) T timeParamsTwo hT
    injective_timeParamsTwo (u, a.2, b.2) ?_ ?_ ?_
  · exact ((contDiff_detSystem doubleSys tanA tanB).comp
      (contDiff_jets hc ![a.1, b.1])).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply]
    simp [T, tangencyMap, detSystem, doubleSys, tanA, tanB, jetCoord_apply, jets_apply_zero,
      jets_apply_one]
  · rw [timeParamsTwo_apply]
    exact hinj

/-- **Triple points are nondegenerate.**  In a family generic at the admissible points, three
admissible points with the same image, none related to a later one, form a nondegenerate zero
of the triple point map. -/
theorem GenericJetsOn.injective_fderiv_tripleMap (h : GenericJetsOn c P)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hP : AdmitsPts P u Q R)
    {a b d : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (hab : ¬ R a b) (had : ¬ R a d)
    (hbd : ¬ R b d) (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2) :
    Function.Injective (fderiv ℝ
      (tripleMap (fun v t => c v a.1 t) (fun v t => c v b.1 t) (fun v t => c v d.1 t))
      (u, a.2, b.2, d.2)) := by
  have hinj := h.triple ![a.1, b.1, d.1] (u, ![a.2, b.2, d.2])
    (by
      have h3 := hP 3 ![a, b, d] (by simp [Fin.forall_fin_succ, ha, hb, hd])
        (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hab, had, hbd])
      have e1 : (fun l => (![a, b, d] l).1) = ![a.1, b.1, d.1] := by
        funext l
        fin_cases l <;> rfl
      have e2 : (fun l => (![a, b, d] l).2) = ![a.2, b.2, d.2] := by
        funext l
        fin_cases l <;> rfl
      rwa [e1, e2] at h3)
    (by simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2])
  let T : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)
  have hT : Function.Injective T := by
    intro y y' hy
    have h3 : y.1 = y'.1 := (Prod.mk.inj hy).1
    have h4 : y.1 + y.2 = y'.1 + y'.2 := (Prod.mk.inj hy).2
    rw [h3] at h4
    exact Prod.ext h3 (add_left_cancel h4)
  refine injective_fderiv_of_forall_eq
    (g := fun x => tripleSys (jets c ![a.1, b.1, d.1] x)) T timeParamsThree hT
    injective_timeParamsThree (u, a.2, b.2, d.2) ?_ ?_ ?_
  · exact (tripleSys.contDiff.comp
      (contDiff_jets hc ![a.1, b.1, d.1])).differentiable (by simp) _
  · intro z
    rw [timeParamsThree_apply]
    simp [T, tripleMap, tripleSys, jetCoord_apply, jets_apply_zero]
  · rw [timeParamsThree_apply]
    exact hinj

/-- **Triple points are transversal.**  In a family generic at the admissible points, at three
admissible points with the same image, none related to a later one, the velocities at the first
two points, not both zero, are linearly independent. -/
theorem GenericJetsOn.planeDet_ne_zero_of_triple (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {a b d : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (hab : ¬ R a b)
    (had : ¬ R a d) (hbd : ¬ R b d) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : c u b.1 b.2 = c u d.1 d.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  intro hdet
  refine h.tripleTangency (fun l => (![a, b, d] l).1) (u, fun l => (![a, b, d] l).2)
    (hP 3 ![a, b, d] (by simp [Fin.forall_fin_succ, ha, hb, hd])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hab, had, hbd]))
    (fun r => ?_) ?_
  · simpa [triA, triB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]
    · simpa [triA, triB, jetCoord_apply, jets_apply_one] using hdet

/-- **No quadruple points.**  In a family generic at the admissible points, four admissible
points, none related to a later one, do not have the same image. -/
theorem GenericJetsOn.ne_of_triple (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b d e : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (he : Q e) (hab : ¬ R a b)
    (had : ¬ R a d) (hae : ¬ R a e) (hbd : ¬ R b d) (hbe : ¬ R b e) (hde : ¬ R d e)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2) :
    c u d.1 d.2 ≠ c u e.1 e.2 := by
  intro h3
  refine h.quad (fun l => (![a, b, d, e] l).1) (u, fun l => (![a, b, d, e] l).2)
    (hP 4 ![a, b, d, e] (by simp [Fin.forall_fin_succ, ha, hb, hd, he])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hab, had, hae, hbd,
        hbe, hde])) ?_
  simp [quadSys, jetCoord_apply, jets_apply_zero, h1, h2, h3]

/-- **At most one cusp at a time.**  In a family generic at the admissible points, the velocity
does not vanish at two admissible points, the first not related to the second, at the same
time. -/
theorem GenericJetsOn.deriv_ne_zero_of_deriv_eq_zero (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {a b : ι × ℝ} (ha : Q a) (hb : Q b) (hab : ¬ R a b)
    (h0 : deriv (c u a.1) a.2 = 0) : deriv (c u b.1) b.2 ≠ 0 := by
  have h1 := h.cusp_cusp (fun _ => a.1) (fun _ => b.1) u (fun _ => a.2) (fun _ => b.2)
    (hP.append (A := fun _ => a) (B := fun _ => b) (fun _ => ha) (fun _ => hb)
      (separatedPts_one _) (separatedPts_one _) (fun _ _ => hab))
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0)
  rw [cuspSys, jetCoord_apply, jets_apply_one] at h1
  exact h1

/-- **No tangency at the time of a cusp, on separated points.**  In a family generic at the
admissible points, if the velocity vanishes at an admissible point, then at two further
admissible points with the same image, none of the three related to a later one, the
velocities, not both zero, are linearly independent. -/
theorem GenericJetsOn.planeDet_ne_zero_of_deriv_eq_zero (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {q a b : ι × ℝ} (hq : Q q) (ha : Q a) (hb : Q b) (hqa : ¬ R q a)
    (hqb : ¬ R q b) (hab : ¬ R a b) (h0 : deriv (c u q.1) q.2 = 0)
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  intro hdet
  refine h.cusp_tangency (fun _ => q.1) (fun l => (![a, b] l).1) u (fun _ => q.2)
    (fun l => (![a, b] l).2)
    (hP.append (A := fun _ => q) (B := ![a, b]) (fun _ => hq)
      (by simp [Fin.forall_fin_succ, ha, hb]) (separatedPts_one _)
      (by simp [separatedPts_cons, separatedPts_empty, hab])
      (by simp [Fin.forall_fin_succ, hqa, hqb]))
    (fun r => ?_) (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0) ?_
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1]
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet

/-- **No triple point at the time of a cusp, on separated points.**  In a family generic at the
admissible points, if the velocity vanishes at an admissible point, then three further
admissible points, none of the four related to a later one, do not have the same image. -/
theorem GenericJetsOn.ne_of_deriv_eq_zero_of_eq (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {q a b d : ι × ℝ} (hq : Q q) (ha : Q a) (hb : Q b) (hd : Q d)
    (hqa : ¬ R q a) (hqb : ¬ R q b) (hqd : ¬ R q d) (hab : ¬ R a b) (had : ¬ R a d)
    (hbd : ¬ R b d) (h0 : deriv (c u q.1) q.2 = 0) (h1 : c u a.1 a.2 = c u b.1 b.2) :
    c u b.1 b.2 ≠ c u d.1 d.2 := by
  intro h2
  refine h.cusp_triple (fun _ => q.1) (fun l => (![a, b, d] l).1) u (fun _ => q.2)
    (fun l => (![a, b, d] l).2)
    (hP.append (A := fun _ => q) (B := ![a, b, d]) (fun _ => hq)
      (by simp [Fin.forall_fin_succ, ha, hb, hd]) (separatedPts_one _)
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hab, had, hbd])
      (by simp [Fin.forall_fin_succ, hqa, hqb, hqd]))
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0) ?_
  simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]

/-- **At most one tangency at a time, on separated points.**  In a family generic at the
admissible points, among four admissible points, none related to a later one, if the first two
have the same image and linearly dependent velocities, not both zero, and the last two have the
same image, with velocities not both zero, then the velocities at the last two points are
linearly independent. -/
theorem GenericJetsOn.planeDet_ne_zero_of_planeDet_eq_zero (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {a b a' b' : ι × ℝ} (ha : Q a) (hb : Q b) (ha' : Q a')
    (hb' : Q b') (hab : ¬ R a b) (hab' : ¬ R a' b') (haa : ¬ R a a') (hab₂ : ¬ R a b')
    (hba : ¬ R b a') (hbb : ¬ R b b') (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0)
    (hdet : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0)
    (h1' : c u a'.1 a'.2 = c u b'.1 b'.2)
    (hv' : deriv (c u a'.1) a'.2 ≠ 0 ∨ deriv (c u b'.1) b'.2 ≠ 0) :
    planeDet (deriv (c u a'.1) a'.2) (deriv (c u b'.1) b'.2) ≠ 0 := by
  intro hdet'
  refine h.tangency_tangency (fun l => (![a, b] l).1) (fun l => (![a', b'] l).1) u
    (fun l => (![a, b] l).2) (fun l => (![a', b'] l).2)
    (hP.append (A := ![a, b]) (B := ![a', b']) (by simp [Fin.forall_fin_succ, ha, hb])
      (by simp [Fin.forall_fin_succ, ha', hb'])
      (by simp [separatedPts_cons, separatedPts_empty, hab])
      (by simp [separatedPts_cons, separatedPts_empty, hab'])
      (by simp [Fin.forall_fin_succ, haa, hab₂, hba, hbb]))
    (fun r => ?_) (fun r => ?_) ?_ ?_
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv'
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1]
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1']
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet'

/-- **No triple point at the time of a tangency, on separated points.**  In a family generic at
the admissible points, if two admissible points have the same image and linearly dependent
velocities, not both zero, then three further admissible points, none of the five related to a
later one, do not have the same image. -/
theorem GenericJetsOn.ne_of_planeDet_eq_zero (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b x y z : ι × ℝ} (ha : Q a) (hb : Q b) (hx : Q x) (hy : Q y) (hz : Q z) (hab : ¬ R a b)
    (hxy : ¬ R x y) (hxz : ¬ R x z) (hyz : ¬ R y z) (hax : ¬ R a x) (hay : ¬ R a y)
    (haz : ¬ R a z) (hbx : ¬ R b x) (hby : ¬ R b y) (hbz : ¬ R b z)
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0)
    (hdet : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0)
    (h3 : c u x.1 x.2 = c u y.1 y.2) : c u y.1 y.2 ≠ c u z.1 z.2 := by
  intro h4
  refine h.tangency_triple (fun l => (![a, b] l).1) (fun l => (![x, y, z] l).1) u
    (fun l => (![a, b] l).2) (fun l => (![x, y, z] l).2)
    (hP.append (A := ![a, b]) (B := ![x, y, z]) (by simp [Fin.forall_fin_succ, ha, hb])
      (by simp [Fin.forall_fin_succ, hx, hy, hz])
      (by simp [separatedPts_cons, separatedPts_empty, hab])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hxy, hxz, hyz])
      (by simp [Fin.forall_fin_succ, hax, hay, haz, hbx, hby, hbz]))
    (fun r => ?_) ?_ ?_
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1]
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h3, h4]

/-- **At most one triple point at a time, on separated points.**  In a family generic at the
admissible points, six admissible points, none related to a later one, do not form two triple
points at the same time. -/
theorem GenericJetsOn.ne_of_two_triples (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b d x y z : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (hx : Q x) (hy : Q y) (hz : Q z)
    (hab : ¬ R a b) (had : ¬ R a d) (hbd : ¬ R b d) (hxy : ¬ R x y) (hxz : ¬ R x z)
    (hyz : ¬ R y z) (hax : ¬ R a x) (hay : ¬ R a y) (haz : ¬ R a z) (hbx : ¬ R b x)
    (hby : ¬ R b y) (hbz : ¬ R b z) (hdx : ¬ R d x) (hdy : ¬ R d y) (hdz : ¬ R d z)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2)
    (h3 : c u x.1 x.2 = c u y.1 y.2) : c u y.1 y.2 ≠ c u z.1 z.2 := by
  intro h4
  refine h.triple_triple (fun l => (![a, b, d] l).1) (fun l => (![x, y, z] l).1) u
    (fun l => (![a, b, d] l).2) (fun l => (![x, y, z] l).2)
    (hP.append (A := ![a, b, d]) (B := ![x, y, z]) (by simp [Fin.forall_fin_succ, ha, hb, hd])
      (by simp [Fin.forall_fin_succ, hx, hy, hz])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hab, had, hbd])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hxy, hxz, hyz])
      (by simp [Fin.forall_fin_succ, hax, hay, haz, hbx, hby, hbz, hdx, hdy, hdz])) ?_ ?_
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h3, h4]

end Fields

section OneEvent

variable {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}
  {P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop} {u : ℝ} {Q : ι × ℝ → Prop}
  {R : ι × ℝ → ι × ℝ → Prop}

/-- In a family generic at the admissible points, an admissible point where the velocity
vanishes is related to every admissible point with its image. -/
theorem GenericJetsOn.rel_of_deriv_eq_zero (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b : ι × ℝ} (ha : Q a) (hb : Q b) (h0 : deriv (c u a.1) a.2 = 0)
    (h1 : c u a.1 a.2 = c u b.1 b.2) : R a b := by
  by_contra hab
  exact h.ne_of_deriv_eq_zero hP ha hb hab h0 h1

/-- In a family generic at the admissible points, the velocity does not vanish at a double point
formed by admissible points. -/
theorem GenericJetsOn.deriv_ne_zero_of_eq (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b : ι × ℝ} (ha : Q a) (hb : Q b) (hab : ¬ R a b) (h1 : c u a.1 a.2 = c u b.1 b.2) :
    deriv (c u a.1) a.2 ≠ 0 :=
  fun h0 => hab (h.rel_of_deriv_eq_zero hP ha hb h0 h1)

/-- In a family generic at the admissible points, the velocities at two of the three admissible
points of a triple point are linearly independent. -/
theorem GenericJetsOn.transversal_of_triple (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b d : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (hab : ¬ R a b) (had : ¬ R a d)
    (hbd : ¬ R b d) (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 :=
  h.planeDet_ne_zero_of_triple hP ha hb hd hab had hbd h1 h2
    (Or.inl (h.deriv_ne_zero_of_eq hP ha hb hab h1))

variable (hR : ∀ a b, R a b → R b a) (hRt : ∀ a b d, R a b → R b d → R a d)
  (hRc : ∀ a b, R a b → c u a.1 a.2 = c u b.1 b.2)

include hR hRt hRc

/-- **At the time of a cusp all double points are transversal.**  In a family generic at the
admissible points, if the velocity vanishes at some admissible point, then the velocities at
every double point formed by admissible points are linearly independent. -/
theorem GenericJetsOn.transversal_of_deriv_eq_zero (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {q a b : ι × ℝ} (hq : Q q) (ha : Q a) (hb : Q b)
    (h0 : deriv (c u q.1) q.2 = 0) (hab : ¬ R a b) (h1 : c u a.1 a.2 = c u b.1 b.2) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  by_cases hqa : R q a
  · exact absurd (hRt _ _ _ (hR _ _ hqa)
      (h.rel_of_deriv_eq_zero hP hq hb h0 ((hRc _ _ hqa).trans h1))) hab
  by_cases hqb : R q b
  · exact absurd (hRt _ _ _ (hR _ _ (h.rel_of_deriv_eq_zero hP hq ha h0
      ((hRc _ _ hqb).trans h1.symm))) hqb) hab
  exact h.planeDet_ne_zero_of_deriv_eq_zero hP hq ha hb hqa hqb hab h0 h1
    (Or.inl (h.deriv_ne_zero_of_eq hP ha hb hab h1))

/-- **At the time of a cusp there is no triple point.**  In a family generic at the admissible
points, if the velocity vanishes at some admissible point, then no three admissible points, no
two of them related, have the same image. -/
theorem GenericJetsOn.no_triple_of_deriv_eq_zero (h : GenericJetsOn c P)
    (hP : AdmitsPts P u Q R) {q a b d : ι × ℝ} (hq : Q q) (ha : Q a) (hb : Q b) (hd : Q d)
    (h0 : deriv (c u q.1) q.2 = 0) (hab : ¬ R a b) (had : ¬ R a d) (hbd : ¬ R b d)
    (h1 : c u a.1 a.2 = c u b.1 b.2) : c u b.1 b.2 ≠ c u d.1 d.2 := by
  intro h2
  by_cases hqa : R q a
  · exact hab (hRt _ _ _ (hR _ _ hqa)
      (h.rel_of_deriv_eq_zero hP hq hb h0 ((hRc _ _ hqa).trans h1)))
  by_cases hqb : R q b
  · exact hab (hRt _ _ _ (hR _ _ (h.rel_of_deriv_eq_zero hP hq ha h0
      ((hRc _ _ hqb).trans h1.symm))) hqb)
  by_cases hqd : R q d
  · exact had (hRt _ _ _ (hR _ _ (h.rel_of_deriv_eq_zero hP hq ha h0
      ((hRc _ _ hqd).trans (h1.trans h2).symm))) hqd)
  exact h.ne_of_deriv_eq_zero_of_eq hP hq ha hb hd hqa hqb hqd hab had hbd h0 h1 h2

/-- **At most one tangency at a time.**  In a family generic at the admissible points, two
double points formed by admissible points, with linearly dependent velocities, at the same time
are the same pair of points up to the relation and up to order. -/
theorem GenericJetsOn.rel_of_two_tangencies (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b a' b' : ι × ℝ} (ha : Q a) (hb : Q b) (ha' : Q a') (hb' : Q b') (hab : ¬ R a b)
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0) (hab' : ¬ R a' b')
    (h1' : c u a'.1 a'.2 = c u b'.1 b'.2)
    (h2' : planeDet (deriv (c u a'.1) a'.2) (deriv (c u b'.1) b'.2) = 0) :
    (R a' a ∧ R b' b) ∨ (R a' b ∧ R b' a) := by
  have hs : ∀ {v w : ι × ℝ}, ¬ R v w → ¬ R w v := fun hvw hwv => hvw (hR _ _ hwv)
  -- a third point on the image of the first tangency contradicts transversality
  have hthird : ∀ w : ι × ℝ, Q w → ¬ R w a → ¬ R w b → c u w.1 w.2 = c u a.1 a.2 → False := by
    intro w hw hwa hwb hwc
    exact h.transversal_of_triple hP ha hb hw hab (hs hwa) (hs hwb) h1 (h1.symm.trans hwc.symm)
      h2
  by_cases haa : R a' a
  · by_cases hbb : R b' b
    · exact Or.inl ⟨haa, hbb⟩
    · exfalso
      exact hthird b' hb' (fun h => hab' (hRt _ _ _ haa (hR _ _ h))) hbb
        (h1'.symm.trans (hRc _ _ haa))
  by_cases hab2 : R a' b
  · by_cases hba : R b' a
    · exact Or.inr ⟨hab2, hba⟩
    · exfalso
      exact hthird b' hb' hba (fun h => hab' (hRt _ _ _ hab2 (hR _ _ h)))
        (h1'.symm.trans ((hRc _ _ hab2).trans h1.symm))
  by_cases hba : R b' a
  · exfalso
    exact hthird a' ha' haa hab2 (h1'.trans (hRc _ _ hba))
  by_cases hbb : R b' b
  · exfalso
    exact hthird a' ha' haa hab2 (h1'.trans ((hRc _ _ hbb).trans h1.symm))
  exfalso
  exact h.planeDet_ne_zero_of_planeDet_eq_zero hP ha hb ha' hb' hab hab' (hs haa) (hs hba)
    (hs hab2) (hs hbb) h1
    (Or.inl (h.deriv_ne_zero_of_eq hP ha hb hab h1)) h2 h1'
    (Or.inl (h.deriv_ne_zero_of_eq hP ha' hb' hab' h1')) h2'

omit hRc in
/-- Among three points, no two of them related, one is related to neither of two given
points. -/
theorem exists_not_rel_of_three {a b x y z : ι × ℝ} (hxy : ¬ R x y) (hxz : ¬ R x z)
    (hyz : ¬ R y z) : ∃ w, (w = x ∨ w = y ∨ w = z) ∧ ¬ R w a ∧ ¬ R w b := by
  by_cases hxa : R x a
  · by_cases hyb : R y b
    · exact ⟨z, Or.inr (Or.inr rfl), fun h => hxz (hRt _ _ _ hxa (hR _ _ h)),
        fun h => hyz (hRt _ _ _ hyb (hR _ _ h))⟩
    · by_cases hya : R y a
      · exact absurd (hRt _ _ _ hxa (hR _ _ hya)) hxy
      · exact ⟨y, Or.inr (Or.inl rfl), hya, hyb⟩
  · by_cases hxb : R x b
    · by_cases hya : R y a
      · exact ⟨z, Or.inr (Or.inr rfl), fun h => hyz (hRt _ _ _ hya (hR _ _ h)),
          fun h => hxz (hRt _ _ _ hxb (hR _ _ h))⟩
      · by_cases hyb : R y b
        · exact absurd (hRt _ _ _ hxb (hR _ _ hyb)) hxy
        · exact ⟨y, Or.inr (Or.inl rfl), hya, hyb⟩
    · exact ⟨x, Or.inl rfl, hxa, hxb⟩

/-- **At the time of a tangency there is no triple point.**  In a family generic at the
admissible points, if two unrelated admissible points have the same image and linearly
dependent velocities, then no three admissible points, no two of them related, have the same
image. -/
theorem GenericJetsOn.no_triple_of_tangency (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b x y z : ι × ℝ} (ha : Q a) (hb : Q b) (hx : Q x) (hy : Q y) (hz : Q z) (hab : ¬ R a b)
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0) (hxy : ¬ R x y)
    (hxz : ¬ R x z) (hyz : ¬ R y z) (h3 : c u x.1 x.2 = c u y.1 y.2) :
    c u y.1 y.2 ≠ c u z.1 z.2 := by
  have hs : ∀ {v w : ι × ℝ}, ¬ R v w → ¬ R w v := fun hvw hwv => hvw (hR _ _ hwv)
  intro h4
  by_cases hall : ¬ R x a ∧ ¬ R x b ∧ ¬ R y a ∧ ¬ R y b ∧ ¬ R z a ∧ ¬ R z b
  · obtain ⟨hxa, hxb, hya, hyb, hza, hzb⟩ := hall
    exact h.ne_of_planeDet_eq_zero hP ha hb hx hy hz hab hxy hxz hyz (hs hxa) (hs hya) (hs hza)
      (hs hxb) (hs hyb) (hs hzb) h1 (Or.inl (h.deriv_ne_zero_of_eq hP ha hb hab h1)) h2 h3 h4
  · -- the two events have the same image
    have himg : c u x.1 x.2 = c u a.1 a.2 := by
      by_contra hne
      apply hall
      exact ⟨fun h => hne (hRc _ _ h), fun h => hne ((hRc _ _ h).trans h1.symm),
        fun h => hne (h3.trans (hRc _ _ h)), fun h => hne (h3.trans ((hRc _ _ h).trans h1.symm)),
        fun h => hne (h3.trans (h4.trans (hRc _ _ h))),
        fun h => hne (h3.trans (h4.trans ((hRc _ _ h).trans h1.symm)))⟩
    obtain ⟨w, hw, hwa, hwb⟩ : ∃ w, (w = x ∨ w = y ∨ w = z) ∧ ¬ R w a ∧ ¬ R w b :=
      exists_not_rel_of_three hR hRt hxy hxz hyz
    have hwimg : c u w.1 w.2 = c u a.1 a.2 := by
      rcases hw with rfl | rfl | rfl
      · exact himg
      · exact h3.symm.trans himg
      · exact h4.symm.trans (h3.symm.trans himg)
    have hwQ : Q w := by
      rcases hw with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    exact h.transversal_of_triple hP ha hb hwQ hab (hs hwa) (hs hwb) h1
      (h1.symm.trans hwimg.symm) h2

omit hRt in
/-- **At most one triple point at a time.**  In a family generic at the admissible points, each
admissible point of a triple point is related to one of the points of any other triple point
formed by admissible points at the same time. -/
theorem GenericJetsOn.rel_of_two_triples (h : GenericJetsOn c P) (hP : AdmitsPts P u Q R)
    {a b d x y z : ι × ℝ} (ha : Q a) (hb : Q b) (hd : Q d) (hx : Q x) (hy : Q y) (hz : Q z)
    (hab : ¬ R a b) (had : ¬ R a d) (hbd : ¬ R b d) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : c u b.1 b.2 = c u d.1 d.2) (hxy : ¬ R x y) (hxz : ¬ R x z) (hyz : ¬ R y z)
    (h3 : c u x.1 x.2 = c u y.1 y.2) (h4 : c u y.1 y.2 = c u z.1 z.2) :
    R x a ∨ R x b ∨ R x d := by
  have hs : ∀ {v w : ι × ℝ}, ¬ R v w → ¬ R w v := fun hvw hwv => hvw (hR _ _ hwv)
  by_contra hcon
  push Not at hcon
  obtain ⟨hxa, hxb, hxd⟩ := hcon
  by_cases hall : ¬ R y a ∧ ¬ R y b ∧ ¬ R y d ∧ ¬ R z a ∧ ¬ R z b ∧ ¬ R z d
  · obtain ⟨hya, hyb, hyd, hza, hzb, hzd⟩ := hall
    exact h.ne_of_two_triples hP ha hb hd hx hy hz hab had hbd hxy hxz hyz (hs hxa) (hs hya)
      (hs hza) (hs hxb) (hs hyb) (hs hzb) (hs hxd) (hs hyd) (hs hzd) h1 h2 h3 h4
  · have himg : c u x.1 x.2 = c u a.1 a.2 := by
      by_contra hne
      apply hall
      exact ⟨fun h => hne (h3.trans (hRc _ _ h)),
        fun h => hne (h3.trans ((hRc _ _ h).trans h1.symm)),
        fun h => hne (h3.trans ((hRc _ _ h).trans (h1.trans h2).symm)),
        fun h => hne (h3.trans (h4.trans (hRc _ _ h))),
        fun h => hne (h3.trans (h4.trans ((hRc _ _ h).trans h1.symm))),
        fun h => hne (h3.trans (h4.trans ((hRc _ _ h).trans (h1.trans h2).symm)))⟩
    exact h.ne_of_triple hP ha hb hd hx hab had (hs hxa) hbd (hs hxb) (hs hxd) h1 h2
      ((h1.trans h2).symm.trans himg.symm)

end OneEvent

end Reidemeister.Smooth


end

section

/-
Generic jets give nondegenerate defects: a family of tangles whose projected curves are generic at
the singular points has only nondegenerate defects, over one point of the plane at a time.
-/

/-!
# Generic jets give nondegenerate defects

The generic properties of a family of plane curves are stated in
`Canon.Lemmas.Reidemeister.Smooth.MultiJet` as conditions on systems of equations in jets
(`Reidemeister.Smooth.GenericJetsOn`) and turned into statements about the curves in the first
part of this file.  This part carries them to a smooth family `G : ℝ → TangleB a c` of tangles:
the projected curves are read in the Euclidean plane through `TangleB.planeEquiv`, the admissible
parameter points are the singular points of the projection (`TangleB.IsSingularParam`), and two
parameter points are related when they give the same point of the tangle
(`TangleB.SameTanglePoint`).

## Main results

* `Reidemeister.Smooth.deriv_equiv_comp`, `Reidemeister.Smooth.cuspMap_equiv_comp`,
  `Reidemeister.Smooth.tangencyMap_equiv_comp`, `Reidemeister.Smooth.tripleMap_equiv_comp`,
  `Reidemeister.Smooth.injective_fderiv_equiv_comp_iff`: velocities, the maps of the three
  events and the nondegeneracy of their zeros are compatible with a linear isomorphism of the
  plane.
* `TangleB.hasNondegenerateDefects_of_genericJetsOn`: if the projected curves of the family are
  generic at the families of singular points giving pairwise different points of the tangle, then
  all defects of the projection at the time `u` are nondegenerate and lie over one point of the
  plane (`TangleB.HasNondegenerateDefects`).
-/

open Set Reidemeister.Smooth
open scoped ContDiff
open Diagram (planeDet)

namespace Reidemeister.Smooth

section Transport

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

/-- The velocity of the image of a curve under a linear isomorphism is the image of the
velocity. -/
theorem deriv_equiv_comp (e : E ≃L[ℝ] E') (γ : ℝ → E) (t : ℝ) :
    deriv (fun τ => e (γ τ)) t = e (deriv γ t) := by
  have h : fderiv ℝ (e ∘ γ) t = (e : E →L[ℝ] E').comp (fderiv ℝ γ t) := e.comp_fderiv
  exact congrArg (fun L : ℝ →L[ℝ] E' => L 1) h

/-- The iterated derivatives of the image of a curve under a linear isomorphism are the images
of the iterated derivatives. -/
theorem iteratedDeriv_equiv_comp (e : E ≃L[ℝ] E') (γ : ℝ → E) (n : ℕ) :
    iteratedDeriv n (fun τ => e (γ τ)) = fun t => e (iteratedDeriv n γ t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    rw [deriv_equiv_comp, iteratedDeriv_succ]

/-- The cusp map of the image of a moving curve under a linear isomorphism. -/
theorem cuspMap_equiv_comp (e : E ≃L[ℝ] E') (γ : ℝ → ℝ → E) (x : ℝ × ℝ) :
    cuspMap (fun v t => e (γ v t)) x = e (cuspMap γ x) :=
  deriv_equiv_comp e (γ x.1) x.2

/-- The tangency map of the images of two moving curves under a linear isomorphism that carries
one bilinear form to the other. -/
theorem tangencyMap_equiv_comp (e : E ≃L[ℝ] E') {A : E →L[ℝ] E →L[ℝ] ℝ}
    {A' : E' →L[ℝ] E' →L[ℝ] ℝ} (hA : ∀ v w, A' (e v) (e w) = A v w) (γ₁ γ₂ : ℝ → ℝ → E)
    (x : ℝ × ℝ × ℝ) :
    tangencyMap A' (fun v t => e (γ₁ v t)) (fun v t => e (γ₂ v t)) x =
      e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) (tangencyMap A γ₁ γ₂ x) := by
  simp [tangencyMap, deriv_equiv_comp, hA]

/-- The triple point map of the images of three moving curves under a linear isomorphism. -/
theorem tripleMap_equiv_comp (e : E ≃L[ℝ] E') (γ₁ γ₂ γ₃ : ℝ → ℝ → E) (x : ℝ × ℝ × ℝ × ℝ) :
    tripleMap (fun v t => e (γ₁ v t)) (fun v t => e (γ₂ v t)) (fun v t => e (γ₃ v t)) x =
      e.prodCongr e (tripleMap γ₁ γ₂ γ₃ x) := by
  simp [tripleMap]

/-- Composition with a linear isomorphism does not affect the injectivity of the derivative. -/
theorem injective_fderiv_equiv_comp_iff {X Y Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y']
    [NormedSpace ℝ Y'] (e : Y ≃L[ℝ] Y') (f : X → Y) (x : X) :
    Function.Injective (fderiv ℝ (fun z => e (f z)) x) ↔ Function.Injective (fderiv ℝ f x) := by
  have h : fderiv ℝ (e ∘ f) x = (e : Y →L[ℝ] Y').comp (fderiv ℝ f x) := e.comp_fderiv
  have h' : fderiv ℝ (fun z => e (f z)) x = (e : Y →L[ℝ] Y').comp (fderiv ℝ f x) := h
  rw [h']
  constructor
  · intro hi v w hvw
    exact hi (by simp [hvw])
  · intro hi
    exact e.injective.comp hi

end Transport

end Reidemeister.Smooth
namespace TangleB

variable {a c : ℕ} {G : ℝ → TangleB a c}
  {P : ∀ k : ℕ, (Fin k → Fin a ⊕ Fin c) → ℝ × (Fin k → ℝ) → Prop} {u : ℝ}

/-- The parameter points `p` and `q` of the components give the same point of the member `G u`
of a family of tangles. -/
def SameTanglePoint (G : ℝ → TangleB a c) (u : ℝ) (p q : (Fin a ⊕ Fin c) × ℝ) : Prop :=
  familyCurve G p.1 u p.2 = familyCurve G q.1 u q.2

/-- The parameter point `p` lies in the parameter set of its component and is a singular point
of the projection of `G u`. -/
def IsSingularParam (G : ℝ → TangleB a c) (u : ℝ) (p : (Fin a ⊕ Fin c) × ℝ) : Prop :=
  p.2 ∈ familyDomain p.1 ∧ IsSingularPoint G u p.1 p.2

/-- A parameter point of the domain at which the projected velocity vanishes is singular. -/
theorem isSingularParam_of_deriv_eq_zero {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (h0 : deriv (projCurve G k u) t = 0) : IsSingularParam G u (k, t) :=
  ⟨ht, Or.inl h0⟩

/-- A parameter point of the domain over whose point of the plane another point of the tangle
lies is singular. -/
theorem isSingularParam_of_projCurve_eq {k k' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain k) (ht' : t' ∈ familyDomain k')
    (hne : familyCurve G k u t ≠ familyCurve G k' u t')
    (hp : projCurve G k u t = projCurve G k' u t') : IsSingularParam G u (k, t) :=
  ⟨ht, Or.inr ⟨k', t', ht', hne.symm, hp.symm⟩⟩

/-- A predicate on families of parameter points that holds at the time `u` for the families of
singular points giving pairwise different points of the tangle `G u` admits these points. -/
theorem admitsPts_isSingularParam
    (hP : ∀ (n : ℕ) (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ),
      (∀ l, τ l ∈ familyDomain (κ l)) →
      (∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l')) →
      (∀ l, IsSingularPoint G u (κ l) (τ l)) → P n κ (u, τ)) :
    AdmitsPts P u (IsSingularParam G u) (SameTanglePoint G u) := by
  intro k A hA hs
  refine hP k _ _ (fun l => (hA l).1) (fun l l' hne => ?_) (fun l => (hA l).2)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact hs l l' hl
  · exact fun heq => hs l' l hl heq.symm

/-- The points of a family of at least two parameter points of the domain that give pairwise
different points of the tangle over one point of the plane are singular. -/
theorem isSingularParam_of_forall {n : ℕ} {k : Fin (n + 2) → Fin a ⊕ Fin c}
    {t : Fin (n + 2) → ℝ} (hmem : ∀ l, t l ∈ familyDomain (k l))
    (hne : ∀ l l', l ≠ l' → familyCurve G (k l) u (t l) ≠ familyCurve G (k l') u (t l'))
    (hp : ∀ l, projCurve G (k l) u (t l) = projCurve G (k 0) u (t 0)) (l : Fin (n + 2)) :
    IsSingularParam G u (k l, t l) := by
  obtain ⟨l', hl'⟩ := exists_ne l
  exact isSingularParam_of_projCurve_eq (hmem l) (hmem l') (hne l l' hl'.symm)
    ((hp l).trans (hp l').symm)

/-- **Generic jets give nondegenerate defects.**  If the projected curves of a smooth family of
tangles, read in the Euclidean plane, are generic at the families of parameter points singled
out by a predicate that holds, at the time `u`, for the singular points giving pairwise
different points of the tangle, then all defects of the projection at the time `u` are
nondegenerate and lie over one point of the plane. -/
theorem hasNondegenerateDefects_of_admitsPts (hG : IsSmoothFamily G)
    (hgen : GenericJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsSingularParam G u) (SameTanglePoint G u)) :
    HasNondegenerateDefects G u := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hd0 : ∀ {k : Fin a ⊕ Fin c} {t : ℝ}, deriv (projCurve G k u) t = 0 →
      deriv (fun τ => planeEquiv (projCurve G k u τ)) t = 0 := fun h0 => by
    rw [deriv_equiv_comp, h0, map_zero]
  have hdet : ∀ (k : Fin a ⊕ Fin c) (t : ℝ) (k' : Fin a ⊕ Fin c) (t' : ℝ),
      planeDet (deriv (fun τ => planeEquiv (projCurve G k u τ)) t)
        (deriv (fun τ => planeEquiv (projCurve G k' u τ)) t') =
      det2 (deriv (projCurve G k u) t) (deriv (projCurve G k' u) t') := fun k t k' t' => by
    rw [deriv_equiv_comp, deriv_equiv_comp, planeDet_planeEquiv]
  have hR : ∀ p q, SameTanglePoint G u p q → SameTanglePoint G u q p := fun _ _ hpq => hpq.symm
  have hRt : ∀ p q r, SameTanglePoint G u p q → SameTanglePoint G u q r → SameTanglePoint G u p r :=
    fun _ _ _ hpq hqr => hpq.trans hqr
  have hRc : ∀ p q, SameTanglePoint G u p q →
      planeEquiv (projCurve G p.1 u p.2) = planeEquiv (projCurve G q.1 u q.2) :=
    fun _ _ hpq => congrArg (fun z => planeEquiv (proj z)) hpq
  -- no tangency at the time of a cusp
  have E1 : ∀ {k : Fin a ⊕ Fin c} {t : ℝ} {k₁ : Fin a ⊕ Fin c} {t₁ : ℝ} {k₂ : Fin a ⊕ Fin c}
      {t₂ : ℝ}, t ∈ familyDomain k → deriv (projCurve G k u) t = 0 → t₁ ∈ familyDomain k₁ →
      t₂ ∈ familyDomain k₂ → familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
      projCurve G k₁ u t₁ = projCurve G k₂ u t₂ →
      det2 (deriv (projCurve G k₁ u) t₁) (deriv (projCurve G k₂ u) t₂) ≠ 0 := by
    intro k t k₁ t₁ k₂ t₂ ht h0 ht₁ ht₂ hne hp
    have h1 : planeDet (deriv (fun τ => planeEquiv (projCurve G k₁ u τ)) t₁)
        (deriv (fun τ => planeEquiv (projCurve G k₂ u τ)) t₂) ≠ 0 :=
      hgen.transversal_of_deriv_eq_zero hR hRt hRc hA (q := (k, t)) (a := (k₁, t₁))
        (b := (k₂, t₂)) (isSingularParam_of_deriv_eq_zero ht h0)
        (isSingularParam_of_projCurve_eq ht₁ ht₂ hne hp)
        (isSingularParam_of_projCurve_eq ht₂ ht₁ hne.symm hp.symm) (hd0 h0) hne
        (congrArg planeEquiv hp)
    rwa [hdet] at h1
  -- no triple point at the time of a cusp
  have E2 : ∀ {k : Fin a ⊕ Fin c} {t : ℝ} {k' : Fin 3 → Fin a ⊕ Fin c} {t' : Fin 3 → ℝ},
      t ∈ familyDomain k → deriv (projCurve G k u) t = 0 → (∀ l, t' l ∈ familyDomain (k' l)) →
      (∀ l l', l ≠ l' →
        familyCurve G (k' l) u (t' l) ≠ familyCurve G (k' l') u (t' l')) →
      (∀ l, projCurve G (k' l) u (t' l) = projCurve G (k' 0) u (t' 0)) → False := by
    intro k t k' t' ht h0 hmem hne hp
    have hq := isSingularParam_of_forall hmem hne hp
    have hcc : ∀ l l', planeEquiv (projCurve G (k' l) u (t' l)) =
        planeEquiv (projCurve G (k' l') u (t' l')) :=
      fun l l' => congrArg planeEquiv ((hp l).trans (hp l').symm)
    exact hgen.no_triple_of_deriv_eq_zero hR hRt hRc hA (q := (k, t)) (a := (k' 0, t' 0))
      (b := (k' 1, t' 1)) (d := (k' 2, t' 2)) (isSingularParam_of_deriv_eq_zero ht h0) (hq 0)
      (hq 1) (hq 2) (hd0 h0) (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
      (hcc 0 1) (hcc 1 2)
  -- no triple point at the time of a tangency
  have E3 : ∀ {k₁ : Fin a ⊕ Fin c} {t₁ : ℝ} {k₂ : Fin a ⊕ Fin c} {t₂ : ℝ}
      {k' : Fin 3 → Fin a ⊕ Fin c} {t' : Fin 3 → ℝ}, t₁ ∈ familyDomain k₁ →
      t₂ ∈ familyDomain k₂ → familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
      projCurve G k₁ u t₁ = projCurve G k₂ u t₂ →
      det2 (deriv (projCurve G k₁ u) t₁) (deriv (projCurve G k₂ u) t₂) = 0 →
      (∀ l, t' l ∈ familyDomain (k' l)) →
      (∀ l l', l ≠ l' →
        familyCurve G (k' l) u (t' l) ≠ familyCurve G (k' l') u (t' l')) →
      (∀ l, projCurve G (k' l) u (t' l) = projCurve G (k' 0) u (t' 0)) → False := by
    intro k₁ t₁ k₂ t₂ k' t' ht₁ ht₂ hne hp hdet0 hmem hne' hp'
    have hq := isSingularParam_of_forall hmem hne' hp'
    have hcc : ∀ l l', planeEquiv (projCurve G (k' l) u (t' l)) =
        planeEquiv (projCurve G (k' l') u (t' l')) :=
      fun l l' => congrArg planeEquiv ((hp' l).trans (hp' l').symm)
    exact hgen.no_triple_of_tangency hR hRt hRc hA (a := (k₁, t₁)) (b := (k₂, t₂))
      (x := (k' 0, t' 0)) (y := (k' 1, t' 1)) (z := (k' 2, t' 2))
      (isSingularParam_of_projCurve_eq ht₁ ht₂ hne hp)
      (isSingularParam_of_projCurve_eq ht₂ ht₁ hne.symm hp.symm) (hq 0) (hq 1) (hq 2) hne
      (congrArg planeEquiv hp) ((hdet k₁ t₁ k₂ t₂).trans hdet0) (hne' 0 1 (by decide))
      (hne' 0 2 (by decide)) (hne' 1 2 (by decide)) (hcc 0 1) (hcc 1 2)
  refine ⟨fun k t ht h0 => ⟨?_, ?_⟩, fun k t k' t' ht ht' h0 hp => ?_,
    fun k₁ t₁ k₂ t₂ ht₁ ht₂ hne hp hdet0 => ?_, fun k t hmem hne hp => ⟨?_, ?_⟩,
    fun k t hmem hne hp => ?_, ?_⟩
  · -- cusps are nondegenerate
    have h1 : Function.Injective
        (fderiv ℝ (cuspMap fun v t => planeEquiv (projCurve G k v t)) (u, t)) :=
      hgen.injective_fderiv_cuspMap hc hA (a := (k, t)) (isSingularParam_of_deriv_eq_zero ht h0)
        (hd0 h0)
    have h2 : (cuspMap fun v t => planeEquiv (projCurve G k v t)) =
        fun x => planeEquiv (cuspMap (projCurve G k) x) :=
      funext fun x => cuspMap_equiv_comp planeEquiv _ x
    rw [h2] at h1
    exact (injective_fderiv_equiv_comp_iff planeEquiv _ _).1 h1
  · -- cusps are ordinary
    have h1 : planeDet (iteratedDeriv 2 (fun τ => planeEquiv (projCurve G k u τ)) t)
        (iteratedDeriv 3 (fun τ => planeEquiv (projCurve G k u τ)) t) ≠ 0 :=
      hgen.planeDet_cusp_ne_zero hA (a := (k, t)) (isSingularParam_of_deriv_eq_zero ht h0)
        (hd0 h0)
    rwa [iteratedDeriv_equiv_comp, iteratedDeriv_equiv_comp, planeDet_planeEquiv] at h1
  · -- no other point over a cusp
    by_contra hne
    have h1 : SameTanglePoint G u (k, t) (k', t') :=
      hgen.rel_of_deriv_eq_zero hA (a := (k, t)) (b := (k', t'))
        (isSingularParam_of_deriv_eq_zero ht h0) (isSingularParam_of_projCurve_eq ht' ht hne hp)
        (hd0 h0) (congrArg planeEquiv hp.symm)
    exact hne h1.symm
  · -- tangencies are nondegenerate
    have hq₁ := isSingularParam_of_projCurve_eq ht₁ ht₂ hne hp
    have hq₂ := isSingularParam_of_projCurve_eq ht₂ ht₁ hne.symm hp.symm
    have hv : deriv (fun τ => planeEquiv (projCurve G k₁ u τ)) t₁ ≠ 0 :=
      hgen.deriv_ne_zero_of_eq hA (a := (k₁, t₁)) (b := (k₂, t₂)) hq₁ hq₂ hne
        (congrArg planeEquiv hp)
    have h1 : Function.Injective (fderiv ℝ
        (tangencyMap planeDetL (fun v t => planeEquiv (projCurve G k₁ v t))
          (fun v t => planeEquiv (projCurve G k₂ v t))) (u, t₁, t₂)) :=
      hgen.injective_fderiv_tangencyMap hc hA (a := (k₁, t₁)) (b := (k₂, t₂)) hq₁ hq₂ hne
        (congrArg planeEquiv hp) (Or.inl hv) ((hdet k₁ t₁ k₂ t₂).trans hdet0)
    have h2 : tangencyMap planeDetL (fun v t => planeEquiv (projCurve G k₁ v t))
        (fun v t => planeEquiv (projCurve G k₂ v t)) =
        fun x => planeEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
          (tangencyMap det2L (projCurve G k₁) (projCurve G k₂) x) :=
      funext fun x => tangencyMap_equiv_comp planeEquiv
        (fun v w => by rw [planeDetL_apply, det2L_apply, planeDet_planeEquiv]) _ _ x
    rw [h2] at h1
    exact (injective_fderiv_equiv_comp_iff _ _ _).1 h1
  · -- triple points are nondegenerate
    have hq := isSingularParam_of_forall hmem hne hp
    have hcc : ∀ l l', planeEquiv (projCurve G (k l) u (t l)) =
        planeEquiv (projCurve G (k l') u (t l')) :=
      fun l l' => congrArg planeEquiv ((hp l).trans (hp l').symm)
    have h1 : Function.Injective (fderiv ℝ
        (tripleMap (fun v τ => planeEquiv (projCurve G (k 0) v τ))
          (fun v τ => planeEquiv (projCurve G (k 1) v τ))
          (fun v τ => planeEquiv (projCurve G (k 2) v τ))) (u, t 0, t 1, t 2)) :=
      hgen.injective_fderiv_tripleMap hc hA (a := (k 0, t 0)) (b := (k 1, t 1))
        (d := (k 2, t 2)) (hq 0) (hq 1) (hq 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)) (hcc 0 1) (hcc 1 2)
    have h2 : tripleMap (fun v τ => planeEquiv (projCurve G (k 0) v τ))
        (fun v τ => planeEquiv (projCurve G (k 1) v τ))
        (fun v τ => planeEquiv (projCurve G (k 2) v τ)) =
        fun x => planeEquiv.prodCongr planeEquiv
          (tripleMap (projCurve G (k 0)) (projCurve G (k 1)) (projCurve G (k 2)) x) :=
      funext fun x => tripleMap_equiv_comp planeEquiv _ _ _ x
    rw [h2] at h1
    exact (injective_fderiv_equiv_comp_iff _ _ _).1 h1
  · -- the first two branches through a triple point are transversal
    have hq := isSingularParam_of_forall hmem hne hp
    have hcc : ∀ l l', planeEquiv (projCurve G (k l) u (t l)) =
        planeEquiv (projCurve G (k l') u (t l')) :=
      fun l l' => congrArg planeEquiv ((hp l).trans (hp l').symm)
    have h1 : planeDet (deriv (fun τ => planeEquiv (projCurve G (k 0) u τ)) (t 0))
        (deriv (fun τ => planeEquiv (projCurve G (k 1) u τ)) (t 1)) ≠ 0 :=
      hgen.transversal_of_triple hA (a := (k 0, t 0)) (b := (k 1, t 1)) (d := (k 2, t 2))
        (hq 0) (hq 1) (hq 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)) (hcc 0 1) (hcc 1 2)
    rwa [hdet] at h1
  · -- no quadruple points
    have hq := isSingularParam_of_forall hmem hne hp
    have hcc : ∀ l l', planeEquiv (projCurve G (k l) u (t l)) =
        planeEquiv (projCurve G (k l') u (t l')) :=
      fun l l' => congrArg planeEquiv ((hp l).trans (hp l').symm)
    exact hgen.ne_of_triple hA (a := (k 0, t 0)) (b := (k 1, t 1)) (d := (k 2, t 2))
      (e := (k 3, t 3)) (hq 0) (hq 1) (hq 2) (hq 3) (hne 0 1 (by decide))
      (hne 0 2 (by decide)) (hne 0 3 (by decide)) (hne 1 2 (by decide)) (hne 1 3 (by decide))
      (hne 2 3 (by decide)) (hcc 0 1) (hcc 1 2) (hcc 2 3)
  · -- all defects lie over one point
    rintro x y (⟨k, t, ht, rfl, h0⟩ | ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, hne, rfl, hx₂, hdet0⟩ |
      ⟨k, t, hmem, hne, hx⟩) (⟨k', t', ht', rfl, h0'⟩ |
      ⟨k₁', t₁', k₂', t₂', ht₁', ht₂', hne', rfl, hy₂, hdet0'⟩ | ⟨k', t', hmem', hne', hy⟩)
    · -- two cusps
      by_contra hxy
      have hs : ¬ SameTanglePoint G u (k, t) (k', t') := fun hs => hxy (congrArg proj hs)
      exact hgen.deriv_ne_zero_of_deriv_eq_zero hA (a := (k, t)) (b := (k', t'))
        (isSingularParam_of_deriv_eq_zero ht h0) (isSingularParam_of_deriv_eq_zero ht' h0') hs
        (hd0 h0) (hd0 h0')
    · exact absurd hdet0' (E1 ht h0 ht₁' ht₂' hne' hy₂.symm)
    · exact (E2 ht h0 hmem' hne' fun l => (hy l).trans (hy 0).symm).elim
    · exact absurd hdet0 (E1 ht' h0' ht₁ ht₂ hne hx₂.symm)
    · -- two tangencies
      have h1 := hgen.rel_of_two_tangencies hR hRt hRc hA (a := (k₁, t₁)) (b := (k₂, t₂))
        (a' := (k₁', t₁')) (b' := (k₂', t₂')) (isSingularParam_of_projCurve_eq ht₁ ht₂ hne hx₂.symm)
        (isSingularParam_of_projCurve_eq ht₂ ht₁ hne.symm hx₂)
        (isSingularParam_of_projCurve_eq ht₁' ht₂' hne' hy₂.symm)
        (isSingularParam_of_projCurve_eq ht₂' ht₁' hne'.symm hy₂) hne
        (congrArg planeEquiv hx₂.symm) ((hdet k₁ t₁ k₂ t₂).trans hdet0) hne'
        (congrArg planeEquiv hy₂.symm) ((hdet k₁' t₁' k₂' t₂').trans hdet0')
      rcases h1 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (congrArg proj h1).symm
      · exact ((congrArg proj h1).trans hx₂).symm
    · exact (E3 ht₁ ht₂ hne hx₂.symm hdet0 hmem' hne' fun l => (hy l).trans (hy 0).symm).elim
    · exact (E2 ht' h0' hmem hne fun l => (hx l).trans (hx 0).symm).elim
    · exact (E3 ht₁' ht₂' hne' hy₂.symm hdet0' hmem hne fun l => (hx l).trans (hx 0).symm).elim
    · -- two triple points
      have hp : ∀ l, projCurve G (k l) u (t l) = projCurve G (k 0) u (t 0) :=
        fun l => (hx l).trans (hx 0).symm
      have hp' : ∀ l, projCurve G (k' l) u (t' l) = projCurve G (k' 0) u (t' 0) :=
        fun l => (hy l).trans (hy 0).symm
      have hq := isSingularParam_of_forall hmem hne hp
      have hq' := isSingularParam_of_forall hmem' hne' hp'
      have hcc : ∀ l l', planeEquiv (projCurve G (k l) u (t l)) =
          planeEquiv (projCurve G (k l') u (t l')) :=
        fun l l' => congrArg planeEquiv ((hp l).trans (hp l').symm)
      have hcc' : ∀ l l', planeEquiv (projCurve G (k' l) u (t' l)) =
          planeEquiv (projCurve G (k' l') u (t' l')) :=
        fun l l' => congrArg planeEquiv ((hp' l).trans (hp' l').symm)
      have h1 := hgen.rel_of_two_triples hR hRc hA (a := (k 0, t 0)) (b := (k 1, t 1))
        (d := (k 2, t 2)) (x := (k' 0, t' 0)) (y := (k' 1, t' 1)) (z := (k' 2, t' 2)) (hq 0)
        (hq 1) (hq 2) (hq' 0) (hq' 1) (hq' 2) (hne 0 1 (by decide)) (hne 0 2 (by decide))
        (hne 1 2 (by decide)) (hcc 0 1) (hcc 1 2) (hne' 0 1 (by decide))
        (hne' 0 2 (by decide)) (hne' 1 2 (by decide)) (hcc' 0 1) (hcc' 1 2)
      have h2 : projCurve G (k' 0) u (t' 0) = x := by
        rcases h1 with h1 | h1 | h1
        · exact (congrArg proj h1).trans (hx 0)
        · exact (congrArg proj h1).trans (hx 1)
        · exact (congrArg proj h1).trans (hx 2)
      exact h2.symm.trans (hy 0)

/-- **Generic jets give nondegenerate defects.**  If the projected curves of a smooth family of
tangles, read in the Euclidean plane, are generic at the families of parameter points singled
out by a predicate `P`, and `P` holds at the time `u` for the families of singular points of
the parameter sets giving pairwise different points of the tangle, then all defects of the
projection at the time `u` are nondegenerate and lie over one point of the plane. -/
theorem hasNondegenerateDefects_of_genericJetsOn (hG : IsSmoothFamily G)
    (hgen : GenericJetsOn (fun u k t => planeEquiv (projCurve G k u t)) P)
    (hP : ∀ (n : ℕ) (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ),
      (∀ l, τ l ∈ familyDomain (κ l)) →
      (∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l')) →
      (∀ l, IsSingularPoint G u (κ l) (τ l)) → P n κ (u, τ)) :
    HasNondegenerateDefects G u :=
  hasNondegenerateDefects_of_admitsPts hG hgen (admitsPts_isSingularParam hP)

end TangleB


end
