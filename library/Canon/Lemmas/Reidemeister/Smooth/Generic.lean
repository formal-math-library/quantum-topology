/-
Generic one-parameter families of plane curves: at most one nondegenerate event at a time.
-/
import Canon.Lemmas.Reidemeister.Smooth.MultiJet
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Generic families of plane curves: one event at a time

Let `c u i t` be a one-parameter family of closed plane curves with the generic properties
`Reidemeister.Smooth.GenericJets c U` of `Canon/Lemmas/Reidemeister/Smooth/MultiJet.lean`, which
are stated there as properties of systems of equations on jets and hold for almost every
perturbation of a family (`Reidemeister.Smooth.ae_genericJets`).  This file translates them into
properties of the curves: at each time `u ∈ U` the family is either in general position or has
exactly one event in the sense of `Canon/Lemmas/Diagram/EventTime.lean`, a nondegenerate cusp, a
nondegenerate tangency or a nondegenerate triple point, and is regular otherwise.

## Main results

* `Reidemeister.Smooth.fderiv_jets_apply`: the derivative of the jets of a jointly smooth family
  with respect to the time and the parameters.
* `Reidemeister.Smooth.GenericJets.planeDet_time_ne_zero`,
  `Reidemeister.Smooth.GenericJets.planeDet_cusp_ne_zero`,
  `Reidemeister.Smooth.GenericJets.injective_fderiv_tangency`,
  `Reidemeister.Smooth.GenericJets.injective_fderiv_triple`: the nondegeneracy of the three
  events in terms of the derivatives of the curves.
* `Reidemeister.Smooth.GenericJets.transversal_of_deriv_eq_zero`,
  `Reidemeister.Smooth.GenericJets.no_triple_of_deriv_eq_zero`,
  `Reidemeister.Smooth.GenericJets.samePt_of_two_tangencies`,
  `Reidemeister.Smooth.GenericJets.no_triple_of_tangency`,
  `Reidemeister.Smooth.GenericJets.samePt_of_two_triples`: two events do not happen at the same
  time, whether or not their parameter points overlap.
* `Reidemeister.Smooth.GenericJets.isCuspTime`, `Reidemeister.Smooth.GenericJets.isTangencyTime`,
  `Reidemeister.Smooth.GenericJets.isTripleTime`: a cusp, a tangency, a triple point of a generic
  family is an event in the sense of `Diagram.IsCuspTime`, `Diagram.IsTangencyTime`,
  `Diagram.IsTripleTime`.
* `Reidemeister.Smooth.GenericJets.isGeneric_or_isEventTimeAt`: at every time of `U` the family
  is in general position or has one event.
-/

open scoped ContDiff
open Diagram

namespace Reidemeister.Smooth

variable {ι : Type*}

section Jets

variable {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)} {k : ℕ}

/-- The entry of order `0` of the jets is the point of the curve. -/
theorem jets_apply_zero (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) (l : Fin k) : jets c κ x l 0 = c x.1 (κ l) (x.2 l) := by
  simp [jets]

/-- The entry of order `1` of the jets is the velocity of the curve. -/
theorem jets_apply_one (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)) (κ : Fin k → ι)
    (x : ℝ × (Fin k → ℝ)) (l : Fin k) : jets c κ x l 1 = deriv (c x.1 (κ l)) (x.2 l) := by
  simp only [jets, Fin.val_one, iteratedDeriv_one]

/-- The jets of a jointly smooth family of plane curves depend smoothly on the time and the
parameters. -/
theorem contDiff_jets (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (κ : Fin k → ι) :
    ContDiff ℝ ∞ (jets c κ) := by
  refine contDiff_pi.2 fun l => contDiff_pi.2 fun m => ?_
  have h := contDiff_iteratedDeriv_uncurry (f := fun u t => c u (κ l) t) (hc (κ l)) m
  exact h.comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ l).comp contDiff_snd))

/-- The derivative of the jets of a jointly smooth family with respect to the time and the
parameters: in the direction `h = (υ, θ)` the entry of order `m` at the `l`-th point changes by
`υ` times its derivative in the time plus `θ l` times the derivative of the next order along the
curve. -/
theorem fderiv_jets_apply (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (κ : Fin k → ι)
    (x h : ℝ × (Fin k → ℝ)) (l : Fin k) (m : Fin 4) :
    fderiv ℝ (jets c κ) x h l m =
      h.1 • deriv (fun v => iteratedDeriv m (c v (κ l)) (x.2 l)) x.1 +
        h.2 l • iteratedDeriv (m + 1) (c x.1 (κ l)) (x.2 l) := by
  set H : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    Function.uncurry fun u t => iteratedDeriv m (c u (κ l)) t with hH
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_iteratedDeriv_uncurry (f := fun u t => c u (κ l) t) (hc (κ l)) m
  have hHd : HasFDerivAt H (fderiv ℝ H (x.1, x.2 l)) (x.1, x.2 l) :=
    (hHs.differentiable (by simp) _).hasFDerivAt
  let A : ℝ × (Fin k → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin k → ℝ)).prod
      ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ ℝ (Fin k → ℝ)))
  have h1 : HasFDerivAt (fun y : ℝ × (Fin k → ℝ) => jets c κ y l m)
      ((fderiv ℝ H (x.1, x.2 l)).comp A) x :=
    HasFDerivAt.comp (g := H) x hHd A.hasFDerivAt
  let Pr : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => EuclideanSpace ℝ (Fin 2)) m).comp
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => Fin 4 → EuclideanSpace ℝ (Fin 2)) l)
  have h2 : HasFDerivAt (fun y : ℝ × (Fin k → ℝ) => jets c κ y l m)
      (Pr.comp (fderiv ℝ (jets c κ) x)) x :=
    HasFDerivAt.comp (g := Pr) x Pr.hasFDerivAt
      ((contDiff_jets hc κ).differentiable (by simp) x).hasFDerivAt
  have h3 := congrArg (fun T : ℝ × (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T h)
    (h2.unique h1)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h3
  have h4 : Pr (fderiv ℝ (jets c κ) x h) = fderiv ℝ (jets c κ) x h l m := rfl
  rw [← h4, h3]
  have hA : A h = h.1 • ((1 : ℝ), (0 : ℝ)) + h.2 l • ((0 : ℝ), (1 : ℝ)) := by
    simp [A]
  rw [hA, map_add, map_smul, map_smul]
  have d1 : HasDerivAt (fun v : ℝ => ((v, x.2 l) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 (x.2 l))
  have d2 : HasDerivAt (fun t : ℝ => ((x.1, t) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) (x.2 l) :=
    (hasDerivAt_const (x.2 l) x.1).prodMk (hasDerivAt_id (x.2 l))
  have e1 : HasDerivAt (fun v => H (v, x.2 l)) (fderiv ℝ H (x.1, x.2 l) (1, 0)) x.1 :=
    HasFDerivAt.comp_hasDerivAt (l := H) x.1 hHd d1
  have e2 : HasDerivAt (fun t => H (x.1, t)) (fderiv ℝ H (x.1, x.2 l) (0, 1)) (x.2 l) :=
    HasFDerivAt.comp_hasDerivAt (l := H) (x.2 l) hHd d2
  rw [← e1.deriv, ← e2.deriv, iteratedDeriv_succ]
  rfl

/-- The derivative of a function of the jets of a jointly smooth family with respect to the time
and the parameters, by the chain rule. -/
theorem fderiv_comp_jets_apply (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (κ : Fin k → ι) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Ψ : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) → Y}
    {Ψ' : (Fin k → Fin 4 → EuclideanSpace ℝ (Fin 2)) →L[ℝ] Y} (x h : ℝ × (Fin k → ℝ))
    (hΨ : HasFDerivAt Ψ Ψ' (jets c κ x)) :
    fderiv ℝ (fun x => Ψ (jets c κ x)) x h = Ψ' (fderiv ℝ (jets c κ) x h) := by
  have h1 : HasFDerivAt (fun x => Ψ (jets c κ x)) (Ψ'.comp (fderiv ℝ (jets c κ) x)) x :=
    hΨ.comp x ((contDiff_jets hc κ).differentiable (by simp) x).hasFDerivAt
  rw [h1.fderiv]
  rfl

end Jets


section Points

/-- The parameter points `a` and `b` of the circles `ℝ / 2πℤ`, given as pairs of an index and a
parameter, are the same point. -/
def SamePt (a b : ι × ℝ) : Prop := SameParam (2 * Real.pi) a.1 b.1 a.2 b.2

/-- Every parameter point is the same point as itself. -/
theorem SamePt.refl (a : ι × ℝ) : SamePt a a := ⟨rfl, 0, by simp⟩

/-- Being the same point of the circles is symmetric. -/
theorem SamePt.symm {a b : ι × ℝ} (h : SamePt a b) : SamePt b a := SameParam.symm h

/-- Being the same point of the circles is transitive. -/
theorem SamePt.trans {a b d : ι × ℝ} (h : SamePt a b) (h' : SamePt b d) : SamePt a d := by
  obtain ⟨h1, k, hk⟩ := h
  obtain ⟨h2, k', hk'⟩ := h'
  exact ⟨h1.trans h2, k + k', by push_cast; linarith⟩

/-- Periodic curves take the same value at parameter points that are the same point of the
circles. -/
theorem SamePt.eq_of_periodic {E : Type*} {γ : ι → ℝ → E}
    (hγ : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) {a b : ι × ℝ} (h : SamePt a b) :
    γ a.1 a.2 = γ b.1 b.2 := by
  obtain ⟨h1, k, hk⟩ := h
  have h2 : a.2 = b.2 + k * (2 * Real.pi) := by linarith
  rw [h1, h2]
  exact ((hγ b.1).int_mul k) b.2

/-- The points of the tuple `P` are pairwise different points of the circles. -/
def DistinctPts {k : ℕ} (P : Fin k → ι × ℝ) : Prop :=
  ∀ l l', l < l' → ¬ SamePt (P l) (P l')

/-- The indices and the parameters of a tuple of pairwise different points are pairwise
distinct. -/
theorem DistinctPts.ptsDistinct {k : ℕ} {P : Fin k → ι × ℝ} (h : DistinctPts P) :
    PtsDistinct (fun l => (P l).1) (fun l => (P l).2) := by
  intro l l' hne hsame
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h l l' hlt hsame
  · exact h l' l hlt (SameParam.symm hsame)

/-- A tuple with a new first point consists of pairwise different points exactly if the new point
differs from all the others, which are pairwise different. -/
theorem distinctPts_cons {k : ℕ} (a : ι × ℝ) (P : Fin k → ι × ℝ) :
    DistinctPts (Matrix.vecCons a P) ↔ (∀ l, ¬ SamePt a (P l)) ∧ DistinctPts P := by
  constructor
  · intro h
    refine ⟨fun l => ?_, fun l l' hlt => ?_⟩
    · have := h 0 l.succ (Fin.succ_pos l)
      simpa using this
    · have := h l.succ l'.succ (Fin.succ_lt_succ_iff.2 hlt)
      simpa using this
  · rintro ⟨h1, h2⟩ l l' hlt
    induction l using Fin.cases with
    | zero =>
      induction l' using Fin.cases with
      | zero => exact absurd hlt (lt_irrefl _)
      | succ l' => simpa using h1 l'
    | succ l =>
      induction l' using Fin.cases with
      | zero => exact absurd hlt (Fin.not_lt_zero _)
      | succ l' => simpa using h2 l l' (Fin.succ_lt_succ_iff.1 hlt)

/-- The empty tuple consists of pairwise different points. -/
theorem distinctPts_empty (P : Fin 0 → ι × ℝ) : DistinctPts P := fun l => l.elim0

/-- Among three pairwise different points of the circles, one is different from two given
points. -/
theorem exists_not_samePt_of_three {a b x y z : ι × ℝ} (hxy : ¬ SamePt x y) (hxz : ¬ SamePt x z)
    (hyz : ¬ SamePt y z) :
    ∃ w, (w = x ∨ w = y ∨ w = z) ∧ ¬ SamePt w a ∧ ¬ SamePt w b := by
  by_cases hxa : SamePt x a
  · by_cases hyb : SamePt y b
    · exact ⟨z, Or.inr (Or.inr rfl), fun h => hxz (hxa.trans h.symm),
        fun h => hyz (hyb.trans h.symm)⟩
    · by_cases hya : SamePt y a
      · exact absurd (hxa.trans hya.symm) hxy
      · exact ⟨y, Or.inr (Or.inl rfl), hya, hyb⟩
  · by_cases hxb : SamePt x b
    · by_cases hya : SamePt y a
      · exact ⟨z, Or.inr (Or.inr rfl), fun h => hyz (hya.trans h.symm),
          fun h => hxz (hxb.trans h.symm)⟩
      · by_cases hyb : SamePt y b
        · exact absurd (hxb.trans hyb.symm) hxy
        · exact ⟨y, Or.inr (Or.inl rfl), hya, hyb⟩
    · exact ⟨x, Or.inl rfl, hxa, hxb⟩

end Points

section Algebra

/-- Two vectors of the plane with vanishing determinant are linearly dependent. -/
theorem exists_smul_add_smul_eq_zero {a b : EuclideanSpace ℝ (Fin 2)} (h : planeDet a b = 0) :
    ∃ υ θ : ℝ, (υ ≠ 0 ∨ θ ≠ 0) ∧ υ • a + θ • b = 0 := by
  by_cases ha : a = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha]⟩
  · have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply ha
      ext j
      fin_cases j
      · exact hcon.1
      · exact hcon.2
    rcases hne with h0 | h1
    · refine ⟨b 0, -a 0, Or.inr (neg_ne_zero.2 h0), ?_⟩
      ext j
      fin_cases j
      · simp; ring
      · simp [planeDet] at h ⊢; linarith
    · refine ⟨b 1, -a 1, Or.inr (neg_ne_zero.2 h1), ?_⟩
      ext j
      fin_cases j
      · simp [planeDet] at h ⊢; linarith
      · simp; ring

/-- Injectivity of the derivative is not affected by composing with injective continuous linear
maps on both sides. -/
theorem injective_fderiv_of_forall_eq {X X' Y Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {g : X → Y} {g' : X' → Y'}
    (T : Y →L[ℝ] Y') (L : X' →L[ℝ] X) (hT : Function.Injective T) (hL : Function.Injective L)
    (x' : X') (hg : DifferentiableAt ℝ g (L x')) (hgg : ∀ z, g' z = T (g (L z)))
    (h : Function.Injective (fderiv ℝ g (L x'))) : Function.Injective (fderiv ℝ g' x') := by
  have h1 : HasFDerivAt g' (T.comp ((fderiv ℝ g (L x')).comp L)) x' := by
    have e : g' = fun z => T (g (L z)) := funext hgg
    rw [e]
    exact T.hasFDerivAt.comp x' (hg.hasFDerivAt.comp x' L.hasFDerivAt)
  rw [h1.fderiv]
  exact hT.comp (h.comp hL)

/-- The linear map `(u, a, b) ↦ (u, ![a, b])` from a time and two parameters to a time and a
pair of parameters. -/
noncomputable def timeParamsTwo : ℝ × ℝ × ℝ →L[ℝ] ℝ × (Fin 2 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (ContinuousLinearMap.pi ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))])

/-- The value of `timeParamsTwo`. -/
theorem timeParamsTwo_apply (z : ℝ × ℝ × ℝ) : timeParamsTwo z = (z.1, ![z.2.1, z.2.2]) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> rfl

/-- The map `timeParamsTwo` is injective. -/
theorem injective_timeParamsTwo : Function.Injective timeParamsTwo := by
  intro z z' h
  rw [timeParamsTwo_apply, timeParamsTwo_apply] at h
  have h1 : z.1 = z'.1 := (Prod.mk.inj h).1
  have h2 : ![z.2.1, z.2.2] = ![z'.2.1, z'.2.2] := (Prod.mk.inj h).2
  have h3 : z.2.1 = z'.2.1 := congrFun h2 0
  have h4 : z.2.2 = z'.2.2 := congrFun h2 1
  exact Prod.ext h1 (Prod.ext h3 h4)

/-- The linear map `(u, a, b, d) ↦ (u, ![a, b, d])` from a time and three parameters to a time
and a triple of parameters. -/
noncomputable def timeParamsThree : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × (Fin 3 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod
    (ContinuousLinearMap.pi ![(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))])

/-- The value of `timeParamsThree`. -/
theorem timeParamsThree_apply (z : ℝ × ℝ × ℝ × ℝ) :
    timeParamsThree z = (z.1, ![z.2.1, z.2.2.1, z.2.2.2]) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> rfl

/-- The map `timeParamsThree` is injective. -/
theorem injective_timeParamsThree : Function.Injective timeParamsThree := by
  intro z z' h
  rw [timeParamsThree_apply, timeParamsThree_apply] at h
  have h1 : z.1 = z'.1 := (Prod.mk.inj h).1
  have h2 : ![z.2.1, z.2.2.1, z.2.2.2] = ![z'.2.1, z'.2.2.1, z'.2.2.2] := (Prod.mk.inj h).2
  have h3 : z.2.1 = z'.2.1 := congrFun h2 0
  have h4 : z.2.2.1 = z'.2.2.1 := congrFun h2 1
  have h5 : z.2.2.2 = z'.2.2.2 := congrFun h2 2
  exact Prod.ext h1 (Prod.ext h3 (Prod.ext h4 h5))

end Algebra


section Fields

variable {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ} {u : ℝ}

/-- Two different parameter points, given by their indices and parameters, form a pair of
distinct points. -/
theorem ptsDistinct_two {i j : ι} {s t : ℝ} (h : ¬ SameParam (2 * Real.pi) i j s t) :
    PtsDistinct ![i, j] ![s, t] := by
  have hd : DistinctPts ![(i, s), (j, t)] := by
    simpa [distinctPts_cons, distinctPts_empty, SamePt] using h
  have e1 : (fun l => (![(i, s), (j, t)] l).1) = ![i, j] := by
    funext l
    fin_cases l <;> rfl
  have e2 : (fun l => (![(i, s), (j, t)] l).2) = ![s, t] := by
    funext l
    fin_cases l <;> rfl
  have h3 := hd.ptsDistinct
  rwa [e1, e2] at h3

/-- Three pairwise different parameter points, given by their indices and parameters, form a
triple of distinct points. -/
theorem ptsDistinct_three {i j k : ι} {s t r : ℝ} (h₁₂ : ¬ SameParam (2 * Real.pi) i j s t)
    (h₁₃ : ¬ SameParam (2 * Real.pi) i k s r) (h₂₃ : ¬ SameParam (2 * Real.pi) j k t r) :
    PtsDistinct ![i, j, k] ![s, t, r] := by
  have hd : DistinctPts ![(i, s), (j, t), (k, r)] := by
    simp only [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, SamePt]
    simp [h₁₂, h₁₃, h₂₃]
  have e1 : (fun l => (![(i, s), (j, t), (k, r)] l).1) = ![i, j, k] := by
    funext l
    fin_cases l <;> rfl
  have e2 : (fun l => (![(i, s), (j, t), (k, r)] l).2) = ![s, t, r] := by
    funext l
    fin_cases l <;> rfl
  have h3 := hd.ptsDistinct
  rwa [e1, e2] at h3

/-- **Cusps are nondegenerate in time.**  In a generic family, where the velocity of a curve
vanishes, its derivative in the time and the acceleration are linearly independent. -/
theorem GenericJets.planeDet_time_ne_zero (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hu : u ∈ U) {i : ι} {t : ℝ}
    (h0 : deriv (c u i) t = 0) :
    planeDet (deriv (fun v => deriv (c v i) t) u) (iteratedDeriv 2 (c u i) t) ≠ 0 := by
  intro hdet
  obtain ⟨υ, θ, hne, hlin⟩ := exists_smul_add_smul_eq_zero hdet
  have hinj := h.cusp (fun _ => i) (u, fun _ => t) hu
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0)
  have h0' : fderiv ℝ (fun x : ℝ × (Fin 1 → ℝ) => cuspSys (jets c (fun _ => i) x))
      (u, fun _ => t) (υ, fun _ => θ) = 0 := by
    rw [fderiv_comp_jets_apply hc _ _ _ cuspSys.hasFDerivAt, cuspSys, jetCoord_apply,
      fderiv_jets_apply hc]
    simp only [Fin.val_one, iteratedDeriv_one]
    exact hlin
  have h1 := hinj (h0'.trans (map_zero _).symm)
  have h2 : υ = 0 := (Prod.mk.inj h1).1
  have h3 : θ = 0 := congrFun (Prod.mk.inj h1).2 0
  rcases hne with h | h
  · exact h h2
  · exact h h3

/-- **Cusps are ordinary.**  In a generic family, where the velocity of a curve vanishes, the
acceleration and the third derivative are linearly independent. -/
theorem GenericJets.planeDet_cusp_ne_zero (h : GenericJets c U) (hu : u ∈ U) {i : ι} {t : ℝ}
    (h0 : deriv (c u i) t = 0) :
    planeDet (iteratedDeriv 2 (c u i) t) (iteratedDeriv 3 (c u i) t) ≠ 0 := by
  have hflat := h.flat (fun _ => i) (u, fun _ => t) hu
  have h1 : jets c (fun _ : Fin 1 => i) (u, fun _ => t) 0 1 = 0 := by
    rw [jets_apply_one]
    exact h0
  have hacc : iteratedDeriv 2 (c u i) t ≠ 0 := by
    intro h2
    apply hflat
    rw [flatSys, ContinuousLinearMap.prod_apply, jetCoord_apply, jetCoord_apply, h1]
    exact Prod.ext rfl h2
  intro hdet
  refine h.cuspDet (fun _ => i) (u, fun _ => t) hu (fun r => Or.inl hacc) ?_
  rw [detSystem_eq_zero_iff]
  exact ⟨by rw [cuspSys, jetCoord_apply, h1], fun r => hdet⟩

/-- **No branch through a cusp.**  In a generic family, a parameter point where the velocity
vanishes has an image different from that of every other parameter point. -/
theorem GenericJets.ne_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U) {a b : ι × ℝ}
    (hab : ¬ SamePt a b) (h0 : deriv (c u a.1) a.2 = 0) : c u a.1 a.2 ≠ c u b.1 b.2 := by
  intro h1
  have hd : DistinctPts ![a, b] := by simpa [distinctPts_cons, distinctPts_empty] using hab
  refine h.cuspBranch (fun l => (![a, b] l).1) (u, fun l => (![a, b] l).2) hu hd.ptsDistinct ?_
  simp only [cuspBranchSys, ContinuousLinearMap.prod_apply, sub_apply, jetCoord_apply,
    jets_apply_zero, jets_apply_one]
  simp [h0, h1]

/-- **Tangencies are nondegenerate.**  In a generic family, at two different parameter points
with the same image and linearly dependent velocities, not both zero, the system "same image and
dependent velocities" in the time and the two parameters has injective derivative. -/
theorem GenericJets.injective_fderiv_tangency (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hu : u ∈ U) {i j : ι} {s t : ℝ}
    (hne : ¬ SameParam (2 * Real.pi) i j s t) (heq : c u i s = c u j t)
    (hv : deriv (c u i) s ≠ 0 ∨ deriv (c u j) t ≠ 0)
    (hdet : planeDet (deriv (c u i) s) (deriv (c u j) t) = 0) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (c x.1 i x.2.1 - c x.1 j x.2.2, planeDet (deriv (c x.1 i) x.2.1) (deriv (c x.1 j) x.2.2)))
      (u, s, t)) := by
  have hinj := h.tangency ![i, j] (u, ![s, t]) hu (ptsDistinct_two hne)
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
    (g := fun x => detSystem doubleSys tanA tanB (jets c ![i, j] x)) T timeParamsTwo hT
    injective_timeParamsTwo (u, s, t) ?_ ?_ ?_
  · exact ((contDiff_detSystem doubleSys tanA tanB).comp
      (contDiff_jets hc ![i, j])).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply]
    simp [T, detSystem, doubleSys, tanA, tanB, jetCoord_apply, jets_apply_zero, jets_apply_one]
  · rw [timeParamsTwo_apply]
    exact hinj

/-- **Triple points are nondegenerate.**  In a generic family, at three pairwise different
parameter points with the same image, the system "the three images coincide" in the time and the
three parameters has injective derivative. -/
theorem GenericJets.injective_fderiv_triple (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2) (hu : u ∈ U) {i j k : ι} {s t r : ℝ}
    (h₁₂ : ¬ SameParam (2 * Real.pi) i j s t) (h₁₃ : ¬ SameParam (2 * Real.pi) i k s r)
    (h₂₃ : ¬ SameParam (2 * Real.pi) j k t r) (heq₁₂ : c u i s = c u j t)
    (heq₂₃ : c u j t = c u k r) :
    Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
      (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2)) (u, s, t, r)) := by
  have hinj := h.triple ![i, j, k] (u, ![s, t, r]) hu (ptsDistinct_three h₁₂ h₁₃ h₂₃)
    (by simp [tripleSys, jetCoord_apply, jets_apply_zero, heq₁₂, heq₂₃])
  refine injective_fderiv_of_forall_eq (g := fun x => tripleSys (jets c ![i, j, k] x))
    (ContinuousLinearMap.id ℝ _) timeParamsThree Function.injective_id
    injective_timeParamsThree (u, s, t, r) ?_ ?_ ?_
  · exact (tripleSys.contDiff.comp (contDiff_jets hc ![i, j, k])).differentiable (by simp) _
  · intro z
    rw [timeParamsThree_apply]
    simp [tripleSys, jetCoord_apply, jets_apply_zero]
  · rw [timeParamsThree_apply]
    exact hinj

/-- **Triple points are transversal.**  In a generic family, at three pairwise different
parameter points with the same image, the velocities at the first two points, not both zero,
are linearly independent. -/
theorem GenericJets.planeDet_ne_zero_of_triple (h : GenericJets c U) (hu : u ∈ U)
    {a b d : ι × ℝ} (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hbd : ¬ SamePt b d)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  intro hdet
  have hd : DistinctPts ![a, b, d] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hab, had, hbd]
  refine h.tripleTangency (fun l => (![a, b, d] l).1) (u, fun l => (![a, b, d] l).2) hu
    hd.ptsDistinct (fun r => ?_) ?_
  · simpa [triA, triB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]
    · simpa [triA, triB, jetCoord_apply, jets_apply_one] using hdet

/-- **No quadruple points.**  In a generic family, four pairwise different parameter points do
not have the same image. -/
theorem GenericJets.ne_of_triple (h : GenericJets c U) (hu : u ∈ U) {a b d e : ι × ℝ}
    (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hae : ¬ SamePt a e) (hbd : ¬ SamePt b d)
    (hbe : ¬ SamePt b e) (hde : ¬ SamePt d e) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : c u b.1 b.2 = c u d.1 d.2) : c u d.1 d.2 ≠ c u e.1 e.2 := by
  intro h3
  have hd : DistinctPts ![a, b, d, e] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hab, had, hae, hbd, hbe, hde]
  refine h.quad (fun l => (![a, b, d, e] l).1) (u, fun l => (![a, b, d, e] l).2) hu
    hd.ptsDistinct ?_
  simp [quadSys, jetCoord_apply, jets_apply_zero, h1, h2, h3]

/-- **At most one cusp at a time.**  In a generic family, the velocity does not vanish at two
different parameter points at the same time. -/
theorem GenericJets.deriv_ne_zero_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    {a b : ι × ℝ} (hab : ¬ SamePt a b) (h0 : deriv (c u a.1) a.2 = 0) :
    deriv (c u b.1) b.2 ≠ 0 := by
  have h1 := h.cusp_cusp (fun _ => a.1) (fun _ => b.1) u (fun _ => a.2) (fun _ => b.2) hu
    (fun _ _ => hab) (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0)
  rw [cuspSys, jetCoord_apply, jets_apply_one] at h1
  exact h1

/-- **No tangency at the time of a cusp, on disjoint points.**  In a generic family, if the
velocity vanishes at a parameter point, then at two further parameter points with the same image,
all three being pairwise different, the velocities, not both zero, are linearly independent. -/
theorem GenericJets.planeDet_ne_zero_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    {q a b : ι × ℝ} (hqa : ¬ SamePt q a) (hqb : ¬ SamePt q b) (hab : ¬ SamePt a b)
    (h0 : deriv (c u q.1) q.2 = 0) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  intro hdet
  have hd : DistinctPts ![a, b] := by simpa [distinctPts_cons, distinctPts_empty] using hab
  refine h.cusp_tangency (fun _ => q.1) (fun l => (![a, b] l).1) u (fun _ => q.2)
    (fun l => (![a, b] l).2) hu hd.ptsDistinct (fun _ l' => ?_) (fun r => ?_)
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0) ?_
  · fin_cases l'
    · exact hqa
    · exact hqb
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1]
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet

/-- **No triple point at the time of a cusp, on disjoint points.**  In a generic family, if the
velocity vanishes at a parameter point, then three further parameter points, all four being
pairwise different, do not have the same image. -/
theorem GenericJets.ne_of_deriv_eq_zero_of_eq (h : GenericJets c U) (hu : u ∈ U)
    {q a b d : ι × ℝ} (hqa : ¬ SamePt q a) (hqb : ¬ SamePt q b) (hqd : ¬ SamePt q d)
    (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hbd : ¬ SamePt b d)
    (h0 : deriv (c u q.1) q.2 = 0) (h1 : c u a.1 a.2 = c u b.1 b.2) :
    c u b.1 b.2 ≠ c u d.1 d.2 := by
  intro h2
  have hd : DistinctPts ![a, b, d] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hab, had, hbd]
  refine h.cusp_triple (fun _ => q.1) (fun l => (![a, b, d] l).1) u (fun _ => q.2)
    (fun l => (![a, b, d] l).2) hu hd.ptsDistinct (fun _ l' => ?_)
    (by rw [cuspSys, jetCoord_apply, jets_apply_one]; exact h0) ?_
  · fin_cases l'
    · exact hqa
    · exact hqb
    · exact hqd
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]

/-- **At most one tangency at a time, on disjoint points.**  In a generic family, among four
pairwise different parameter points, if the first two have the same image and linearly dependent
velocities, not both zero, and the last two have the same image, with velocities not both zero,
then the velocities at the last two points are linearly independent. -/
theorem GenericJets.planeDet_ne_zero_of_planeDet_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    {a b a' b' : ι × ℝ} (hab : ¬ SamePt a b) (hab' : ¬ SamePt a' b') (haa : ¬ SamePt a a')
    (hab₂ : ¬ SamePt a b') (hba : ¬ SamePt b a') (hbb : ¬ SamePt b b')
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0)
    (hdet : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0)
    (h1' : c u a'.1 a'.2 = c u b'.1 b'.2)
    (hv' : deriv (c u a'.1) a'.2 ≠ 0 ∨ deriv (c u b'.1) b'.2 ≠ 0) :
    planeDet (deriv (c u a'.1) a'.2) (deriv (c u b'.1) b'.2) ≠ 0 := by
  intro hdet'
  have hd : DistinctPts ![a, b] := by simpa [distinctPts_cons, distinctPts_empty] using hab
  have hd' : DistinctPts ![a', b'] := by simpa [distinctPts_cons, distinctPts_empty] using hab'
  refine h.tangency_tangency (fun l => (![a, b] l).1) (fun l => (![a', b'] l).1) u
    (fun l => (![a, b] l).2) (fun l => (![a', b'] l).2) hu hd.ptsDistinct hd'.ptsDistinct
    (fun l l' => ?_) (fun r => ?_) (fun r => ?_) ?_ ?_
  · fin_cases l <;> fin_cases l'
    · exact haa
    · exact hab₂
    · exact hba
    · exact hbb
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

/-- **No triple point at the time of a tangency, on disjoint points.**  In a generic family, if
two parameter points have the same image and linearly dependent velocities, not both zero, then
three further parameter points, all five being pairwise different, do not have the same image. -/
theorem GenericJets.ne_of_planeDet_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    {a b x y z : ι × ℝ} (hab : ¬ SamePt a b) (hxy : ¬ SamePt x y) (hxz : ¬ SamePt x z)
    (hyz : ¬ SamePt y z) (hax : ¬ SamePt a x) (hay : ¬ SamePt a y) (haz : ¬ SamePt a z)
    (hbx : ¬ SamePt b x) (hby : ¬ SamePt b y) (hbz : ¬ SamePt b z)
    (h1 : c u a.1 a.2 = c u b.1 b.2)
    (hv : deriv (c u a.1) a.2 ≠ 0 ∨ deriv (c u b.1) b.2 ≠ 0)
    (hdet : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0)
    (h3 : c u x.1 x.2 = c u y.1 y.2) : c u y.1 y.2 ≠ c u z.1 z.2 := by
  intro h4
  have hd : DistinctPts ![a, b] := by simpa [distinctPts_cons, distinctPts_empty] using hab
  have hd' : DistinctPts ![x, y, z] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hxy, hxz, hyz]
  refine h.tangency_triple (fun l => (![a, b] l).1) (fun l => (![x, y, z] l).1) u
    (fun l => (![a, b] l).2) (fun l => (![x, y, z] l).2) hu hd.ptsDistinct hd'.ptsDistinct
    (fun l l' => ?_) (fun r => ?_) ?_ ?_
  · fin_cases l <;> fin_cases l'
    · exact hax
    · exact hay
    · exact haz
    · exact hbx
    · exact hby
    · exact hbz
  · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hv
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun r => ?_⟩
    · simp [doubleSys, jetCoord_apply, jets_apply_zero, h1]
    · simpa [tanA, tanB, jetCoord_apply, jets_apply_one] using hdet
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h3, h4]

/-- **At most one triple point at a time, on disjoint points.**  In a generic family, six
pairwise different parameter points do not form two triple points at the same time. -/
theorem GenericJets.ne_of_two_triples (h : GenericJets c U) (hu : u ∈ U)
    {a b d x y z : ι × ℝ} (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hbd : ¬ SamePt b d)
    (hxy : ¬ SamePt x y) (hxz : ¬ SamePt x z) (hyz : ¬ SamePt y z)
    (hax : ¬ SamePt a x) (hay : ¬ SamePt a y) (haz : ¬ SamePt a z)
    (hbx : ¬ SamePt b x) (hby : ¬ SamePt b y) (hbz : ¬ SamePt b z)
    (hdx : ¬ SamePt d x) (hdy : ¬ SamePt d y) (hdz : ¬ SamePt d z)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2)
    (h3 : c u x.1 x.2 = c u y.1 y.2) : c u y.1 y.2 ≠ c u z.1 z.2 := by
  intro h4
  have hd : DistinctPts ![a, b, d] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hab, had, hbd]
  have hd' : DistinctPts ![x, y, z] := by
    simp [distinctPts_cons, distinctPts_empty, Fin.forall_fin_succ, hxy, hxz, hyz]
  refine h.triple_triple (fun l => (![a, b, d] l).1) (fun l => (![x, y, z] l).1) u
    (fun l => (![a, b, d] l).2) (fun l => (![x, y, z] l).2) hu hd.ptsDistinct hd'.ptsDistinct
    (fun l l' => ?_) ?_ ?_
  · fin_cases l <;> fin_cases l'
    · exact hax
    · exact hay
    · exact haz
    · exact hbx
    · exact hby
    · exact hbz
    · exact hdx
    · exact hdy
    · exact hdz
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h1, h2]
  · simp [tripleSys, jetCoord_apply, jets_apply_zero, h3, h4]

end Fields


section OneEvent

variable {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ} {u : ℝ}

/-- In a generic family, a parameter point where the velocity vanishes is the only parameter
point with its image. -/
theorem GenericJets.samePt_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U) {a b : ι × ℝ}
    (h0 : deriv (c u a.1) a.2 = 0) (h1 : c u a.1 a.2 = c u b.1 b.2) : SamePt a b := by
  by_contra hab
  exact h.ne_of_deriv_eq_zero hu hab h0 h1

/-- In a generic family, the velocity does not vanish at a double point. -/
theorem GenericJets.deriv_ne_zero_of_eq (h : GenericJets c U) (hu : u ∈ U) {a b : ι × ℝ}
    (hab : ¬ SamePt a b) (h1 : c u a.1 a.2 = c u b.1 b.2) : deriv (c u a.1) a.2 ≠ 0 :=
  fun h0 => hab (h.samePt_of_deriv_eq_zero hu h0 h1)

/-- In a generic family, the velocities at two of the three parameter points of a triple point
are linearly independent. -/
theorem GenericJets.transversal_of_triple (h : GenericJets c U) (hu : u ∈ U) {a b d : ι × ℝ}
    (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hbd : ¬ SamePt b d)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 :=
  h.planeDet_ne_zero_of_triple hu hab had hbd h1 h2 (Or.inl (h.deriv_ne_zero_of_eq hu hab h1))

/-- **At the time of a cusp all double points are transversal.**  In a generic family of closed
curves, if the velocity vanishes at some parameter point, then the velocities at every double
point are linearly independent. -/
theorem GenericJets.transversal_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    (hper : ∀ i, Function.Periodic (c u i) (2 * Real.pi)) {q a b : ι × ℝ}
    (h0 : deriv (c u q.1) q.2 = 0) (hab : ¬ SamePt a b) (h1 : c u a.1 a.2 = c u b.1 b.2) :
    planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) ≠ 0 := by
  by_cases hqa : SamePt q a
  · exact absurd (hqa.symm.trans (h.samePt_of_deriv_eq_zero hu h0
      ((SamePt.eq_of_periodic (γ := c u) hper hqa).trans h1))) hab
  by_cases hqb : SamePt q b
  · exact absurd ((h.samePt_of_deriv_eq_zero hu h0
      ((SamePt.eq_of_periodic (γ := c u) hper hqb).trans h1.symm)).symm.trans hqb) hab
  exact h.planeDet_ne_zero_of_deriv_eq_zero hu hqa hqb hab h0 h1
    (Or.inl (h.deriv_ne_zero_of_eq hu hab h1))

/-- **At the time of a cusp there is no triple point.**  In a generic family of closed curves,
if the velocity vanishes at some parameter point, then no three pairwise different parameter
points have the same image. -/
theorem GenericJets.no_triple_of_deriv_eq_zero (h : GenericJets c U) (hu : u ∈ U)
    (hper : ∀ i, Function.Periodic (c u i) (2 * Real.pi)) {q a b d : ι × ℝ}
    (h0 : deriv (c u q.1) q.2 = 0) (hab : ¬ SamePt a b) (had : ¬ SamePt a d)
    (hbd : ¬ SamePt b d) (h1 : c u a.1 a.2 = c u b.1 b.2) : c u b.1 b.2 ≠ c u d.1 d.2 := by
  intro h2
  by_cases hqa : SamePt q a
  · exact hab (hqa.symm.trans (h.samePt_of_deriv_eq_zero hu h0
      ((SamePt.eq_of_periodic (γ := c u) hper hqa).trans h1)))
  by_cases hqb : SamePt q b
  · exact hab ((h.samePt_of_deriv_eq_zero hu h0
      ((SamePt.eq_of_periodic (γ := c u) hper hqb).trans h1.symm)).symm.trans hqb)
  by_cases hqd : SamePt q d
  · exact had ((h.samePt_of_deriv_eq_zero hu h0
      ((SamePt.eq_of_periodic (γ := c u) hper hqd).trans (h1.trans h2).symm)).symm.trans hqd)
  exact h.ne_of_deriv_eq_zero_of_eq hu hqa hqb hqd hab had hbd h0 h1 h2

/-- **At most one tangency at a time.**  In a generic family of closed curves, two double points
with linearly dependent velocities at the same time are the same pair of parameter points, up
to order. -/
theorem GenericJets.samePt_of_two_tangencies (h : GenericJets c U) (hu : u ∈ U)
    (hper : ∀ i, Function.Periodic (c u i) (2 * Real.pi)) {a b a' b' : ι × ℝ}
    (hab : ¬ SamePt a b) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0) (hab' : ¬ SamePt a' b')
    (h1' : c u a'.1 a'.2 = c u b'.1 b'.2)
    (h2' : planeDet (deriv (c u a'.1) a'.2) (deriv (c u b'.1) b'.2) = 0) :
    (SamePt a' a ∧ SamePt b' b) ∨ (SamePt a' b ∧ SamePt b' a) := by
  -- a third point on the image of the first tangency contradicts transversality
  have hthird : ∀ w : ι × ℝ, ¬ SamePt w a → ¬ SamePt w b →
      c u w.1 w.2 = c u a.1 a.2 → False := by
    intro w hwa hwb hw
    exact h.transversal_of_triple hu hab (fun h => hwa h.symm) (fun h => hwb h.symm) h1
      (h1.symm.trans hw.symm) h2
  by_cases haa : SamePt a' a
  · by_cases hbb : SamePt b' b
    · exact Or.inl ⟨haa, hbb⟩
    · exfalso
      exact hthird b' (fun h => hab' (haa.trans h.symm)) hbb
        (h1'.symm.trans (SamePt.eq_of_periodic (γ := c u) hper haa))
  by_cases hab2 : SamePt a' b
  · by_cases hba : SamePt b' a
    · exact Or.inr ⟨hab2, hba⟩
    · exfalso
      exact hthird b' hba (fun h => hab' (hab2.trans h.symm))
        (h1'.symm.trans ((SamePt.eq_of_periodic (γ := c u) hper hab2).trans h1.symm))
  by_cases hba : SamePt b' a
  · exfalso
    exact hthird a' haa hab2 (h1'.trans (SamePt.eq_of_periodic (γ := c u) hper hba))
  by_cases hbb : SamePt b' b
  · exfalso
    exact hthird a' haa hab2
      (h1'.trans ((SamePt.eq_of_periodic (γ := c u) hper hbb).trans h1.symm))
  exfalso
  exact h.planeDet_ne_zero_of_planeDet_eq_zero hu hab hab' (fun h => haa h.symm)
    (fun h => hba h.symm) (fun h => hab2 h.symm) (fun h => hbb h.symm) h1
    (Or.inl (h.deriv_ne_zero_of_eq hu hab h1)) h2 h1'
    (Or.inl (h.deriv_ne_zero_of_eq hu hab' h1')) h2'

/-- **At the time of a tangency there is no triple point.**  In a generic family of closed
curves, if two different parameter points have the same image and linearly dependent velocities,
then no three pairwise different parameter points have the same image. -/
theorem GenericJets.no_triple_of_tangency (h : GenericJets c U) (hu : u ∈ U)
    (hper : ∀ i, Function.Periodic (c u i) (2 * Real.pi)) {a b x y z : ι × ℝ}
    (hab : ¬ SamePt a b) (h1 : c u a.1 a.2 = c u b.1 b.2)
    (h2 : planeDet (deriv (c u a.1) a.2) (deriv (c u b.1) b.2) = 0) (hxy : ¬ SamePt x y)
    (hxz : ¬ SamePt x z) (hyz : ¬ SamePt y z) (h3 : c u x.1 x.2 = c u y.1 y.2) :
    c u y.1 y.2 ≠ c u z.1 z.2 := by
  intro h4
  by_cases hall : ¬ SamePt x a ∧ ¬ SamePt x b ∧ ¬ SamePt y a ∧ ¬ SamePt y b ∧ ¬ SamePt z a ∧
      ¬ SamePt z b
  · obtain ⟨hxa, hxb, hya, hyb, hza, hzb⟩ := hall
    exact h.ne_of_planeDet_eq_zero hu hab hxy hxz hyz (fun h => hxa h.symm)
      (fun h => hya h.symm) (fun h => hza h.symm) (fun h => hxb h.symm) (fun h => hyb h.symm)
      (fun h => hzb h.symm) h1 (Or.inl (h.deriv_ne_zero_of_eq hu hab h1)) h2 h3 h4
  · -- the two events have the same image
    have hp : ∀ {v w : ι × ℝ}, SamePt v w → c u v.1 v.2 = c u w.1 w.2 :=
      fun hvw => SamePt.eq_of_periodic (γ := c u) hper hvw
    have himg : c u x.1 x.2 = c u a.1 a.2 := by
      by_contra hne
      apply hall
      exact ⟨fun h => hne (hp h), fun h => hne ((hp h).trans h1.symm),
        fun h => hne (h3.trans (hp h)), fun h => hne (h3.trans ((hp h).trans h1.symm)),
        fun h => hne (h3.trans (h4.trans (hp h))),
        fun h => hne (h3.trans (h4.trans ((hp h).trans h1.symm)))⟩
    obtain ⟨w, hw, hwa, hwb⟩ := exists_not_samePt_of_three (a := a) (b := b) hxy hxz hyz
    have hwimg : c u w.1 w.2 = c u a.1 a.2 := by
      rcases hw with rfl | rfl | rfl
      · exact himg
      · exact h3.symm.trans himg
      · exact h4.symm.trans (h3.symm.trans himg)
    exact h.transversal_of_triple hu hab (fun h => hwa h.symm) (fun h => hwb h.symm) h1
      (h1.symm.trans hwimg.symm) h2

/-- **At most one triple point at a time.**  In a generic family of closed curves, each
parameter point of a triple point is one of the parameter points of any other triple point at
the same time. -/
theorem GenericJets.samePt_of_two_triples (h : GenericJets c U) (hu : u ∈ U)
    (hper : ∀ i, Function.Periodic (c u i) (2 * Real.pi)) {a b d x y z : ι × ℝ}
    (hab : ¬ SamePt a b) (had : ¬ SamePt a d) (hbd : ¬ SamePt b d)
    (h1 : c u a.1 a.2 = c u b.1 b.2) (h2 : c u b.1 b.2 = c u d.1 d.2) (hxy : ¬ SamePt x y)
    (hxz : ¬ SamePt x z) (hyz : ¬ SamePt y z) (h3 : c u x.1 x.2 = c u y.1 y.2)
    (h4 : c u y.1 y.2 = c u z.1 z.2) : SamePt x a ∨ SamePt x b ∨ SamePt x d := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hxa, hxb, hxd⟩ := hcon
  by_cases hall : ¬ SamePt y a ∧ ¬ SamePt y b ∧ ¬ SamePt y d ∧ ¬ SamePt z a ∧ ¬ SamePt z b ∧
      ¬ SamePt z d
  · obtain ⟨hya, hyb, hyd, hza, hzb, hzd⟩ := hall
    exact h.ne_of_two_triples hu hab had hbd hxy hxz hyz (fun h => hxa h.symm)
      (fun h => hya h.symm) (fun h => hza h.symm) (fun h => hxb h.symm) (fun h => hyb h.symm)
      (fun h => hzb h.symm) (fun h => hxd h.symm) (fun h => hyd h.symm) (fun h => hzd h.symm)
      h1 h2 h3 h4
  · have hp : ∀ {v w : ι × ℝ}, SamePt v w → c u v.1 v.2 = c u w.1 w.2 :=
      fun hvw => SamePt.eq_of_periodic (γ := c u) hper hvw
    have himg : c u x.1 x.2 = c u a.1 a.2 := by
      by_contra hne
      apply hall
      exact ⟨fun h => hne (h3.trans (hp h)), fun h => hne (h3.trans ((hp h).trans h1.symm)),
        fun h => hne (h3.trans ((hp h).trans (h1.trans h2).symm)),
        fun h => hne (h3.trans (h4.trans (hp h))),
        fun h => hne (h3.trans (h4.trans ((hp h).trans h1.symm))),
        fun h => hne (h3.trans (h4.trans ((hp h).trans (h1.trans h2).symm)))⟩
    exact h.ne_of_triple hu hab had (fun h => hxa h.symm) hbd (fun h => hxb h.symm)
      (fun h => hxd h.symm) h1 h2 ((h1.trans h2).symm.trans himg.symm)

end OneEvent

section Events

variable {n : ℕ} {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ} {u : ℝ}

/-- **A cusp of a generic family is a cusp event.**  At a time of `U` at which the velocity of a
curve of a generic family of closed plane curves vanishes, the family has a nondegenerate cusp
and is regular otherwise. -/
theorem GenericJets.isCuspTime (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) (hu : u ∈ U) {i : Fin n} {t₀ : ℝ}
    (h0 : deriv (c u i) t₀ = 0) : Diagram.IsCuspTime c u i t₀ where
  deriv_eq_zero := h0
  planeDet_time := h.planeDet_time_ne_zero hc hu h0
  planeDet_cusp := h.planeDet_cusp_ne_zero hu h0
  sameParam_of_deriv_eq_zero := fun j t ht => by
    by_contra hne
    exact h.deriv_ne_zero_of_deriv_eq_zero hu (a := (i, t₀)) (b := (j, t)) hne h0 ht
  transversal := fun j k s t heq hne =>
    h.transversal_of_deriv_eq_zero hu (hper u) (q := (i, t₀)) (a := (j, s)) (b := (k, t)) h0
      hne heq
  no_triple := fun j k l s t r h1 h2 => by
    by_contra hcon
    push Not at hcon
    exact h.no_triple_of_deriv_eq_zero hu (hper u) (q := (i, t₀)) (a := (j, s)) (b := (k, t))
      (d := (l, r)) h0 hcon.1 hcon.2.2 hcon.2.1 h1 h2

/-- **A tangency of a generic family is a tangency event.**  At a time of `U` at which two
different parameter points of a generic family of closed plane curves have the same image and
linearly dependent velocities, the family has a nondegenerate tangency and is regular
otherwise. -/
theorem GenericJets.isTangencyTime (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) (hu : u ∈ U) {i j : Fin n}
    {s t : ℝ} (hne : ¬ Diagram.SameParam i j s t) (heq : c u i s = c u j t)
    (hdet : planeDet (deriv (c u i) s) (deriv (c u j) t) = 0) :
    Diagram.IsTangencyTime c u i j s t where
  not_sameParam := hne
  eq := heq
  planeDet_eq_zero := hdet
  injective_fderiv := h.injective_fderiv_tangency hc hu hne heq
    (Or.inl (h.deriv_ne_zero_of_eq hu (a := (i, s)) (b := (j, t)) hne heq)) hdet
  deriv_ne_zero := fun k r h0 =>
    h.transversal_of_deriv_eq_zero hu (hper u) (q := (k, r)) (a := (i, s)) (b := (j, t)) h0
      hne heq hdet
  sameParam_of_planeDet_eq_zero := fun k l r r' heq' hne' hdet' => by
    rcases h.samePt_of_two_tangencies hu (hper u) (a := (i, s)) (b := (j, t)) (a' := (k, r))
      (b' := (l, r')) hne heq hdet hne' heq' hdet' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩
  no_triple := fun k l m r r' r'' h1 h2 => by
    by_contra hcon
    push Not at hcon
    exact h.no_triple_of_tangency hu (hper u) (a := (i, s)) (b := (j, t)) (x := (k, r))
      (y := (l, r')) (z := (m, r'')) hne heq hdet hcon.1 hcon.2.2 hcon.2.1 h1 h2

/-- **A triple point of a generic family is a triple point event.**  At a time of `U` at which
three pairwise different parameter points of a generic family of closed plane curves have the
same image, the family has a nondegenerate triple point and is regular otherwise. -/
theorem GenericJets.isTripleTime (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) (hu : u ∈ U) {i j k : Fin n}
    {s t r : ℝ} (h₁₂ : ¬ Diagram.SameParam i j s t) (h₁₃ : ¬ Diagram.SameParam i k s r)
    (h₂₃ : ¬ Diagram.SameParam j k t r) (heq₁₂ : c u i s = c u j t)
    (heq₂₃ : c u j t = c u k r) : Diagram.IsTripleTime c u i j k s t r where
  not_sameParam₁₂ := h₁₂
  not_sameParam₁₃ := h₁₃
  not_sameParam₂₃ := h₂₃
  eq₁₂ := heq₁₂
  eq₂₃ := heq₂₃
  injective_fderiv := h.injective_fderiv_triple hc hu h₁₂ h₁₃ h₂₃ heq₁₂ heq₂₃
  deriv_ne_zero := fun l q h0 =>
    h.no_triple_of_deriv_eq_zero hu (hper u) (q := (l, q)) (a := (i, s)) (b := (j, t))
      (d := (k, r)) h0 h₁₂ h₁₃ h₂₃ heq₁₂ heq₂₃
  transversal := fun l m q q' heq hne hdet =>
    h.no_triple_of_tangency hu (hper u) (a := (l, q)) (b := (m, q')) (x := (i, s))
      (y := (j, t)) (z := (k, r)) hne heq hdet h₁₂ h₁₃ h₂₃ heq₁₂ heq₂₃
  sameParam_of_eq := fun l q heq => by
    by_contra hcon
    push Not at hcon
    exact h.ne_of_triple hu (a := (i, s)) (b := (j, t)) (d := (k, r)) (e := (l, q)) h₁₂ h₁₃
      hcon.1 h₂₃ hcon.2.1 hcon.2.2 heq₁₂ heq₂₃ ((heq₁₂.trans heq₂₃).symm.trans heq.symm)
  eq_of_triple := fun l m o q q' q'' h1 h2 hlm hmo hlo => by
    rcases h.samePt_of_two_triples hu (hper u) (a := (i, s)) (b := (j, t)) (d := (k, r))
      (x := (l, q)) (y := (m, q')) (z := (o, q'')) h₁₂ h₁₃ h₂₃ heq₁₂ heq₂₃ hlm hlo hmo h1 h2
      with h' | h' | h'
    · exact SamePt.eq_of_periodic (γ := c u) (hper u) h'
    · exact (SamePt.eq_of_periodic (γ := c u) (hper u) h').trans heq₁₂.symm
    · exact (SamePt.eq_of_periodic (γ := c u) (hper u) h').trans (heq₁₂.trans heq₂₃).symm

/-- **One event at a time.**  At every time of `U`, a generic family of closed plane curves is
either in general position, or has exactly one event, a nondegenerate cusp, a nondegenerate
tangency or a nondegenerate triple point, and is regular otherwise. -/
theorem GenericJets.isGeneric_or_isEventTimeAt (h : GenericJets c U)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (c u i) (2 * Real.pi)) (hu : u ∈ U) :
    Reidemeister.IsGeneric (2 * Real.pi) (c u) ∨ ∃ x, Diagram.IsEventTimeAt c u x := by
  by_cases hcusp : ∃ i t₀, deriv (c u i) t₀ = 0
  · obtain ⟨i, t₀, h0⟩ := hcusp
    exact Or.inr ⟨c u i t₀, Or.inl ⟨i, t₀, h.isCuspTime hc hper hu h0, rfl⟩⟩
  by_cases htan : ∃ i j s t, ¬ Diagram.SameParam i j s t ∧ c u i s = c u j t ∧
      planeDet (deriv (c u i) s) (deriv (c u j) t) = 0
  · obtain ⟨i, j, s, t, hne, heq, hdet⟩ := htan
    exact Or.inr ⟨c u i s, Or.inr (Or.inl ⟨i, j, s, t, h.isTangencyTime hc hper hu hne heq hdet,
      rfl⟩)⟩
  by_cases htri : ∃ i j k s t r, ¬ Diagram.SameParam i j s t ∧ ¬ Diagram.SameParam i k s r ∧
      ¬ Diagram.SameParam j k t r ∧ c u i s = c u j t ∧ c u j t = c u k r
  · obtain ⟨i, j, k, s, t, r, h₁₂, h₁₃, h₂₃, heq₁₂, heq₂₃⟩ := htri
    exact Or.inr ⟨c u i s, Or.inr (Or.inr ⟨i, j, k, s, t, r,
      h.isTripleTime hc hper hu h₁₂ h₁₃ h₂₃ heq₁₂ heq₂₃, rfl⟩)⟩
  refine Or.inl ⟨Real.two_pi_pos, fun i => ?_, hper u, fun i t h0 => hcusp ⟨i, t, h0⟩,
    fun i j s t hcr hdet => htan ⟨i, j, s, t, hcr.2, hcr.1, hdet⟩, fun i j k s t r h1 h2 => ?_⟩
  · exact (contDiff_of_contDiff_uncurry (f := fun u t => c u i t) (hc i) u).of_le (by simp)
  · by_contra hcon
    push Not at hcon
    exact htri ⟨i, j, k, s, t, r, hcon.1, hcon.2.2, hcon.2.1, h1, h2⟩

end Events

end Reidemeister.Smooth
