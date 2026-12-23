/-
Translations in time of the sections on which orientations are taken, and of their borders.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules

/-!
# Translated sections

A translation in time keeps the orientation sections and the evaluations, and it carries the
operators of a path to those of the translated path.  So it carries the auxiliary borders of a
trajectory to those of the translated trajectory.

* `FarTopology.InstantonClosed.shift_mem_orientationSubmodule`.
* `FarTopology.InstantonClosed.isFraming_transport_shift`.
* `FarTopology.InstantonClosed.isAuxiliaryPair_transport_shift`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*}

/-- A translation after a translation. -/
theorem shift_shift (a b : ℝ) (u : PairPath M) : shift a (shift b u) = shift (a + b) u := by
  funext t
  simp [shift, sub_sub]

/-- The translation by zero. -/
@[simp]
theorem shift_zero (u : PairPath M) : shift 0 u = u := by
  funext t
  simp [shift]

variable (M) in
/-- A translation in time as a linear equivalence. -/
def shiftEquiv (c : ℝ) : PairPath M ≃ₗ[ℝ] PairPath M where
  toFun := shift c
  invFun := shift (-c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := by simp [shift_shift]
  right_inv u := by simp [shift_shift]

/-- The equivalence translates. -/
@[simp]
theorem shiftEquiv_apply (c : ℝ) (u : PairPath M) : shiftEquiv M c u = shift c u := rfl

/-- Its inverse translates back. -/
@[simp]
theorem shiftEquiv_symm_apply (c : ℝ) (u : PairPath M) :
    (shiftEquiv M c).symm u = shift (-c) u := rfl

/-- A border translated twice. -/
theorem transport_shift_shift (a b : ℝ) (x : Border (PairPath M) (PairPath M)) :
    (x.transport (shift b) (shift (-b))).transport (shift a) (shift (-a)) =
      x.transport (shift (a + b)) (shift (-(a + b))) := by
  obtain ⟨m, n, ψ, Q, N⟩ := x
  have h : -b + -a = -(a + b) := by ring
  simp only [SingularInstanton.Border.transport, shift_shift, h]
  rfl

/-- The time derivative commutes with translations. -/
theorem timeDeriv_shift (c : ℝ) (u : PairPath M) :
    timeDeriv (shift c u) = shift c (timeDeriv u) := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact deriv_comp_sub_const (fun s => (u s).1 x) c t
  · exact deriv_comp_sub_const (fun s => (u s).2 a x) c t

/-- The operators of a translated path. -/
theorem pathOperator_shift (L : ℝ → Pair M → Pair M) (s : ℝ → ℝ) (c : ℝ) (u : PairPath M) :
    pathOperator (fun t => L (t - c)) (fun t => s (t - c)) (shift c u) =
      shift c (pathOperator L s u) := by
  funext t
  simp only [pathOperator, timeDeriv_shift]
  rfl

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} [CompactSpace M]

/-- Translations keep the orientation sections. -/
theorem shift_mem_orientationSubmodule (c : ℝ) {u : PairPath M}
    (hu : u ∈ orientationSubmodule e) : shift c u ∈ orientationSubmodule e := by
  obtain ⟨⟨hs, hre⟩, hexp, hgrow⟩ := hu
  have hsub : ∀ {F : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → IsSmoothFamily fun t => F (t - c) :=
    fun hF => hF.comp ((contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd)
  have e0 : shift c u = fun t => u (t + -c) := funext fun t => by simp [shift, sub_eq_add_neg]
  refine ⟨⟨⟨hsub hs.1, fun a => hsub (hs.2 a)⟩, fun t x => hre _ x⟩, ?_, fun η hη j w => ?_⟩
  · rw [e0]
    refine isExpSmall_translate hs (isCompact_Icc (a := -|c|) (b := 0)) (fun t ht => ?_) hexp
    rcases le_or_gt 0 (t + -c) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by linarith [mem_Ici.1 ht, le_abs_self c], h.le⟩
  · obtain ⟨C, hC⟩ := hgrow η hη j w
    obtain ⟨D, hD⟩ := exists_bound_timeDeriv e hs j w (isCompact_Icc (a := 0) (b := |c|))
    refine ⟨|C| * Real.exp (η * |c|) + |D|, fun t ht x => ?_⟩
    rw [e0, iterate_timeDeriv_translate]
    have key : ∀ n : ℝ, (t + -c ≤ 0 → n ≤ C * Real.exp (η * |t + -c|)) →
        (t + -c ∈ Icc 0 |c| → n ≤ D) →
        n ≤ (|C| * Real.exp (η * |c|) + |D|) * Real.exp (η * |t|) := fun n hn hn' => by
      have h1 : 1 ≤ Real.exp (η * |t|) := Real.one_le_exp (by positivity)
      rw [add_mul]
      rcases le_or_gt (t + -c) 0 with h | h
      · refine le_add_of_le_of_nonneg ((hn h).trans ?_) (by positivity)
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        have := abs_add_le t (-c)
        rw [abs_neg] at this
        nlinarith
      · refine le_add_of_nonneg_of_le (by positivity) ((hn' ⟨h.le, ?_⟩).trans
          ((le_abs_self D).trans (le_mul_of_one_le_right (abs_nonneg D) h1)))
        linarith [mem_Iic.1 ht, neg_le_abs c]
    exact ⟨key _ (fun h => (hC _ h x).1) (fun h => (hD _ h x).1),
      fun a => key _ (fun h => (hC _ h x).2 a) (fun h => (hD _ h x).2 a)⟩

/-- Translations keep membership in the orientation sections. -/
theorem shift_mem_iff (c : ℝ) (u : PairPath M) :
    shift c u ∈ orientationSubmodule e ↔ u ∈ orientationSubmodule e := by
  refine ⟨fun h => ?_, shift_mem_orientationSubmodule c⟩
  simpa [shift_shift] using shift_mem_orientationSubmodule (-c) h

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace M] in
/-- Translations keep the evaluations. -/
theorem comp_shift_mem_evalForms (c : ℝ) {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    (fun u => q (shift c u)) ∈ evalForms M := by
  obtain ⟨p, w, rfl⟩ := hq
  exact ⟨(p.1 - c, p.2), w, rfl⟩

/-- **Translated borders frame the translated operators.** -/
theorem isFraming_transport_shift (c : ℝ) {D D' : PairPath M → PairPath M}
    (hD : ∀ u, D' (shift c u) = shift c (D u)) {b : Border (PairPath M) (PairPath M)}
    (hb : b.IsFraming D (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) :
    (b.transport (shift c) (shift (-c))).IsFraming D' (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) := by
  let C : BorderEquiv (orientationSubmodule e : Set (PairPath M))
      (orientationSubmodule e : Set (PairPath M)) (evalForms M) (orientationSubmodule e)
      (orientationSubmodule e) (evalForms M) :=
    { unknown := shiftEquiv M c
      rhs := shiftEquiv M c
      mem_unknown := shift_mem_iff c
      mem_rhs := shift_mem_iff c
      mem_form := fun q => ⟨fun h => by simpa [shift_shift] using comp_shift_mem_evalForms c h,
        fun h => comp_shift_mem_evalForms (-c) h⟩ }
  have h := (C.isFraming_push_iff (D := D) (D' := D') (fun u => hD u) b).2 hb
  obtain ⟨m, n, ψ, Q, N⟩ := b
  exact h

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace M] in
/-- The velocity of a translated path. -/
theorem velocity_translate (A : ℝ → Form M) (c : ℝ) :
    velocity (fun t => A (t + c)) = shift (-c) (velocity A) := by
  funext t
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  simpa [velocity, shift] using deriv_comp_add_const (fun s => A s a x) c t

variable [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}

/-- **Translations carry auxiliary pairs to auxiliary pairs.** -/
theorem isAuxiliaryPair_transport_shift {A : ℝ → Form M}
    {b c : Border (PairPath M) (PairPath M)} (h : IsAuxiliaryPair P π b c A) (τ : ℝ) :
    IsAuxiliaryPair P π (b.transport (shift (-τ)) (shift τ))
      (c.transport (shift (-τ)) (shift τ)) fun t => A (t + τ) := by
  obtain ⟨hm, hn, hb, hpos, k, l, ψ, Q, N, rfl, hQ, hc⟩ := h
  rw [← coe_orientationSubmodule] at hb hc hQ
  have h1 := isFraming_transport_shift (-τ) (D' := linearizedOperator P π fun t => A (t + τ))
    (fun u => ?_) hb
  · rw [neg_neg, coe_orientationSubmodule] at h1
    have h2 := isFraming_transport_shift (-τ)
      (D' := pathOperator (fun t => hessian P π (A (t + τ))) fun _ => 1) (fun u => ?_) hc
    · rw [neg_neg, coe_orientationSubmodule] at h2
      refine ⟨?_, ?_, h1, ?_, k, l, fun j => shift (-τ) (ψ j), fun u => Q (shift τ u), N, ?_, ?_,
        h2⟩
      · obtain ⟨m, n, φ, R, K⟩ := b; exact hm
      · obtain ⟨m, n, φ, R, K⟩ := b; exact hn
      · obtain ⟨m, n, φ, R, K⟩ := b
        intro i
        show 0 < R (shift τ (velocity fun t => A (t + τ))) i
        rw [velocity_translate, shift_shift, add_neg_cancel, shift_zero]
        exact hpos i
      · simp only [SingularInstanton.Border.ofComplex, SingularInstanton.Border.transport]
        congr 4
        funext j
        split <;> rfl
      · intro u hu i
        rw [← coe_orientationSubmodule] at hu
        exact hQ (shift τ u) (shift_mem_orientationSubmodule τ hu) i
    · rw [← pathOperator_shift]
      simp [sub_neg_eq_add]
  · funext t
    simp [linearizedOperator, timeDeriv_shift, shift, sub_neg_eq_add]

end FarTopology.InstantonClosed

end
