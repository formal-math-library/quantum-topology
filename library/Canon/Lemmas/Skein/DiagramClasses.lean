/-
Isotopy classes of positively ordered stated diagrams: invariants, and what a rule applies to.
-/
import Canon.Lemmas.Skein.DiagramPictures
import Canon.Lemmas.Skein.EmptyDiagram
import Canon.Lemmas.Skein.TangleEnds

/-!
# Isotopy classes of stated diagrams

Isotopy of positively ordered stated diagrams (`Skein.PositiveDiagram.Isotopic`) is reflexive and
symmetric.  It keeps the number of components and the states of the ends, so the class of the
empty diagram contains the empty diagram only, and the states that occur on the ends of a
diagram are read from its class.  Every rule of the rewriting relation
(`Skein.PositiveDiagram.Step`) applies to a diagram with a component, so no rule applies to
the class of the empty diagram.

## Main statements

* `Skein.PositiveDiagram.Isotopic.refl`, `Skein.PositiveDiagram.Isotopic.symm`.
* `Skein.PositiveDiagram.Class.mk_eq_mk_empty_iff`: only the empty diagram is in the class of
  the empty diagram.
* `Skein.PositiveDiagram.Class.ends_nonempty_iff_of_mk_eq`: diagrams of one class have ends
  with the same states.
* `Skein.PositiveDiagram.Step.exists_nonempty`, `Skein.PositiveDiagram.not_step_empty`: a rule
  applies to non-empty diagrams only.
* `Skein.PositiveDiagram.rewrites_single_iff`, `Skein.PositiveDiagram.not_rewrites_zero`,
  `Skein.PositiveDiagram.not_rewrites_single_empty`,
  `Skein.PositiveDiagram.descends_single_empty_iff`: the rewriting relation on multiples of
  one class, on zero and on multiples of the empty diagram.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.PositiveDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-! ### Isotopy -/

/-- Every positively ordered stated diagram is isotopic to itself. -/
theorem Isotopic.refl (D : PositiveDiagram o) : Isotopic D D := by
  obtain ⟨n, m, c, a, σ, h, e⟩ := D.2.1
  exact ⟨n, m, fun _ => c, fun _ => a, σ, fun _ => D,
    HalfPlaneBand.isSmoothBandDeformation_const (fun i => h.1.1.1.1 i) h.1.1.2.1,
    fun u _ => ⟨h, e⟩, rfl, rfl⟩

/-- Isotopy of positively ordered stated diagrams is symmetric: the deformation is run
backwards. -/
theorem Isotopic.symm {D D' : PositiveDiagram o} (h : Isotopic D D') : Isotopic D' D := by
  obtain ⟨n, m, c, a, σ, T, hsm, hT, h0, h1⟩ := h
  refine ⟨n, m, fun u => c (1 - u), fun u => a (1 - u), σ, fun u => T (1 - u),
    HalfPlaneBand.isSmoothBandDeformation_reverse hsm,
    fun u hu => hT (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_, ?_⟩
  · show T (1 - 0) = D'
    rw [sub_zero, h1]
  · show T (1 - 1) = D
    rw [sub_self, h0]

/-- A property of diagrams that isotopy keeps is a property of their classes. -/
theorem Class.iff_of_mk_eq {P : PositiveDiagram o → Prop}
    (hP : ∀ D D' : PositiveDiagram o, Isotopic D D' → (P D ↔ P D')) {D D' : PositiveDiagram o}
    (h : Class.mk D = Class.mk D') : P D ↔ P D' := by
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel D₁ D₂ hr => exact hP D₁ D₂ hr
  | refl D₁ => exact Iff.rfl
  | symm D₁ D₂ _ ih => exact ih.symm
  | trans D₁ D₂ D₃ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Isotopic diagrams are both empty or both non-empty. -/
theorem Isotopic.bands_eq_empty_iff {D D' : PositiveDiagram o} (h : Isotopic D D') :
    D.1.1.1 = ∅ ↔ D'.1.1.1 = ∅ := by
  obtain ⟨n, m, c, a, σ, T, -, hT, rfl, rfl⟩ := h
  rw [(hT 0 (left_mem_Icc.2 zero_le_one)).2, (hT 1 (right_mem_Icc.2 zero_le_one)).2]
  exact (HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).trans
    (HalfPlaneBand.bandSystemSet_eq_empty_iff _ _).symm

/-- The ends with a given state of a system of rectangles are non-empty exactly when one of the
rectangles has an end with this state. -/
theorem bandEnds_nonempty_iff {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M) (σ : Fin m → Bool → ℤˣ)
    (l : ℤˣ) : (bandEnds a σ l).Nonempty ↔ ∃ e : Fin m × Bool, σ e.1 e.2 = l := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨e, he, -⟩ := mem_bandEnds_iff.1 hp
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, mem_bandEnds_iff.2 ⟨e, he, 0, by simp, rfl⟩⟩

/-- Isotopic diagrams have ends with the same states. -/
theorem Isotopic.ends_nonempty_iff {D D' : PositiveDiagram o} (h : Isotopic D D') (l : ℤˣ) :
    (D.1.1.2 l).Nonempty ↔ (D'.1.1.2 l).Nonempty := by
  obtain ⟨n, m, c, a, σ, T, -, hT, rfl, rfl⟩ := h
  rw [(hT 0 (left_mem_Icc.2 zero_le_one)).2, (hT 1 (right_mem_Icc.2 zero_le_one)).2]
  exact (bandEnds_nonempty_iff _ _ _).trans (bandEnds_nonempty_iff _ _ _).symm

/-- **The class of the empty diagram contains the empty diagram only.** -/
theorem Class.mk_eq_mk_empty_iff {D : PositiveDiagram o} :
    Class.mk D = Class.mk (empty o) ↔ D.1.1.1 = ∅ := by
  constructor
  · intro h
    exact (Class.iff_of_mk_eq (P := fun D => D.1.1.1 = ∅)
      (fun _ _ h => h.bands_eq_empty_iff) h).2 rfl
  · intro h
    rw [eq_empty_of_bands_eq_empty h]

/-- **Diagrams of one class have ends with the same states.** -/
theorem Class.ends_nonempty_iff_of_mk_eq {D D' : PositiveDiagram o}
    (h : Class.mk D = Class.mk D') (l : ℤˣ) :
    (D.1.1.2 l).Nonempty ↔ (D'.1.1.2 l).Nonempty :=
  Class.iff_of_mk_eq (P := fun D => (D.1.1.2 l).Nonempty) (fun _ _ h => h.ends_nonempty_iff l) h

/-! ### What a rule applies to -/

variable {R : Type*} [CommRing R] {r : Rˣ}

/-- **A rule applies to a non-empty diagram.**  If `D → E`, then `D` is the class of a diagram
with a component: the crossing, the loop, the arc or the two strands of the rule. -/
theorem Step.exists_nonempty {D : Class o} {E : Class o →₀ R} (h : Step o R r D E) :
    ∃ D₀ : PositiveDiagram o, D = Class.mk D₀ ∧ D₀.1.1.1.Nonempty := by
  cases h with
  | @crossing Dp DA DB h =>
    obtain ⟨ψ, f, -, -, -, hp, -⟩ := h
    refine ⟨Dp, rfl, diagramChart ψ f !₂[2, 0, 0], ?_⟩
    have hmem : diagramChart ψ f !₂[2, 0, 0] ∈
        diagramChart ψ f '' (ribbonCrossing ∩ standardBall) := by
      refine ⟨_, ⟨Or.inl ⟨by simp, ?_⟩, fun k => ?_⟩, rfl⟩
      · have h0 : Real.smoothTransition (1 - (2 : ℝ) * 2) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by norm_num)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          h0]
        norm_num
      · fin_cases k <;> simp
        norm_num
    rw [← hp] at hmem
    exact hmem.1
  | @loop D D' h =>
    obtain ⟨ψ, f, -, -, -, hb, -⟩ := h
    refine ⟨D', rfl, diagramChart ψ f !₂[3 / 2, 0, 0], ?_⟩
    rw [hb]
    refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩
    · simp
      norm_num
    · simp
  | @arc D D' h =>
    obtain ⟨ψ, f, -, -, -, -, hb, -⟩ := h
    refine ⟨D', rfl, Prod.map ψ f (HalfPlaneBand.pt (1 / 4) 0, 1 / 2), ?_⟩
    rw [hb]
    refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
      norm_num
    · rw [HalfPlaneBand.pt_val_one]
      norm_num
  | @arcSame D D' μ h =>
    obtain ⟨ψ, f, -, -, -, -, hb, -⟩ := h
    refine ⟨D', rfl, Prod.map ψ f (HalfPlaneBand.pt (1 / 4) 0, 1 / 2), ?_⟩
    rw [hb]
    refine Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_one]
      norm_num
    · rw [HalfPlaneBand.pt_val_one]
      norm_num
  | @exchange D₁ D₂ D₃ h =>
    obtain ⟨ψ, f, -, -, h1, -⟩ := h
    refine ⟨D₁, rfl, Prod.map ψ f (HalfPlaneBand.pt 0 1, 0), ?_⟩
    have hmem : Prod.map ψ f (HalfPlaneBand.pt 0 1, 0) ∈
        Prod.map ψ f '' (endStrands ∩ standardHalfBall) := by
      refine ⟨_, ⟨Or.inr ⟨HalfPlaneBand.pt_val_one 0 1, by norm_num⟩, fun k => ?_, by norm_num⟩,
        rfl⟩
      fin_cases k
      · show |(HalfPlaneBand.pt 0 1).val 0| ≤ 3
        rw [HalfPlaneBand.pt_val_zero]
        norm_num
      · show |(HalfPlaneBand.pt 0 1).val 1| ≤ 3
        rw [HalfPlaneBand.pt_val_one]
        norm_num
    rw [← h1] at hmem
    exact hmem.1

/-- **No rule applies to the empty diagram.** -/
theorem not_step_empty (E : Class o →₀ R) : ¬ Step o R r (Class.mk (empty o)) E := by
  intro h
  obtain ⟨D₀, e, hne⟩ := h.exists_nonempty
  exact hne.ne_empty (Class.mk_eq_mk_empty_iff.1 e.symm)

/-! ### The rewriting relation on multiples of one class -/

/-- Nothing is rewritten in the zero element. -/
theorem not_rewrites_zero (y : Class o →₀ R) : ¬ Step.Rewrites o R r 0 y := by
  rintro ⟨D, E, -, hD, -⟩
  simp at hD

/-- **The rewriting relation on the multiples of one class.**  A multiple `c D` of the class of
a diagram is rewritten to `y` exactly when `c ≠ 0` and `y = c E` for some `E` with `D → E`. -/
theorem rewrites_single_iff {D : Class o} {c : R} {y : Class o →₀ R} :
    Step.Rewrites o R r (Finsupp.single D c) y ↔ c ≠ 0 ∧ ∃ E, Step o R r D E ∧ y = c • E := by
  constructor
  · rintro ⟨D', E, hstep, hD', rfl⟩
    obtain ⟨rfl, hc⟩ : D' = D ∧ c ≠ 0 := by
      rw [Finsupp.mem_support_iff] at hD'
      by_cases e : D' = D
      · subst e
        exact ⟨rfl, by simpa using hD'⟩
      · exact absurd (Finsupp.single_eq_of_ne e) hD'
    refine ⟨hc, E, hstep, ?_⟩
    rw [Finsupp.single_eq_same, sub_self, zero_add]
  · rintro ⟨hc, E, hstep, rfl⟩
    refine ⟨D, E, hstep, ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact hc
    · rw [Finsupp.single_eq_same, sub_self, zero_add]

/-- On the class of a diagram the rewriting relation is the relation `D → E`. -/
theorem Step.rewrites_single [Nontrivial R] {D : Class o} {E : Class o →₀ R} (h : Step o R r D E) :
    Step.Rewrites o R r (Finsupp.single D 1) E :=
  rewrites_single_iff.2 ⟨one_ne_zero, E, h, (one_smul R E).symm⟩

/-- A multiple of the empty diagram is not rewritten. -/
theorem not_rewrites_single_empty (c : R) (y : Class o →₀ R) :
    ¬ Step.Rewrites o R r (Finsupp.single (Class.mk (empty o)) c) y := by
  intro h
  obtain ⟨-, E, hE, -⟩ := rewrites_single_iff.1 h
  exact not_step_empty E hE

/-- **A multiple of the empty diagram has no descendant but itself.** -/
theorem descends_single_empty_iff (c : R) (y : Class o →₀ R) :
    Step.Descends o R r (Finsupp.single (Class.mk (empty o)) c) y ↔
      y = Finsupp.single (Class.mk (empty o)) c := by
  constructor
  · intro h
    rcases Relation.ReflTransGen.cases_head h with e | ⟨z, hz, -⟩
    · exact e.symm
    · exact absurd hz (not_rewrites_single_empty c z)
  · rintro rfl
    exact Relation.ReflTransGen.refl

end Skein.PositiveDiagram
