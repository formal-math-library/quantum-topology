import Canon.Other.Proofs.TQFT.FiniteGauge.StateSpace
import Canon.Other.Proofs.Lemmas.FiniteGauge.Bundle

/-!
# The transgression lines as a bundle on the groupoid of bundles

The maps of lines are functorial, the inner product of a line does not depend on the choice at
which it is read, and the state space is, isometrically, the space of invariant sections.
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteGauge

variable {G : Type} [Group G] {n : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I 1 Y] {o : ManifoldOrientation I Y}
  {f : CircleCochain G (n + 1)} [CompactSpace Y] [BoundarylessManifold I Y]

namespace PrincipalBundle

variable {P Q R : PrincipalBundle G Y}

omit [CompactSpace Y] [BoundarylessManifold I Y] in
@[ext]
theorem LineChoice.ext' {t t' : P.LineChoice n o} (h : t.label = t'.label)
    (h' : t.cycle = t'.cycle) : t = t' := by
  cases t
  cases t'
  cases h
  cases h'
  rfl

theorem Iso.lineMap_apply (φ : P.Iso Q) (s : (P.transgressionLine o f).1) (t : Q.LineChoice n o) :
    (φ.lineMap o f s).1 t = s.1 (t.comap φ) :=
  rfl

/-- The maps of lines respect composition. -/
theorem Iso.lineMap_of_comp (φ : P.Iso Q) (ψ : Q.Iso R) {χ : P.Iso R} (h : ∀ p, χ p = ψ (φ p)) :
    χ.lineMap o f = (ψ.lineMap o f).comp (φ.lineMap o f) := by
  refine LinearMap.ext fun s ↦ Subtype.ext (funext fun t ↦ congrArg s.1 ?_)
  exact LineChoice.ext' (funext fun p ↦ congrArg t.label (h p)) rfl

/-- The map of lines of an isomorphism is bijective. -/
theorem Iso.lineMap_bijective (φ : P.Iso Q) : Function.Bijective (φ.lineMap o f) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨φ.symm.lineMap o f, fun s ↦ ?_, fun s ↦ ?_⟩ <;>
    refine Subtype.ext (funext fun t ↦ congrArg s.1 ?_) <;>
    refine LineChoice.ext' (funext fun p ↦ congrArg t.label ?_) rfl
  · exact φ.toHomeomorph.symm_apply_apply p
  · exact φ.toHomeomorph.apply_symm_apply p

omit [CompactSpace Y] [BoundarylessManifold I Y] in
theorem choiceForm_apply (t : P.LineChoice n o) (s s' : P.LineChoice n o → ℂ) :
    P.choiceForm t s s' = starRingEnd ℂ (s t) * s' t :=
  rfl

omit [CompactSpace Y] [BoundarylessManifold I Y] in
/-- Choices with homologous cycles give one inner product, as the transition factors are unit. -/
theorem choiceForm_congr (t t' : P.LineChoice n o) {a : singularChains Y (n + 1)}
    (h : t'.cycle = t.cycle + singularBoundary Y n a) (s s' : P.lineSections o f) :
    P.choiceForm t' s.1 s'.1 = P.choiceForm t s.1 s'.1 := by
  simp only [choiceForm_apply, s.2 t t' a h, s'.2 t t' a h, transitionFactor, map_mul]
  rw [mul_mul_mul_comm, Complex.conj_mul', Circle.norm_coe]
  simp

/-- The inner product of the line is read at any choice, if all fundamental cycles are
homologous. -/
theorem transgressionLine_form_apply
    (huniq : ∀ c c' : singularChains Y n, IsFundamentalCycle o c → IsFundamentalCycle o c' →
      ∃ a, c' = c + singularBoundary Y n a)
    (t : P.LineChoice n o) (s s' : (P.transgressionLine o f).1) :
    (P.transgressionLine o f).2 s.1 s'.1 = starRingEnd ℂ (s.1 t) * s'.1 t := by
  have h : Nonempty (P.LineChoice n o) := ⟨t⟩
  obtain ⟨a, ha⟩ := huniq _ _ h.some.isFundamentalCycle t.isFundamentalCycle
  simp only [transgressionLine, dif_pos h]
  exact (P.choiceForm_congr h.some t ha s s').symm

end PrincipalBundle

omit [CompactSpace Y] [BoundarylessManifold I Y] in
theorem finsum_form_apply {ι S : Type*} [Finite ι] [AddCommMonoid S] [Module ℂ S]
    (F : ι → S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ) (s s' : S) : (∑ᶠ i, F i) s s' = ∑ᶠ i, F i s s' := by
  cases nonempty_fintype ι
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply, LinearMap.sum_apply]

theorem IsoClasses.line_form_apply (q : IsoClasses G Y)
    (u u' : ∀ P : {P : PrincipalBundle G Y // P.isoClass = q}, P.1.LineChoice n o → ℂ) :
    (q.line o f).2 u u' = ((Quot.out q : PrincipalBundle G Y).transgressionLine o f).2
      (u ⟨Quot.out q, Quot.out_eq q⟩) (u' ⟨Quot.out q, Quot.out_eq q⟩) :=
  rfl

variable [Finite G]

theorem twistedStateSpace_form_apply [Finite (IsoClasses G Y)]
    (s s' : ∀ (q : IsoClasses G Y) (P : {P : PrincipalBundle G Y // P.isoClass = q}),
      P.1.LineChoice n o → ℂ) :
    (twistedStateSpace o f).2 s s' =
      ∑ᶠ q : IsoClasses G Y, (q.mass : ℂ) * (q.line o f).2 (s q) (s' q) :=
  (finsum_form_apply _ s s').trans (finsum_congr fun _ ↦ rfl)

theorem invariantSections_form_apply [Finite (IsoClasses G Y)]
    (s s' : ∀ P : PrincipalBundle G Y, P.LineChoice n o → ℂ) :
    (invariantSections o f).2 s s' = ∑ᶠ q : IsoClasses G Y,
      (q.mass : ℂ) * ((Quot.out q : PrincipalBundle G Y).transgressionLine o f).2
        (s (Quot.out q)) (s' (Quot.out q)) :=
  (finsum_form_apply _ s s').trans (finsum_congr fun _ ↦ rfl)

omit [CompactSpace Y] [BoundarylessManifold I Y] [Finite G] in
theorem apply_isoClass (u : ∀ (q : IsoClasses G Y)
      (P : {P : PrincipalBundle G Y // P.isoClass = q}),
      P.1.LineChoice n o → ℂ) {P : PrincipalBundle G Y} {q : IsoClasses G Y}
    (hP : P.isoClass = q) : u P.isoClass ⟨P, rfl⟩ = u q ⟨P, hP⟩ := by
  subst hP
  rfl

/-- The state space as the space of invariant sections: the component at the class of `P` is read
at `P`. -/
def stateSpaceEquivInvariantSections (o : ManifoldOrientation I Y)
    (f : CircleCochain G (n + 1)) :
    (twistedStateSpace o f).1 ≃ₗ[ℂ] (invariantSections o f).1 where
  toFun s := ⟨fun P ↦ s.1 P.isoClass ⟨P, rfl⟩,
    fun P ↦ (s.2 P.isoClass trivial).1 ⟨P, rfl⟩, fun P Q φ ↦ by
      have hQ : Q.isoClass = P.isoClass := (PrincipalBundle.isoClass_eq_iff.mpr ⟨φ⟩).symm
      exact ((s.2 P.isoClass trivial).2 ⟨P, rfl⟩ ⟨Q, hQ⟩ φ).trans
        (Subtype.ext (apply_isoClass s.1 hQ).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := ⟨fun _ P ↦ s.1 P.1, fun _ _ ↦
    ⟨fun P ↦ s.2.1 P.1, fun P Q φ ↦ s.2.2 P.1 Q.1 φ⟩⟩
  left_inv s := Subtype.ext (funext fun _ ↦ funext fun P ↦ apply_isoClass s.1 P.2)
  right_inv _ := rfl

/-- The state space is the space of invariant sections as an inner product space. -/
theorem stateSpaceEquivInvariantSections_isometry [Finite (IsoClasses G Y)]
    (s s' : (twistedStateSpace o f).1) :
    (invariantSections o f).2 (stateSpaceEquivInvariantSections o f s).1
      (stateSpaceEquivInvariantSections o f s').1 = (twistedStateSpace o f).2 s.1 s'.1 := by
  rw [twistedStateSpace_form_apply, invariantSections_form_apply]
  refine finsum_congr fun q ↦ ?_
  rw [IsoClasses.line_form_apply, ← apply_isoClass s.1 (Quot.out_eq q),
    ← apply_isoClass s'.1 (Quot.out_eq q)]
  rfl

end Canon.FiniteGauge

end
