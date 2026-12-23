import Canon.Topology.Knot.ColoredJones.KauffmanBracket

noncomputable section

namespace SphereDiscSizing

open Set Topology Function unitInterval
open scoped ContDiff Manifold

section Tame

variable {Y : Type*} [TopologicalSpace Y]

/-- The half-size ball map of the cube is injective. -/
theorem halfBall_injective : Injective SkeinCube.halfBall := by
  intro p q h
  have h' : (1 / 2 : ℝ) • p.1 = (1 / 2 : ℝ) • q.1 := congrArg Subtype.val h
  exact Subtype.ext (smul_right_injective _ (by norm_num) h')

/-- A tame ball is injective. -/
theorem injective_of_isTameBall {β : C(SkeinCube, Y)} (h : IsTameBall Y β) : Injective β := by
  obtain ⟨T, hT, rfl⟩ := h
  exact hT.injective.comp halfBall_injective

/-- The reflection of the cube is an involution. -/
theorem reflect_reflect (p : SkeinCube) : SkeinCube.reflect (SkeinCube.reflect p) = p :=
  Subtype.ext (Prod.ext (neg_neg _) rfl)

/-- The reflection of the cube is an embedding. -/
theorem isEmbedding_reflect : IsEmbedding SkeinCube.reflect := by
  refine (SkeinCube.reflect.continuous.isClosedEmbedding fun p q h => ?_).isEmbedding
  have h' := congrArg SkeinCube.reflect h
  rwa [reflect_reflect, reflect_reflect] at h'

/-- Halving and reflecting the cube commute. -/
theorem halfBall_reflect (p : SkeinCube) :
    SkeinCube.halfBall (SkeinCube.reflect p) = SkeinCube.reflect (SkeinCube.halfBall p) :=
  Subtype.ext (Prod.ext (mul_neg _ _) rfl)

/-- The mirror image of a tame ball is a tame ball. -/
theorem isTameBall_comp_reflect {β : C(SkeinCube, Y)} (h : IsTameBall Y β) :
    IsTameBall Y (β.comp SkeinCube.reflect) := by
  obtain ⟨T, hT, rfl⟩ := h
  exact ⟨T.comp SkeinCube.reflect, hT.comp isEmbedding_reflect,
    ContinuousMap.ext fun p => congrArg T (halfBall_reflect p)⟩

/-- Isotopy through tame balls is symmetric (run the isotopy backwards). -/
theorem isotopicBalls_symm {β₀ β : C(SkeinCube, Y)} (h : β ∈ isotopicBalls Y β₀) :
    β₀ ∈ isotopicBalls Y β := by
  obtain ⟨H, hH, h0, h1⟩ := h
  let K : C(I × SkeinCube, Y) :=
    ⟨fun q => H (σ q.1, q.2),
      H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨K, fun t => ?_, fun x => ?_, fun x => ?_⟩
  · have e : K.curry t = H.curry (σ t) := ContinuousMap.ext fun _ => rfl
    rw [e]
    exact hH _
  · change H (σ 0, x) = β x
    rw [unitInterval.symm_zero]
    exact h1 x
  · change H (σ 1, x) = β₀ x
    rw [unitInterval.symm_one]
    exact h0 x

/-- Reflecting the cube carries an isotopy through tame balls to one between the mirror
images. -/
theorem comp_reflect_mem_isotopicBalls {β₀ β : C(SkeinCube, Y)} (h : β ∈ isotopicBalls Y β₀) :
    β.comp SkeinCube.reflect ∈ isotopicBalls Y (β₀.comp SkeinCube.reflect) := by
  obtain ⟨H, hH, h0, h1⟩ := h
  let K : C(I × SkeinCube, Y) := ⟨fun q => H (q.1, SkeinCube.reflect q.2), by fun_prop⟩
  refine ⟨K, fun t => ?_, fun x => h0 _, fun x => h1 _⟩
  have e : K.curry t = (H.curry t).comp SkeinCube.reflect := ContinuousMap.ext fun _ => rfl
  rw [e]
  exact isTameBall_comp_reflect (hH t)

end Tame

section Owed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IY : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold IY ∞ Y]
  [SecondCountableTopology Y] [Fact (Module.finrank ℝ E = 3)]

/-- The unproved statement: a ball and its mirror image are not both joined, through tame
balls, to oriented cube charts of one orientation `o`. -/
def owed_not_mem_isotopicBalls_reflect (o : ManifoldOrientation IY Y) : Prop :=
  ∀ {β β₁ β₂ : C(SkeinCube, Y)}, β₁ ∈ SkeinCube.orientedCharts o →
    β₂ ∈ SkeinCube.orientedCharts o → β ∈ isotopicBalls Y β₁ →
      β.comp SkeinCube.reflect ∉ isotopicBalls Y β₂

/-- No oriented cube chart of `o` is isotopic through tame balls to the mirror image of an
oriented cube chart of `o`: a statement about smooth ends only. -/
def owed_noMirrorJoin (o : ManifoldOrientation IY Y) : Prop :=
  ∀ β₁ ∈ SkeinCube.orientedCharts o, ∀ β₂ ∈ SkeinCube.orientedCharts o,
    β₂ ∉ isotopicBalls Y (β₁.comp SkeinCube.reflect)

/-- The unproved statement is equivalent to the statement on smooth ends. -/
theorem owed_not_mem_isotopicBalls_reflect_iff_noMirrorJoin (o : ManifoldOrientation IY Y) :
    owed_not_mem_isotopicBalls_reflect o ↔ owed_noMirrorJoin o := by
  constructor
  · intro h β₁ h₁ β₂ h₂ hj
    have e : (β₂.comp SkeinCube.reflect).comp SkeinCube.reflect = β₂ :=
      ContinuousMap.ext fun p => congrArg β₂ (reflect_reflect p)
    have e₁ : (β₁.comp SkeinCube.reflect).comp SkeinCube.reflect = β₁ :=
      ContinuousMap.ext fun p => congrArg β₁ (reflect_reflect p)
    have hβ := comp_reflect_mem_isotopicBalls hj
    rw [e₁] at hβ
    refine h h₁ h₂ hβ ?_
    rw [e]
    exact SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts o h₂)
  · intro h β β₁ β₂ h₁ h₂ hβ hr
    exact h β₁ h₁ β₂ h₂ (SkeinCube.isotopicBalls_trans (comp_reflect_mem_isotopicBalls hβ)
      (isotopicBalls_symm hr))

end Owed

end SphereDiscSizing

end
