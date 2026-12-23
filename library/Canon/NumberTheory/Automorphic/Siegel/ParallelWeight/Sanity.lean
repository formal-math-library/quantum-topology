import Canon.NumberTheory.Automorphic.Siegel.ParallelWeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open scoped Manifold ContDiff Matrix
open MeasureTheory AutomorphicRepresentation Matrix LieAlgebra.Symplectic

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace ParallelWeightSanity

local notation "𝕁" => Matrix.J (Fin 2) ℝ

/-- `M₄(ℝ)` in `2 × 2` blocks. -/
abbrev M4 := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ

/-- The commutator of two elements of `𝔤𝔰𝔭₄` lies in `𝔰𝔭₄`. -/
theorem gsp_commutator {X Y : M4} {c d : ℝ} (hX : Xᵀ * 𝕁 + 𝕁 * X = c • 𝕁)
    (hY : Yᵀ * 𝕁 + 𝕁 * Y = d • 𝕁) :
    (X * Y - Y * X)ᵀ * 𝕁 + 𝕁 * (X * Y - Y * X) = (0 : ℝ) • 𝕁 := by
  have hX' : Xᵀ * 𝕁 = c • 𝕁 - 𝕁 * X := eq_sub_of_add_eq hX
  have hY' : Yᵀ * 𝕁 = d • 𝕁 - 𝕁 * Y := eq_sub_of_add_eq hY
  have e1 : Yᵀ * (Xᵀ * 𝕁) = c • (d • 𝕁 - 𝕁 * Y) - (d • 𝕁 - 𝕁 * Y) * X := by
    rw [hX', Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hY']
  have e2 : Xᵀ * (Yᵀ * 𝕁) = d • (c • 𝕁 - 𝕁 * X) - (c • 𝕁 - 𝕁 * X) * Y := by
    rw [hY', Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, hX']
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, e1, e2]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_assoc, zero_smul]
  module

/-- A family over one place, read at that place. -/
theorem single_unit_apply (M : M4) (w : Unit) : (Pi.single w M : Unit → M4) () = M := by
  cases w; exact Pi.single_eq_same _ _

/-- `𝔤𝔰𝔭₄(ℝ) = {X | XᵀJ + JX ∈ ℝJ}` as a Lie subalgebra of `M₄(ℝ)`. -/
def gspFour : LieSubalgebra ℝ M4 where
  carrier := {X | ∃ c : ℝ, Xᵀ * 𝕁 + 𝕁 * X = c • 𝕁}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_smul, ← hc, ← hd]; abel⟩
  smul_mem' := fun r _ ⟨c, hc⟩ => ⟨r * c, by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hc, smul_smul]⟩
  lie_mem' := fun ⟨_, hc⟩ ⟨_, hd⟩ => ⟨0, by rw [Ring.lie_def]; exact gsp_commutator hc hd⟩

/-- The frame `𝔤𝔰𝔭₄(ℝ) → ∏_{Unit} M₄(ℝ)`, `X ↦ X`. -/
def gspFourEmbedding : gspFour →ₗ[ℝ] Unit → M4 where
  toFun X _ := X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The identity of `M₄(ℝ) = 𝔤𝔩₄(ℝ)`, over one place. -/
def glFourEmbedding : M4 →ₗ[ℝ] Unit → M4 where
  toFun X _ := X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `λ(X) = (tr X₁₁ - tr X₂₂)/2 + (i/2) tr X₁₂ - (3i/2) tr X₂₁`: `2i tr B` on
`[[A, B], [-B, A]]`, `tr S` and `-i tr S` on `[[S, 0], [0, -S]]` and `[[0, S], [S, 0]]`, `0` on `1`. -/
def holWitness (X : M4) : ℂ :=
  ((X.toBlocks₁₁.trace : ℂ) - X.toBlocks₂₂.trace) / 2 + Complex.I / 2 * X.toBlocks₁₂.trace -
    3 * Complex.I / 2 * X.toBlocks₂₁.trace

/-- `λ₀(X) = (tr X₁₁ - tr X₂₂)/2 - (i/2)(tr X₁₂ + tr X₂₁)`: kills `𝔭⁻` and the centre, weight `0`
on `𝔨`. -/
def weightZeroWitness (X : M4) : ℂ :=
  ((X.toBlocks₁₁.trace : ℂ) - X.toBlocks₂₂.trace) / 2 -
    Complex.I / 2 * (X.toBlocks₁₂.trace + X.toBlocks₂₁.trace)

theorem holWitness_one : holWitness 1 = 0 := by
  rw [show (1 : M4) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
  simp only [holWitness, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂, trace_zero, sub_self, Complex.ofReal_zero, zero_div, mul_zero,
    add_zero]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K] [TopologicalSpace K]
  {Ad : Representation ℝ K 𝔤} {𝔨 : LieSubalgebra ℝ 𝔤} {exp : 𝔨 → K}

/-- The trivial `(𝔤, K)`-module on a finite-dimensional `V`: `𝔤` acts by `0`, `K` trivially. -/
def trivialGK (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    GKModule 𝔤 K Ad 𝔨 exp V where
  lie := 0
  map_lie _ _ := by simp
  rep := Representation.trivial ℂ K V
  continuous_apply v ℓ := continuous_const.congr fun k => by
    rw [Representation.trivial_apply]
  exists_decomposition := by
    refine ⟨fun i => if i = 0 then ⊤ else ⊥, ?_, ?_, fun i => ⟨inferInstance, fun k x hx => ?_⟩⟩
    · intro i
      rcases eq_or_ne i 0 with rfl | hi
      · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => (if_neg hj).le)
      · simp only [hi, ↓reduceIte, ne_eq, disjoint_bot_left]
    · exact eq_top_iff.mpr (le_iSup_of_le 0 (by simp only [↓reduceIte, le_refl]))
    · simpa only [Submodule.mem_comap, Representation.trivial_apply] using hx
  hasDerivAt X v ℓ := by
    simpa only [Representation.trivial_apply, LinearMap.zero_apply, map_zero] using
      hasDerivAt_const (0 : ℝ) (ℓ v)
  conj_eq _ _ := by simp

/-- `𝔤𝔰𝔭₄(ℝ)`, included into `M₄(ℝ)` at one place, is a `𝔤𝔰𝔭₄`-frame. -/
theorem isGSpFourFrame_gspFour : IsGSpFourFrame gspFourEmbedding where
  map_lie _ _ _ := rfl
  injective _ _ h := Subtype.ext (congrFun h ())
  mem_range_iff Y := ⟨by rintro ⟨X, rfl⟩ _; exact X.2,
    fun h => ⟨⟨Y (), h ()⟩, funext fun _ => rfl⟩⟩

/-- Non-instance: `𝔤𝔩₄(ℝ)` is not a `𝔤𝔰𝔭₄`-frame (`[[E₁₂, 0], [0, 0]] ∉ 𝔤𝔰𝔭₄`). -/
theorem not_isGSpFourFrame_glFour : ¬ IsGSpFourFrame glFourEmbedding := by
  intro h
  obtain ⟨c, hc⟩ := (h.mem_range_iff _).mp ⟨fromBlocks !![0, 1; 0, 0] 0 0 0, rfl⟩ ()
  have := congrFun (congrFun hc (Sum.inr 0)) (Sum.inl 1)
  simp [glFourEmbedding, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.one_apply] at this

/-- `λ = holWitness` acting on `ℂ` at one place satisfies all three conditions at `1`. -/
theorem isHolomorphicWeightTwoVector_holWitness :
    IsHolomorphicWeightTwoVector (ι := Unit) (fun X : Unit → M4 => X)
      (fun X => holWitness (X ()) • (1 : Module.End ℂ ℂ)) (1 : ℂ) := by
  refine ⟨fun w S X Y _ hX hY => ?_, fun w A B X _ _ hX => ?_, fun w X hX => ?_⟩
  · have hX' : X () = fromBlocks S 0 0 (-S) := (congrFun hX ()).trans (single_unit_apply _ w)
    have hY' : Y () = fromBlocks 0 S S 0 := (congrFun hY ()).trans (single_unit_apply _ w)
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, holWitness, hX',
      hY', toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, trace_neg, trace_zero]
    push_cast
    linear_combination (S.trace : ℂ) * Complex.I_sq
  · have hX' : X () = fromBlocks A B (-B) A :=
      (congrFun hX ()).trans (single_unit_apply _ w)
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, holWitness, hX',
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, trace_neg]
    push_cast
    ring
  · have hX' : X () = 1 := (congrFun hX ()).trans (single_unit_apply _ w)
    simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, hX',
      holWitness_one]

/-- Non-instance: `λ + tr` (still `2i tr B` on `𝔨`, still killing `𝔭⁻`) fails only because the
centre `1` acts by `tr 1 = 4 ≠ 0`. -/
theorem not_isHolomorphicWeightTwoVector_centralShift :
    ¬ IsHolomorphicWeightTwoVector (ι := Unit) (fun X : Unit → M4 => X)
      (fun X => (holWitness (X ()) + ((X ()).trace : ℂ)) • (1 : Module.End ℂ ℂ)) (1 : ℂ) := by
  rintro ⟨-, -, h⟩
  have := h () (fun _ => 1) (funext fun _ => (single_unit_apply 1 ()).symm)
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, holWitness_one,
    trace_one, Fintype.card_sum, Fintype.card_fin] at this
  norm_num at this

/-- Non-instance: `λ₀` (killing `𝔭⁻` and the centre) has `𝔨`-weight `0`, not `det²`:
`[[0, 1], [-1, 0]]` acts by `0 ≠ 4i`. -/
theorem not_isHolomorphicWeightTwoVector_weightZero :
    ¬ IsHolomorphicWeightTwoVector (ι := Unit) (fun X : Unit → M4 => X)
      (fun X => weightZeroWitness (X ()) • (1 : Module.End ℂ ℂ)) (1 : ℂ) := by
  rintro ⟨-, h, -⟩
  have := h () 0 1 (fun _ => fromBlocks 0 1 (-1) 0) (by simp) isSymm_one
    (funext fun _ => (single_unit_apply _ ()).symm)
  simp only [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul, mul_one, weightZeroWitness,
    toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂,
    trace_neg, trace_zero, trace_one, Fintype.card_fin] at this
  push_cast at this
  have h2 : (2 : ℂ) * Complex.I * 2 = 0 := by linear_combination -this
  simp [Complex.I_ne_zero] at h2

/-- Non-instance: the trivial module `ℂ` is not of parallel weight 2 at any nonempty set of
places (`[[0, 1], [-1, 0]]` would have to act by `4i`). -/
theorem not_isParallelWeightTwo_trivial {ι : Type*} [DecidableEq ι] [Nonempty ι]
    (e : 𝔤 →ₗ[ℝ] ι → M4) :
    ¬ (trivialGK ℂ : GKModule 𝔤 K Ad 𝔨 exp ℂ).IsParallelWeightTwo e := by
  rintro ⟨hF, -, -, v, hv, -, hwt, -⟩
  obtain ⟨w⟩ := ‹Nonempty ι›
  have hmem : ∀ u, ∃ c : ℝ, ((Pi.single w (fromBlocks 0 1 (-1) 0) : ι → M4) u)ᵀ * 𝕁 +
      𝕁 * (Pi.single w (fromBlocks 0 1 (-1) 0) : ι → M4) u = c • 𝕁 := by
    intro u
    refine ⟨0, ?_⟩
    rcases eq_or_ne u w with rfl | hu
    · simp only [Pi.single_eq_same]
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply]
      rw [← fromBlocks_one, fromBlocks_add]
      simp
    · simp [hu]
  obtain ⟨X, hX⟩ := (hF.mem_range_iff _).mpr hmem
  have h := hwt w 0 1 X (by simp) isSymm_one hX
  simp [trivialGK, Matrix.trace_one, Complex.I_ne_zero] at h
  exact hv (by simpa using h)

/-- Non-instance, concretely: the trivial `(𝔤𝔰𝔭₄(ℝ), 1)`-module `ℂ` with the frame of
`isGSpFourFrame_gspFour` is not of parallel weight 2. -/
theorem not_isParallelWeightTwo_trivial_gspFour :
    ¬ (trivialGK ℂ : GKModule gspFour Unit (Representation.trivial ℝ Unit gspFour) ⊥
      (fun _ => ()) ℂ).IsParallelWeightTwo gspFourEmbedding :=
  not_isParallelWeightTwo_trivial _

/-- Non-instance: the reducible trivial module `ℂ²` is never of parallel weight 2 (`ℂ × 0` is
stable), whatever the places and the frame. -/
theorem not_isParallelWeightTwo_trivial_prod {ι : Type*} [DecidableEq ι]
    (e : 𝔤 →ₗ[ℝ] ι → M4) :
    ¬ (trivialGK (ℂ × ℂ) : GKModule 𝔤 K Ad 𝔨 exp (ℂ × ℂ)).IsParallelWeightTwo e := by
  rintro ⟨-, -, hirr, -⟩
  rcases hirr (LinearMap.ker (LinearMap.snd ℂ ℂ ℂ)) (fun X x _ => by simp [trivialGK])
      (fun k x hx => by simpa [trivialGK, Representation.trivial_apply] using hx) with h | h
  · have : ((1, 0) : ℂ × ℂ) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h] at this
    simp at this
  · have : ((0, 1) : ℂ × ℂ) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by
      rw [h]; exact Submodule.mem_top
    simp at this

section Automorphic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] [MeasurableSpace Ginf]
  [BorelSpace Ginf] {Kinf : Subgroup Ginf} [CompactSpace Kinf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] [MeasurableSpace Gfin] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin] {Vf : Type*} [AddCommGroup Vf] [Module ℂ Vf]
  {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf}
  (F' : Type*) [Field F'] [NumberField F'] [NumberField.IsTotallyReal F']
  [DecidableEq (NumberField.InfinitePlace F')]
  (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (ρf : Representation ℂ Gfin Vf)
  (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
  (hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (𝒩 : Set (Subgroup (Ginf × Gfin)))
  (μN : ∀ N : Subgroup (Ginf × Gfin),
    Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N))
  (ν : Measure (Ginf × Gfin)) [ν.IsHaarMeasure]
  (e : GroupLieAlgebra 𝓜 Ginf →ₗ[ℝ] {w : NumberField.InfinitePlace F' // w.IsReal} → M4)

/-- Non-instance: for every totally real `F'` (which has a real place) and all cuspidal data, the
trivial archimedean module `ℂ` is not of parallel weight 2. -/
theorem not_isParallelWeightTwoAutomorphicRepresentation_trivial :
    ¬ IsParallelWeightTwoAutomorphicRepresentation F' D
      (trivialGK ℂ : GKModule _ Kinf Ad 𝔨 expK ℂ) ρf Γ A μ hμ 𝒩 μN hμN ν e := by
  have : Nonempty {w : NumberField.InfinitePlace F' // w.IsReal} := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F'))
    exact ⟨⟨w, NumberField.IsTotallyReal.isReal w⟩⟩
  exact fun h => not_isParallelWeightTwo_trivial e h.2

/-- Non-instance: the zero representation is never a parallel weight 2 automorphic
representation (it has no nonzero vector). -/
theorem not_isParallelWeightTwoAutomorphicRepresentation_zero :
    ¬ IsParallelWeightTwoAutomorphicRepresentation F' D
      (trivialGK PUnit : GKModule _ Kinf Ad 𝔨 expK PUnit) ρf Γ A μ hμ 𝒩 μN hμN ν e := by
  rintro ⟨-, -, -, -, v, hv, -⟩
  exact hv (Subsingleton.elim _ _)

end Automorphic

end ParallelWeightSanity
