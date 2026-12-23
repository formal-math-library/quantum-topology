/-
Orientations of the irreducible locus given by a determinant function of frames of crossed
homomorphisms.
-/
import Canon.Lemmas.SU2Rep.LocusMap
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Orientations of the irreducible locus from frames of crossed homomorphisms

Let `Γ` be a group with tangent charts of dimension `n`.  A frame at an irreducible representation
`ρ` consists of `n` crossed homomorphisms.  A real function `D` of representations and frames
that multiplies by `det P` when a frame changes by the matrix `P` modulo principal crossed
homomorphisms, vanishes on no frame that is independent modulo principal ones and is continuous
orients the irreducible locus: `n` trace functions are positive coordinates at the class of `ρ`
when, for some frame, the product of `D` and of the determinant of their derivatives along the
frame is positive.  No invariance under conjugation is asked for, as `SU(2)` is connected.

## Main definitions and results

* `SU2Rep.traceTangentDet ρ γ f`: the determinant of the derivatives of the trace functions of
  the `γ i` along the members `f j` of a frame.
* `SU2Rep.IsFrameDet Γ n D`: the hypotheses on `D`.
* `SU2Rep.HasTangentCharts.exists_orientation_of_isFrameDet`: the orientation of the locus.
* `SU2Rep.HasTangentCharts.exists_frame_pos`: there are positive coordinates at every class, when
  `2 ≤ n`.
-/

open Matrix Topology Module
open scoped Manifold ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ] {n : ℕ}

/-- The determinant of the matrix of the derivatives of the trace functions of the `γ i` along
the members `f j` of a frame at `ρ`. -/
noncomputable def traceTangentDet (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin n → Γ)
    (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (Matrix.of fun i j => traceTangent ρ γ (f j) i).det

variable (Γ) in
/-- A function `D` of representations and frames of `n` functions behaves as the determinant of
a frame modulo principal crossed homomorphisms: at irreducible representations it multiplies by
the determinant of a change of frame and does not vanish on independent frames, and it is
continuous. -/
structure IsFrameDet (n : ℕ)
    (D : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → (Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) → ℝ) :
    Prop where
  /-- A change of frame modulo principal crossed homomorphisms multiplies by its determinant. -/
  change : ∀ ρ, IsIrreducible ρ → ∀ (f f' : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ)
    (P : Matrix (Fin n) (Fin n) ℝ), (∀ j, f j ∈ cocycles ρ) → (∀ j, f' j ∈ cocycles ρ) →
    (∀ j, f' j - ∑ i, P i j • f i ∈ coboundaries ρ) → D ρ f' = P.det * D ρ f
  /-- Frames that are independent modulo principal crossed homomorphisms have a nonzero value. -/
  ne_zero : ∀ ρ, IsIrreducible ρ → ∀ f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ j, f j ∈ cocycles ρ) →
    (∀ b : Fin n → ℝ, ∑ j, b j • f j ∈ coboundaries ρ → b = 0) → D ρ f ≠ 0
  /-- The value is continuous along continuous families. -/
  continuous : ∀ {X : Type} [TopologicalSpace X] (σ : X → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (f : X → Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ δ, Continuous fun y => (σ y δ).1) → (∀ j δ, Continuous fun y => f y j δ) →
    Continuous fun y => D (σ y) (f y)

/-! ### Linear algebra -/

/-- A linear map of `ℝⁿ` multiplies the determinant of `n` vectors by its determinant. -/
theorem det_of_apply_linearMap (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j => L (v j) i).det =
      LinearMap.det L * (Matrix.of fun i j => v j i).det := by
  have h : ∀ w : Fin n → EuclideanSpace ℝ (Fin n),
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w = (Matrix.of fun i j => w j i).det :=
    fun w => by
      rw [Basis.det_apply]
      congr 1
  rw [← h, ← h]
  exact Basis.det_comp _ L v

/-! ### Conjugation of crossed homomorphisms -/

/-- The matrix of a conjugate representation at a group element. -/
theorem coe_conj_apply (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (δ : Γ) :
    (conj A ρ δ).1 = A.1 * (ρ δ).1 * (A⁻¹).1 := rfl

/-- Conjugation by an element of `SU(2)` takes crossed homomorphisms to crossed homomorphisms
for the conjugate representation. -/
theorem conj_mem_cocycles {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (A : specialUnitaryGroup (Fin 2) ℂ) {f : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : f ∈ cocycles ρ) :
    (fun δ => A.1 * f δ * (A⁻¹).1) ∈ cocycles (conj A ρ) := by
  refine ⟨fun δ => conj_mem_su2 A (hf.1 δ), fun δ δ' => ?_⟩
  have e : (conj A ρ δ)⁻¹ = A * (ρ δ)⁻¹ * A⁻¹ := by
    change (A * ρ δ * A⁻¹)⁻¹ = _
    group
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (A⁻¹).1 * (A.1 * X) = X := fun X => by
    rw [← mul_assoc, coe_inv_mul_self, one_mul]
  simp only
  rw [hf.2, e, coe_conj_apply]
  simp only [Submonoid.coe_mul, mul_add, add_mul, mul_assoc, h1]

/-- The derivatives of trace functions do not change under conjugation. -/
theorem traceTangent_conj (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (γ : Fin n → Γ)
    (f : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    traceTangent (conj A ρ) γ (fun δ => A.1 * f δ * (A⁻¹).1) = traceTangent ρ γ f := by
  refine PiLp.ext fun i => ?_
  rw [traceTangent_apply, traceTangent_apply, coe_conj_apply]
  congr 1
  have h1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (A⁻¹).1 * (A.1 * X) = X := fun X => by
    rw [← mul_assoc, coe_inv_mul_self, one_mul]
  simp only [mul_assoc, h1]
  rw [Matrix.trace_mul_comm]
  simp only [mul_assoc, coe_inv_mul_self, mul_one]

/-- The conjugate by the identity is the representation itself. -/
theorem conj_one_apply (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : conj 1 ρ = ρ := by
  ext1 δ
  simp [conj]

/-- The determinant of the derivatives of trace functions is continuous along continuous
families. -/
theorem continuous_traceTangentDet {X : Type*} [TopologicalSpace X]
    {σ : X → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {f : X → Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hσ : ∀ δ, Continuous fun y => (σ y δ).1)
    (hf : ∀ j δ, Continuous fun y => f y j δ) (γ : Fin n → Γ) :
    Continuous fun y => traceTangentDet (σ y) γ (f y) :=
  Continuous.matrix_det <| continuous_matrix fun i j =>
    Complex.continuous_re.comp (Continuous.matrix_trace (A := fun y => f y j (γ i) * (σ y (γ i)).1)
      ((hf j (γ i)).mul (hσ (γ i))))

namespace HasTangentCharts

variable [HasTraceCharts Γ n] {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- The differential of trace coordinates at a class, as a map of the model space. -/
noncomputable def traceJacobian (γ : Fin n → Γ) (x : irreducibleLocus Γ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv (𝓡 n) (𝓡 n) (traceCoord γ) x

/-- The determinant of the derivatives of trace functions along a frame is the determinant of
the differential of their coordinates times the determinant in the preferred chart. -/
theorem traceTangentDet_eq_det_mfderiv_mul (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) (γ : Fin n → Γ)
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hf : ∀ j, f j ∈ cocycles ρ) :
    traceTangentDet ρ γ f =
      (traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩).det *
        traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f := by
  unfold traceTangentDet
  rw [ContinuousLinearMap.det, ← det_of_apply_linearMap]
  congr 1
  ext i j
  exact congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i)
    (hΓ.mfderiv_traceCoord hρ γ (hf j)).symm

omit [HasTraceCharts Γ n] in
/-- A frame along which some trace functions have independent derivatives is independent modulo
principal crossed homomorphisms. -/
theorem eq_zero_of_sum_smul_mem_coboundaries {γ : Fin n → Γ}
    {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ} (hdet : traceTangentDet ρ γ f ≠ 0)
    {b : Fin n → ℝ} (h : ∑ j, b j • f j ∈ coboundaries ρ) : b = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun i => ?_)
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i)
    (traceTangent_eq_zero_of_mem_coboundaries γ h)
  simpa [map_sum, map_smul, Matrix.mulVec, dotProduct, mul_comm] using h1

/-- A frame of crossed homomorphisms that is dual to the coordinates of the preferred chart. -/
theorem exists_dualFrame (hΓ : HasTangentCharts Γ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃ f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ, (∀ j, f j ∈ cocycles ρ) ∧
      ∀ j, traceTangent ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) (f j) =
        EuclideanSpace.single j 1 := by
  choose f hf using fun j => hΓ.exists_tangentOfCocycle_eq hρ
    (EuclideanSpace.single j 1 : EuclideanSpace ℝ (Fin n))
  exact ⟨f, fun j => (hf j).1, fun j => (hf j).2⟩

omit [HasTraceCharts Γ n] in
/-- A dual frame has determinant `1` in the preferred chart. -/
theorem traceTangentDet_dualFrame {γ : Fin n → Γ} {f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j, traceTangent ρ γ (f j) = EuclideanSpace.single j 1) :
    traceTangentDet ρ γ f = 1 := by
  have h : (Matrix.of fun i j => traceTangent ρ γ (f j) i) = 1 := by
    ext i j
    simp [hf j, Matrix.one_apply]
  rw [traceTangentDet, h, Matrix.det_one]

variable {D : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → (Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ) → ℝ}

/-- The value on a frame is the determinant of its coordinates in the preferred chart times the
value on a dual frame. -/
theorem frameDet_eq_traceTangentDet_mul (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) {f f₀ : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j, f j ∈ cocycles ρ) (hf₀ : ∀ j, f₀ j ∈ cocycles ρ)
    (hd : ∀ j, traceTangent ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) (f₀ j) =
      EuclideanSpace.single j 1) :
    D ρ f = traceTangentDet ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) f * D ρ f₀ := by
  set w := chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩
  refine hD.change ρ (mk_mem_irreducibleLocus_iff.1 hρ) f₀ f _ hf₀ hf fun j => ?_
  refine (hΓ.tangentOfCocycle_eq_zero_iff hρ (Submodule.sub_mem _ (hf j)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf₀ i)))).1 ?_
  change traceTangent ρ w (f j - _) = 0
  rw [map_sub, map_sum, sub_eq_zero]
  simp only [map_smul, hd, of_apply]
  simpa using ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (traceTangent ρ w (f j))).symm

/-- The values on a dual frame at a representation and on one at a conjugate have the same
sign. -/
theorem frameDet_dualFrame_mul_pos (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D)
    {ρ' : Γ →* specialUnitaryGroup (Fin 2) ℂ} (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
    (hρ' : RepSpace.mk ρ' ∈ irreducibleLocus Γ) (hmk : RepSpace.mk ρ = RepSpace.mk ρ')
    {f f' : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hf : ∀ j, f j ∈ cocycles ρ) (hf' : ∀ j, f' j ∈ cocycles ρ')
    (hd : ∀ j, traceTangent ρ (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) (f j) =
      EuclideanSpace.single j 1)
    (hd' : ∀ j, traceTangent ρ' (chartWords (n := n) ⟨RepSpace.mk ρ', hρ'⟩) (f' j) =
      EuclideanSpace.single j 1) :
    0 < D ρ f * D ρ' f' := by
  obtain ⟨A, rfl⟩ := Quotient.exact hmk
  have hw : chartWords (n := n) ⟨RepSpace.mk (conj A ρ), hρ'⟩ =
      chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩ := congrArg _ (Subtype.ext hmk.symm)
  set Ad : specialUnitaryGroup (Fin 2) ℂ → Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun B j δ => B.1 * f j δ * (B⁻¹).1
  have hAdd : ∀ B j, traceTangent (conj B ρ) (chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩) (Ad B j) =
      EuclideanSpace.single j 1 := fun B j => (traceTangent_conj B ρ _ (f j)).trans (hd j)
  have hne : ∀ B, D (conj B ρ) (Ad B) ≠ 0 := fun B => by
    refine hD.ne_zero _ ?_ _ (fun j => conj_mem_cocycles B (hf j)) fun b hb =>
      eq_zero_of_sum_smul_mem_coboundaries ?_ hb (γ := chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩)
    · have e : RepSpace.mk ρ = RepSpace.mk (conj B ρ) :=
        Quotient.sound (s := conjSetoid Γ) ⟨B, rfl⟩
      exact mk_mem_irreducibleLocus_iff.1 (e ▸ hρ)
    · rw [traceTangentDet_dualFrame (hAdd B)]
      exact one_ne_zero
  have hstar : Continuous fun B : specialUnitaryGroup (Fin 2) ℂ => (B⁻¹).1 :=
    continuous_star.comp continuous_subtype_val
  have hc : Continuous fun B => D (conj B ρ) (Ad B) :=
    hD.continuous _ _
      (fun δ => (continuous_subtype_val.mul continuous_const).mul hstar)
      fun j δ => (continuous_subtype_val.mul continuous_const).mul hstar
  have hA : D (conj A ρ) f' = D (conj A ρ) (Ad A) := by
    have h := hΓ.frameDet_eq_traceTangentDet_mul hD hρ' (fun j => conj_mem_cocycles A (hf j)) hf'
      hd'
    rw [hw, traceTangentDet_dualFrame (hAdd A), one_mul] at h
    exact h.symm
  have h1 : D (conj 1 ρ) (Ad 1) = D ρ f := by
    rw [conj_one_apply]
    congr 1
    funext j δ
    simp [Ad]
  rw [hA, ← h1]
  have := Gauge.simplyConnectedSpace_specialUnitaryGroup_two
  rcases lt_or_gt_of_ne (hne 1) with h | h <;> rcases lt_or_gt_of_ne (hne A) with h' | h'
  · exact mul_pos_of_neg_of_neg h h'
  · obtain ⟨B, hB⟩ := intermediate_value_univ (1 : specialUnitaryGroup (Fin 2) ℂ) A hc
      ⟨h.le, h'.le⟩
    exact absurd hB (hne B)
  · obtain ⟨B, hB⟩ := intermediate_value_univ A (1 : specialUnitaryGroup (Fin 2) ℂ) hc
      ⟨h'.le, h.le⟩
    exact absurd hB (hne B)
  · exact mul_pos h h'

/-- A function on the locus that, times the determinant of the differential of trace coordinates,
has the sign of the product of `D` and of the determinant along any frame. -/
theorem exists_classValue (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D) :
    ∃ ε : irreducibleLocus Γ → ℝ, ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (x : irreducibleLocus Γ), RepSpace.mk ρ = x.1 →
      ∀ (γ : Fin n → Γ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ), (∀ j, f j ∈ cocycles ρ) →
      ∃ c : ℝ, 0 ≤ c ∧
        D ρ f * traceTangentDet ρ γ f = c * (ε x * (traceJacobian γ x).det) := by
  have hrep : ∀ x : irreducibleLocus Γ, ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ,
      RepSpace.mk ρ = x.1 := fun x => ⟨x.2.choose, x.2.choose_spec.1⟩
  choose R hR using hrep
  have hRmem : ∀ x, RepSpace.mk (R x) ∈ irreducibleLocus Γ := fun x => by
    rw [hR x]
    exact x.2
  choose F hF hFd using fun x => hΓ.exists_dualFrame (hRmem x)
  set ε : irreducibleLocus Γ → ℝ := fun x => D (R x) (F x) with hε
  refine ⟨ε, fun ρ x hx γ f hf => ?_⟩
  obtain ⟨x, hxmem⟩ := x
  subst hx
  set ξ : irreducibleLocus Γ := ⟨RepSpace.mk ρ, hxmem⟩
  obtain ⟨f₀, hf₀, hd₀⟩ := hΓ.exists_dualFrame hxmem
  have hpos := hΓ.frameDet_dualFrame_mul_pos hD hxmem (hRmem ξ) (hR ξ).symm hf₀ (hF ξ) hd₀
    (hFd ξ)
  have hne : ε ξ ≠ 0 := right_ne_zero_of_mul hpos.ne'
  refine ⟨traceTangentDet ρ (chartWords (n := n) ξ) f ^ 2 * (D ρ f₀ / ε ξ),
    mul_nonneg (sq_nonneg _) (le_of_lt ?_), ?_⟩
  · rw [div_eq_mul_inv]
    have : D ρ f₀ * (ε ξ)⁻¹ = D ρ f₀ * ε ξ / (ε ξ) ^ 2 := by field_simp
    rw [this]
    exact div_pos hpos (by positivity)
  · rw [hΓ.frameDet_eq_traceTangentDet_mul hD hxmem hf hf₀ hd₀,
      hΓ.traceTangentDet_eq_det_mfderiv_mul hxmem γ hf]
    field_simp
    ring

/-- The values at nearby classes have the signs of the changes of coordinates. -/
theorem eventually_classValue_mul_det_pos (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D)
    {ε : irreducibleLocus Γ → ℝ}
    (hmain : ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (x : irreducibleLocus Γ),
      RepSpace.mk ρ = x.1 →
      ∀ (γ : Fin n → Γ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ), (∀ j, f j ∈ cocycles ρ) →
      ∃ c : ℝ, 0 ≤ c ∧ D ρ f * traceTangentDet ρ γ f = c * (ε x * (traceJacobian γ x).det))
    (x₀ : irreducibleLocus Γ) :
    ∀ᶠ x in 𝓝 x₀, 0 < ε x * ε x₀ * (tangentCoordChange (𝓡 n) x x₀ x).det := by
  obtain ⟨R₀, hR₀⟩ : ∃ ρ, RepSpace.mk ρ = x₀.1 := ⟨x₀.2.choose, x₀.2.choose_spec.1⟩
  obtain ⟨c₀, hc₀⟩ := hΓ.exists_chart _ (hR₀ ▸ x₀.2)
  obtain ⟨c, hcγ, hV, hσ, himage⟩ := c₀.exists_through hc₀
  set y₀ := c₀.coord (RepSpace.mk (R₀)) with hy₀'
  have hy₀ : y₀ ∈ c.V := hV ▸ c₀.coord_mem hc₀
  set w := chartWords (n := n) x₀
  set τ : c.V → Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ := fun y j => tangentCocycle c.σ y.1 j
  have hτ : ∀ (y : c.V) j, τ y j ∈ cocycles (c.σ y.1) := fun y j =>
    c.tangentCocycle_mem y.2 j
  have hσc : ∀ δ, Continuous fun y : c.V => (c.σ y.1 δ).1 := fun δ =>
    continuous_matrix fun p q =>
      continuousOn_iff_continuous_domRestrict.1 (c.contDiffOn δ p q).continuousOn
  have hτc : ∀ j δ, Continuous fun y : c.V => τ y j δ := fun j δ => by
    refine Continuous.mul (continuous_matrix fun p q => ?_)
      (continuous_star.comp (hσc δ))
    exact continuousOn_iff_continuous_domRestrict.1
      (((c.contDiffOn δ p q).continuousOn_fderiv_of_isOpen c.isOpen_V (by simp)).clm_apply
        continuousOn_const)
  set G : c.V → ℝ := fun y => D (c.σ y.1) (τ y) * traceTangentDet (c.σ y.1) w (τ y)
  have hG : Continuous G :=
    (hD.continuous _ τ hσc hτc).mul (continuous_traceTangentDet hσc hτc w)
  have hx₀ : RepSpace.mk (c.σ y₀) = x₀.1 := by rw [hσ]; exact hR₀
  have hcoord : c.coord x₀.1 = y₀ := by rw [← hx₀, c.coord_mk hy₀]
  have hdual : traceTangentDet (c.σ y₀) c.γ (τ ⟨y₀, hy₀⟩) = 1 :=
    traceTangentDet_dualFrame fun j => c.traceTangent_tangentCocycle hy₀ j
  have hG₀ : G ⟨y₀, hy₀⟩ ≠ 0 := by
    refine mul_ne_zero (hD.ne_zero _ (c.isIrreducible _ hy₀) (τ ⟨y₀, hy₀⟩)
      (hτ ⟨y₀, hy₀⟩) fun b hb =>
      eq_zero_of_sum_smul_mem_coboundaries (by rw [hdual]; exact one_ne_zero) hb) ?_
    have hmem : RepSpace.mk (c.σ y₀) ∈ irreducibleLocus Γ := by rw [hx₀]; exact x₀.2
    have h1 := hΓ.traceTangentDet_eq_det_mfderiv_mul hmem c.γ (hτ ⟨y₀, hy₀⟩)
    rw [hdual] at h1
    have hw : chartWords (n := n) ⟨RepSpace.mk (c.σ y₀), hmem⟩ = w :=
      congrArg _ (Subtype.ext hx₀)
    rw [hw] at h1
    exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  obtain ⟨U, hU, hUo, hyU⟩ : ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      (∀ y (hy : y ∈ c.V), y ∈ U → 0 < G ⟨y, hy⟩ * G ⟨y₀, hy₀⟩) ∧ IsOpen U ∧ y₀ ∈ U := by
    obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1
      (isOpen_lt continuous_const (hG.mul continuous_const) :
        IsOpen {y : c.V | 0 < G y * G ⟨y₀, hy₀⟩})
    refine ⟨U, fun y hy hyU => ?_, hUo, ?_⟩
    · exact (Set.ext_iff.1 hUeq ⟨y, hy⟩).1 hyU
    · exact (Set.ext_iff.1 hUeq ⟨y₀, hy₀⟩).2 (mul_self_pos.2 hG₀)
  have hxc : x₀.1 ∈ c.image := by rw [himage, ← hR₀]; exact hc₀
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (c.isOpen_image.mem_nhds hxc),
    (c.continuous_coord.comp continuous_subtype_val).continuousAt.preimage_mem_nhds
      (hUo.mem_nhds (show c.coord x₀.1 ∈ U by rw [hcoord]; exact hyU)),
    (chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_source.mem_nhds (mem_chart_source _ x₀)]
    with x hxi hxU hxs
  have hy : c.coord x.1 ∈ c.V := c.coord_mem hxi
  have hGpos := hU _ hy hxU
  obtain ⟨k, hk, hkeq⟩ := hmain (c.σ (c.coord x.1)) x (c.mk_coord hxi) w
    (τ ⟨c.coord x.1, hy⟩) (hτ ⟨c.coord x.1, hy⟩)
  obtain ⟨k₀, hk₀, hk₀eq⟩ := hmain (c.σ y₀) x₀ hx₀ w (τ ⟨y₀, hy₀⟩) (hτ ⟨y₀, hy₀⟩)
  have hkey : ∀ x, x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x₀).source →
      (traceJacobian w x).det = (tangentCoordChange (𝓡 n) x x₀ x).det := by
    intro x hxs
    have heq : traceCoord w =ᶠ[𝓝 x] chartAt (EuclideanSpace ℝ (Fin n)) x₀ := by
      filter_upwards [(chartAt (EuclideanSpace ℝ (Fin n)) x₀).open_source.mem_nhds hxs]
        with z hz
      exact (chartAt_eq_traceCoord x₀ hz).symm
    have h := heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 n) hxs] at h
    exact congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => T.det) h
  have hone : (traceJacobian w x₀).det = 1 := by
    have h : traceJacobian w x₀ = ContinuousLinearMap.id ℝ _ := by
      obtain ⟨x₀, hmem⟩ := x₀
      obtain ⟨σ, rfl, -⟩ := id hmem
      exact ContinuousLinearMap.ext fun v => hΓ.mfderiv_traceCoord_chartWords hmem v
    simp [h, ContinuousLinearMap.det]
  change 0 < D (c.σ (c.coord x.1)) (τ ⟨_, hy⟩) * traceTangentDet _ w (τ ⟨_, hy⟩) *
    (D (c.σ y₀) (τ ⟨_, hy₀⟩) * traceTangentDet _ w (τ ⟨_, hy₀⟩)) at hGpos
  rw [hkeq, hk₀eq, hkey x hxs, hone, mul_one] at hGpos
  by_contra hle
  have h2 : k * (ε x * (tangentCoordChange (𝓡 n) x x₀ x).det) * (k₀ * ε x₀) =
      k * k₀ * (ε x * ε x₀ * (tangentCoordChange (𝓡 n) x x₀ x).det) := by ring
  rw [h2] at hGpos
  exact absurd hGpos (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk hk₀)
    (not_lt.1 hle)))

/-- **The orientation of a frame determinant.**  The irreducible locus has an orientation for
which trace functions are positive coordinates at the class of `ρ` whenever, for some frame of
crossed homomorphisms at `ρ`, the product of the value of `D` and of the determinant of their
derivatives along the frame is positive. -/
theorem exists_orientation_of_isFrameDet (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D) :
    ∃ o : Manifold.Orientation (𝓡 n) (irreducibleLocus Γ),
      ∀ (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ)
        (γ : Fin n → Γ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ), (∀ j, f j ∈ cocycles ρ) →
        0 < D ρ f * traceTangentDet ρ γ f →
        o.PreservesAt (Manifold.Orientation.euclidean n) (traceCoord γ) ⟨RepSpace.mk ρ, hρ⟩ := by
  classical
  obtain ⟨ε, hmain⟩ := hΓ.exists_classValue hD
  set ori : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := (Manifold.Orientation.euclidean n).toFun 0
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_sign ori ε (hΓ.eventually_classValue_mul_det_pos hD hmain)
  refine ⟨o, fun ρ hρ γ f hf hpos => ?_⟩
  obtain ⟨k, hk, hkeq⟩ := hmain ρ ⟨RepSpace.mk ρ, hρ⟩ rfl γ f hf
  rw [hkeq] at hpos
  have hpos' : 0 < ε ⟨RepSpace.mk ρ, hρ⟩ * (traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩).det :=
    (pos_iff_pos_of_mul_pos hpos).1 (lt_of_le_of_ne hk fun h => by simp [← h] at hpos)
  refine (Manifold.carriesOrientation_iff_sign_det ori (o.toFun ⟨RepSpace.mk ρ, hρ⟩) ori
    (traceJacobian γ ⟨RepSpace.mk ρ, hρ⟩)).2 ?_
  rw [if_pos rfl, ho]
  rcases mul_pos_iff.1 hpos' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1, if_pos rfl, one_mul]
    exact (sign_pos h2).symm
  · rw [if_neg (not_lt.2 h1.le), if_neg fun h => Module.Ray.ne_neg_self ori h.symm]
    exact (by rw [sign_neg h2]; rfl)

/-- At every irreducible class some trace functions are positive coordinates for a frame
determinant, when `n` is at least two. -/
theorem exists_frame_pos (hΓ : HasTangentCharts Γ n) (hD : IsFrameDet Γ n D) (hn : 2 ≤ n)
    (hρ : RepSpace.mk ρ ∈ irreducibleLocus Γ) :
    ∃ (γ : Fin n → Γ) (f : Fin n → Γ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, f j ∈ cocycles ρ) ∧ 0 < D ρ f ∧ 0 < traceTangentDet ρ γ f := by
  obtain ⟨f, hf, hd⟩ := hΓ.exists_dualFrame hρ
  set w := chartWords (n := n) ⟨RepSpace.mk ρ, hρ⟩
  have hdet : traceTangentDet ρ w f = 1 := traceTangentDet_dualFrame hd
  rcases lt_or_gt_of_ne (hD.ne_zero ρ (mk_mem_irreducibleLocus_iff.1 hρ) f hf fun b hb =>
    eq_zero_of_sum_smul_mem_coboundaries (by rw [hdet]; exact one_ne_zero) hb) with h | h
  · let π : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    refine ⟨w ∘ π, f ∘ π, fun j => hf _, ?_, ?_⟩
    · rw [hD.change ρ (mk_mem_irreducibleLocus_iff.1 hρ) f (f ∘ π)
        (Matrix.of fun i j => if π j = i then 1 else 0) hf (fun j => hf _) fun j => by
          simp [ite_smul]]
      have hP : (Matrix.of fun i j => if π j = i then (1 : ℝ) else 0).det = -1 := by
        have h' : (Matrix.of fun i j => if π j = i then (1 : ℝ) else 0) =
            (π.permMatrix ℝ)ᵀ := by
          ext i j
          simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
        rw [h', Matrix.det_transpose, Matrix.det_permutation, Equiv.Perm.sign_swap hne]
        simp
      rw [hP]
      linarith
    · have h' : traceTangentDet ρ (w ∘ π) (f ∘ π) = 1 := traceTangentDet_dualFrame fun j => by
        refine PiLp.ext fun i => ?_
        rw [traceTangent_apply]
        refine ((traceTangent_apply ρ w (f (π j)) (π i)).symm.trans
          (congrArg (fun u : EuclideanSpace ℝ (Fin n) => u (π i)) (hd (π j)))).trans ?_
        simp
      rw [h']
      exact one_pos
  · exact ⟨w, f, hf, h, by rw [hdet]; exact one_pos⟩

end HasTangentCharts

end SU2Rep
