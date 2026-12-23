/-
Laminations of a space read off from one global chart, five charts of three-space and one of
the plane.
-/
import Canon.Lemmas.Riemannian.GeodesicDistance
import Canon.Topology.Lamination.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Laminations with one chart

* `Lamination.subset_support_of_mem_leaves`, `Lamination.exists_mem_leaves_of_mem_support`: the
  leaves of a lamination lie in its support and cover it.
* `Lamination.ofHomeomorph h B hB`: for a homeomorphism `h : M ≃ₜ ℝᵖ × ℝᵏ` and a closed subset `B`
  of `ℝᵏ`, the lamination of `M` whose support is the set of the points with transverse coordinate
  in `B` and whose only chart is `h`. Its leaves are the slices of `h` over the points of `B`
  (`Lamination.mem_leaves_ofHomeomorph`).
* `Lamination.splitHomeo`, `Lamination.bendHomeo`, `Lamination.polarHomeo`: charts of `ℝ³` whose
  slices are the vertical lines, the parabolas `x₁ = y x₀² + c` of the planes `x₂ = y`, and the
  half-circles `x₁² + e^{-2 x₀} = e^w` of the planes `x₂ = y`.
* `Lamination.pointHomeo`, `Lamination.halfBendHomeo`: charts of `ℝ³` whose slices are the points,
  and the curves `x₁ = y max(x₀, 0)² + c` of the planes `x₂ = y`, each a half-line followed by half
  of a parabola (`Lamination.halfBentLine`).
* `Lamination.planeHomeo`: the chart of the plane `ℝ²` whose slices are the horizontal lines.
-/

open Set

namespace Lamination

variable {M : Type*} [TopologicalSpace M] {p k : ℕ}

/-- Points joined by plaques of a lamination lie in its support together. -/
theorem mem_support_iff_of_eqvGen_samePlaque (L : Lamination M p k) {x y : M}
    (h : Relation.EqvGen L.SamePlaque x y) : x ∈ L.support ↔ y ∈ L.support := by
  induction h with
  | rel a b hab =>
    obtain ⟨φ, -, ha, hb, -⟩ := hab
    exact ⟨fun _ ↦ hb.1, fun _ ↦ ha.1⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Each leaf of a lamination lies in its support. -/
theorem subset_support_of_mem_leaves (L : Lamination M p k) {ℓ : Set M} (hℓ : ℓ ∈ L.leaves) :
    ℓ ⊆ L.support := by
  obtain ⟨x, hx, rfl⟩ := hℓ
  exact fun y hy ↦ (mem_support_iff_of_eqvGen_samePlaque L hy).1 hx

/-- Each point of the support of a lamination lies on a leaf. -/
theorem exists_mem_leaves_of_mem_support (L : Lamination M p k) {x : M} (hx : x ∈ L.support) :
    ∃ ℓ ∈ L.leaves, x ∈ ℓ :=
  ⟨_, ⟨x, hx, rfl⟩, Relation.EqvGen.refl x⟩

/-- The lamination of `M` read off from a global chart `h : M ≃ₜ ℝᵖ × ℝᵏ` and a closed set `B` of
the transversal `ℝᵏ`: its support is the set of points whose transverse coordinate is in `B`, and
its only chart is `h`. -/
def ofHomeomorph (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ)) (B : Set (Fin k → ℝ)) (hB : IsClosed B) :
    Lamination M p k where
  support := {x | (h x).2 ∈ B}
  isClosed_support := hB.preimage (continuous_snd.comp h.continuous)
  atlas := {h.toOpenPartialHomeomorph}
  exists_mem_source _ _ := ⟨h.toOpenPartialHomeomorph, mem_singleton _, mem_univ _⟩
  image_eq_prod φ hφ := by
    obtain rfl : φ = h.toOpenPartialHomeomorph := hφ
    refine ⟨B, ?_⟩
    ext q
    constructor
    · rintro ⟨x, ⟨hx, -⟩, rfl⟩
      exact ⟨mem_univ _, hx⟩
    · rintro ⟨-, hq⟩
      refine ⟨h.symm q, ⟨?_, mem_univ _⟩, h.apply_symm_apply q⟩
      change (h (h.symm q)).2 ∈ B
      rwa [h.apply_symm_apply]
  transverse φ hφ ψ hψ _ _ _ _ he := by
    obtain rfl : φ = h.toOpenPartialHomeomorph := hφ
    obtain rfl : ψ = h.toOpenPartialHomeomorph := hψ
    exact he

/-- Points joined by plaques of `ofHomeomorph h B` have the same transverse coordinate. -/
theorem snd_eq_of_eqvGen_samePlaque_ofHomeomorph (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ))
    (B : Set (Fin k → ℝ)) (hB : IsClosed B) {x y : M}
    (hxy : Relation.EqvGen (ofHomeomorph h B hB).SamePlaque x y) : (h x).2 = (h y).2 := by
  induction hxy with
  | rel a b hab =>
    obtain ⟨φ, hφ, -, -, he⟩ := hab
    obtain rfl : φ = h.toOpenPartialHomeomorph := hφ
    exact he
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A point of the support of `ofHomeomorph h B` is joined by plaques exactly to the points with
the same transverse coordinate. -/
theorem eqvGen_samePlaque_ofHomeomorph (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ))
    (B : Set (Fin k → ℝ)) (hB : IsClosed B) {x y : M} (hx : (h x).2 ∈ B) :
    Relation.EqvGen (ofHomeomorph h B hB).SamePlaque x y ↔ (h x).2 = (h y).2 := by
  refine ⟨snd_eq_of_eqvGen_samePlaque_ofHomeomorph h B hB, fun he ↦ ?_⟩
  refine .rel _ _ ⟨h.toOpenPartialHomeomorph, mem_singleton _, ⟨hx, mem_univ _⟩,
    ⟨?_, mem_univ _⟩, he⟩
  change (h y).2 ∈ B
  rwa [← he]

/-- The slice of a global chart `h` over the point `b` of the transversal is the image of the
curve (or plaque) `a ↦ h⁻¹ (a, b)`. -/
theorem setOf_snd_eq (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ)) (b : Fin k → ℝ) :
    {x | (h x).2 = b} = range fun a : Fin p → ℝ ↦ h.symm (a, b) := by
  ext x
  constructor
  · intro hx
    refine ⟨(h x).1, ?_⟩
    change h.symm ((h x).1, b) = x
    rw [← show (h x).2 = b from hx, Prod.mk.eta, h.symm_apply_apply]
  · rintro ⟨a, rfl⟩
    change (h (h.symm (a, b))).2 = b
    rw [h.apply_symm_apply]

/-- The leaves of `ofHomeomorph h B` are the slices of the chart over the points of `B`. -/
theorem mem_leaves_ofHomeomorph (h : M ≃ₜ (Fin p → ℝ) × (Fin k → ℝ)) (B : Set (Fin k → ℝ))
    (hB : IsClosed B) (ℓ : Set M) :
    ℓ ∈ (ofHomeomorph h B hB).leaves ↔ ∃ b ∈ B, ℓ = {x | (h x).2 = b} := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(h x).2, hx, ?_⟩
    ext z
    exact (eqvGen_samePlaque_ofHomeomorph h B hB hx).trans eq_comm
  · rintro ⟨b, hb, rfl⟩
    have hx : (h (h.symm (0, b))).2 ∈ B := by rwa [h.apply_symm_apply]
    refine ⟨h.symm (0, b), hx, ?_⟩
    ext z
    refine Iff.trans ?_ (eqvGen_samePlaque_ofHomeomorph h B hB hx).symm
    rw [h.apply_symm_apply]
    exact eq_comm

/-! ### Three charts of three-space -/

/-- The coordinates of `ℝ³` split into the first and the last two: a global chart
`ℝ³ ≃ₜ ℝ¹ × ℝ²`, whose slices are the vertical lines. -/
noncomputable def splitHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 1 → ℝ) × (Fin 2 → ℝ) where
  toFun x := (![x 0], ![x 1, x 2])
  invFun q := !₂[q.1 0, q.2 0, q.2 1]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      rfl
    · fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · fin_cases i
      exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · fin_cases i
      · exact (EuclideanSpace.proj (1 : Fin 3)).continuous
      · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_apply (0 : Fin 1)).comp continuous_fst
    · exact (continuous_apply (0 : Fin 2)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 2)).comp continuous_snd

/-- The slice of `splitHomeo` over `b` is the vertical line over `b`. -/
theorem setOf_splitHomeo_snd_eq (b : Fin 2 → ℝ) :
    {x | (splitHomeo x).2 = b} = range (Riemannian.verticalLine (b 0) (b 1)) := by
  rw [setOf_snd_eq]
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a 0, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨![t], rfl⟩

/-- The map `(x₀, x₁, x₂) ↦ (x₀, x₁ - x₂ x₀², x₂)` of `ℝ³`, which straightens the parabolas
`x₁ = y x₀² + c` of the planes `x₂ = y`. -/
noncomputable def bendHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, x 1 - x 2 * x 0 ^ 2, x 2]
  invFun y := !₂[y 0, y 1 + y 2 * y 0 ^ 2, y 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.sub
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.mul
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2))
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.add
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.mul
          ((EuclideanSpace.proj (0 : Fin 3)).continuous.pow 2))
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The slice of the chart `bendHomeo.trans splitHomeo` over `b` is the parabola
`x₁ = b₁ x₀² + b₀` of the plane `x₂ = b₁`, a line when `b₁ = 0`. -/
theorem setOf_bendHomeo_trans_splitHomeo_snd_eq (b : Fin 2 → ℝ) :
    {x | ((bendHomeo.trans splitHomeo) x).2 = b} =
      {x : EuclideanSpace ℝ (Fin 3) | x 1 - b 1 * x 0 ^ 2 = b 0 ∧ x 2 = b 1} := by
  ext x
  change ![x 1 - x 2 * x 0 ^ 2, x 2] = b ↔ _
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · change x 1 - x 2 * x 0 ^ 2 = b 0
      rw [h1]
      exact h0
    · exact h1

/-- The chart `(x₀, x₁, x₂) ↦ (x₁ e^{x₀}, (log (x₁² + e^{-2 x₀}), x₂))` of `ℝ³`, whose slices are
the half-circles `x₁² + e^{-2 x₀} = e^w` of the planes `x₂ = y`. -/
noncomputable def polarHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 1 → ℝ) × (Fin 2 → ℝ) where
  toFun x := (![x 1 * Real.exp (x 0)], ![Real.log (x 1 ^ 2 + Real.exp (-2 * x 0)), x 2])
  invFun q := !₂[(Real.log (1 + q.1 0 ^ 2) - q.2 0) / 2,
    q.1 0 * Real.exp ((q.2 0 - Real.log (1 + q.1 0 ^ 2)) / 2), q.2 1]
  left_inv x := by
    have he : 0 < Real.exp (x 0) := Real.exp_pos _
    have h2 : Real.exp (-2 * x 0) = (Real.exp (x 0) ^ 2)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      congr 1
      push_cast
      ring
    have hpos : 0 < x 1 ^ 2 + Real.exp (-2 * x 0) := by positivity
    have key : Real.log (1 + (x 1 * Real.exp (x 0)) ^ 2) =
        2 * x 0 + Real.log (x 1 ^ 2 + Real.exp (-2 * x 0)) := by
      have e : 1 + (x 1 * Real.exp (x 0)) ^ 2 =
          Real.exp (x 0) ^ 2 * (x 1 ^ 2 + Real.exp (-2 * x 0)) := by
        rw [h2]
        field_simp
        ring
      rw [e, Real.log_mul (pow_pos he 2).ne' hpos.ne', Real.log_pow, Real.log_exp]
      push_cast
      ring
    ext i
    fin_cases i
    · change (Real.log (1 + (x 1 * Real.exp (x 0)) ^ 2) -
        Real.log (x 1 ^ 2 + Real.exp (-2 * x 0))) / 2 = x 0
      rw [key]
      ring
    · change x 1 * Real.exp (x 0) * Real.exp ((Real.log (x 1 ^ 2 + Real.exp (-2 * x 0)) -
        Real.log (1 + (x 1 * Real.exp (x 0)) ^ 2)) / 2) = x 1
      rw [key, mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    · rfl
  right_inv q := by
    have hu : 0 < 1 + q.1 0 ^ 2 := by positivity
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      change q.1 0 * Real.exp ((q.2 0 - Real.log (1 + q.1 0 ^ 2)) / 2) *
        Real.exp ((Real.log (1 + q.1 0 ^ 2) - q.2 0) / 2) = q.1 0
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    · fin_cases i
      · change Real.log ((q.1 0 * Real.exp ((q.2 0 - Real.log (1 + q.1 0 ^ 2)) / 2)) ^ 2 +
          Real.exp (-2 * ((Real.log (1 + q.1 0 ^ 2) - q.2 0) / 2))) = q.2 0
        have e : (q.1 0 * Real.exp ((q.2 0 - Real.log (1 + q.1 0 ^ 2)) / 2)) ^ 2 +
            Real.exp (-2 * ((Real.log (1 + q.1 0 ^ 2) - q.2 0) / 2)) = Real.exp (q.2 0) := by
          rw [mul_pow, ← Real.exp_nat_mul]
          have e1 : ((2 : ℕ) : ℝ) * ((q.2 0 - Real.log (1 + q.1 0 ^ 2)) / 2) =
              q.2 0 - Real.log (1 + q.1 0 ^ 2) := by
            push_cast
            ring
          have e2 : -2 * ((Real.log (1 + q.1 0 ^ 2) - q.2 0) / 2) =
              q.2 0 - Real.log (1 + q.1 0 ^ 2) := by ring
          rw [e1, e2, Real.exp_sub, Real.exp_log hu]
          field_simp
          ring
        rw [e, Real.log_exp]
      · rfl
  continuous_toFun := by
    have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0 :=
      (EuclideanSpace.proj (0 : Fin 3)).continuous
    have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1 :=
      (EuclideanSpace.proj (1 : Fin 3)).continuous
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · fin_cases i
      exact h1.mul h0.rexp
    · fin_cases i
      · exact ((h1.pow 2).add (continuous_const.mul h0).rexp).log fun x ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg (x 1)) (Real.exp_pos _)).ne'
      · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
  continuous_invFun := by
    have hu : Continuous fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ q.1 0 :=
      (continuous_apply (0 : Fin 1)).comp continuous_fst
    have hw : Continuous fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ q.2 0 :=
      (continuous_apply (0 : Fin 2)).comp continuous_snd
    have hl : Continuous fun q : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ Real.log (1 + q.1 0 ^ 2) := by
      exact (continuous_const.add (hu.pow 2)).log fun q ↦
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (q.1 0))).ne'
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (hl.sub hw).div_const 2
    · exact hu.mul ((hw.sub hl).div_const 2).rexp
    · exact (continuous_apply (1 : Fin 2)).comp continuous_snd

/-- The slice of `polarHomeo` over `b` is a half-circle, parametrised by the arc length of the
hyperbolic metric. -/
theorem polarHomeo_symm_apply (s : ℝ) (b : Fin 2 → ℝ) :
    polarHomeo.symm (![Real.sinh s], b) = Riemannian.halfCircle (b 0) (b 1) s := by
  have hc : 0 < Real.cosh s := Real.cosh_pos s
  have h1 : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by rw [Real.cosh_sq]; ring
  ext i
  fin_cases i
  · change (Real.log (1 + Real.sinh s ^ 2) - b 0) / 2 = Real.log (Real.cosh s) - b 0 / 2
    rw [h1, Real.log_pow]
    push_cast
    ring
  · change Real.sinh s * Real.exp ((b 0 - Real.log (1 + Real.sinh s ^ 2)) / 2) =
      Real.exp (b 0 / 2) * (Real.sinh s / Real.cosh s)
    rw [h1, Real.log_pow, show (b 0 - ((2 : ℕ) : ℝ) * Real.log (Real.cosh s)) / 2 =
      b 0 / 2 - Real.log (Real.cosh s) by push_cast; ring, Real.exp_sub, Real.exp_log hc]
    ring
  · rfl

/-- The slice of `polarHomeo` over `b` is the image of the half-circle `halfCircle (b 0) (b 1)`. -/
theorem setOf_polarHomeo_snd_eq_range (b : Fin 2 → ℝ) :
    {x | (polarHomeo x).2 = b} = range (Riemannian.halfCircle (b 0) (b 1)) := by
  rw [setOf_snd_eq]
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨Real.arsinh (a 0), ?_⟩
    rw [← polarHomeo_symm_apply, Real.sinh_arsinh]
    congr 2
    funext i
    fin_cases i
    rfl
  · rintro ⟨s, rfl⟩
    exact ⟨![Real.sinh s], polarHomeo_symm_apply s b⟩

/-- The slice of `polarHomeo` over `b` is a half-circle. -/
theorem setOf_polarHomeo_snd_eq (b : Fin 2 → ℝ) :
    {x | (polarHomeo x).2 = b} =
      {x : EuclideanSpace ℝ (Fin 3) |
        x 1 ^ 2 + Real.exp (-2 * x 0) = Real.exp (b 0) ∧ x 2 = b 1} := by
  ext x
  have hpos : 0 < x 1 ^ 2 + Real.exp (-2 * x 0) := by positivity
  change ![Real.log (x 1 ^ 2 + Real.exp (-2 * x 0)), x 2] = b ↔ _
  constructor
  · rintro rfl
    exact ⟨(Real.exp_log hpos).symm, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · change Real.log (x 1 ^ 2 + Real.exp (-2 * x 0)) = b 0
      rw [h0, Real.log_exp]
    · exact h1

/-! ### Two more charts of three-space -/

/-- The chart of `ℝ³` with no leaf coordinate, `ℝ³ ≃ₜ ℝ⁰ × ℝ³`, whose slices are the points. -/
noncomputable def pointHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ (Fin 0 → ℝ) × (Fin 3 → ℝ) where
  toFun x := (0, x.ofLp)
  invFun q := WithLp.toLp 2 q.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl
  continuous_toFun := continuous_const.prodMk (PiLp.continuous_ofLp 2 _)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp continuous_snd

/-- The slice of `pointHomeo` over `b` is the point `b`. -/
theorem setOf_pointHomeo_snd_eq (b : Fin 3 → ℝ) :
    {x | (pointHomeo x).2 = b} = {WithLp.toLp 2 b} := by
  ext x
  constructor
  · rintro rfl
    rfl
  · rintro rfl
    rfl

/-- The map `(x₀, x₁, x₂) ↦ (x₀, x₁ - x₂ max(x₀, 0)², x₂)` of `ℝ³`, which straightens the curves
`x₁ = y max(x₀, 0)² + c` of the planes `x₂ = y`: a half-line for `x₀ ≤ 0` followed by half of a
parabola for `x₀ ≥ 0`. -/
noncomputable def halfBendHomeo : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, x 1 - x 2 * max (x 0) 0 ^ 2, x 2]
  invFun y := !₂[y 0, y 1 + y 2 * max (y 0) 0 ^ 2, y 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv y := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.sub
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.mul
          (((EuclideanSpace.proj (0 : Fin 3)).continuous.max continuous_const).pow 2))
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.add
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.mul
          (((EuclideanSpace.proj (0 : Fin 3)).continuous.max continuous_const).pow 2))
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The slice of the chart `halfBendHomeo.trans splitHomeo` over `b` is the curve
`x₁ = b₁ max(x₀, 0)² + b₀` of the plane `x₂ = b₁`, a line when `b₁ = 0`. -/
theorem setOf_halfBendHomeo_trans_splitHomeo_snd_eq (b : Fin 2 → ℝ) :
    {x | ((halfBendHomeo.trans splitHomeo) x).2 = b} =
      {x : EuclideanSpace ℝ (Fin 3) | x 1 - b 1 * max (x 0) 0 ^ 2 = b 0 ∧ x 2 = b 1} := by
  ext x
  change ![x 1 - x 2 * max (x 0) 0 ^ 2, x 2] = b ↔ _
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · change x 1 - x 2 * max (x 0) 0 ^ 2 = b 0
      rw [h1]
      exact h0
    · exact h1

/-- The curve `t ↦ (t, b₁ max(t, 0)² + b₀, b₁)` of `ℝ³`, a parametrisation of the slice of
`halfBendHomeo.trans splitHomeo` over `b`. -/
noncomputable def halfBentLine (b : Fin 2 → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t, b 1 * max t 0 ^ 2 + b 0, b 1]

/-- The slice of `halfBendHomeo.trans splitHomeo` over `b` is the set of the points of the curve
`halfBentLine b`. -/
theorem setOf_halfBendHomeo_trans_splitHomeo_snd_eq_range (b : Fin 2 → ℝ) :
    {x | ((halfBendHomeo.trans splitHomeo) x).2 = b} = range (halfBentLine b) := by
  rw [setOf_halfBendHomeo_trans_splitHomeo_snd_eq]
  ext x
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, ?_⟩
    ext i
    fin_cases i
    · rfl
    · change b 1 * max (x 0) 0 ^ 2 + b 0 = x 1
      rw [← h0]
      ring
    · exact h1.symm
  · rintro ⟨t, rfl⟩
    refine ⟨?_, rfl⟩
    change b 1 * max t 0 ^ 2 + b 0 - b 1 * max t 0 ^ 2 = b 0
    ring

/-- For negative parameters the curve `halfBentLine b` is the vertical line over `(b₀, b₁)`. -/
theorem halfBentLine_of_nonpos (b : Fin 2 → ℝ) {t : ℝ} (ht : t ≤ 0) :
    halfBentLine b t = Riemannian.verticalLine (b 0) (b 1) t := by
  ext i
  fin_cases i
  · rfl
  · change b 1 * max t 0 ^ 2 + b 0 = b 0
    rw [max_eq_right ht]
    ring
  · rfl

/-! ### A chart of the plane -/

/-- The two coordinates of the plane: a global chart `ℝ² ≃ₜ ℝ¹ × ℝ¹`, whose slices are the
horizontal lines. -/
noncomputable def planeHomeo : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 1 → ℝ) × (Fin 1 → ℝ) where
  toFun x := (![x 0], ![x 1])
  invFun q := !₂[q.1 0, q.2 0]
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · fin_cases i
      rfl
    · fin_cases i
      rfl
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
    · fin_cases i
      exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · fin_cases i
      exact (EuclideanSpace.proj (1 : Fin 2)).continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact (continuous_apply (0 : Fin 1)).comp continuous_fst
    · exact (continuous_apply (0 : Fin 1)).comp continuous_snd

/-- The slice of `planeHomeo` over `b` is the horizontal line `x₁ = b₀`. -/
theorem setOf_planeHomeo_snd_eq (b : Fin 1 → ℝ) :
    {x | (planeHomeo x).2 = b} = {x : EuclideanSpace ℝ (Fin 2) | x 1 = b 0} := by
  ext x
  change ![x 1] = b ↔ x 1 = b 0
  constructor
  · rintro rfl
    rfl
  · intro h
    funext i
    fin_cases i
    exact h

end Lamination
