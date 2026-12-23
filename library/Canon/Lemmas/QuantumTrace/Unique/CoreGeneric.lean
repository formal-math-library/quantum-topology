/-
Regular shears of finitely many curves of a thickened plane triangle.
-/
import Canon.Lemmas.Knot.RegularProjection
import Canon.Lemmas.QuantumTrace.Unique.CoreShear
import Canon.Lemmas.QuantumTrace.Unique.GluedChain

/-!
# Regular shears

The vertical projection of the image of a curve of `ℝ² × ℝ` under the linear shear
`(p, z) ↦ (p + z • w, z)` is its projection along the direction `(-w, 1)`.  For finitely many
curves almost every direction is regular (`Knot.RegularProjection.dense_regular_directions`),
so there are arbitrarily small vectors `w` for which the sheared curves have immersed shadows
with transverse double points and no triple points.  This file states this in the form used
for the cut-off shears of a thickened triangle (`Skein.coreShear`), and collects the facts
about the collar lines of the triangle, in plane coordinates, which control the zone where the
shear is cut off.

## Main definitions and results

* `Skein.coreProj w`: the projection `(p, z) ↦ p + z • w` of `ℝ² × ℝ` along `(-w, 1)`.
* `Skein.exists_regular_shear`: small vectors `w` with `(-w, 1)` regular for given curves.
* `Skein.shearedShadow χ w`: the shadow `p + (z * χ p) • w` of a sheared point;
  `Skein.deriv_shearedShadow`: where `χ = 1` its velocity is the projection of the velocity.
* `Skein.collarPlane k t u`, `Skein.collarDir k`: the collar lines in plane coordinates;
  `Skein.collarPlane_add_ne_of_lt`, `Skein.collarPlane_add_ne_of_ne`: displaced points of
  collar lines are separated by their barycentric coordinates;
  `Skein.deriv_shearedShadow_collarPlane_ne_zero`, `Skein.eq_of_shearedShadow_eq`: a collar
  line of constant height stays immersed and embedded under a small cut-off shear.
-/

open scoped Manifold ContDiff Topology
open Set Surface

noncomputable section

namespace Skein

/-! ### The projection of `ℝ² × ℝ` along a direction -/

/-- The projection of `ℝ² × ℝ` to the plane along the direction `(-w, 1)`: the point `(p, z)`
goes to `p + z • w`. -/
def coreProj (w : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ContinuousLinearMap.fst ℝ _ _ + (ContinuousLinearMap.snd ℝ _ _).smulRight w

/-- The projection along the direction `(-w, 1)` in coordinates. -/
theorem coreProj_apply (w : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    coreProj w q = q.1 + q.2 • w := rfl

/-- Two points with the same projection along `(-w, 1)` differ by a multiple of `(-w, 1)`. -/
theorem sub_eq_smul_of_coreProj_eq {w : EuclideanSpace ℝ (Fin 2)}
    {q q' : EuclideanSpace ℝ (Fin 2) × ℝ} (h : coreProj w q = coreProj w q') :
    q - q' = (q.2 - q'.2) • ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  rw [coreProj_apply, coreProj_apply] at h
  refine Prod.ext ?_ ?_
  · show q.1 - q'.1 = (q.2 - q'.2) • (-w)
    rw [smul_neg, sub_smul, neg_sub, sub_eq_sub_iff_add_eq_add]
    exact h.trans (add_comm _ _)
  · show q.2 - q'.2 = (q.2 - q'.2) • (1 : ℝ)
    rw [smul_eq_mul, mul_one]

/-- The projection along `(-w, 1)` of two vectors which are linearly independent together with
`(-w, 1)` are linearly independent. -/
theorem linearIndependent_coreProj {w : EuclideanSpace ℝ (Fin 2)}
    {a b : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : LinearIndependent ℝ ![a, b, ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)]) :
    LinearIndependent ℝ ![coreProj w a, coreProj w b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 : coreProj w (s • a + t • b) = coreProj w 0 := by
    rw [map_add, map_smul, map_smul, hst, map_zero]
  have h2 := sub_eq_smul_of_coreProj_eq h1
  rw [sub_zero] at h2
  have h3 := Fintype.linearIndependent_iff.1 h
    ![s, t, -((s • a + t • b).2 - (0 : EuclideanSpace ℝ (Fin 2) × ℝ).2)] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [neg_smul, ← h2]
    abel)
  exact ⟨h3 0, h3 1⟩

/-! ### Regular directions -/

/-- The identification of `ℝ² × ℝ` with Euclidean `3`-space, as a linear map. -/
def coreLift : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.1 0, q.1 1, q.2]
  map_add' q q' := by
    ext i
    fin_cases i <;> simp
  map_smul' r q := by
    ext i
    fin_cases i <;> simp

/-- The identification of `ℝ² × ℝ` with Euclidean `3`-space in coordinates. -/
theorem coreLift_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    coreLift q = !₂[q.1 0, q.1 1, q.2] := rfl

/-- The identification of `ℝ² × ℝ` with Euclidean `3`-space is injective. -/
theorem injective_coreLift : Function.Injective coreLift := by
  intro q q' h
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  simp only [coreLift_apply] at h0 h1 h2
  refine Prod.ext ?_ (by simpa using h2)
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- **A regular shear.**  For finitely many `C²` curves of `ℝ² × ℝ` there are arbitrarily small
vectors `w` of the plane such that the direction `(-w, 1)` is regular for the curves: it is
parallel to no nonzero velocity, two points of the curves on a line of this direction are
passed with velocities linearly independent together with the direction, and no line of this
direction meets the curves in three points. -/
theorem exists_regular_shear {ι : Type*} [Finite ι] {G : ι → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hG : ∀ κ, ContDiff ℝ 2 (G κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ (Fin 2), |w 0| + |w 1| < ε ∧ ‖w‖ < ε ∧
      (∀ κ t, deriv (G κ) t ≠ 0 → deriv (G κ) t ∉
        Submodule.span ℝ {((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)}) ∧
      (∀ κ l s t, ∀ r : ℝ, r ≠ 0 →
        G κ s - G l t = r • ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) →
        LinearIndependent ℝ ![deriv (G κ) s, deriv (G l) t,
          ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)]) ∧
      ∀ κ l μ s t u, ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → a + b ≠ 0 →
        G κ s - G l t = a • ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) →
        G l t - G μ u ≠ b • ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  classical
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  set L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap coreLift with hL
  have hLapp : ∀ q, L q = coreLift q := fun q => rfl
  have hLinj : Function.Injective L := injective_coreLift
  set γ : Fin N → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t => L (G (e.symm k) t) with hγ
  have hγc : ∀ k, ContDiff ℝ 2 (γ k) := fun k => L.contDiff.comp (hG _)
  have hγd : ∀ k t, deriv (γ k) t = L (deriv (G (e.symm k)) t) := fun k t =>
    (L.hasFDerivAt.comp_hasDerivAt t
      ((hG (e.symm k)).differentiable (by norm_num) t).hasDerivAt).deriv
  -- a regular direction near the vertical one
  set ε' : ℝ := min (ε / 8) (1 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min (by linarith) (by norm_num)
  obtain ⟨v, hvreg, hvdist⟩ := (Knot.RegularProjection.dense_regular_directions hγc).exists_dist_lt
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) hε'pos
  obtain ⟨hv1, hv2, hv3⟩ := hvreg
  rw [dist_eq_norm] at hvdist
  have hcoord : ∀ i, |(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - v) i| < ε' := fun i =>
    lt_of_le_of_lt (Knot.RegularProjection.abs_coord_le_norm _ i) hvdist
  have hv0 : |v 0| < ε' := by simpa using hcoord 0
  have hv1' : |v 1| < ε' := by simpa using hcoord 1
  have hv2' : |1 - v 2| < ε' := by simpa using hcoord 2
  have hε'2 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'8 : ε' ≤ ε / 8 := min_le_left _ _
  have hv2pos : 1 / 2 < v 2 := by
    have := (abs_lt.1 hv2').2
    linarith
  have hv2ne : v 2 ≠ 0 := by linarith
  set w : EuclideanSpace ℝ (Fin 2) := !₂[-(v 0 / v 2), -(v 1 / v 2)] with hw
  have hw0 : |w 0| < 2 * ε' := by
    show |(-(v 0 / v 2))| < 2 * ε'
    rw [abs_neg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < v 2), div_lt_iff₀ (by linarith)]
    nlinarith [abs_nonneg (v 0)]
  have hw1 : |w 1| < 2 * ε' := by
    show |(-(v 1 / v 2))| < 2 * ε'
    rw [abs_neg, abs_div, abs_of_pos (by linarith : (0 : ℝ) < v 2), div_lt_iff₀ (by linarith)]
    nlinarith [abs_nonneg (v 1)]
  -- the lift of the direction `(-w, 1)` is a multiple of `v`
  have hLν : L ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = (v 2)⁻¹ • v := by
    rw [hLapp, coreLift_apply]
    ext i
    fin_cases i
    · simp [hw, div_eq_inv_mul]
    · simp [hw, div_eq_inv_mul]
    · simp [hv2ne]
  have hinv : (v 2)⁻¹ ≠ 0 := inv_ne_zero hv2ne
  refine ⟨w, by linarith, ?_, fun κ t ht hmem => ?_, fun κ l s t r hr h => ?_,
    fun κ l μ s t u a b ha hb hab h h' => ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : Real.sqrt (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) ≤ Real.sqrt ((4 * ε') ^ 2) := by
      apply Real.sqrt_le_sqrt
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (w 0), abs_nonneg (w 1)]
    rw [Real.sqrt_sq (by linarith)] at h1
    linarith
  · -- no velocity is parallel to the direction
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    have h1 : deriv (γ (e κ)) t ≠ 0 := by
      rw [hγd, e.symm_apply_apply]
      exact fun h0 => ht (hLinj (by rw [h0, map_zero]))
    apply hv1 (e κ) t h1
    rw [hγd, e.symm_apply_apply, ← hr, map_smul, hLν, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · -- transversality
    have h1 : γ (e κ) s - γ (e l) t = (r * (v 2)⁻¹) • v := by
      simp only [hγ, e.symm_apply_apply]
      rw [← map_sub, h, map_smul, hLν, smul_smul]
    have h2 := hv2 (e κ) (e l) s t _ (mul_ne_zero hr hinv) h1
    rw [hγd, hγd, e.symm_apply_apply, e.symm_apply_apply] at h2
    have h3 : LinearIndependent ℝ ![L (deriv (G κ) s), L (deriv (G l) t),
        (v 2)⁻¹ • v] := (Knot.RegularProjection.linearIndependent_smul_third_iff hinv).2 h2
    rw [← hLν] at h3
    have h4 : (L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        ![deriv (G κ) s, deriv (G l) t, ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] =
        ![L (deriv (G κ) s), L (deriv (G l) t), L ((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] := by
      funext i
      fin_cases i <;> rfl
    refine LinearIndependent.of_comp
      (L : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ?_
    rw [h4]
    exact h3
  · -- no triple points
    have h1 : γ (e κ) s - γ (e l) t = (a * (v 2)⁻¹) • v := by
      simp only [hγ, e.symm_apply_apply]
      rw [← map_sub, h, map_smul, hLν, smul_smul]
    have h2 : γ (e l) t - γ (e μ) u = (b * (v 2)⁻¹) • v := by
      simp only [hγ, e.symm_apply_apply]
      rw [← map_sub, h', map_smul, hLν, smul_smul]
    refine hv3 (e κ) (e l) (e μ) s t u _ _ (mul_ne_zero ha hinv) (mul_ne_zero hb hinv) ?_ h1 h2
    rw [← add_mul]
    exact mul_ne_zero hab hinv

/-! ### The shadow of a sheared point -/

/-- The shadow of the point `(p, z)` after the cut-off shear along `w`: the point
`p + (z * χ p) • w` of the plane. -/
def shearedShadow (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (w : EuclideanSpace ℝ (Fin 2))
    (q : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  q.1 + (q.2 * χ q.1) • w

variable {χ : EuclideanSpace ℝ (Fin 2) → ℝ} {w : EuclideanSpace ℝ (Fin 2)}

/-- Where the cut-off is `1` the sheared shadow is the projection along `(-w, 1)`. -/
theorem shearedShadow_of_eq_one {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : χ q.1 = 1) :
    shearedShadow χ w q = coreProj w q := by
  rw [shearedShadow, h, mul_one, coreProj_apply]

/-- Where the cut-off vanishes the sheared shadow is the shadow. -/
theorem shearedShadow_of_eq_zero {q : EuclideanSpace ℝ (Fin 2) × ℝ} (h : χ q.1 = 0) :
    shearedShadow χ w q = q.1 := by
  rw [shearedShadow, h, mul_zero, zero_smul, add_zero]

/-- The sheared shadow of a smooth curve is smooth. -/
theorem contDiff_shearedShadow (hχ : ContDiff ℝ ∞ χ) {G : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ fun τ => shearedShadow χ w (G τ) := by
  unfold shearedShadow
  exact (contDiff_fst.comp hG).add
    (((contDiff_snd.comp hG).mul (hχ.comp (contDiff_fst.comp hG))).fun_smul contDiff_const)

/-- Where the cut-off function is `1` along a curve, the velocity of its sheared shadow is the
projection of its velocity. -/
theorem deriv_shearedShadow {G : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {τ : ℝ}
    (hG : DifferentiableAt ℝ G τ) (hχ : ∀ᶠ τ' in 𝓝 τ, χ (G τ').1 = 1) :
    deriv (fun τ => shearedShadow χ w (G τ)) τ = coreProj w (deriv G τ) := by
  have h1 : (fun τ => shearedShadow χ w (G τ)) =ᶠ[𝓝 τ] fun τ => coreProj w (G τ) := by
    filter_upwards [hχ] with τ' hτ'
    exact shearedShadow_of_eq_one hτ'
  rw [h1.deriv_eq]
  exact ((coreProj w).hasFDerivAt.comp_hasDerivAt τ hG.hasDerivAt).deriv

/-- The projection along `(-w, 1)` of a vector which is not a multiple of `(-w, 1)` is not
zero. -/
theorem coreProj_ne_zero {d : EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : d ∉ Submodule.span ℝ {((-w, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)}) :
    coreProj w d ≠ 0 := by
  intro h0
  apply h
  have h1 : coreProj w d = coreProj w 0 := by rw [h0, map_zero]
  have h2 := sub_eq_smul_of_coreProj_eq h1
  rw [sub_zero] at h2
  rw [h2]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-! ### Collar lines in plane coordinates -/

/-- The point of the plane at the distance `u` from the side `k` on the collar line over the
point `t` of that side. -/
def collarPlane (k : Fin 3) (t u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (collarPoint k t u)

/-- The barycentric coordinates of a point of a collar line. -/
theorem planeToTriangle_collarPlane (k : Fin 3) (t u : ℝ) :
    planeToTriangle (collarPlane k t u) = collarPoint k t u := by
  funext i
  fin_cases k <;> fin_cases i <;>
    simp [collarPlane, triangleToPlane, planeToTriangle, collarPoint]
  all_goals ring

/-- The direction of the collar lines of the side `k`. -/
def collarDir (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  collarPlane k 0 1 - collarPlane k 0 0

/-- A collar line is a straight line, run at unit speed in the distance from the side. -/
theorem collarPlane_eq_add_smul (k : Fin 3) (t u : ℝ) :
    collarPlane k t u = collarPlane k t 0 + u • collarDir k := by
  ext i
  fin_cases k <;> fin_cases i <;>
    simp [collarPlane, collarDir, triangleToPlane, collarPoint]
  all_goals ring

/-- The direction of a collar line is not zero. -/
theorem collarDir_ne_zero (k : Fin 3) : collarDir k ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  fin_cases k <;> simp [collarPlane, collarDir, triangleToPlane, collarPoint] at h0 h1

/-- A displaced point near the side `k` on a collar line of that side is different from a
displaced point far from that side. -/
theorem collarPlane_add_ne_of_lt {k : Fin 3} {t u d η s s' : ℝ}
    {Y : EuclideanSpace ℝ (Fin 2)} (hu : u < d) (hs : |s| * (|w 0| + |w 1|) ≤ η)
    (hs' : |s'| * (|w 0| + |w 1|) ≤ η) (hY : d + 2 * η < planeToTriangle Y (k + 2)) :
    collarPlane k t u + s • w ≠ Y + s' • w := by
  intro h
  have h1 := abs_planeToTriangle_add_smul_sub_le (collarPlane k t u) w hs (k + 2)
  have h2 := abs_planeToTriangle_add_smul_sub_le Y w hs' (k + 2)
  rw [h, planeToTriangle_collarPlane, collarPoint_add_two] at h1
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  linarith

/-- Displaced points of two collar lines of one side over two points of the side which are far
from each other are different. -/
theorem collarPlane_add_ne_of_ne {k : Fin 3} {t t' u u' η s s' : ℝ}
    (ht : 2 * η < |t - t'|) (hs : |s| * (|w 0| + |w 1|) ≤ η)
    (hs' : |s'| * (|w 0| + |w 1|) ≤ η) :
    collarPlane k t u + s • w ≠ collarPlane k t' u' + s' • w := by
  intro h
  have h1 := abs_planeToTriangle_add_smul_sub_le (collarPlane k t u) w hs k
  have h2 := abs_planeToTriangle_add_smul_sub_le (collarPlane k t' u') w hs' k
  rw [h, planeToTriangle_collarPlane, collarPoint_self] at h1
  rw [planeToTriangle_collarPlane, collarPoint_self] at h2
  have h3 := abs_le.1 h1
  have h4 := abs_le.1 h2
  rcases lt_abs.1 ht with h6 | h6 <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- For a small vector `w` the sheared shadows of two points of the same height are different
if the points are. -/
theorem eq_of_shearedShadow_eq {K : NNReal} {B h : ℝ} (hχ : LipschitzWith K χ) (hh : |h| ≤ B)
    (hw : B * K * ‖w‖ < 1) {p p' : EuclideanSpace ℝ (Fin 2)}
    (hpp : shearedShadow χ w (p, h) = shearedShadow χ w (p', h)) : p = p' := by
  have h1 := injective_coreShear (χ := χ) (ζ := fun _ => h) (w := w) hχ (fun _ => hh) hw 1
  have h2 : coreShear χ (fun _ => h) w (1, (p, (0 : ℝ))) =
      coreShear χ (fun _ => h) w (1, (p', (0 : ℝ))) := by
    simp only [coreShear, Real.smoothTransition.one, one_mul]
    exact congrArg (fun x => (x, (0 : ℝ))) hpp
  exact congrArg Prod.fst (h1 h2)

/-- For a small vector `w` the sheared shadow of a collar line of constant height, run at a
nonzero constant speed, has a nonzero velocity. -/
theorem deriv_shearedShadow_collarPlane_ne_zero {K : NNReal} {B h : ℝ}
    (hχd : Differentiable ℝ χ) (hχ : LipschitzWith K χ) (hh : |h| ≤ B)
    (hw : B * K * ‖w‖ < 1) (k : Fin 3) (t : ℝ) {a : ℝ} (ha : a ≠ 0) (b τ : ℝ) :
    deriv (fun τ => shearedShadow χ w (collarPlane k t (a * τ + b), h)) τ ≠ 0 := by
  set e : EuclideanSpace ℝ (Fin 2) := a • collarDir k with he
  have he0 : e ≠ 0 := smul_ne_zero ha (collarDir_ne_zero k)
  have h1 : HasDerivAt (fun τ => collarPlane k t (a * τ + b)) e τ := by
    have h2 : (fun τ => collarPlane k t (a * τ + b)) =
        fun τ => collarPlane k t 0 + (a * τ + b) • collarDir k :=
      funext fun τ => collarPlane_eq_add_smul k t _
    rw [h2]
    have h3 : HasDerivAt (fun τ : ℝ => a * τ + b) a τ := by
      simpa using ((hasDerivAt_id τ).const_mul a).add_const b
    exact (h3.smul_const (collarDir k)).const_add _
  have h4 : HasDerivAt (fun τ => χ (collarPlane k t (a * τ + b)))
      (fderiv ℝ χ (collarPlane k t (a * τ + b)) e) τ :=
    (hχd _).hasFDerivAt.comp_hasDerivAt τ h1
  have h5 : HasDerivAt (fun τ => shearedShadow χ w (collarPlane k t (a * τ + b), h))
      (e + (h * fderiv ℝ χ (collarPlane k t (a * τ + b)) e) • w) τ := by
    unfold shearedShadow
    exact h1.add ((h4.const_mul h).smul_const w)
  rw [h5.deriv]
  intro h0
  have h6 : e = -((h * fderiv ℝ χ (collarPlane k t (a * τ + b)) e) • w) :=
    eq_neg_of_add_eq_zero_left h0
  have h7 : ‖fderiv ℝ χ (collarPlane k t (a * τ + b)) e‖ ≤ K * ‖e‖ :=
    ((fderiv ℝ χ _).le_opNorm e).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hχ) (norm_nonneg _))
  have hB : 0 ≤ B := (abs_nonneg _).trans hh
  have h8 : ‖e‖ ≤ B * K * ‖w‖ * ‖e‖ := by
    calc ‖e‖ = |h| * ‖fderiv ℝ χ (collarPlane k t (a * τ + b)) e‖ * ‖w‖ := by
          conv_lhs => rw [h6]
          rw [norm_neg, norm_smul, norm_mul, Real.norm_eq_abs]
      _ ≤ B * (K * ‖e‖) * ‖w‖ := by gcongr
      _ = B * K * ‖w‖ * ‖e‖ := by ring
  have hpos : 0 < ‖e‖ := norm_pos_iff.2 he0
  nlinarith

end Skein
