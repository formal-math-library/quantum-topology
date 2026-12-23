/-
The one-tetrahedron H-triangulation of the 3-sphere with the trefoil.
-/
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.QuantumTeichmuller.ConeSign
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.Orientation
import Canon.QuantumTeichmuller.KnotTriangulations

/-!
# The H-triangulation of the trefoil

A positive tetrahedron whose side opposite to `i` is glued to the side opposite to `3 - i` is a
one-vertex H-triangulation of the 3-sphere and a trefoil, the edge `03` being the knot.

## Main definitions

* `QuantumTeichmuller.TrefoilSphere.trefoilKnot`: the trefoil `(√3/2 e(2a), 1/2 e(3a))`.

## Main results

* `QuantumTeichmuller.OrderedTriangulation.isOneVertexHTriangulation_trefoilKnot`: the
  H-triangulation.
-/

open TuraevViro
open Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace QuantumTeichmuller

namespace TrefoilSphere

/-- The curve of the trefoil in `ℝ⁴`. -/
def trefoilCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.sqrt 3 / 2 * Real.cos (2 * t), Real.sqrt 3 / 2 * Real.sin (2 * t),
    1 / 2 * Real.cos (3 * t), 1 / 2 * Real.sin (3 * t)]

theorem trefoilCurve_mem (t : ℝ) :
    trefoilCurve t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have h : ‖trefoilCurve t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [trefoilCurve, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
    linear_combination (3 / 4 : ℝ) * Real.cos_sq_add_sin_sq (2 * t) +
      (1 / 4 : ℝ) * Real.cos_sq_add_sin_sq (3 * t)
  simpa [pow_eq_one_iff_of_nonneg] using h

theorem contDiff_trefoilCurve : ContDiff ℝ ∞ trefoilCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;> simp [trefoilCurve] <;> fun_prop

theorem deriv_trefoilCurve_ne_zero (t : ℝ) : deriv trefoilCurve t ≠ 0 := by
  intro h
  have hd := (contDiff_trefoilCurve.differentiable (by simp) t).hasDerivAt
  rw [h] at hd
  have h2 := (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt t hd
  have h3 := (EuclideanSpace.proj (3 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).hasFDerivAt
    |>.comp_hasDerivAt t hd
  have k2 := ((((hasDerivAt_id t).const_mul (3 : ℝ)).cos).const_mul (1 / 2 : ℝ))
  have k3 := ((((hasDerivAt_id t).const_mul (3 : ℝ)).sin).const_mul (1 / 2 : ℝ))
  have a := h2.unique (k2.congr_of_eventuallyEq (.of_eq (funext fun s => by simp [trefoilCurve])))
  have b := h3.unique (k3.congr_of_eventuallyEq (.of_eq (funext fun s => by simp [trefoilCurve])))
  simp at a b
  have := Real.cos_sq_add_sin_sq (3 * t)
  simp [a, b] at this

/-- The trefoil `(√3/2 e(2a), 1/2 e(3a))` in the 3-sphere. -/
def trefoilKnot : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ t := ⟨trefoilCurve t, trefoilCurve_mem t⟩
  contMDiff' _ :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    Manifold.contMDiff_sphere_of_contDiff contDiff_trefoilCurve trefoilCurve_mem
  periodic' _ t := Subtype.ext <| by
    simp only [trefoilCurve]
    rw [show 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) by push_cast; ring,
      show 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_nat_mul_two_pi]
  mfderiv_ne_zero' _ t :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero
    ((Manifold.contMDiff_sphere_of_contDiff contDiff_trefoilCurve
        trefoilCurve_mem).mdifferentiableAt
      (by simp))
    (deriv_trefoilCurve_ne_zero t)
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have hc (l : Fin 4) := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v l)
      (congrArg Subtype.val h)
    have c2 := hc 0; have s2 := hc 1; have c3 := hc 2; have s3 := hc 3
    simp [trefoilCurve] at c2 s2 c3 s3
    have hπ := Real.pi_pos
    have e2 : turn (2 * s / (2 * Real.pi)) = turn (2 * t / (2 * Real.pi)) :=
      Complex.ext (by rw [turn_re, turn_re, mul_div_cancel₀ _ (by positivity),
          mul_div_cancel₀ _ (by positivity)]; exact c2)
        (by rw [turn_im, turn_im, mul_div_cancel₀ _ (by positivity),
          mul_div_cancel₀ _ (by positivity)]; exact s2)
    have e3 : turn (3 * s / (2 * Real.pi)) = turn (3 * t / (2 * Real.pi)) :=
      Complex.ext (by rw [turn_re, turn_re, mul_div_cancel₀ _ (by positivity),
          mul_div_cancel₀ _ (by positivity)]; exact c3)
        (by rw [turn_im, turn_im, mul_div_cancel₀ _ (by positivity),
          mul_div_cancel₀ _ (by positivity)]; exact s3)
    obtain ⟨m, hm⟩ := turn_eq_iff.1 e2
    obtain ⟨n, hn⟩ := turn_eq_iff.1 e3
    refine ⟨n - m, ?_⟩
    field_simp at hm hn
    push_cast
    linarith

/-- The point of the edge from `0` to `3` at `a`. -/
theorem image_edge {x : Point} (h1 : x.1 1 = 0) (h2 : x.1 2 = 0) :
    image x = trefoilCurve (2 * Real.pi * x.1 3) := by
  have hs := sum_point x
  have hp : prism x.1 = std 1 0 := by
    funext i; fin_cases i <;> simp [prism, std, h1, h2]; linarith
  obtain ⟨-, ha, -⟩ := std_values (ρ := 1) one_pos (le_refl (0 : ℝ)) zero_le_one
  have hw : wPart (prism x.1) (height x.1) = (1 / 2 : ℝ) * turn (3 * x.1 3) := by
    rw [wPart, hp, ha, rad_std_one, show height x.1 = 3 * x.1 3 by simp [height, h1, h2]]
    simp [turn]
    ring
  have hz : zPart (prism x.1) (height x.1) = (Real.sqrt 3 / 2 : ℝ) * turn (2 * x.1 3) := by
    rw [zPart, hw, hp, ha, norm_mul, norm_turn, Complex.norm_real,
      show height x.1 = 3 * x.1 3 by simp [height, h1, h2]]
    have hr : Real.sqrt (1 - (‖(1 / 2 : ℝ)‖ * 1) ^ 2) = Real.sqrt 3 / 2 := by
      rw [show 1 - (‖(1 / 2 : ℝ)‖ * 1) ^ 2 = 3 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [hr, show (0 : ℝ) / 3 + 2 * (3 * x.1 3) / 3 = 2 * x.1 3 by ring]
  ext i
  fin_cases i <;>
    simp [image, spherePoint, trefoilCurve, hz, hw, turn_re, turn_im, mul_left_comm (2 : ℝ),
      mul_assoc, mul_comm (Real.pi)]

end TrefoilSphere

open TrefoilSphere

namespace OrderedTriangulation

/-- A positive tetrahedron with the side opposite to `i` glued to the side opposite to `3 - i` is
a one-vertex H-triangulation of the 3-sphere and the trefoil, with the edge `03` for the knot. -/
theorem isOneVertexHTriangulation_trefoilKnot (X : OrderedTriangulation) (t₀ : X.Tet)
    (ht : ∀ t, t = t₀) (hsign : X.sign t₀ = 1) (hp : ∀ i, X.partner (t₀, i) = (t₀, i.rev))
    (s : TetEdge) (hs : s.1 = {0, 3}) :
    X.IsOneVertexHTriangulation (Manifold.sphereOrientation 3) trefoilKnot (X.edge t₀ s) := by
  let φ : X.Tet ≃ triangulation.Tet :=
    ⟨fun _ => (), fun _ => t₀, fun t => (ht t).symm, fun _ => rfl⟩
  refine ⟨triangulation, φ, ⟨fun f => ?_, fun t => ?_⟩, fun _ _ h => h, card_vertex, ?_⟩
  · refine ⟨(hp _).trans (Prod.ext rfl ?_), ?_⟩
    · show ((side (f, false)).2).rev = (side (f, true)).2
      revert f; decide
    · show ∀ k : Fin 3, perm f ((side (f, false)).2.succAbove k) = (side (f, true)).2.succAbove k
      revert f; decide
  · obtain rfl := ht t
    rw [hsign, Units.val_one]
    exact exists_map_hasLocalSign
  ext p
  constructor
  · rintro ⟨t, s', x, he, hsupp, rfl⟩
    have key : s'.1 = {0, 3} := by
      let lab : X.Edge → Bool := Quot.lift (fun v => decide (v.2.1 = ({0, 3} : Finset (Fin 4))))
        (by
          rintro ⟨u, a⟩ ⟨u', a'⟩ ⟨i, j, k, -, -, h1, h2⟩
          obtain rfl := ht u
          rw [hp] at h2
          simp only at h1 h2 ⊢
          rw [h1, h2]
          clear h1 h2
          revert i j k; decide)
      have := congrArg lab he
      simp only [lab, edge] at this
      simpa [hs] using this
    have h1 := hsupp 1 (by rw [key]; decide)
    have h2 := hsupp 2 (by rw [key]; decide)
    refine Set.mem_iUnion.2 ⟨0, 2 * Real.pi * (x : Fin 4 → ℝ) 3, Subtype.ext ?_⟩
    exact (image_edge (x := x) h1 h2).symm
  · intro hpm
    obtain ⟨i, r, rfl⟩ := Set.mem_iUnion.1 hpm
    set a := Int.fract (r / (2 * Real.pi)) with ha
    let x : Point := point (1 - a) 0 0 a
      ⟨sub_nonneg.2 (Int.fract_lt_one _).le, le_rfl, le_rfl, Int.fract_nonneg _⟩ (by ring)
    refine ⟨t₀, s, x, rfl, fun b hb => ?_, Subtype.ext ?_⟩
    · rw [hs] at hb
      fin_cases b <;> simp_all [x, point]
    · show image x = trefoilCurve r
      rw [image_edge rfl rfl, show (x.1 3) = a from rfl]
      have hr : r = 2 * Real.pi * a + ⌊r / (2 * Real.pi)⌋ * (2 * Real.pi) := by
        rw [ha, Int.fract]; field_simp; ring
      conv_rhs => rw [hr]
      simp only [trefoilCurve]
      rw [mul_add 2, mul_add 3,
        show (2 : ℝ) * (⌊r / (2 * Real.pi)⌋ * (2 * Real.pi)) =
          ((2 * ⌊r / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        show (3 : ℝ) * (⌊r / (2 * Real.pi)⌋ * (2 * Real.pi)) =
          ((3 * ⌊r / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
        Real.sin_add_int_mul_two_pi]

end OrderedTriangulation

end QuantumTeichmuller

end
