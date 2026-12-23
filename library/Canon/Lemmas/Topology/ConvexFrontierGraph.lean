/-
Near a frontier point, a planar convex body lies above the graph of a continuous function.
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Complex.Basic

/-!
# A planar convex body near a frontier point

Let `C` be a closed convex subset of the plane with an interior point and let `p` be a point of
`C` outside the interior.  An orientation-preserving similarity taking `p` to `0` and an interior
point to `i` shows `C` near `p` as the region on and above the graph of a continuous function,
with the interior strictly above the graph.

## Main results

* `Convex.exists_frontier_graph`: the local description of a planar convex body.
-/

noncomputable section

open Set Metric Topology

namespace Convex

/-- **A planar convex body is a supergraph near each frontier point.** -/
theorem exists_frontier_graph {C : Set ℂ} (hC : Convex ℝ C) (hcl : IsClosed C)
    (hne : (interior C).Nonempty) {p : ℂ} (hp : p ∈ C) (hpi : p ∉ interior C) :
    ∃ (α : ℂ) (δ : ℝ) (f : ℝ → ℝ), α ≠ 0 ∧ 0 < δ ∧ Continuous f ∧ f 0 = 0 ∧
      ∀ w : ℂ, |w.re| < δ → |w.im| < δ →
        (p + w / α ∈ C ↔ f w.re ≤ w.im) ∧ (p + w / α ∈ interior C ↔ f w.re < w.im) := by
  obtain ⟨q, hq⟩ := hne
  have hqp : q - p ≠ 0 := sub_ne_zero.2 fun e => hpi (e ▸ hq)
  let α : ℂ := Complex.I / (q - p)
  have hα : α ≠ 0 := div_ne_zero Complex.I_ne_zero hqp
  let e : ℂ ≃ₜ ℂ := (Homeomorph.mulRight₀ α⁻¹ (inv_ne_zero hα)).trans (Homeomorph.addLeft p)
  have he : ∀ w, e w = p + w / α := fun w => by
    simp [e, div_eq_mul_inv]
  let D : Set ℂ := e ⁻¹' C
  have hDi : interior D = e ⁻¹' interior C := (e.preimage_interior C).symm
  have hDc : IsClosed D := hcl.preimage e.continuous
  have hmid : ∀ (a b : ℝ) (x y : ℂ), a + b = 1 → e (a • x + b • y) = a • e x + b • e y := by
    intro a b x y hab
    simp only [he, Complex.real_smul]
    have : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination (-p) * this
  have hD : Convex ℝ D := fun x hx y hy a b ha hb hab => by
    show e (a • x + b • y) ∈ C
    rw [hmid a b x y hab]
    exact hC hx hy ha hb hab
  have h0 : (0 : ℂ) ∈ D := by
    show e 0 ∈ C
    rwa [he, zero_div, add_zero]
  have h0i : (0 : ℂ) ∉ interior D := by
    rw [hDi, mem_preimage, he, zero_div, add_zero]
    exact hpi
  have hI : Complex.I ∈ interior D := by
    rw [hDi, mem_preimage, he]
    simpa [α, div_div_cancel₀ Complex.I_ne_zero] using hq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior Complex.I hI
  -- points at height one
  have hone : ∀ u : ℝ, |u| < r → (⟨u, 1⟩ : ℂ) ∈ interior D := fun u hu => hball (by
    have e1 : (⟨u, 1⟩ : ℂ) - Complex.I = (u : ℂ) := by apply Complex.ext <;> simp
    rw [mem_ball, dist_eq_norm, e1, Complex.norm_real]
    exact hu)
  -- nothing of the body lies below zero on the axis
  have hneg : ∀ v : ℝ, (⟨0, v⟩ : ℂ) ∈ D → 0 ≤ v := by
    intro v hv
    by_contra hv0
    have hv0' : v < 0 := not_le.1 hv0
    refine h0i ?_
    have e1 : ((-v / (1 - v) : ℝ)) • Complex.I + ((1 / (1 - v) : ℝ)) • (⟨0, v⟩ : ℂ) = 0 := by
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, mul_zero, mul_one, add_zero]
      field_simp
      ring
    rw [← e1]
    exact hD.combo_interior_self_mem_interior hI hv (div_pos (by linarith) (by linarith))
      (div_nonneg zero_le_one (by linarith)) (by rw [← add_div, div_eq_one_iff_eq (by linarith)]; ring)
  let S : ℝ → Set ℝ := fun u => {v | (⟨u, v⟩ : ℂ) ∈ D}
  have hbdd : ∀ u, |u| < r → ∀ v ∈ S u, -1 ≤ v := by
    intro u hu v hv
    have e1 : (⟨0, (v + 1) / 2⟩ : ℂ) = (1 / 2 : ℝ) • (⟨u, v⟩ : ℂ) + (1 / 2 : ℝ) • ⟨-u, 1⟩ := by
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring
    have := hneg ((v + 1) / 2) (by
      rw [e1]
      exact hD hv (interior_subset (hone (-u) (by rwa [abs_neg]))) (by norm_num) (by norm_num)
        (by norm_num))
    linarith
  have hSne : ∀ u, |u| < r → (1 : ℝ) ∈ S u := fun u hu =>
    (interior_subset (hone u hu) : (⟨u, 1⟩ : ℂ) ∈ D)
  have hSc : ∀ u, IsClosed (S u) := fun u => by
    have e1 : S u = (fun v : ℝ => (u : ℂ) + (v : ℂ) * Complex.I) ⁻¹' D := by
      ext v
      show (⟨u, v⟩ : ℂ) ∈ D ↔ (u : ℂ) + (v : ℂ) * Complex.I ∈ D
      rw [show (u : ℂ) + (v : ℂ) * Complex.I = ⟨u, v⟩ from Complex.re_add_im ⟨u, v⟩]
    rw [e1]
    exact hDc.preimage (by fun_prop)
  let g : ℝ → ℝ := fun u => sInf (S u)
  have hg : ∀ u, |u| < r → g u ∈ S u := fun u hu =>
    (hSc u).csInf_mem ⟨1, hSne u hu⟩ ⟨-1, hbdd u hu⟩
  have hgle : ∀ u, |u| < r → ∀ v ∈ S u, g u ≤ v := fun u hu v hv =>
    csInf_le ⟨-1, hbdd u hu⟩ hv
  have hconv : ConvexOn ℝ (Ioo (-r) r) g := by
    refine ⟨convex_Ioo _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : |a • x + b • y| < r := abs_lt.2 (convex_Ioo (-r) r hx hy ha hb hab)
    refine hgle _ hxy _ ?_
    show (⟨_, _⟩ : ℂ) ∈ D
    convert hD (hg x (abs_lt.2 hx)) (hg y (abs_lt.2 hy)) ha hb hab using 1
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hgc : ContinuousOn g (Ioo (-r) r) := hconv.continuousOn isOpen_Ioo
  have hr2 : -(r / 2) ≤ r / 2 := by linarith
  let f : ℝ → ℝ := fun u => g (projIcc (-(r / 2)) (r / 2) hr2 u)
  have hf : Continuous f := hgc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun u =>
      ⟨by linarith [(projIcc (-(r / 2)) (r / 2) hr2 u).2.1],
        by linarith [(projIcc (-(r / 2)) (r / 2) hr2 u).2.2]⟩
  have hfg : ∀ u, |u| < r / 2 → f u = g u := fun u hu => by
    obtain ⟨a, b⟩ := abs_lt.1 hu
    simp only [f]
    rw [projIcc_of_mem hr2 ⟨a.le, b.le⟩]
  have hg0 : g 0 = 0 := by
    have h00 : (0 : ℝ) ∈ S 0 := by
      show (⟨0, 0⟩ : ℂ) ∈ D
      exact h0
    exact le_antisymm (hgle 0 (by simpa using hr) 0 h00) (hneg _ (hg 0 (by simpa using hr)))
  have hf0 : f 0 = 0 := by rw [hfg 0 (by simpa using half_pos hr), hg0]
  refine ⟨α, min (r / 2) 1, f, hα, lt_min (half_pos hr) one_pos, hf, hf0, fun w hu hv => ?_⟩
  obtain ⟨u, v⟩ := w
  simp only at hu hv ⊢
  have hur : |u| < r := by linarith [min_le_left (r / 2) 1]
  have hv1 : v < 1 := (le_abs_self v).trans_lt (hv.trans_le (min_le_right _ _))
  rw [hfg u (hu.trans_le (min_le_left _ _)), ← he, ← mem_preimage, ← mem_preimage (f := e),
    ← hDi]
  have hup : ∀ v', g u ≤ v' → v' < 1 →
      (⟨u, v'⟩ : ℂ) ∈ D ∧ (g u < v' → (⟨u, v'⟩ : ℂ) ∈ interior D) := by
    intro v' h1 h2
    have hlt : 0 < 1 - g u := by linarith
    have e1 : (((v' - g u) / (1 - g u) : ℝ)) • (⟨u, 1⟩ : ℂ) + (((1 - v') / (1 - g u) : ℝ)) • ⟨u, g u⟩ =
        ⟨u, v'⟩ := by
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> field_simp <;> ring
    refine ⟨?_, fun h3 => ?_⟩ <;> rw [← e1]
    · exact hD (hSne u hur) (hg u hur) (div_nonneg (by linarith) hlt.le)
        (div_nonneg (by linarith) hlt.le) (by field_simp; ring)
    · exact hD.combo_interior_self_mem_interior (hone u hur) (hg u hur)
        (div_pos (by linarith) hlt) (div_nonneg (by linarith) hlt.le) (by field_simp; ring)
  refine ⟨⟨fun h => hgle u hur v h, fun h => (hup v h hv1).1⟩, ⟨fun h => ?_, fun h =>
    (hup v h.le hv1).2 h⟩⟩
  refine lt_of_le_of_ne (hgle u hur v (interior_subset h : (⟨u, v⟩ : ℂ) ∈ D)) fun heq => ?_
  obtain ⟨η, hη, hη'⟩ := Metric.isOpen_iff.1 isOpen_interior _ h
  have hlow : (⟨u, v - η / 2⟩ : ℂ) ∈ D := interior_subset (hη' (by
    have e2 : (⟨u, v - η / 2⟩ : ℂ) - ⟨u, v⟩ = ((-(η / 2) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [mem_ball, dist_eq_norm, e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hη)]
    linarith))
  linarith [hgle u hur (v - η / 2) hlow]

end Convex
