/-
Rigidity of Euclidean triangle groups by the scale of the induced similarity.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TriangleRigidity.Embedding
import Mathlib.Analysis.Complex.Basic

/-!
# Euclidean triangles

For `1/p + 1/q + 1/r = 1` the triangle lies in the plane `ℂ`.  Lifting `z` to
`(z, 1, |z|² / 2)` turns the reflections in lines into those of a form on `ℂ × ℝ × ℝ` in which two
lifts pair to minus half the square of their distance, so the second vertex is the point of its
orbit nearest to the first.  An automorphism fixing the first cone and moving the second to a
conjugate is the conjugation by the dilation by the image of the second vertex, and this factor
and that of the inverse automorphism multiply to one and have modulus at least one.

## Main results

* `Manifold3.SeifertIsotopy.exists_euclidean_triangle`
* `Manifold3.SeifertIsotopy.exists_affine_of_cones`
* `Manifold3.SeifertIsotopy.exists_cone_powers_of_equiv`
-/

noncomputable section

namespace Manifold3.SeifertIsotopy

open NormalSurfaces.SeifertClass MirrorChamber Real
open scoped ComplexConjugate
open PolygonPlane (cycleCoxeter)

variable {α : Fin 3 → ℕ}

/-- The form of the Euclidean plane and a hyperbolic pair of coordinates. -/
def lightForm : LinearMap.BilinForm ℝ (ℂ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ
    (fun x y => x.1.re * y.1.re + x.1.im * y.1.im - (x.2.1 * y.2.2 + x.2.2 * y.2.1))
    (fun x y z => by simp; ring) (fun c x y => by simp; ring) (fun x y z => by simp; ring)
    (fun c x y => by simp; ring)

theorem lightForm_apply (x y : ℂ × ℝ × ℝ) : lightForm x y =
    x.1.re * y.1.re + x.1.im * y.1.im - (x.2.1 * y.2.2 + x.2.2 * y.2.1) :=
  rfl

/-- The point of the cone over a point of the plane. -/
def lightLift (z : ℂ) : ℂ × ℝ × ℝ :=
  (z, 1, Complex.normSq z / 2)

theorem lightLift_injective : Function.Injective lightLift := fun _ _ h => congrArg Prod.fst h

/-- Two lifts pair to minus half the square of their distance. -/
theorem lightForm_lightLift (z w : ℂ) :
    lightForm (lightLift z) (lightLift w) = -Complex.normSq (z - w) / 2 := by
  simp [lightForm_apply, lightLift, Complex.normSq_apply]
  ring

/-- The reflection in a line of the plane. -/
theorem reflect_lightLift {e : ℂ} (he : e.re ^ 2 + e.im ^ 2 = 1) (d : ℝ) (z : ℂ) :
    reflect lightForm (e, 0, d) (lightLift z) =
      lightLift (-e ^ 2 * conj z + 2 * (d : ℂ) * e) := by
  have h1 : (reflect lightForm (e, 0, d) (lightLift z)).1 = -e ^ 2 * conj z + 2 * (d : ℂ) * e := by
    apply Complex.ext <;> simp [reflect_apply, lightForm_apply, lightLift, pow_two]
    · linear_combination (-(z.re)) * he
    · linear_combination (-(z.im)) * he
  refine Prod.ext h1 (Prod.ext ?_ ?_)
  · simp [reflect_apply, lightLift]
  · show (reflect lightForm (e, 0, d) (lightLift z)).2.2 = Complex.normSq _ / 2
    rw [← h1]
    simp [reflect_apply, lightForm_apply, lightLift, Complex.normSq_apply]
    linear_combination (-(2 * (e.re * z.re + e.im * z.im - d) ^ 2)) * he

/-- **A Euclidean triangle** with the vertices `0` and `1`: a mirror system, the first cone a
rotation about `0` and the second one about `1`. -/
theorem exists_euclidean_triangle (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 = α 0 * α 1 * α 2) :
    ∃ (n : ZMod 3 → ℂ × ℝ × ℝ) (hn : IsMirrorSystem lightForm (triangleCoxeter hα) n) (μ ν : ℂ),
      lightForm (n 0) (lightLift 0) = 0 ∧ lightForm (n 1) (lightLift 0) = 0 ∧
      0 < lightForm (n 2) (lightLift 0) ∧ 0 < lightForm (n 0) (lightLift 1) ∧
      lightForm (n 1) (lightLift 1) = 0 ∧ lightForm (n 2) (lightLift 1) = 0 ∧
      μ ≠ 0 ∧ ν ≠ 0 ∧ ν ≠ 1 ∧
      (∀ z, hn.rep ((triangleCoxeter hα).simple 0 * (triangleCoxeter hα).simple 1) (lightLift z) =
          lightLift (μ * z)) ∧
      ∀ z, hn.rep ((triangleCoxeter hα).simple 1 * (triangleCoxeter hα).simple 2) (lightLift z) =
        lightLift (ν * z + (1 - ν)) := by
  have h : ∀ i, (0 : ℝ) < α i := fun i => by exact_mod_cast (by have := hα i; omega : 0 < α i)
  have hR : (α 1 : ℝ) * α 2 + α 0 * α 2 + α 0 * α 1 = α 0 * α 1 * α 2 := by exact_mod_cast hsum
  have h2 : ∀ i, π / α i ≤ π / 2 := fun i =>
    div_le_div_of_nonneg_left pi_pos.le two_pos (by exact_mod_cast hα i)
  set a := π / α 0 with ha
  set b := π / α 1 with hb
  set c := π / α 2 with hc
  have habc : a + b + c = π := by
    have := h 0
    have := h 1
    have := h 2
    rw [ha, hb, hc, show π / α 0 + π / α 1 + π / α 2 =
      π * ((α 1 * α 2 + α 0 * α 2 + α 0 * α 1) / (α 0 * α 1 * α 2)) by field_simp, hR,
      div_self (by positivity), mul_one]
  have hsa : 0 < sin a := sin_pos_of_pos_of_lt_pi (div_pos pi_pos (h 0))
    (by linarith [pi_pos, h2 0])
  have hsb : 0 < sin b := sin_pos_of_pos_of_lt_pi (div_pos pi_pos (h 1))
    (by linarith [pi_pos, h2 1])
  set u : ℂ := ⟨sin a, -cos a⟩
  set v : ℂ := ⟨-sin b, -cos b⟩
  have hu : u.re ^ 2 + u.im ^ 2 = 1 := by simp [u]
  have hv : v.re ^ 2 + v.im ^ 2 = 1 := by simp [v]
  let n : ZMod 3 → ℂ × ℝ × ℝ := fun i =>
    if i = 0 then (u, 0, 0) else if i = 1 then (Complex.I, 0, 0) else (v, 0, -sin b)
  have e0 : n 0 = (u, 0, 0) := rfl
  have e1 : n 1 = (Complex.I, 0, 0) := rfl
  have e2 : n 2 = (v, 0, -sin b) := rfl
  have hunit : ∀ i, lightForm (n i) (n i) = 1 := by
    intro i
    rcases zmod_three_cases i with rfl | rfl | rfl
    · rw [e0, lightForm_apply]; simp only [mul_zero, add_zero, sub_zero]; linear_combination hu
    · simp [e1, lightForm_apply]
    · rw [e2, lightForm_apply]
      simp only [zero_mul, mul_zero, add_zero, sub_zero]
      linear_combination hv
  have h20 : lightForm (n 2) (n 0) = -cos c := by
    rw [show c = π - (a + b) by linarith, cos_pi_sub, neg_neg, cos_add]
    simp [e0, e2, u, v, lightForm_apply]
    ring
  have hn : IsMirrorSystem lightForm (triangleCoxeter hα) n :=
    isMirrorSystem_triangle hα n (fun x y => by simp only [lightForm_apply]; ring) hunit
      (by simp [e0, e1, u, lightForm_apply, a]) (by simp [e1, e2, v, lightForm_apply, b]) h20
  have hI : ∀ z, reflect lightForm (n 1) (lightLift z) = lightLift (conj z) := fun z => by
    rw [e1, reflect_lightLift (by simp)]
    simp [Complex.I_sq]
  refine ⟨n, hn, -u ^ 2, -conj v ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun z => ?_,
    fun z => ?_⟩
  · simp [e0, lightLift, lightForm_apply]
  · simp [e1, lightLift, lightForm_apply]
  · simpa [e2, lightLift, lightForm_apply] using hsb
  · simpa [e0, u, lightLift, lightForm_apply] using hsa
  · simp [e1, lightLift, lightForm_apply]
  · simp [e2, v, lightLift, lightForm_apply]
  · refine neg_ne_zero.2 (pow_ne_zero _ fun e => ?_)
    simp [e] at hu
  · refine neg_ne_zero.2 (pow_ne_zero _ fun e => ?_)
    have e' := congrArg conj e
    simp at e'
    simp [e'] at hv
  · intro e
    have e' := congrArg Complex.re e
    simp [v, pow_two] at e'
    nlinarith [sin_sq_add_cos_sq b]
  · rw [map_mul, Module.End.mul_apply, hn.rep_simple, hn.rep_simple, hI, e0,
      reflect_lightLift hu]
    simp
  · rw [map_mul, Module.End.mul_apply, hn.rep_simple, hn.rep_simple, e2, reflect_lightLift hv, hI]
    congr 1
    have hvv : conj v * v = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply]
      exact_mod_cast (by linear_combination hv : v.re * v.re + v.im * v.im = 1)
    have hre : ((-sin b : ℝ) : ℂ) * 2 = v + conj v := by
      rw [Complex.add_conj]
      show _ = ((2 * -sin b : ℝ) : ℂ)
      push_cast
      ring
    simp only [map_add, map_mul, map_neg, map_pow, Complex.conj_conj, Complex.conj_ofReal,
      map_ofNat]
    linear_combination conj v * hre + hvv

/-- A conjugate of an affine map by an affine map. -/
theorem rep_conj_lightLift {hα : ∀ i, 2 ≤ α i} {n : ZMod 3 → ℂ × ℝ × ℝ}
    (hn : IsMirrorSystem lightForm (triangleCoxeter hα) n)
        {j : OrbifoldGroup true 0 α →* (triangleCoxeter hα).Group} {g k : OrbifoldGroup true 0 α}
            {μ τ ν σ : ℂ} (hμ : μ ≠ 0)
    (hg : ∀ z, hn.rep (j g) (lightLift z) = lightLift (μ * z + τ))
    (hk : ∀ z, hn.rep (j k) (lightLift z) = lightLift (ν * z + σ)) (z : ℂ) :
    hn.rep (j (g * k * g⁻¹)) (lightLift z) = lightLift (ν * z + (μ * σ + (1 - ν) * τ)) := by
  have hz : lightLift z = hn.rep (j g) (lightLift (μ⁻¹ * (z - τ))) := by
    rw [hg, mul_inv_cancel_left₀ hμ, sub_add_cancel]
  rw [map_mul j, map_mul, Module.End.mul_apply, hz, ← Module.End.mul_apply (hn.rep (j g⁻¹)),
    ← map_mul, ← map_mul j, inv_mul_cancel, map_one, map_one, Module.End.one_apply, map_mul j,
    map_mul, Module.End.mul_apply, hk, hg]
  congr 1
  field_simp
  ring

/-- An endomorphism that keeps the rotation about `0` and moves the centre of the second one to
`l` acts on translation parts by the factor `l`. -/
theorem exists_affine_of_cones {hα : ∀ i, 2 ≤ α i} {n : ZMod 3 → ℂ × ℝ × ℝ}
    (hn : IsMirrorSystem lightForm (triangleCoxeter hα) n)
        {j : OrbifoldGroup true 0 α →* (triangleCoxeter hα).Group}
            {f : OrbifoldGroup true 0 α →* OrbifoldGroup true 0 α} {μ ν l : ℂ} (hμ : μ ≠ 0)
                (hν : ν ≠ 0)
    (h0 : ∀ z, hn.rep (j (triangleCone α 0)) (lightLift z) = lightLift (μ * z))
    (h1 : ∀ z, hn.rep (j (triangleCone α 1)) (lightLift z) = lightLift (ν * z + (1 - ν)))
    (f0 : ∀ z, hn.rep (j (f (triangleCone α 0))) (lightLift z) = lightLift (μ * z))
    (f1 : ∀ z, hn.rep (j (f (triangleCone α 1))) (lightLift z) = lightLift (ν * z + l * (1 - ν)))
        (g : OrbifoldGroup true 0 α) :
    ∃ m t : ℂ, m ≠ 0 ∧ (∀ z, hn.rep (j g) (lightLift z) = lightLift (m * z + t)) ∧
      ∀ z, hn.rep (j (f g)) (lightLift z) = lightLift (m * z + l * t) := by
  have hg : g ∈ Subgroup.closure {(triangleCone α 0), (triangleCone α 1)} := by
    rw [triangle_closure_eq_top]
    exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨μ, 0, hμ, fun z => by rw [h0, add_zero], fun z => by rw [f0, mul_zero, add_zero]⟩
    · exact ⟨ν, 1 - ν, hν, h1, f1⟩
  | one => exact ⟨1, 0, one_ne_zero, fun z => by simp, fun z => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, t, hm, a, a'⟩ := hx
    obtain ⟨m', t', hm', b, b'⟩ := hy
    refine ⟨m * m', m * t' + t, mul_ne_zero hm hm', fun z => ?_, fun z => ?_⟩
    · rw [map_mul, map_mul, Module.End.mul_apply, b, a]
      ring_nf
    · rw [map_mul, map_mul, map_mul, Module.End.mul_apply, b', a']
      ring_nf
  | inv x _ hx =>
    obtain ⟨m, t, hm, a, a'⟩ := hx
    refine ⟨m⁻¹, -(m⁻¹ * t), inv_ne_zero hm, fun z => ?_, fun z => ?_⟩
    · have hz : lightLift z = hn.rep (j x) (lightLift (m⁻¹ * z + -(m⁻¹ * t))) := by
        rw [a]
        congr 1
        field_simp
        ring
      rw [hz, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        Module.End.one_apply]
    · have hz : lightLift z = hn.rep (j (f x)) (lightLift (m⁻¹ * z + l * -(m⁻¹ * t))) := by
        rw [a']
        congr 1
        field_simp
        ring
      rw [map_inv f, hz, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one,
        map_one, Module.End.one_apply]

/-- **Rigidity of Euclidean triangles.**  An automorphism that fixes the first cone moves the
second to a conjugate by a power of the first. -/
theorem exists_cone_powers_of_equiv (hα : ∀ i, 2 ≤ α i)
    (hsum : α 1 * α 2 + α 0 * α 2 + α 0 * α 1 = α 0 * α 1 * α 2)
    (ψ : OrbifoldGroup true 0 α ≃* OrbifoldGroup true 0 α)
    (hψ0 : ψ (triangleCone α 0) = (triangleCone α 0)) {h : OrbifoldGroup true 0 α}
    (hψ1 : ψ (triangleCone α 1) = h * (triangleCone α 1) * h⁻¹) :
    ∃ i k : ℤ, h = (triangleCone α 0) ^ i * (triangleCone α 1) ^ k := by
  obtain ⟨n, hn, μ, ν, hP0, hP1, hP2, hQ0, hQ1, hQ2, hμ, hν, hν1, hx, hy⟩ :=
    exists_euclidean_triangle hα hsum
  obtain ⟨j, hj, hj0, hj1⟩ := exists_triangle_embedding hα
  have h0 : ∀ z, hn.rep (j (triangleCone α 0)) (lightLift z) = lightLift (μ * z) := by
    rw [hj0]; exact hx
  have h1 : ∀ z, hn.rep (j (triangleCone α 1)) (lightLift z) = lightLift (ν * z + (1 - ν)) := by
    rw [hj1]; exact hy
  -- every element is an affine map
  have haff : ∀ g, ∃ m t : ℂ, m ≠ 0 ∧
      ∀ z, hn.rep (j g) (lightLift z) = lightLift (m * z + t) := fun g => by
    obtain ⟨m, t, hm, ht, -⟩ := exists_affine_of_cones hn
        (f := MonoidHom.id (OrbifoldGroup true 0 α)) (l := 1) hμ hν
      h0 h1 h0 (fun z => by rw [MonoidHom.id_apply, h1, one_mul]) g
    exact ⟨m, t, hm, ht⟩
  -- the factor of an element: the image of the second vertex
  have hfactor : ∀ k, ∃ l : ℂ,
      (∀ z, hn.rep (j (k * (triangleCone α 1) * k⁻¹)) (lightLift z) = lightLift
          (ν * z + l * (1 - ν))) ∧
      1 ≤ Complex.normSq l ∧
          (Complex.normSq l = 1 → ∃ i m : ℤ, k = (triangleCone α 0) ^ i * (triangleCone α 1) ^ m) :=
              by
    intro k
    obtain ⟨m, t, hm, ht⟩ := haff k
    obtain ⟨hle, heq⟩ :=
      exists_cone_powers_of_pairing_eq hn hP0 hP1 hP2 hQ0 hQ1 hQ2 hj hj0 hj1 k
    rw [ht, mul_one, lightForm_lightLift, lightForm_lightLift, zero_sub, zero_sub,
      Complex.normSq_neg, Complex.normSq_neg, map_one] at hle heq
    refine ⟨m + t, fun z => ?_, by linarith, fun e => heq (by rw [e])⟩
    rw [rep_conj_lightLift hn hm ht h1]
    ring_nf
  obtain ⟨h', hh'⟩ : ∃ h', ψ.symm (triangleCone α 1) = h' * (triangleCone α 1) * h'⁻¹ := by
    have e : IsConj (triangleCone α 1) (ψ.symm (triangleCone α 1)) := by
      refine IsConj.symm ?_
      have := MonoidHom.map_isConj ψ.symm.toMonoidHom (isConj_iff.2 ⟨h, hψ1.symm⟩)
      simpa using this
    obtain ⟨g, hg⟩ := isConj_iff.1 e
    exact ⟨g, hg.symm⟩
  obtain ⟨l, hl, hl1, hleq⟩ := hfactor h
  obtain ⟨l', hl', hl1', -⟩ := hfactor h'
  obtain ⟨m, t, -, ha, ha'⟩ := exists_affine_of_cones hn (f := ψ.toMonoidHom) hμ hν h0 h1
    (fun z => by rw [MulEquiv.coe_toMonoidHom, hψ0, h0])
    (fun z => by rw [MulEquiv.coe_toMonoidHom, hψ1]; exact hl z) (ψ.symm (triangleCone α 1))
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at ha'
  -- compare the affine maps of the second cone
  have e₀ := fun z => lightLift_injective ((ha z).symm.trans (by rw [hh']; exact hl' z))
  have e₁ := fun z => lightLift_injective ((ha' z).symm.trans (h1 z))
  have et : t = l' * (1 - ν) := by simpa using e₀ 0
  have et' : l * t = 1 - ν := by simpa using e₁ 0
  have hll : l * l' = 1 := by
    rw [et, ← mul_assoc] at et'
    exact (mul_eq_right₀ (sub_ne_zero.2 hν1.symm)).1 et'
  have hprod : Complex.normSq l * Complex.normSq l' = 1 := by
    rw [← map_mul, hll, map_one]
  exact hleq (le_antisymm (by nlinarith) hl1)

end Manifold3.SeifertIsotopy

end
