/-
The star operator of a form of degree two at a point.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.PairingBounds
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.StandardStar

/-!
# The star operator at a point

A star operator of a form `w` of degree two at a point is carried to the standard one by some
complex linear automorphism that carries `w` to the standard form.  The pairings
`ε_k top (f * st h)` are then a positive multiple of the sums of products of coefficients in that
frame, which gives its properties and bounds that are the same at all points.

## Main definitions and results

* `HodgeRiemann.Form.IsStarAt`: the property.
* `HodgeRiemann.Form.IsStarAt.exists_frame`: the pairing in a frame.
* `HodgeRiemann.Form.IsStarAt.mem_gr`, `HodgeRiemann.Form.IsStarAt.apply_apply`: degree, square.
-/

open Finset

noncomputable section

namespace HodgeRiemann

namespace Form

variable {d : ℕ}

/-- `st` is the star operator of `w`: a complex frame carries the pair to the standard one. -/
def IsStarAt (w : Form d) (st : Form d →ₗ[ℝ] Form d) : Prop :=
  ∃ g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ),
    pullback (g.toLinearMap.restrictScalars ℝ) w = standardForm d ∧
      ∀ f, pullback (g.toLinearMap.restrictScalars ℝ) (st f) =
        stdStar d (pullback (g.toLinearMap.restrictScalars ℝ) f)

theorem pullback_symm_apply (g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) (f : Form d) :
    pullback (g.symm.toLinearMap.restrictScalars ℝ)
      (pullback (g.toLinearMap.restrictScalars ℝ) f) = f := by
  rw [← AlgHom.comp_apply, ← pullback_comp, ← LinearMap.restrictScalars_comp,
    LinearEquiv.comp_symm]
  exact AlgHom.congr_fun pullback_id f

theorem pullback_injective (g : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)) :
    Function.Injective (pullback (g.toLinearMap.restrictScalars ℝ)) :=
  Function.LeftInverse.injective (pullback_symm_apply g)

namespace IsStarAt

variable {w : Form d} {st : Form d →ₗ[ℝ] Form d} (h : IsStarAt w st)

include h in
/-- In a frame the pairings of the star are the sums of products of coefficients, with one
positive factor for all degrees. -/
theorem exists_frame : ∃ (g : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)) (c : ℝ), 0 < c ∧
    Function.Injective (pullback (g.restrictScalars ℝ)) ∧
    pullback (g.restrictScalars ℝ) w = standardForm d ∧
    (∀ f, pullback (g.restrictScalars ℝ) (st f) =
      stdStar d (pullback (g.restrictScalars ℝ) f)) ∧
    ∀ {k : ℕ} {f : Form d}, f ∈ gr d k → ∀ u, hodgeSign k * top d (f * st u) =
      c * ∑ S, pullback (g.restrictScalars ℝ) f S * pullback (g.restrictScalars ℝ) u S := by
  obtain ⟨g, hw, hst⟩ := h
  have hN : 0 < Complex.normSq (LinearMap.det g.toLinearMap) :=
    Complex.normSq_pos.2 g.isUnit_det'.ne_zero
  refine ⟨g.toLinearMap, (Complex.normSq (LinearMap.det g.toLinearMap))⁻¹, inv_pos.2 hN,
    pullback_injective g, hw, hst, @fun k f hf u => ?_⟩
  rw [eq_inv_mul_iff_mul_eq₀ hN.ne', mul_left_comm, ← top_pullback_complex, map_mul, hst,
    top_mul_stdStar (pullback_mem_gr _ hf)]

include h in
theorem mem_gr {k : ℕ} {f : Form d} (hf : f ∈ gr d k) : st f ∈ gr d (2 * d - k) := by
  obtain ⟨g, -, hst⟩ := h
  rw [← pullback_symm_apply g (st f), hst]
  exact pullback_mem_gr _ (stdStar_mem_gr (pullback_mem_gr _ hf))

include h in
theorem apply_apply (f : Form d) : st (st f) = (-1 : ℝ) ^ d • f := by
  obtain ⟨g, -, hst⟩ := h
  exact pullback_injective g (by rw [hst, hst, stdStar_stdStar, map_smul])

include h in
theorem top_mul_comm {k : ℕ} {f u : Form d} (hf : f ∈ gr d k) (hu : u ∈ gr d k) :
    top d (f * st u) = top d (u * st f) := by
  obtain ⟨g, c, -, -, -, -, hpair⟩ := h.exists_frame
  refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (hodgeSign_mul_self k)) ?_
  rw [hpair hf, hpair hu]
  simp only [mul_comm]

include h in
theorem top_mul_pos {k : ℕ} {f : Form d} (hf : f ∈ gr d k) (h0 : f ≠ 0) :
    0 < hodgeSign k * top d (f * st f) := by
  obtain ⟨g, c, hc, hinj, -, -, hpair⟩ := h.exists_frame
  rw [hpair hf]
  refine mul_pos hc ?_
  have hne : pullback (g.restrictScalars ℝ) f ≠ 0 := fun h' =>
    h0 (hinj (h'.trans (map_zero _).symm))
  obtain ⟨S, hS⟩ : ∃ S, pullback (g.restrictScalars ℝ) f S ≠ 0 :=
    not_forall.1 fun h' => hne (ext h')
  exact sum_pos' (fun T _ => mul_self_nonneg _) ⟨S, mem_univ _, mul_self_pos.2 hS⟩

include h in
/-- The star preserves the product of middle forms for an even `d`. -/
theorem top_apply_mul_apply {k : ℕ} (hd : d = 2 * k) {f u : Form d} (hf : f ∈ gr d d)
    (hu : u ∈ gr d d) : top d (st f * st u) = top d (f * u) := by
  have hstf : st f ∈ gr d d := by
    simpa [two_mul] using h.mem_gr hf
  rw [h.top_mul_comm hstf hu, h.apply_apply]
  have hs : (-1 : ℝ) ^ d = 1 := by rw [hd, pow_mul]; simp
  have hc := mul_comm_of_mem_gr hu hf
  rw [show d * d = 2 * (k * d) by rw [hd]; ring, pow_mul, neg_one_sq, one_pow, one_smul] at hc
  rw [hs, one_smul, hc]

end IsStarAt

theorem sum_sq_J (f : Form d) : ∑ S, J d f S ^ 2 = ∑ S, f S ^ 2 := by
  let e : Finset (Coord d) → Finset (Coord d) := fun S => ofSlices (slice 1 S) (slice 0 S)
  have he : Function.Involutive e := fun S =>
    ext_slice (by ext; simp [e]) (by ext; simp [e])
  rw [← Equiv.sum_comp he.toPerm fun S => J d f S ^ 2]
  refine sum_congr rfl fun S _ => ?_
  have hS : ofSlices (slice 0 S) (slice 1 S) = S := ext_slice (by ext; simp) (by ext; simp)
  have hJ := J_apply_ofSlices f (slice 0 S) (slice 1 S)
  rw [hS] at hJ
  simp only [Function.Involutive.coe_toPerm, e, hJ, mul_pow, ← pow_mul]
  rw [Even.neg_one_pow ⟨#(slice 0 S \ slice 1 S), by omega⟩, one_mul]

/-- A linear map that vanishes where another does, in one degree, is bounded by it there. -/
theorem exists_sum_sq_le_of_gr {k : ℕ} (F G : Form d →ₗ[ℝ] Form d)
    (h : ∀ f ∈ gr d k, G f = 0 → F f = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f ∈ gr d k, ∑ S, F f S ^ 2 ≤ C * ∑ S, G f S ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_sum_sq_le_of_ker_le (F ∘ₗ (gradeCLM d k).toLinearMap)
    (G ∘ₗ (gradeCLM d k).toLinearMap) fun f hf => h _ (gradeCLM_mem_gr f) hf
  exact ⟨C, hC, fun f hf => by simpa [gradeCLM_of_mem hf] using hb f⟩

namespace IsStarAt

variable {w : Form d} {st : Form d →ₗ[ℝ] Form d}

/-- Multiplication by `i` preserves the pairing. -/
theorem top_J_mul (h : IsStarAt w st) {k : ℕ} {f : Form d} (hf : f ∈ gr d k) :
    hodgeSign k * top d (J d f * st (J d f)) = hodgeSign k * top d (f * st f) := by
  obtain ⟨g, c, -, -, -, -, hpair⟩ := h.exists_frame
  have hJf : J d f ∈ gr d k := pullback_mem_gr _ hf
  rw [hpair hf, hpair hJf, ← J_pullback]
  congr 1
  simpa only [pow_two] using sum_sq_J _

/-- Away from the primitive middle forms the star differs from `J` by the product with the form,
uniformly. -/
theorem exists_bound_primitive {k : ℕ} (hd : d = 2 * k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (w : Form d) (st : Form d →ₗ[ℝ] Form d), IsStarAt w st → w ∈ gr d 2 →
      ∀ f ∈ gr d d, hodgeSign d * top d ((st f - J d f) * st (st f - J d f)) ≤
        C * (hodgeSign (2 + d) * top d (w * f * st (w * f))) := by
  obtain ⟨C, hC, hb⟩ := exists_sum_sq_le_of_gr (stdStar d - (J d).toLinearMap)
    (LinearMap.mulLeft ℝ (standardForm d))
    fun f hf hL => sub_eq_zero.2 (stdStar_eq_J_of_primitive hd hf hL)
  refine ⟨C, hC, fun w st h hw f hf => ?_⟩
  have hy : st f - J d f ∈ gr d d :=
    sub_mem (by simpa [two_mul] using h.mem_gr hf) (pullback_mem_gr _ hf)
  obtain ⟨g, c, hc, -, hgw, hst, hpair⟩ := h.exists_frame
  rw [hpair hy, hpair (mul_mem_gr hw hf), map_mul, hgw, map_sub, hst, ← J_pullback,
    mul_left_comm C]
  gcongr
  simpa only [pow_two, LinearMap.sub_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
    using hb _ (pullback_mem_gr (g.restrictScalars ℝ) hf)

end IsStarAt

end Form

end HodgeRiemann
