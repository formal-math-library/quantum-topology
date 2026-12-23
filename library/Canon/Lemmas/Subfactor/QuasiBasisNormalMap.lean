import Canon.Lemmas.VonNeumann.MinimalIndex

/-!
# Expectations with a finite quasi-basis

An expectation `E` with a finite quasi-basis `b` is weakly continuous on bounded sets and satisfies
the complete inequality of Pimsner and Popa, with the norm of `b` in place of the index:
`∑ᵢⱼ ⟪vᵢ, E (xᵢ⋆ xⱼ) vⱼ⟫` is the sum over `k` of the squares of `‖∑ᵢ E (bₖ⋆ xᵢ) vᵢ‖`.  For the
continuity, a weak limit `L k` of `E (d bₖ)`, with `d` tending weakly to zero, has
`∑ L k bₖ⋆ = 0`, hence vanishes.

## Main results

* `Subfactor.IsQuasiBasis.norm_sum_apply_sq_le`: the inequality.
* `Subfactor.IsQuasiBasis.isNormalMap`: continuity on bounded sets.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace Subfactor

open VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
  {κ : Type*} [Fintype κ] {b : κ → H →L[ℂ] H}

/-- **The complete inequality** of Pimsner and Popa for an expectation with a finite
quasi-basis. -/
theorem IsQuasiBasis.norm_sum_apply_sq_le (hb : IsQuasiBasis M E b) (hE : IsExpectation N M E)
    {ι : Type*} [Fintype ι] (x : ι → H →L[ℂ] H) (hx : ∀ i, x i ∈ M) (v : ι → H) :
    ‖∑ i, x i (v i)‖ ^ 2 ≤
      (∑ k, ‖b k‖ ^ 2 + 1) * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re := by
  let w : κ → H := fun k => ∑ i, E (star (b k) * x i) (v i)
  have hsum : ∑ i, x i (v i) = ∑ k, b k (w k) := by
    simp only [w, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hb.expansion (hx i), sum_apply]
    rfl
  have hform : (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re = ∑ k, ‖w k‖ ^ 2 := by
    have hE' : ∀ i j, E (star (x i) * x j) =
        ∑ k, star (E (star (b k) * x i)) * E (star (b k) * x j) := fun i j => by
      conv_lhs => rw [← hb.expansion (hx j), Finset.mul_sum]
      rw [hE.map_sum _ fun k _ => by
        rw [← mul_assoc]
        exact mul_mem (mul_mem (star_mem (hx i)) (hb.mem k))
          (hE.map_mem' (mul_mem (star_mem (hb.mem k)) (hx j)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, hE.map_mul_right (mul_mem (star_mem (hx i)) (hb.mem k))
        (hE.map_mem (mul_mem (star_mem (hb.mem k)) (hx j))),
        ← hE.map_star (mul_mem (star_mem (hb.mem k)) (hx i)), star_mul, star_star]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun T : H →L[ℂ] H => ⟪v i, T (v j)⟫_ℂ) (hE' i j)]
    simp only [sum_apply, inner_sum, mul_apply_eq_comp, w,
      ← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, ← Complex.re_sum, sum_inner,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    refine congrArg Complex.re ?_
    conv_lhs => arg 2; intro i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  rw [hsum, hform]
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => (b k).le_opNorm (w k))) 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun k _ => sq_nonneg _)

/-- **Continuity.** An expectation with a finite quasi-basis is continuous on bounded sets for
the weak operator topologies. -/
theorem IsQuasiBasis.isNormalMap (hb : IsQuasiBasis M E b) (hE : IsExpectation N M E) :
    IsNormalMap fun a : M.toStarSubalgebra => E a := by
  refine ⟨fun a => hE.norm_map_le a.2, fun x hx => ?_⟩
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro v w
  show Tendsto (fun y : M.toStarSubalgebra => ⟪w, E y v⟫_ℂ) _ (𝓝 ⟪w, E x v⟫_ℂ)
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let d : M.toStarSubalgebra → H →L[ℂ] H := fun y => (y : H →L[ℂ] H) - (x : H →L[ℂ] H)
  have hd : ∀ y, d y ∈ M := fun y => sub_mem y.2 x.2
  have hd0 : ∀ p q : H, Tendsto (fun y => ⟪p, d y q⟫_ℂ) (U : Filter _) (𝓝 0) := fun p q => by
    have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
      ((tendsto_comap (f := fun y : M.toStarSubalgebra => toWOT y)).mono_left
        (hU.trans inf_le_left)) q p).sub_const ⟪p, (x : H →L[ℂ] H) q⟫_ℂ
    simp only [d, sub_apply, inner_sub_right]
    refine h.trans (le_of_eq (congrArg 𝓝 ?_))
    exact sub_self _
  have hbd : ∀ᶠ y in (U : Filter M.toStarSubalgebra), ‖d y‖ ≤ 2 :=
    hU (mem_inf_of_right (mem_principal.2 fun y hy => (norm_sub_le _ _).trans (by
      linarith [show ‖(y : H →L[ℂ] H)‖ ≤ 1 from hy])))
  have hdM : ∀ y k, d y * b k ∈ M := fun y k => mul_mem (hd y) (hb.mem k)
  have hlim : ∀ k, ∃ L ∈ N, ∀ p q : H,
      Tendsto (fun y => ⟪p, E (d y * b k) q⟫_ℂ) (U : Filter _) (𝓝 ⟪p, L q⟫_ℂ) := fun k => by
    obtain ⟨c, hc, -, hcg⟩ := exists_scale (2 * ‖b k‖) (0 : N.toStarSubalgebra)
    let g : M.toStarSubalgebra → N.toStarSubalgebra :=
      fun y => ⟨E (d y * b k), hE.map_mem (hdM y k)⟩
    obtain ⟨z, -, hz⟩ := exists_tendsto_ultrafilter U (fun y => c • g y) (hbd.mono fun y hy =>
      hcg _ ((hE.norm_map_le (hdM y k)).trans ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right hy (norm_nonneg _)))))
    refine ⟨c⁻¹ • (z : H →L[ℂ] H), smul_mem_vonNeumann N _ z.2, fun p q => ?_⟩
    have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1 hz q p).const_mul c⁻¹
    rw [smul_apply, inner_smul_right]
    refine h.congr fun y => ?_
    show c⁻¹ * ⟪p, (c • E (d y * b k)) q⟫_ℂ = _
    rw [smul_apply, inner_smul_right, inv_mul_cancel_left₀ hc]
  choose L hLN hL using hlim
  have hexp : ∀ y, ∑ k, E (d y * b k) * star (b k) = d y := fun y => hb.expansion_right hE (hd y)
  have hL0 : ∑ k, L k * star (b k) = 0 := by
    refine ContinuousLinearMap.ext fun q => ext_inner_left ℂ fun p => ?_
    rw [zero_apply, inner_zero_right]
    refine tendsto_nhds_unique ?_ (hd0 p q)
    simp only [sum_apply, mul_apply_eq_comp, inner_sum]
    refine (tendsto_finsetSum _ fun k _ => hL k p (star (b k) q)).congr fun y => ?_
    conv_rhs => rw [← hexp y, sum_apply, inner_sum]
    rfl
  have hbb : ∀ k m, star (b k) * b m ∈ M := fun k m => mul_mem (star_mem (hb.mem k)) (hb.mem m)
  have hLm : ∀ m, L m = 0 := fun m => by
    have h1 : L m = ∑ k, L k * E (star (b k) * b m) := by
      refine ContinuousLinearMap.ext fun q => ext_inner_left ℂ fun p => ?_
      simp only [sum_apply, mul_apply_eq_comp, inner_sum]
      refine tendsto_nhds_unique (hL m p q) ?_
      refine (tendsto_finsetSum _ fun k _ => hL k p (E (star (b k) * b m) q)).congr fun y => ?_
      have h2 : E (d y * b m) = ∑ k, E (d y * b k) * E (star (b k) * b m) := by
        conv_lhs => rw [← hexp y, Finset.sum_mul]
        rw [hE.map_sum _ fun k _ => mul_mem (mul_mem (hE.le (hE.map_mem (hdM y k)))
          (star_mem (hb.mem k))) (hb.mem m)]
        exact Finset.sum_congr rfl fun k _ => by
          rw [mul_assoc, hE.map_mul_left (hE.map_mem (hdM y k)) (hbb k m)]
      conv_rhs => rw [h2, sum_apply, inner_sum]
      rfl
    rw [h1, show ∑ k, L k * E (star (b k) * b m) = E ((∑ k, L k * star (b k)) * b m) from ?_,
      hL0, zero_mul, hE.map_zero]
    rw [Finset.sum_mul, hE.map_sum _ fun k _ =>
      mul_mem (mul_mem (hE.le (hLN k)) (star_mem (hb.mem k))) (hb.mem m)]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_assoc (L k), hE.map_mul_left (hLN k) (hbb k m)]
  have h : Tendsto (fun y => ∑ k, ⟪w, E (d y * b k) (E (star (b k)) v)⟫_ℂ) (U : Filter _) (𝓝 0) := by
    simpa [hLm] using tendsto_finsetSum (Finset.univ : Finset κ)
      (fun k _ => hL k w (E (star (b k)) v))
  have h' := h.add_const ⟪w, E x v⟫_ℂ
  rw [zero_add] at h'
  refine h'.congr fun y => ?_
  have h3 : E (d y) = ∑ k, E (d y * b k) * E (star (b k)) := by
    conv_lhs => rw [← hexp y]
    rw [hE.map_sum _ fun k _ => mul_mem (hE.le (hE.map_mem (hdM y k))) (star_mem (hb.mem k))]
    exact Finset.sum_congr rfl fun k _ => hE.map_mul_left (hE.map_mem (hdM y k)) (star_mem (hb.mem k))
  have h4 : E y = E (d y) + E x := by
    rw [hE.map_sub y.2 x.2, sub_add_cancel]
  rw [h4, add_apply, inner_add_right, h3, sum_apply, inner_sum]
  rfl

end Subfactor
