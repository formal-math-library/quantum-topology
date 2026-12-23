/-
An embedding onto a corner of a standard space.
-/
import Canon.Lemmas.VonNeumann.StandardForm.Basic
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Representations on corners of a standard space

Let the algebra `M` act on `K` so that finitely many orthogonal projections commuting with it
cover `K`, each with the orbit of a unit vector in its range as range, and let `e i` be orthogonal
minimal projections of `M` that act as the projections on these vectors. Then `K` is, as a left
module, the part of the standard space fixed by `∑ i, e i` acting from the right, and, through an
antiunitary involution of `K`, as a right module the part fixed by it acting from the left.

## Main results

* `VonNeumannAlgebra.StandardForm.exists_leftCornerEmbedding`: the embedding of left modules.
* `VonNeumannAlgebra.StandardForm.exists_cornerEmbedding`: the embedding of right modules.
-/

universe u

open ContinuousLinearMap TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra.StandardForm

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} (S : StandardForm M)
  (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K))
  {κ : Type*} [Fintype κ] {z : κ → K →L[ℂ] K} {e : κ → M.toStarSubalgebra} {s : κ → K}

/-- **A left module on the corner of a standard space.** -/
theorem exists_leftCornerEmbedding (hz : ∀ i, IsStarProjection (z i))
    (hz₀ : ∀ i j, i ≠ j → z i * z j = 0) (hone : ∑ i, z i = 1)
    (hzc : ∀ i m, Commute (z i) (π m)) (hs : ∀ i, ‖s i‖ = 1) (hzs : ∀ i, z i (s i) = s i)
    (hrank : ∀ i v, π (e i) v = ⟪s i, v⟫_ℂ • s i)
    (horb : ∀ i v, z i v = v → ∃ m, π m (s i) = v)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ∃ V : K →ₗᵢ[ℂ] S.space, (∀ m v, V (π m v) = S.rep m (V v)) ∧
      ∀ w, (S.right (∑ i, e i)).unop w = w ↔ w ∈ Set.range V := by
  classical
  have hes : ∀ i, π (e i) (s i) = s i := fun i => by
    rw [hrank, inner_self_eq_norm_sq_to_K, hs]
    simp
  -- the operators of the right action of the projections
  let r : κ → S.space →L[ℂ] S.space := fun i => (S.right (e i)).unop
  have hrsa : ∀ i, star (r i) = r i := fun i => by
    show star (S.right (e i)).unop = _
    rw [← MulOpposite.unop_star, ← map_star, hstar]
  have hrr : ∀ i j, r i * r j = (S.right (e j * e i)).unop := fun i j => by
    show (S.right (e i)).unop * (S.right (e j)).unop = _
    rw [map_mul, MulOpposite.unop_mul]
  have hrcomm : ∀ i m w, S.rep m (r i w) = r i (S.rep m w) := fun i m w => S.rep_right_comm m _ w
  -- the unit vectors
  have hξ : ∀ i, ∃ ξ : S.space, ‖ξ‖ = 1 ∧ S.rep (e i) ξ = ξ ∧ r i ξ = ξ := fun i => by
    have hne : ∃ v, S.rep (e i) (r i v) ≠ 0 := by
      by_contra hc
      push Not at hc
      have h0 := S.mul_eq_zero_of_rep_mul_right (hstar i) hc
      rw [hidem] at h0
      have h1 := hes i
      rw [h0, map_zero, zero_apply] at h1
      exact (norm_ne_zero_iff.1 (by rw [hs]; exact one_ne_zero) : s i ≠ 0) h1.symm
    obtain ⟨v, hv⟩ := hne
    refine ⟨(‖S.rep (e i) (r i v)‖⁻¹ : ℂ) • S.rep (e i) (r i v), ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    · rw [map_smul, ← S.rep_mul_apply, hidem]
    · rw [map_smul, ← hrcomm, ← mul_apply_eq_comp (r i) (r i), hrr, hidem]
  choose ξ hξn hξl hξr using hξ
  have hadj : ∀ (i : κ) a b, ⟪r i a, b⟫_ℂ = ⟪a, r i b⟫_ℂ := fun i a b => by
    conv_lhs => rw [← hrsa i, star_eq_adjoint, adjoint_inner_left]
  have hzadj : ∀ (i : κ) a b, ⟪z i a, b⟫_ℂ = ⟪a, z i b⟫_ℂ := fun i a b => by
    conv_lhs => rw [← (hz i).isSelfAdjoint.star_eq, star_eq_adjoint, adjoint_inner_left]
  have hzz : ∀ i j v, i ≠ j → z i (z j v) = 0 := fun i j v h => by
    rw [← mul_apply_eq_comp, hz₀ i j h, zero_apply]
  have hzπ : ∀ i m v, z i (π m v) = π m (z i v) := fun i m v => DFunLike.congr_fun (hzc i m).eq v
  -- equal inner products
  have hinner : ∀ i j a b, ⟪S.rep a (ξ i), S.rep b (ξ j)⟫_ℂ = ⟪π a (s i), π b (s j)⟫_ℂ := by
    intro i j a b
    rcases eq_or_ne i j with rfl | hij
    · obtain ⟨c, hc⟩ := hmin i (star a * b)
      have hl : ⟪S.rep (a * e i) (ξ i), S.rep (b * e i) (ξ i)⟫_ℂ = c := by
        rw [← adjoint_inner_right, ← star_eq_adjoint, ← map_star, ← S.rep_mul_apply, star_mul,
          hstar, ← mul_assoc, mul_assoc (e i), hc, map_smul, smul_apply, inner_smul_right, hξl,
          inner_self_eq_norm_sq_to_K, hξn]
        simp
      have hr : ⟪π (a * e i) (s i), π (b * e i) (s i)⟫_ℂ = c := by
        rw [← adjoint_inner_right, ← star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
          star_mul, hstar, ← mul_assoc, mul_assoc (e i), hc, map_smul, smul_apply,
          inner_smul_right, hes, inner_self_eq_norm_sq_to_K, hs]
        simp
      rw [S.rep_mul_apply, S.rep_mul_apply, hξl] at hl
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hes] at hr
      rw [hl, hr]
    · have hl : ⟪S.rep a (ξ i), S.rep b (ξ j)⟫_ℂ = 0 := by
        conv_lhs => rw [← hξr i, hrcomm, hadj, ← hξr j, hrcomm, ← mul_apply_eq_comp (r i) (r j),
          hrr, horth j i (Ne.symm hij), map_zero]
        simp
      rw [hl, ← hzs i, ← hzπ, hzadj, ← hzs j, ← hzπ, hzz i j _ hij, inner_zero_right]
  have huniq : ∀ i a b, π a (s i) = π b (s i) → S.rep a (ξ i) = S.rep b (ξ i) := by
    intro i a b h
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
    simp only [inner_sub_left, inner_sub_right, hinner, h]
    ring
  have horb' : ∀ i v, ∃ m, π m (s i) = z i v := fun i v =>
    horb i _ (DFunLike.congr_fun (hz i).isIdempotentElem.eq v)
  choose g hg using horb'
  let f : K →ₗ[ℂ] S.space :=
    { toFun := fun v => ∑ i, S.rep (g i v) (ξ i)
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_apply, ← map_add]
        exact huniq i _ _ (by rw [map_add, add_apply, hg, hg, hg, map_add])
      map_smul' := fun c v => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_apply, ← map_smul]
        exact huniq i _ _ (by rw [map_smul, smul_apply, hg, hg, map_smul]) }
  have hsum : ∀ v, ∑ i, z i v = v := fun v => by rw [← sum_apply, hone]; rfl
  let V : K →ₗᵢ[ℂ] S.space := f.isometryOfInner fun v w => by
    show ⟪∑ i, S.rep (g i v) (ξ i), ∑ j, S.rep (g j w) (ξ j)⟫_ℂ = _
    conv_rhs => rw [← hsum v, ← hsum w]
    simp only [sum_inner, inner_sum, hinner, hg]
  have hV : ∀ v, V v = ∑ i, S.rep (g i v) (ξ i) := fun v => rfl
  have hVm : ∀ m v, V (π m v) = S.rep m (V v) := fun m v => by
    rw [hV, hV, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← S.rep_mul_apply]
    exact huniq i _ _ (by rw [hg, map_mul, mul_apply_eq_comp, hg, hzπ])
  have hVz : ∀ i v, V (z i v) = S.rep (g i v) (ξ i) := fun i v => by
    rw [hV, Finset.sum_eq_single i (fun j _ hji => ?_) fun h => absurd (Finset.mem_univ i) h]
    · exact huniq i _ _ (by
        rw [hg, hg, ← mul_apply_eq_comp, (hz i).isIdempotentElem.eq])
    · refine (huniq j _ 0 ?_).trans (by rw [map_zero, zero_apply])
      rw [hg, map_zero, zero_apply, hzz j i v hji]
  have hVs : ∀ i, V (s i) = ξ i := fun i => by
    rw [← hzs i, hVz, huniq i _ 1 (by rw [hg, hzs, map_one, one_apply_eq_self]), map_one,
      one_apply_eq_self]
  -- the projections of the range
  let Vc := V.toContinuousLinearMap
  have hVV : ∀ v, adjoint Vc (V v) = v := fun v =>
    DFunLike.congr_fun ((norm_map_iff_adjoint_comp_self Vc).1 V.norm_map) v
  have hP : ∀ i, r i = Vc ∘L z i ∘L adjoint Vc := by
    intro i
    let P := Vc ∘L z i ∘L adjoint Vc
    have hVadj : ∀ m w, adjoint Vc (S.rep m w) = π m (adjoint Vc w) := fun m w =>
      ext_inner_right ℂ fun v => by
        rw [adjoint_inner_left, ← adjoint_inner_right (S.rep m), ← star_eq_adjoint, ← map_star]
        show ⟪w, S.rep (star m) (V v)⟫_ℂ = _
        rw [← hVm, map_star, star_eq_adjoint, ← adjoint_inner_right (π m)]
        exact (adjoint_inner_left Vc _ _).symm
    obtain ⟨y, hy⟩ := (S.mem_commutant P).1 (by
      rintro _ ⟨m, rfl⟩
      refine ContinuousLinearMap.ext fun w => ?_
      show S.rep m (V (z i (adjoint Vc w))) = V (z i (adjoint Vc (S.rep m w)))
      rw [hVadj, hzπ, hVm])
    have hrP : r i * P = P := ContinuousLinearMap.ext fun w => by
      show r i (V (z i (adjoint Vc w))) = V (z i (adjoint Vc w))
      rw [hVz, ← hrcomm, hξr]
    have hPsa : star P = P := by
      show star (Vc ∘L z i ∘L adjoint Vc) = _
      rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint (z i),
        (hz i).isSelfAdjoint.star_eq, ContinuousLinearMap.comp_assoc]
    have hPr : P * r i = P := by
      have h := congrArg star hrP
      rwa [star_mul, hrsa, hPsa] at h
    obtain ⟨c, hc⟩ := hmin i y
    have hPc : P = c • r i := by
      rw [← MulOpposite.unop_smul, ← map_smul, ← hc, map_mul, map_mul, MulOpposite.unop_mul,
        MulOpposite.unop_mul, hy, ← mul_assoc]
      exact ((congrArg (· * r i) hrP).trans hPr).symm
    have hPξ : P (ξ i) = ξ i := by
      show V (z i (adjoint Vc (ξ i))) = ξ i
      rw [← hVs i, hVV, hzs]
    have hc1 : c = 1 := by
      have h := DFunLike.congr_fun hPc (ξ i)
      rw [hPξ, smul_apply, hξr] at h
      have hne : ξ i ≠ 0 := norm_ne_zero_iff.1 (by rw [hξn]; exact one_ne_zero)
      exact (smul_left_injective ℂ hne (h.symm.trans (one_smul ℂ _).symm))
    rw [hc1, one_smul] at hPc
    exact hPc.symm
  refine ⟨V, hVm, fun w => ?_⟩
  have hp : (S.right (∑ i, e i)).unop w = V (adjoint Vc w) := by
    rw [map_sum, ← MulOpposite.opAddEquiv_symm_apply, map_sum, sum_apply]
    conv_rhs => rw [← hsum (adjoint Vc w), map_sum]
    exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (hP i) w
  rw [hp]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨v, hv⟩ => by rw [← hv, hVV]⟩

/-- **A right module on the corner of a standard space.** -/
theorem exists_cornerEmbedding (hz : ∀ i, IsStarProjection (z i))
    (hz₀ : ∀ i j, i ≠ j → z i * z j = 0) (hone : ∑ i, z i = 1)
    (hzc : ∀ i m, Commute (z i) (π m)) (hs : ∀ i, ‖s i‖ = 1) (hzs : ∀ i, z i (s i) = s i)
    (hrank : ∀ i v, π (e i) v = ⟪s i, v⟫_ℂ • s i)
    (horb : ∀ i v, z i v = v → ∃ m, π m (s i) = v)
    (hmin : ∀ i m, ∃ c : ℂ, e i * m * e i = c • e i) (hstar : ∀ i, star (e i) = e i)
    (hidem : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (j : K ≃ₗᵢ⋆[ℂ] K) (hj : ∀ v, j (j v) = v) :
    ∃ W : K →ₗᵢ[ℂ] S.space, (∀ m v, W (transpose j (π m) v) = (S.right m).unop (W v)) ∧
      ∀ ξ, S.rep (∑ i, e i) ξ = ξ ↔ ξ ∈ Set.range W := by
  obtain ⟨V, hV, hrange⟩ := S.exists_leftCornerEmbedding π hz hz₀ hone hzc hs hzs hrank horb hmin
    hstar hidem horth
  let W : K →ₗᵢ[ℂ] S.space :=
    { toFun := fun v => S.J (V (j v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun c v => by simp [map_smulₛₗ]
      norm_map' := fun v => by
        show ‖S.J (V (j v))‖ = _
        rw [S.J.norm_map, V.norm_map, j.norm_map] }
  refine ⟨W, fun m v => ?_, fun ξ => ?_⟩
  · show S.J (V (j (transpose j (π m) v))) = (S.right m).unop (S.J (V (j v)))
    rw [transpose_apply, hj, ← map_star, hV, S.right_apply, S.J_J]
  · have hp : (S.right (∑ i, e i)).unop (S.J ξ) = S.J (S.rep (∑ i, e i) ξ) := by
      rw [S.right_apply, star_sum, Finset.sum_congr rfl fun i _ => hstar i, S.J_J]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨u, hu⟩ := (hrange _).1 (hp.trans (congrArg S.J h))
      exact ⟨j u, show S.J (V (j (j u))) = ξ by rw [hj, hu, S.J_J]⟩
    · obtain ⟨v, rfl⟩ := h
      exact S.J.injective (hp.symm.trans ((hrange _).2 ⟨j v, (S.J_J _).symm⟩))

end VonNeumannAlgebra.StandardForm
