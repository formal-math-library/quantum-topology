import Canon.Lemmas.TangleGeneral.OrthogonalLift
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Loops of unit vectors

In a Euclidean space of dimension at least three a loop of unit vectors is contracted, with its
ends fixed, by a continuous family of linear isometries: a polynomial loop near it misses a
direction, towards which it is pushed along great circles, and the lift of the paths of lines
gives the isometries.

## Main results

* `TangleGeneral.exists_isometries_map_eq`: isometries carrying the end of paths of unit vectors
  along.
* `TangleGeneral.exists_unit_contraction`: loops of unit vectors are null.
-/

open Module unitInterval
open scoped RealInnerProductSpace

noncomputable section

namespace TangleGeneral

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In finite dimension an isometry undoes its adjoint. -/
theorem mul_star_self_of_inner {L : V →L[ℝ] V} (h : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫) :
    L * star L = 1 := by
  have hl : ∀ x, star L (L x) = x :=
    DFunLike.congr_fun ((ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self L).1 h)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := LinearMap.injective_iff_surjective (f := L.toLinearMap).1
    (Function.LeftInverse.injective hl) x
  exact congrArg L (hl y)

/-- The adjoint of an isometry is one. -/
theorem inner_star_of_inner {L : V →L[ℝ] V} (h : ∀ x y, ⟪L x, L y⟫ = ⟪x, y⟫) (x y : V) :
    ⟪star L x, star L y⟫ = ⟪x, y⟫ := by
  rw [← h, show L (star L x) = x from DFunLike.congr_fun (mul_star_self_of_inner h) x,
    show L (star L y) = y from DFunLike.congr_fun (mul_star_self_of_inner h) y]

/-- Paths of unit vectors with one common end are the images of the end under a continuous family
of isometries, which are the identity at the end and along constant paths. -/
theorem exists_isometries_map_eq {A : Type*} [TopologicalSpace A] {h : A → I → V}
    (hc : Continuous ↿h) (hn : ∀ a t, ‖h a t‖ = 1) {z : V} (hz : ∀ a, h a 1 = z) :
    ∃ L : A → I → V →L[ℝ] V, Continuous ↿L ∧ (∀ a t x y, ⟪L a t x, L a t y⟫ = ⟪x, y⟫) ∧
      (∀ a, L a 1 = 1) ∧ (∀ a t, L a t z = h a t) ∧
      ∀ a, (∀ t, h a t = z) → ∀ t, L a t = 1 := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a₀⟩⟩
  · refine ⟨fun _ _ ↦ 1, continuous_const, fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a,
      fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩
  have hz1 : ‖z‖ = 1 := hz a₀ ▸ hn a₀ 1
  have ho : Orthonormal ℝ ((↑) : ({z} : Set V) → V) :=
    ⟨fun ⟨x, hx⟩ ↦ by rw [Set.mem_singleton_iff] at hx; simpa [hx] using hz1,
      fun x y hxy ↦ absurd (Subsingleton.elim x y) hxy⟩
  obtain ⟨u, b₀, hu, hb₀⟩ := ho.exists_orthonormalBasis_extension
  let b : OrthonormalBasis (Fin u.card) ℝ V := b₀.reindex u.equivFin
  have hzu : z ∈ u := hu rfl
  let Γ : A → I → V →L[ℝ] V := fun a t ↦ (innerSL ℝ (h a t)).smulRight (h a t)
  have hΓ : Continuous ↿Γ :=
    ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp
      ((innerSL ℝ).continuous.comp hc)).clm_apply hc
  have hP : ∀ a t, IsStarProjection (Γ a t) := fun a t ↦ by
    have e : Γ a t = (ℝ ∙ h a t).starProjection := ContinuousLinearMap.ext fun x ↦
      (Submodule.starProjection_unit_singleton ℝ (hn a t) x).symm
    rw [e]
    exact isStarProjection_starProjection
  have hb : ∀ a i, Γ a 1 (b i) = b i ∨ Γ a 1 (b i) = 0 := fun a i ↦ by
    show ⟪h a 1, b i⟫ • h a 1 = b i ∨ ⟪h a 1, b i⟫ • h a 1 = 0
    rw [hz a]
    by_cases hi : b i = z
    · exact Or.inl (by simp [hi, hz1])
    · refine Or.inr ?_
      obtain ⟨j, hj⟩ : ∃ j, b j = z := ⟨u.equivFin ⟨z, hzu⟩, by simp [b, hb₀]⟩
      rw [← hj, b.orthonormal.2 (fun e ↦ hi ((congrArg b e).symm.trans hj)), zero_smul]
  have hΓa : ∀ a, Continuous (Γ a) := fun a ↦ hΓ.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun a t ↦ orthLift (Γ a) b t, continuous_orthLift b hΓ hP,
    fun a t ↦ inner_orthLift b (hΓa a) (hP a) t, fun a ↦ orthLift_one b (hP a), fun a t ↦ ?_,
    fun a ha t ↦ ?_⟩
  · have := orthLift_apply_unit b (hΓa a) (hP a) (hb a) (w := h a)
      (hc.comp (continuous_const.prodMk continuous_id)) (hn a) (fun _ _ ↦ rfl) t
    rwa [hz a] at this
  · have e : Γ a = fun _ ↦ Γ a 1 := funext fun s ↦ by simp only [Γ, ha]
    show orthLift (Γ a) b t = 1
    rw [e]
    exact orthLift_const b (hP a 1).1 t

/-- Near a loop in a finite-dimensional space there is a smooth loop with the same ends. -/
theorem exists_contDiff_near {v : I → V} (hv : Continuous v) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ → V, ContDiff ℝ 1 p ∧ p 0 = v 0 ∧ p 1 = v 1 ∧ ∀ s : I, ‖p s - v s‖ < ε := by
  let b := stdOrthonormalBasis ℝ V
  let N : ℝ := finrank ℝ V + 1
  have hN : (0 : ℝ) < N := by positivity
  have hδ : 0 < ε / (3 * N) := by positivity
  choose q hq using fun i ↦ exists_polynomial_near_of_continuousOn 0 1
    (fun r : ℝ ↦ ⟪b i, v (Set.projIcc (0 : ℝ) 1 zero_le_one r)⟫)
    (continuous_const.inner (hv.comp continuous_projIcc)).continuousOn _ hδ
  have hq' : ∀ i (s : I), |(q i).eval (s : ℝ) - ⟪b i, v s⟫| ≤ ε / (3 * N) := fun i s ↦ by
    have h := (hq i s s.2).le
    rwa [Set.projIcc_val zero_le_one s] at h
  let p₀ : ℝ → V := fun s ↦ ∑ i, (q i).eval s • b i
  have hnear : ∀ s : I, ‖p₀ s - v s‖ ≤ ε / 3 * (finrank ℝ V / N) := fun s ↦ by
    have e : p₀ s - v s = ∑ i, ((q i).eval (s : ℝ) - ⟪b i, v s⟫) • b i := by
      simp [p₀, sub_smul, Finset.sum_sub_distrib, b.sum_repr']
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (ε / (3 * N)) fun i _ ↦ ?_).trans
      (le_of_eq ?_))
    · simpa [norm_smul] using hq' i s
    · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
  refine ⟨fun s ↦ p₀ s + (1 - s) • (v 0 - p₀ 0) + s • (v 1 - p₀ 1), ?_, by simp, by simp,
    fun s ↦ ?_⟩
  · exact ((ContDiff.sum fun i _ ↦ ((q i).contDiff_aeval _).smul contDiff_const).add
      ((contDiff_const.sub contDiff_id).smul contDiff_const)).add (contDiff_id.smul contDiff_const)
  · have hlt : ε / 3 * (finrank ℝ V / N) < ε / 3 :=
      mul_lt_of_lt_one_right (by positivity) ((div_lt_one hN).2 (lt_add_one _))
    have h0 : ‖v 0 - p₀ 0‖ ≤ ε / 3 * (finrank ℝ V / N) := by
      rw [norm_sub_rev]; simpa using hnear 0
    have h1 : ‖v 1 - p₀ 1‖ ≤ ε / 3 * (finrank ℝ V / N) := by
      rw [norm_sub_rev]; simpa using hnear 1
    have hs := hnear s
    have s0 := s.2.1
    have s1 := s.2.2
    calc _ = ‖(p₀ s - v s) + ((1 - (s : ℝ)) • (v 0 - p₀ 0) + (s : ℝ) • (v 1 - p₀ 1))‖ := by
            congr 1; module
      _ ≤ ‖p₀ s - v s‖ + ((1 - (s : ℝ)) * ‖v 0 - p₀ 0‖ + (s : ℝ) * ‖v 1 - p₀ 1‖) := by
            refine (norm_add_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans
              (le_of_eq ?_)) _)
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg s0]
      _ < ε := by nlinarith

/-- **Loops of unit vectors are null** in dimension at least three, by homotopies fixing the
ends. -/
theorem exists_unit_contraction (hV : 3 ≤ finrank ℝ V) {v : I → V} (hv : Continuous v)
    (hn : ∀ s, ‖v s‖ = 1) (hl : v 0 = v 1) :
    ∃ h : I → I → V, Continuous ↿h ∧ (∀ s t, ‖h s t‖ = 1) ∧ (∀ s, h s 0 = v s) ∧
      (∀ s, h s 1 = v 0) ∧ ∀ t, h 0 t = v 0 ∧ h 1 t = v 0 := by
  obtain ⟨p, hp, hp0, hp1, hpv⟩ := exists_contDiff_near hv one_pos
  obtain ⟨q, hq⟩ := (ContDiff.dense_compl_range_of_finrank_lt_finrank
    (f := fun x : ℝ × ℝ ↦ x.2 • p x.1) (contDiff_snd.smul (hp.comp contDiff_fst))
    (by simpa using (show 2 < finrank ℝ V by omega))).nonempty
  have hq0 : q ≠ 0 := fun e ↦ hq ⟨(0, 0), by simp [e]⟩
  -- from the loop to the smooth one, then along great circles to the direction of `q`
  let w : I → I → V := fun s t ↦
    (1 - min (2 * (t : ℝ)) 1) • v s + min (2 * (t : ℝ)) 1 •
      ((1 - max (2 * (t : ℝ) - 1) 0) • p s + max (2 * (t : ℝ) - 1) 0 • q)
  have hw : ∀ s t, w s t ≠ 0 := by
    intro s t e
    rcases le_or_gt (2 * (t : ℝ)) 1 with h | h
    · simp only [w, min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_zero, one_smul, zero_smul,
        add_zero] at e
      have e' : v s = -((2 * (t : ℝ)) • (p s - v s)) := by
        rw [eq_neg_iff_add_eq_zero, ← e]
        module
      have hs := congrArg (‖·‖) e'
      simp only [hn, norm_neg, norm_smul, Real.norm_eq_abs] at hs
      rw [abs_of_nonneg (by linarith [t.2.1])] at hs
      nlinarith [hpv s, norm_nonneg (p s - v s), t.2.1]
    · simp only [w, min_eq_right h.le, max_eq_left (sub_nonneg.2 h.le), sub_self, zero_smul,
        zero_add, one_smul] at e
      refine hq ⟨((s : ℝ), -((1 - (2 * (t : ℝ) - 1)) / (2 * (t : ℝ) - 1))), ?_⟩
      have h2 : (2 * (t : ℝ) - 1) ≠ 0 := ne_of_gt (by linarith)
      refine smul_right_injective V h2 ?_
      simp only [smul_smul]
      rw [mul_neg, mul_div_cancel₀ _ h2, neg_smul, neg_eq_iff_add_eq_zero]
      exact e
  let h₁ : I → I → V := fun s t ↦ ‖w s t‖⁻¹ • w s t
  have hwc : Continuous ↿w := by
    have := hp.continuous
    fun_prop
  have h₁c : Continuous ↿h₁ :=
    ((continuous_norm.comp hwc).inv₀ fun x ↦ norm_ne_zero_iff.2 (hw x.1 x.2)).smul hwc
  have h₁n : ∀ s t, ‖h₁ s t‖ = 1 := fun s t ↦ norm_smul_inv_norm (hw s t)
  have h₁0 : ∀ s, h₁ s 0 = v s := fun s ↦ by simp [h₁, w, hn s]
  let z := ‖q‖⁻¹ • q
  have h₁1 : ∀ s, h₁ s 1 = z := fun s ↦ by norm_num [h₁, w, z]
  have h₁l : ∀ t, h₁ 1 t = h₁ 0 t := fun t ↦ by
    simp [h₁, w, hl, hp0, hp1]
  -- turned back so that the ends stay
  obtain ⟨L, hLc, hLi, -, hLz, -⟩ := exists_isometries_map_eq (A := Unit)
    (h := fun _ t ↦ h₁ 0 t) (h₁c.comp (continuous_const.prodMk continuous_snd))
    (fun _ ↦ h₁n 0) (fun _ ↦ h₁1 0)
  have hL0 : ∀ x, L () 0 (star (L () 0) x) = x :=
    DFunLike.congr_fun (mul_star_self_of_inner (hLi () 0))
  have hlz : L () 0 z = v 0 := (hLz () 0).trans (h₁0 0)
  have hback : ∀ t, star (L () t) (h₁ 0 t) = z := fun t ↦ by
    rw [← hLz () t]
    exact DFunLike.congr_fun
      ((ContinuousLinearMap.inner_map_map_iff_adjoint_comp_self _).1 (hLi () t)) z
  refine ⟨fun s t ↦ L () 0 (star (L () t) (h₁ s t)), ?_, fun s t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_,
    fun t ↦ ⟨?_, ?_⟩⟩
  · exact (L () 0).continuous.comp ((continuous_star.comp (hLc.comp
      ((continuous_const : Continuous fun _ : I × I ↦ ()).prodMk continuous_snd))).clm_apply h₁c)
  · rw [← h₁n s t, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hLi,
      inner_star_of_inner (hLi () t)]
  · simp only [h₁0, hL0]
  · simp only [h₁1]
    rw [← h₁1 0, hback, hlz]
  · simp only [hback, hlz]
  · simp only [h₁l, hback, hlz]

end TangleGeneral
