/-
Aligned fields are nearly gradients near their zeros.
-/
import Canon.Lemmas.Manifold.FunctionGluing
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ScaledNeck

/-!
# Aligned fields near their zeros

Near its zeros an aligned field is the gradient of a function, up to the square of its length.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_gradient_sub_le`: the function.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- There is a smooth function that is equal to given ones near finitely many points. -/
private theorem exists_contMDiff_forall_eventuallyEq [T2Space M] [CompactSpace M] {J : Type*}
    [Finite J] {x : J → M} (hx : Function.Injective x) {u : J → M → ℝ}
    (hu : ∀ j, ∀ᶠ y in 𝓝 (x j), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (u j) y) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ ∀ j, f =ᶠ[𝓝 (x j)] u j := by
  classical
  have := Fintype.ofFinite J
  have h1 (s : Finset J) : ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ j ∈ s, f =ᶠ[𝓝 (x j)] u j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, contMDiff_const, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f, hf, hfs⟩ := ih
      obtain ⟨k, hk, hks, hki⟩ := exists_contMDiff_eventuallyEq_of_inter (I := 𝓡 3)
        (s := x '' s) (t := {x i}) (s.finite_toSet.image x).isClosed isClosed_singleton
        (f := f) (g := u i) (fun y _ => .of_forall hf) (by simpa using hu i) (by
          rintro _ ⟨j, hj, rfl⟩ h
          exact absurd (hx h ▸ hj) hi)
      refine ⟨k, hk, fun j hj => ?_⟩
      obtain rfl | hj := Finset.mem_insert.1 hj
      · exact hki _ rfl
      · exact (hks _ ⟨j, hj, rfl⟩).trans (hfs j hj)
  obtain ⟨f, hf, h⟩ := h1 .univ
  exact ⟨f, hf, fun j => h j (Finset.mem_univ j)⟩

/-- Near a zero of the third order a field is nearly a gradient. -/
private theorem ExactField.IsCubicZero.exists_gradient_sub_le {G : ExactField o}
    {σ ρ c : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M} (hf : G.IsCubicZero σ ρ 0 c f)
    (hσ : |σ| = 1) (hρ : ρ ≠ 0) : ∃ u : M → ℝ, (∀ᶠ x in 𝓝 (f 0), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ u x) ∧
      ∀ᶠ x in 𝓝 (f 0), ∀ k, |G.field x k - G.gradient u x k| ≤
        12 * |c| * (G.field x ⬝ᵥ G.field x) := by
  let φ (p : ℂ × ℝ) : ℝ := ρ * (σ * (c * p.1.re ^ 4 / 4 +
    (1 - 3 * c * p.1.re ^ 2) * p.1.im ^ 2 / 2 - p.2 ^ 2 / 2))
  have hre : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (contDiff_const.mul
    ((((contDiff_const.mul (hre.pow 4)).div_const 4).add (((contDiff_const.sub
      (contDiff_const.mul (hre.pow 2))).mul (him.pow 2)).div_const 2)).sub
        ((contDiff_snd.pow 2).div_const 2)))
  have hφ' (p v : ℂ × ℝ) : fderiv ℝ φ p v = ρ * (σ * (
      (c * p.1.re ^ 3 - 3 * c * p.1.re * p.1.im ^ 2) * v.1.re +
        (1 - 3 * c * p.1.re ^ 2) * p.1.im * v.1.im - p.2 * v.2)) := by
    refine ((hφ.differentiable (by simp) p).lineDeriv_eq_fderiv).symm.trans (HasDerivAt.deriv ?_)
    have h1 : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
    have h2 : HasDerivAt (fun t : ℝ => (p + t • v).1.re) v.1.re 0 :=
      (Complex.reCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
    have h3 : HasDerivAt (fun t : ℝ => (p + t • v).1.im) v.1.im 0 :=
      (Complex.imCLM.comp (.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt 0 h1
    have h4 : HasDerivAt (fun t : ℝ => (p + t • v).2) v.2 0 :=
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
    refine ((((((h2.pow 4).const_mul c).div_const 4).add (((((h2.pow 2).const_mul
      (3 * c)).const_sub 1).mul (h3.pow 2)).div_const 2)).sub
        ((h4.pow 2).div_const 2)).const_mul σ).const_mul ρ |>.congr_deriv ?_
    simp [-mul_eq_mul_left_iff]
    ring
  have hu {x : M} (hx : x ∈ f.target) : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (φ ∘ f.symm) x :=
    hφ.contMDiff.contMDiffAt.comp x (hf.isSmoothChart.contMDiffOn_symm.contMDiffAt
      (f.open_target.mem_nhds hx))
  have h1 (p) (hp : p ∈ f.source) (k : Fin 3) : G.gradient (φ ∘ f.symm) (f p) k =
      σ * ![c * p.1.re ^ 3 - 3 * c * p.1.re * p.1.im ^ 2, (1 - 3 * c * p.1.re ^ 2) * p.1.im,
        -p.2] k := by
    have h2 : G.frame k (f p) = mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) f p
        (ρ⁻¹ • (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) k) := by
      have h2 : G.vector (Pi.single k 1) (f p) = G.frame k (f p) := by
        simp [ExactField.vector, Pi.single_apply, ite_smul]
      rw [hf.mfderiv_apply p hp, ← h2]
      refine congrArg (G.vector · (f p)) (funext fun i => ?_)
      fin_cases k <;> fin_cases i <;> simp [hρ]
    have h3 : (φ ∘ f.symm) ∘ f =ᶠ[𝓝 p] φ := by
      filter_upwards [f.open_source.mem_nhds hp] with q hq
      exact congrArg φ (f.left_inv hq)
    have h4 := mfderiv_comp p ((hu (f.map_source hp)).mdifferentiableAt (by simp))
      (hf.isSmoothChart.mdifferentiable.mdifferentiableAt hp)
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv] at h4
    rw [ExactField.gradient, frameDeriv, h2]
    refine (congrArg (fun A : ℂ × ℝ →L[ℝ] ℝ =>
      A (ρ⁻¹ • (![(1, 0), (Complex.I, 0), (0, 1)] : Fin 3 → ℂ × ℝ) k)) h4).symm.trans ?_
    rw [hφ']
    fin_cases k <;> simp <;> field_simp
  refine ⟨φ ∘ f.symm, ?_, ?_⟩
  · filter_upwards [f.open_target.mem_nhds (f.map_source hf.zero_mem)] with x hx
    exact hu hx
  · have h2 : ∀ᶠ p : ℂ × ℝ in 𝓝 0, p ∈ f.source ∧ |p.1.re| < 1 ∧
        1 / 2 < 1 - 3 * c * p.1.re ^ 2 := by
      have h2 : Continuous fun p : ℂ × ℝ => |p.1.re| := hre.continuous.abs
      have h3 : Continuous fun p : ℂ × ℝ => 1 - 3 * c * p.1.re ^ 2 :=
        continuous_const.sub (continuous_const.mul (hre.continuous.pow 2))
      exact (f.open_source.eventually_mem hf.zero_mem).and ((h2.continuousAt.eventually_lt_const
        (by simp)).and (h3.continuousAt.eventually_const_lt (by norm_num)))
    rw [← f.map_nhds_eq hf.zero_mem, eventually_map]
    filter_upwards [h2] with p ⟨hp, hp1, hp2⟩ k
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    set m := G.field (f p) ⬝ᵥ G.field (f p) with hm
    have h3 : m = (c * p.1.re ^ 3) ^ 2 + ((1 - 3 * c * p.1.re ^ 2) * p.1.im) ^ 2 + p.2 ^ 2 := by
      rw [hm, hf.field_apply p hp, Matrix.vec3_dotProduct]
      simp
      linear_combination ((c * p.1.re ^ 3) ^ 2 +
        ((1 - 3 * c * p.1.re ^ 2) * p.1.im) ^ 2 + p.2 ^ 2) * hσ2
    have h4 : p.1.im ^ 2 ≤ 4 * m := by
      rw [h3, mul_pow]
      nlinarith [sq_nonneg (c * p.1.re ^ 3), sq_nonneg p.2, mul_nonneg (sq_nonneg p.1.im)
        (by nlinarith : 0 ≤ (1 - 3 * c * p.1.re ^ 2) ^ 2 - 1 / 4)]
    have h5 : 0 ≤ |c| * m := mul_nonneg (abs_nonneg c) (by linarith [sq_nonneg p.1.im])
    clear_value m
    rw [h1 p hp, hf.field_apply p hp, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, hσ, one_mul]
    fin_cases k
    · have h6 : |3 * c * p.1.re * p.1.im ^ 2| ≤ 12 * |c| * m := by
        rw [abs_mul, abs_mul, abs_mul, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg c),
          mul_nonneg (mul_nonneg (abs_nonneg c) (sub_nonneg.2 hp1.le)) (sq_nonneg p.1.im)]
      simpa using h6
    · simpa using by linarith
    · simpa using by linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- Near its zeros an aligned field is the gradient of a function, up to its square. -/
theorem AlignedField.exists_gradient_sub_le [T2Space M] [CompactSpace M]
    (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hB : H.core < B) :
    ∃ (f : M → ℝ) (D : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      ∀ x k, |N.field x k - N.gradient f x k| ≤ D * (N.field x ⬝ᵥ N.field x) := by
  have hB0 : 0 < B := H.core_pos.trans hB
  obtain ⟨k, -, φ, hφ, h⟩ := N.exists_isCubicZero hB0
  have h1 (j : Fin g ⊕ Fin g) : N.toExactField.IsCubicZero (zeroSign j) μ 0 k (φ j) := by
    have h1 := h N.toExactField 1 j rfl fun p hp => by
      rw [(N.isScaled j).field_apply p hp.2, sub_self, zero_smul, zero_add, one_smul]
    rwa [sub_self, zero_div, one_mul] at h1
  choose u hu hu' using fun j => (h1 j).exists_gradient_sub_le (by cases j <;> simp [zeroSign])
    hμ.ne'
  have h2 (j : Fin g ⊕ Fin g) : N.handle j 0 ∈ (N.handle j).target :=
    (N.handle j).map_source ((N.isScaled j).source_eq ▸ mem_ball_self hB0)
  have hinj : Function.Injective fun j => φ j 0 := fun i j hij => by
    by_contra h3
    have h4 : N.handle i 0 = N.handle j 0 := (hφ i).symm.trans (hij.trans (hφ j))
    exact disjoint_left.1 (N.disjoint h3) (.inl (h2 i)) (.inl (h4 ▸ h2 j))
  obtain ⟨f, hf, hfu⟩ := exists_contMDiff_forall_eventuallyEq hinj hu
  have hN : Continuous fun x => N.field x ⬝ᵥ N.field x :=
    N.contMDiff.continuous.dotProduct N.contMDiff.continuous
  have hN0 (x : M) : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h3 (x : M) : ∃ D, ∀ᶠ y in 𝓝 x, ∀ k,
      |N.field y k - N.gradient f y k| ≤ D * (N.field y ⬝ᵥ N.field y) := by
    by_cases hx : N.field x = 0
    · obtain ⟨j, rfl⟩ := exists_handle_eq hB hx
      refine ⟨12 * |k|, ?_⟩
      rw [← hφ j]
      filter_upwards [hu' j, (hfu j).eventuallyEq_nhds] with y hy hy' i
      have h3 : N.gradient f y i = N.gradient (u j) y i := by
        rw [ExactField.gradient, frameDeriv, hy'.mfderiv_eq]
        rfl
      rw [h3]
      exact hy i
    · have h3 (k : Fin 3) : Continuous fun y => |N.field y k - N.gradient f y k| :=
        (((continuous_apply k).comp N.contMDiff.continuous).sub (contMDiff_frameDeriv
          (contMDiff_totalSpace_of_isLocalFrameOn N.isFrame k) hf).continuous).abs
      have h4 : 0 < N.field x ⬝ᵥ N.field x :=
        (hN0 x).lt_of_ne fun h => hx (dotProduct_self_eq_zero.1 h.symm)
      let e (k : Fin 3) : ℝ := |N.field x k - N.gradient f x k|
      refine ⟨(∑ k, e k + 1) / (N.field x ⬝ᵥ N.field x), eventually_all.2 fun k => ?_⟩
      refine ((h3 k).continuousAt.eventually_lt (continuous_const.mul hN).continuousAt
        (lt_of_lt_of_eq ?_ (div_mul_cancel₀ _ h4.ne').symm)).mono fun y => le_of_lt
      exact lt_add_of_le_of_pos (Finset.single_le_sum (f := e) (fun k _ => abs_nonneg _)
        (Finset.mem_univ k)) one_pos
  choose D hD using h3
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover _ hD
  refine ⟨f, ∑ x ∈ s, |D x|, hf, fun x k => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs.ge (mem_univ x))
  exact (hxy k).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (D k)) hy)) (hN0 x))

end SeibergWitten.HeegaardPlug
