import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Lemmas.VonNeumann.ConnesFusion.Form
import Canon.Lemmas.VonNeumann.DualizableIndex
import Canon.Lemmas.VonNeumann.NormalHom.Kernel

/-!
# Expectations with the complete inequality on a bimodule

For an `M`-`N`-bimodule `X`, an expectation `E` of the commutant of the right action onto the
algebra of the left one gives an `M`-valued form on the bounded vectors of `X`, by the preimages
of `E (ξ ∘ ζ⋆)` in the part of `M` on which the left action is faithful.  The complete inequality of Pimsner and Popa makes this
form positive, makes it dominate the operators `ξ⋆`, and gives the inequality of Schwarz for the
preimage of `E`.

## Main results

* `VonNeumannAlgebra.Bimodule.IndexExpectation`: the data.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.norm_sum_adjoint_sq_le`: domination of `ξ⋆`.
* `VonNeumannAlgebra.Bimodule.IndexExpectation.norm_sum_expect_sq_le`: inequality of Schwarz.
-/

universe u

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

attribute [local instance] elementsAddCommMonoid elementsModule

open StandardForm

variable {H K L : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

namespace Bimodule

/-- An expectation of the commutant of the right action onto the algebra of the left one, normal
and with the complete inequality of Pimsner and Popa. -/
structure IndexExpectation (X : Bimodule M N) where
  /-- The expectation. -/
  toFun : (X.space →L[ℂ] X.space) → X.space →L[ℂ] X.space
  /-- The constant of the inequality. -/
  const : ℝ
  /-- The constant is positive. -/
  const_pos : 0 < const
  /-- `toFun` is an expectation. -/
  isExpectation : Subfactor.IsExpectation X.leftImage X.rightCommutant toFun
  /-- The expectation is normal. -/
  isNormalMap : IsNormalMap fun a : X.rightCommutant.toStarSubalgebra => toFun a
  /-- The complete inequality. -/
  bound : ∀ (n : ℕ) (a : Fin n → X.space →L[ℂ] X.space), (∀ i, a i ∈ X.rightCommutant) →
    ∀ v : Fin n → X.space, ‖∑ i, a i (v i)‖ ^ 2 ≤
      const * (∑ i, ∑ j, ⟪v i, toFun (star (a i) * a j) (v j)⟫_ℂ).re

/-- The operator `ξ ∘ ζ⋆` of two bounded vectors, in the commutant of the right action. -/
def outer {X : Bimodule M N} {T : StandardForm N} (ξ ζ : T.boundedVectors X) :
    X.rightCommutant.toStarSubalgebra :=
  ⟨ξ.1 ∘L ContinuousLinearMap.adjoint ζ.1, mem_rightCommutant.2 fun y => by
    simpa using RelativeTensorProduct.sum_comp_adjoint_comp_right
      (fun _ : Unit => ξ) (fun _ => ζ) y⟩

/-- The underlying operator of `outer`. -/
@[simp] theorem coe_outer {X : Bimodule M N} {T : StandardForm N} (ξ ζ : T.boundedVectors X) :
    (outer ξ ζ : X.space →L[ℂ] X.space) = ξ.1 ∘L ContinuousLinearMap.adjoint ζ.1 := rfl

/-- The adjoint of `ξ ∘ ζ⋆` is `ζ ∘ ξ⋆`. -/
theorem star_outer {X : Bimodule M N} {T : StandardForm N} (ξ ζ : T.boundedVectors X) :
    star (outer ξ ζ) = outer ζ ξ := Subtype.ext <| by
  show star (ξ.1 ∘L ContinuousLinearMap.adjoint ζ.1) = ζ.1 ∘L ContinuousLinearMap.adjoint ξ.1
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

namespace IndexExpectation

variable {X : Bimodule M N} (D : X.IndexExpectation) {T : StandardForm N}

/-- The expectation takes its values in the image of the left action. -/
theorem exists_left_eq (a : X.rightCommutant.toStarSubalgebra) :
    ∃ m, X.left m = D.toFun a :=
  IsNormalMap.mem_range.mp (D.isExpectation.map_mem a.2)

/-- The central projection of `M` that cuts out the part on which the left action is faithful. -/
def support (_D : X.IndexExpectation) : M.toStarSubalgebra :=
  (IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose

/-- The support is central. -/
theorem commute_support (m : M.toStarSubalgebra) : Commute m D.support :=
  (IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.2.1 m

/-- The support acts as one. -/
@[simp] theorem left_support : X.left D.support = 1 :=
  (IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.2.2.1

/-- The support is idempotent. -/
theorem support_mul_support : D.support * D.support = D.support :=
  (IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.1.isIdempotentElem

/-- The support is self-adjoint. -/
@[simp] theorem star_support : star D.support = D.support :=
  (IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.1.isSelfAdjoint.star_eq

/-- The left action is isometric below the support. -/
theorem norm_left (m : M.toStarSubalgebra) (h : m * D.support = m) :
    ‖X.left m‖ = ‖(m : H →L[ℂ] H)‖ :=
  ((IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.2.2.2.2 m).trans
    (congrArg (fun a : M.toStarSubalgebra => ‖(a : H →L[ℂ] H)‖) h)

/-- The left action is injective below the support. -/
theorem eq_of_left_eq {a b : M.toStarSubalgebra} (ha : a * D.support = a)
    (hb : b * D.support = b) (h : X.left a = X.left b) : a = b := by
  have h0 := ((IsNormalMap.exists_central_projection_ker X.left X.left_normal).choose_spec.2.2.2.1
    (a - b)).1 (by rw [map_sub, h, sub_self])
  change (a - b) * D.support = 0 at h0
  rwa [sub_mul, ha, hb, sub_eq_zero] at h0

/-- Below the support, left multiples stay there. -/
theorem mul_mul_support (m : M.toStarSubalgebra) {a : M.toStarSubalgebra}
    (ha : a * D.support = a) : (a * m) * D.support = a * m := by
  rw [mul_assoc, (D.commute_support m).eq, ← mul_assoc, ha]

/-- Below the support the inverse of the left action is weakly continuous on bounded sets. -/
theorem tendsto_toWOT_of_left {α : Type*} {l : Filter α} {g : α → M.toStarSubalgebra}
    {g₀ : M.toStarSubalgebra} {r : ℝ} (hr : ∀ᶠ a in l, ‖(g a : H →L[ℂ] H)‖ ≤ r)
    (hg : ∀ a, g a * D.support = g a) (hg₀ : g₀ * D.support = g₀)
    (h : ∀ v w, Tendsto (fun a => ⟪w, X.left (g a) v⟫_ℂ) l (𝓝 ⟪w, X.left g₀ v⟫_ℂ)) :
    Tendsto (fun a => toWOT (g a)) l (𝓝 (toWOT g₀)) := by
  obtain ⟨c, hc, -, hcg⟩ := exists_scale r g₀
  rw [← tendsto_toWOT_smul_iff hc, tendsto_iff_ultrafilter]
  intro U hU
  have hball : ∀ᶠ a in (U : Filter α), ‖((c • g a : M.toStarSubalgebra) : H →L[ℂ] H)‖ ≤ 1 :=
    hU (hr.mono fun a ha => hcg _ ha)
  obtain ⟨z, -, hz⟩ := exists_tendsto_ultrafilter U (fun a => c • g a) hball
  have hzs : z * D.support = z := Subtype.ext <| ContinuousLinearMap.ext fun v =>
    ext_inner_left ℂ fun w => by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto] at hz
      refine tendsto_nhds_unique (hz ((D.support : H →L[ℂ] H) v) w) ?_
      refine (hz v w).congr fun a => ?_
      conv_lhs => rw [← hg a]
      rfl
  have hzc : z = c • g₀ := D.eq_of_left_eq hzs (by rw [smul_mul_assoc, hg₀]) <|
    ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => by
      refine tendsto_nhds_unique (IsNormalMap.tendsto X.left X.left_normal hball hz v w) ?_
      simpa [map_smul, inner_smul_right] using ((h v w).mono_left hU).const_mul c
  exact hzc ▸ hz

/-- The preimage below the support of a value of the expectation. -/
theorem exists_preimage (a : X.rightCommutant.toStarSubalgebra) :
    ∃ m, m * D.support = m ∧ X.left m = D.toFun a := by
  obtain ⟨m, hm⟩ := D.exists_left_eq a
  exact ⟨m * D.support, by rw [mul_assoc, D.support_mul_support],
    by rw [map_mul, left_support, mul_one, hm]⟩

/-- The expectation, with values in `M` below the support. -/
def expect : X.rightCommutant.toStarSubalgebra →ₗ[ℂ] M.toStarSubalgebra where
  toFun a := (D.exists_preimage a).choose
  map_add' a b := D.eq_of_left_eq (D.exists_preimage _).choose_spec.1
    (by rw [add_mul, (D.exists_preimage a).choose_spec.1, (D.exists_preimage b).choose_spec.1]) <| by
    rw [map_add, (D.exists_preimage _).choose_spec.2, (D.exists_preimage _).choose_spec.2,
      (D.exists_preimage _).choose_spec.2]
    exact D.isExpectation.map_add a.2 b.2
  map_smul' c a := D.eq_of_left_eq (D.exists_preimage _).choose_spec.1
    (by rw [RingHom.id_apply, smul_mul_assoc, (D.exists_preimage a).choose_spec.1]) <| by
    rw [map_smul, (D.exists_preimage _).choose_spec.2, (D.exists_preimage _).choose_spec.2]
    exact D.isExpectation.map_smul c a.2

/-- The defining property of `expect`. -/
@[simp] theorem left_expect (a : X.rightCommutant.toStarSubalgebra) :
    X.left (D.expect a) = D.toFun a :=
  (D.exists_preimage a).choose_spec.2

/-- The values of `expect` lie below the support. -/
theorem expect_mul_support (a : X.rightCommutant.toStarSubalgebra) :
    D.expect a * D.support = D.expect a :=
  (D.exists_preimage a).choose_spec.1

/-- `expect` commutes with adjoints. -/
theorem expect_star (a : X.rightCommutant.toStarSubalgebra) :
    D.expect (star a) = star (D.expect a) := by
  refine D.eq_of_left_eq (D.expect_mul_support _) ?_ ?_
  · have h := congrArg star (D.expect_mul_support a)
    rwa [star_mul, star_support, ← (D.commute_support _).eq] at h
  · rw [left_expect, StarHomClass.map_star X.left, left_expect]
    exact D.isExpectation.map_star a.2

/-- `expect` fixes the left action below the support. -/
theorem expect_left {m : M.toStarSubalgebra} {a : X.rightCommutant.toStarSubalgebra}
    (hm : m * D.support = m) (h : (a : X.space →L[ℂ] X.space) = X.left m) : D.expect a = m :=
  D.eq_of_left_eq (D.expect_mul_support a) hm <| by
    rw [left_expect, h]
    exact D.isExpectation.map_of_mem (IsNormalMap.mem_range.mpr ⟨m, rfl⟩)

/-- `expect` is linear over `M` on the left. -/
theorem expect_left_mul {m : M.toStarSubalgebra} {a b : X.rightCommutant.toStarSubalgebra}
    (h : (b : X.space →L[ℂ] X.space) = X.left m * (a : X.space →L[ℂ] X.space)) :
    D.expect b = m * D.expect a :=
  D.eq_of_left_eq (D.expect_mul_support b) (by rw [mul_assoc, D.expect_mul_support]) <| by
    rw [map_mul, left_expect, left_expect, h]
    exact D.isExpectation.map_mul_left (IsNormalMap.mem_range.mpr ⟨m, rfl⟩) a.2

/-- `expect` is linear over `M` on the right. -/
theorem expect_mul_left {m : M.toStarSubalgebra} {a b : X.rightCommutant.toStarSubalgebra}
    (h : (b : X.space →L[ℂ] X.space) = (a : X.space →L[ℂ] X.space) * X.left m) :
    D.expect b = D.expect a * m :=
  D.eq_of_left_eq (D.expect_mul_support b) (D.mul_mul_support m (D.expect_mul_support a)) <| by
    rw [map_mul, left_expect, left_expect, h]
    exact D.isExpectation.map_mul_right a.2 (IsNormalMap.mem_range.mpr ⟨m, rfl⟩)

/-- The complete inequality on a finite family with values in the subalgebra. -/
theorem bound_fintype {ι : Type*} [Fintype ι] (a : ι → X.rightCommutant.toStarSubalgebra)
    (v : ι → X.space) : ‖∑ i, (a i : X.space →L[ℂ] X.space) (v i)‖ ^ 2 ≤
      D.const * (∑ i, ∑ j, ⟪v i, X.left (D.expect (star (a i) * a j)) (v j)⟫_ℂ).re := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have h := D.bound _ (fun k => (a (e k) : X.space →L[ℂ] X.space)) (fun k => (a (e k)).2)
    fun k => v (e k)
  rw [e.sum_comp fun i => (a i : X.space →L[ℂ] X.space) (v i),
    e.sum_comp fun i => ∑ j, ⟪v i, D.toFun (star (a i : X.space →L[ℂ] X.space) *
      (a (e j) : X.space →L[ℂ] X.space)) (v (e j))⟫_ℂ] at h
  refine h.trans (le_of_eq (congrArg (fun z : ℂ => D.const * z.re) ?_))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.sum_comp fun j => ⟪v i, D.toFun (star (a i : X.space →L[ℂ] X.space) *
    (a j : X.space →L[ℂ] X.space)) (v j)⟫_ℂ]
  exact Finset.sum_congr rfl fun j _ => by rw [left_expect]; rfl

/-- A hermitian matrix over `M` below the support whose form is nonnegative on `X` has
nonnegative form in every representation. -/
theorem re_sum_inner_nonneg {ι : Type*} [Fintype ι] (G : ι → ι → M.toStarSubalgebra)
    (hG : ∀ i j, star (G i j) = G j i) (hz : ∀ i j, G i j * D.support = G i j)
    (h : ∀ v : ι → X.space, 0 ≤ (∑ i, ∑ j, ⟪v i, X.left (G i j) (v j)⟫_ℂ).re)
    (σ : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (w : ι → L) :
    0 ≤ (∑ i, ∑ j, ⟪w i, σ (G i j) (w j)⟫_ℂ).re := by
  classical
  have := X.leftImage.isClosed_toStarSubalgebra
  let π : X.leftImage.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space) :=
    X.leftImage.toStarSubalgebra.subtype
  let Gm : CStarMatrix ι ι X.leftImage.toStarSubalgebra :=
    CStarMatrix.ofMatrix fun i j => ⟨X.left (G i j), IsNormalMap.mem_range.mpr ⟨_, rfl⟩⟩
  have hval : ∀ v : ι → X.space,
      matrixForm π Gm v = ∑ i, ∑ j, ⟪v i, X.left (G i j) (v j)⟫_ℂ := fun v => by
    simp only [matrixForm, matrixAct, inner_sum]
    rfl
  obtain ⟨W, hW⟩ := exists_star_mul_self_eq_of_matrixForm_nonneg π Subtype.val_injective Gm
    (CStarMatrix.ext fun i j => Subtype.ext <| by
      show star (X.left (G j i)) = X.left (G i j)
      rw [← StarHomClass.map_star X.left, hG])
    (fun v => (h v).trans_eq (congrArg Complex.re (hval v).symm))
  have hW' : ∀ k i, ∃ m, m * D.support = m ∧ X.left m = W k i := fun k i => by
    obtain ⟨m, hm⟩ := IsNormalMap.mem_range.mp (W k i).2
    exact ⟨m * D.support, by rw [mul_assoc, D.support_mul_support],
      by rw [map_mul, left_support, mul_one, hm]⟩
  choose W' hW'1 hW'2 using hW'
  have hGW : ∀ i j, G i j = ∑ k, star (W' k i) * W' k j := fun i j => by
    refine D.eq_of_left_eq (hz i j)
      (by simp only [Finset.sum_mul, mul_assoc, hW'1]) ?_
    simp only [map_sum, map_mul, StarHomClass.map_star, hW'2]
    refine (congrArg (fun m : CStarMatrix ι ι X.leftImage.toStarSubalgebra =>
      (m i j : X.space →L[ℂ] X.space)) hW).trans ?_
    rw [CStarMatrix.mul_apply]
    simp [CStarMatrix.star_apply]
  calc (0 : ℝ) ≤ ∑ k, ‖∑ i, σ (W' k i) (w i)‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    _ = _ := by
      simp only [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_to_complex, ← Complex.re_sum, hGW,
        map_sum, map_mul, StarHomClass.map_star, sum_apply, mul_apply_eq_comp, sum_inner,
        inner_sum, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      refine congrArg Complex.re ?_
      rw [Finset.sum_comm]
      refine Eq.trans ?_ Finset.sum_comm
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **Inequality of Schwarz** for `expect`: the form of `E(aᵢ⋆ aⱼ)` dominates that of
`E(aᵢ)⋆ E(aⱼ)`. -/
theorem norm_sum_expect_sq_le {ι : Type*} [Fintype ι]
    (σ : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (a : ι → X.rightCommutant.toStarSubalgebra) (w : ι → L) :
    ‖∑ i, σ (D.expect (a i)) (w i)‖ ^ 2 ≤
      (∑ i, ∑ j, ⟪w i, σ (D.expect (star (a i) * a j)) (w j)⟫_ℂ).re := by
  let e : ι → X.rightCommutant.toStarSubalgebra := fun i =>
    ⟨X.left (D.expect (a i)),
      leftImage_le_rightCommutant X (IsNormalMap.mem_range.mpr ⟨_, rfl⟩)⟩
  let b : ι → X.rightCommutant.toStarSubalgebra := fun i => a i - e i
  set G : ι → ι → M.toStarSubalgebra := fun i j =>
    D.expect (star (a i) * a j) - star (D.expect (a i)) * D.expect (a j)
  have hb : ∀ i j, D.expect (star (b i) * b j) = G i j := by
    intro i j
    have h1 : D.expect (star (e i) * a j) = star (D.expect (a i)) * D.expect (a j) :=
      D.expect_left_mul (by rw [map_star]; rfl)
    have h2 : D.expect (star (a i) * e j) = star (D.expect (a i)) * D.expect (a j) :=
      (D.expect_mul_left rfl).trans (by rw [D.expect_star])
    have h3 : D.expect (star (e i) * e j) = star (D.expect (a i)) * D.expect (a j) :=
      D.expect_left (by rw [mul_assoc, D.expect_mul_support]) (by rw [map_mul, map_star]; rfl)
    simp only [b, star_sub, sub_mul, mul_sub, map_sub, h1, h2, h3, sub_self, sub_zero, G]
  have hG : ∀ i j, star (G i j) = G j i := fun i j => by
    simp only [G, star_sub, star_mul, star_star, ← D.expect_star]
  have h := D.re_sum_inner_nonneg G hG (fun i j => by
    simp only [G, sub_mul, mul_assoc, D.expect_mul_support]) (fun v => ?_) σ w
  · have he : ∑ i, ∑ j, ⟪w i, σ (star (D.expect (a i)) * D.expect (a j)) (w j)⟫_ℂ =
        ((‖∑ i, σ (D.expect (a i)) (w i)‖ ^ 2 : ℝ) : ℂ) := by
      refine Eq.trans ?_ ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (∑ i, σ (D.expect (a i)) (w i))).trans
        (by rw [Complex.ofReal_pow]; rfl))
      simp only [sum_inner, inner_sum, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      exact Finset.sum_comm
    simp only [G, map_sub, sub_apply, inner_sub_right, Finset.sum_sub_distrib, Complex.sub_re,
      he, Complex.ofReal_re] at h
    linarith
  · have h' := (sq_nonneg _).trans (D.bound_fintype b v)
    simp only [hb] at h'
    exact nonneg_of_mul_nonneg_right h' D.const_pos

/-- The `M`-valued form `ξ, ζ ↦ E(ξ ∘ ζ⋆)` on bounded vectors. -/
def pair (ξ ζ : T.boundedVectors X) : M.toStarSubalgebra := D.expect (outer ξ ζ)

/-- The defining property of `pair`. -/
theorem left_pair (ξ ζ : T.boundedVectors X) :
    X.left (D.pair ξ ζ) = D.toFun (ξ.1 ∘L ContinuousLinearMap.adjoint ζ.1) :=
  D.left_expect _

/-- `pair` is hermitian. -/
theorem star_pair (ξ ζ : T.boundedVectors X) : star (D.pair ξ ζ) = D.pair ζ ξ := by
  rw [pair, ← D.expect_star, star_outer]; rfl

/-- `pair` is additive in the first vector. -/
theorem pair_add_left (ξ ξ' ζ : T.boundedVectors X) :
    D.pair (ξ + ξ') ζ = D.pair ξ ζ + D.pair ξ' ζ := by
  rw [pair, pair, pair, ← map_add]
  exact congrArg D.expect (Subtype.ext (ContinuousLinearMap.add_comp _ _ _))

/-- `pair` is homogeneous in the first vector. -/
theorem pair_smul_left (c : ℂ) (ξ ζ : T.boundedVectors X) :
    D.pair (c • ξ) ζ = c • D.pair ξ ζ := by
  rw [pair, pair, ← map_smul]
  exact congrArg D.expect (Subtype.ext (ContinuousLinearMap.smul_comp c _ _))

/-- `pair` is linear over `M` in the first vector. -/
theorem pair_left_mul {m : M.toStarSubalgebra} {ξ ξ' ζ : T.boundedVectors X}
    (h : ξ'.1 = X.left m ∘L ξ.1) : D.pair ξ' ζ = m * D.pair ξ ζ :=
  D.expect_left_mul (by
    rw [coe_outer, coe_outer, h, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc])

/-- `pair` is conjugate-linear over `M` in the second vector. -/
theorem pair_mul_left {m : M.toStarSubalgebra} {ξ ζ ζ' : T.boundedVectors X}
    (h : ζ'.1 = X.left m ∘L ζ.1) : D.pair ξ ζ' = D.pair ξ ζ * star m := by
  rw [← D.star_pair ζ' ξ, D.pair_left_mul h, star_mul, star_pair]

/-- The action of `N` moves across `pair` with an adjoint. -/
theorem pair_balanced {n : N.toStarSubalgebra} {ξ ξ' ζ ζ' : T.boundedVectors X}
    (hξ : ξ'.1 = ξ.1 ∘L T.rep n) (hζ : ζ'.1 = ζ.1 ∘L T.rep (star n)) :
    D.pair ξ' ζ = D.pair ξ ζ' := by
  refine congrArg D.expect (Subtype.ext ?_)
  rw [coe_outer, coe_outer, hξ, hζ, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint (T.rep _), ← map_star, star_star,
    ContinuousLinearMap.comp_assoc]

/-- **Domination.** The form of `pair` dominates `ξ⋆`, up to the constant. -/
theorem norm_sum_adjoint_sq_le {ι : Type*} [Fintype ι] (ξ : ι → T.boundedVectors X)
    (x : ι → X.space) : ‖∑ i, ContinuousLinearMap.adjoint (ξ i).1 (x i)‖ ^ 2 ≤
      D.const * (∑ i, ∑ j, ⟪x i, X.left (D.pair (ξ i) (ξ j)) (x j)⟫_ℂ).re := by
  classical
  have := X.rightCommutant.isClosed_toStarSubalgebra
  let π : X.rightCommutant.toStarSubalgebra →⋆ₐ[ℂ] (X.space →L[ℂ] X.space) :=
    X.rightCommutant.toStarSubalgebra.subtype
  let G : CStarMatrix ι ι X.rightCommutant.toStarSubalgebra :=
    CStarMatrix.ofMatrix fun i j => outer (ξ i) (ξ j)
  have hval : ∀ v : ι → X.space, matrixForm π G v =
      ((‖∑ i, ContinuousLinearMap.adjoint (ξ i).1 (v i)‖ ^ 2 : ℝ) : ℂ) := fun v => by
    refine Eq.trans ?_ ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
      (∑ i, ContinuousLinearMap.adjoint (ξ i).1 (v i))).trans
      (by rw [Complex.ofReal_pow]; rfl))
    simp only [matrixForm, matrixAct, inner_sum, sum_inner,
      ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_comm
  obtain ⟨W, hW⟩ := exists_star_mul_self_eq_of_matrixForm_nonneg π Subtype.val_injective G
    (CStarMatrix.ext fun i j => star_outer _ _)
    (fun v => by rw [hval, Complex.ofReal_re]; exact sq_nonneg _)
  have hG : ∀ i j, outer (ξ i) (ξ j) = ∑ k, star (W k i) * W k j := fun i j => by
    show G i j = _
    rw [hW, CStarMatrix.mul_apply]
    rfl
  calc ‖∑ i, ContinuousLinearMap.adjoint (ξ i).1 (x i)‖ ^ 2
      = ∑ k, ‖matrixAct π W x k‖ ^ 2 := by
        rw [← Complex.ofReal_inj, ← hval, hW, matrixForm_star_mul_self]
    _ ≤ ∑ k, D.const *
        (∑ i, ∑ j, ⟪x i, X.left (D.expect (star (W k i) * W k j)) (x j)⟫_ℂ).re :=
        Finset.sum_le_sum fun k _ => D.bound_fintype (fun i => W k i) x
    _ = _ := by
        rw [← Finset.mul_sum, ← Complex.re_sum]
        congr 2
        simp only [pair, hG, map_sum, sum_apply, inner_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The form of `pair` is nonnegative in every representation. -/
theorem re_sum_pair_nonneg {ι : Type*} [Fintype ι]
    (σ : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (ξ : ι → T.boundedVectors X) (w : ι → L) :
    0 ≤ (∑ i, ∑ j, ⟪w i, σ (D.pair (ξ i) (ξ j)) (w j)⟫_ℂ).re :=
  D.re_sum_inner_nonneg (fun i j => D.pair (ξ i) (ξ j)) (fun _ _ => D.star_pair _ _)
    (fun _ _ => D.expect_mul_support _)
    (fun v => nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (D.norm_sum_adjoint_sq_le ξ v))
      D.const_pos) σ w

end IndexExpectation

end Bimodule

end VonNeumannAlgebra
