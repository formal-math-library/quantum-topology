/-
Real forms of a space with a Hermitian form.
-/
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.CircleForms
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Real forms of a Hermitian space

The holomorphic representatives of the classes of a Lagrangian subgroup span a real subspace `W`
of the holomorphic forms on which the imaginary part of the Hermitian form vanishes and which is
maximal so.  Everything about periods follows: no form is orthogonal to `W`, conjugation with
respect to `W` is an isometry, and functionals are given by values on a basis of `W`.

## Main results

* `FarTopology.ConformalBlocks.mem_span_image_of_forall_im_inner_eq_zero`: maximality.
* `FarTopology.ConformalBlocks.exists_reflection_of_isotropic`: the conjugation.
* `FarTopology.ConformalBlocks.existsUnique_inner_eq`: forms with given periods on a basis.
-/

namespace FarTopology.ConformalBlocks

open Module Submodule
open scoped ComplexConjugate InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Isotropic

variable {W : Submodule ℝ V}

/-- A vector of a maximal isotropic real subspace which is orthogonal to it vanishes, so no vector
is. -/
theorem eq_zero_of_inner_eq_zero_of_maximal
    (hmax : ∀ x : V, (∀ w ∈ W, (⟪w, x⟫_ℂ).im = 0) → x ∈ W) {d : V}
    (h : ∀ w ∈ W, ⟪w, d⟫_ℂ = 0) : d = 0 :=
  inner_self_eq_zero.1 (h d (hmax d fun w hw => by rw [h w hw, Complex.zero_im]))

/-- **Conjugation with respect to a maximal isotropic real subspace** `W` is an isometry, and its
graph consists of the pairs whose values on `W` are conjugate. -/
theorem exists_reflection_of_isotropic [FiniteDimensional ℂ V]
    (hiso : ∀ u ∈ W, ∀ w ∈ W, (⟪u, w⟫_ℂ).im = 0)
    (hmax : ∀ x : V, (∀ w ∈ W, (⟪w, x⟫_ℂ).im = 0) → x ∈ W) :
    ∃ N : V →ₗ[ℝ] V, (∀ k, ‖N k‖ = ‖k‖) ∧
      ∀ h k, h = N k ↔ ∀ w ∈ W, ⟪w, h⟫_ℂ = conj ⟪w, k⟫_ℂ := by
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  have key : ∀ k, ∀ w ∈ W, ⟪w, W.reflection k⟫_ℂ = conj ⟪w, k⟫_ℂ := fun k w hw => by
    have h1 : (⟪w, k - W.starProjection k⟫_ℂ).re = 0 :=
      inner_right_of_mem_orthogonal hw (W.sub_starProjection_mem_orthogonal k)
    have h2 := hiso w hw _ (W.starProjection_apply_mem k)
    have h3 : ⟪w, W.reflection k⟫_ℂ =
        ⟪w, W.starProjection k⟫_ℂ - ⟪w, k - W.starProjection k⟫_ℂ := by
      rw [← inner_sub_right, reflection_apply]
      congr 1
      abel
    rw [h3]
    rw [inner_sub_right, Complex.sub_re] at h1
    rw [inner_sub_right]
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im] <;> linarith
  refine ⟨W.reflection.toLinearEquiv.toLinearMap, fun k => W.reflection.norm_map k,
    fun h k => ⟨?_, fun hh => sub_eq_zero.1 (eq_zero_of_inner_eq_zero_of_maximal hmax ?_)⟩⟩
  · rintro rfl w hw
    exact key k w hw
  · exact fun w hw => by simp [inner_sub_right, hh w hw, key k w hw]

/-- A real basis of a maximal isotropic subspace is linearly independent over `ℂ`. -/
theorem linearIndependent_complex_of_isotropic {ι : Type*} {v : ι → V}
    (hiso : ∀ u ∈ W, ∀ w ∈ W, (⟪u, w⟫_ℂ).im = 0) (hv : ∀ i, v i ∈ W)
    (hli : LinearIndependent ℝ v) : LinearIndependent ℂ v := by
  refine linearIndependent_iff'.2 fun s z hz => ?_
  set x := ∑ i ∈ s, (z i).re • v i with hx
  set y := ∑ i ∈ s, (z i).im • v i with hy
  have hxy : x + Complex.I • y = 0 := by
    rw [← hz, hx, hy, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm Complex.I,
      Complex.re_add_im]
  have hxW : x ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hv i)
  have hyW : y ∈ W := W.sum_mem fun i _ => W.smul_mem _ (hv i)
  have key : ∀ w ∈ W, ⟪w, x⟫_ℂ = 0 ∧ ⟪w, y⟫_ℂ = 0 := fun w hw => by
    have h : ⟪w, x⟫_ℂ + Complex.I * ⟪w, y⟫_ℂ = 0 := by
      rw [← inner_smul_right, ← inner_add_right, hxy, inner_zero_right]
    have h1 := hiso w hw x hxW
    have h2 := hiso w hw y hyW
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im] at hre him
    exact ⟨Complex.ext (by simp; linarith) h1, Complex.ext (by simp; linarith) h2⟩
  have hx0 := linearIndependent_iff'.1 hli s _ (inner_self_eq_zero.1 (key x hxW).1)
  have hy0 := linearIndependent_iff'.1 hli s _ (inner_self_eq_zero.1 (key y hyW).2)
  exact fun i hi => Complex.ext (hx0 i hi) (hy0 i hi)

/-- A spanning family of a maximal isotropic subspace spans over `ℂ`. -/
theorem span_complex_eq_top_of_maximal [FiniteDimensional ℂ V] {ι : Type*} {v : ι → V}
    (hmax : ∀ x : V, (∀ w ∈ W, (⟪w, x⟫_ℂ).im = 0) → x ∈ W)
    (hv : W = span ℝ (Set.range v)) : span ℂ (Set.range v) = ⊤ := by
  refine orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun d hd => ?_)
  refine eq_zero_of_inner_eq_zero_of_maximal hmax fun w hw => inner_right_of_mem_orthogonal ?_ hd
  rw [hv] at hw
  exact span_le_restrictScalars ℝ ℂ _ hw

/-- **Values on a basis of a maximal isotropic subspace**: there is exactly one vector with given
values. -/
theorem existsUnique_inner_eq [FiniteDimensional ℂ V] {n : ℕ} {v : Fin n → V}
    (hiso : ∀ u ∈ W, ∀ w ∈ W, (⟪u, w⟫_ℂ).im = 0)
    (hmax : ∀ x : V, (∀ w ∈ W, (⟪w, x⟫_ℂ).im = 0) → x ∈ W)
    (hli : LinearIndependent ℝ v) (hv : W = span ℝ (Set.range v)) (φ : Fin n → ℂ) :
    ∃! h : V, ∀ i, ⟪v i, h⟫_ℂ = φ i := by
  have hmem : ∀ i, v i ∈ W := fun i => hv ▸ subset_span (Set.mem_range_self i)
  let B := Basis.mk (linearIndependent_complex_of_isotropic hiso hmem hli)
    (span_complex_eq_top_of_maximal hmax hv).ge
  have hinj : ∀ d : V, (∀ i, ⟪v i, d⟫_ℂ = 0) → d = 0 := fun d hd =>
    eq_zero_of_inner_eq_zero_of_maximal hmax fun w hw => by
      rw [hv] at hw
      induction hw using span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hd i
      | zero => exact inner_zero_left _
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul r x _ hx => rw [← Complex.coe_smul, inner_smul_left, hx, mul_zero]
  let T : V →ₗ[ℂ] Fin n → ℂ := LinearMap.pi fun i => (innerSL ℂ (v i)).toLinearMap
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun d hd =>
    hinj d fun i => congrFun hd i
  obtain ⟨h, hh⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_fin_fun, finrank_eq_card_basis B, Fintype.card_fin])).1 hT φ
  exact ⟨h, fun i => congrFun hh i, fun h' hh' => hT <| funext fun i => by
    rw [hh]
    exact hh' i⟩

end Isotropic

section Lattice

variable {M : Type*} [AddCommGroup M] {Θ : M →+ V} {β : M →ₗ[ℤ] M →ₗ[ℤ] ℤ} {c : ℝ}
  {L : Submodule ℤ M}

/-- The images of classes orthogonal for `β` have real products. -/
theorem im_inner_eq_zero_of_apply_eq_zero (hc : c ≠ 0)
    (hβ : ∀ a b, (β a b : ℝ) = c * (⟪Θ a, Θ b⟫_ℂ).im) {A B : Set M}
    (h : ∀ a ∈ A, ∀ b ∈ B, β a b = 0) :
    ∀ u ∈ span ℝ (Θ '' A), ∀ w ∈ span ℝ (Θ '' B), (⟪u, w⟫_ℂ).im = 0 := by
  intro u hu
  induction hu using span_induction with
  | zero => simp
  | add x y _ _ hx hy => intro w hw; simp [hx w hw, hy w hw, inner_add_left]
  | smul r x _ hx =>
    intro w hw
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul, hx w hw,
      mul_zero]
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    intro w hw
    induction hw using span_induction with
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy, inner_add_right]
    | smul r x _ hx =>
      rw [← Complex.coe_smul, inner_smul_right, Complex.im_ofReal_mul, hx, mul_zero]
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have := hβ a b
      rw [h a ha b hb, Int.cast_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hc

/-- Integral relations of a real combination: the classes `∑ ψ (r k) • a k` over coordinates
integral on the coefficients. -/
theorem exists_integral_relations
    (hβ : ∀ a b, (β a b : ℝ) = c * (⟪Θ a, Θ b⟫_ℂ).im) {κ : Type*} [Fintype κ] (a : κ → M)
    (r : κ → ℝ) :
    ∃ (m : ℕ) (q : Fin m → κ → ℤ) (t : Fin m → ℝ), (∀ k, r k = ∑ j, (q j k : ℝ) * t j) ∧
      ∀ b : M, (⟪Θ b, ∑ k, r k • Θ (a k)⟫_ℂ).im = 0 → ∀ j, β b (∑ k, q j k • a k) = 0 := by
  obtain ⟨m, ψ, t, hint, hsum⟩ :=
    StableMappingClass.Moduli.exists_integral_coordinates (Set.finite_range r)
  choose q hq using fun j k => hint j (r k) (Set.mem_range_self k)
  refine ⟨m, q, t, fun k => ?_, fun b hb j => ?_⟩
  · rw [hsum _ (Set.mem_range_self k)]
    exact Finset.sum_congr rfl fun j _ => by rw [hq, Rat.cast_intCast]
  have h0 : ∑ k, r k * (β b (a k) : ℝ) = 0 := by
    have : ∀ k, r k * (β b (a k) : ℝ) = c * (⟪Θ b, r k • Θ (a k)⟫_ℂ).im := fun k => by
      rw [hβ, ← Complex.coe_smul, inner_smul_right, Complex.im_ofReal_mul]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, ← Complex.im_sum, ← inner_sum,
      hb, mul_zero]
  have h1 : ∑ k, (q j k : ℚ) * (β b (a k) : ℚ) = 0 := by
    have h := congrArg (ψ j) h0
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (r k), ← zsmul_eq_mul (r k), map_zsmul, hq, zsmul_eq_mul, mul_comm]
  simp only [map_sum, map_zsmul, smul_eq_mul]
  exact_mod_cast h1

/-- **Maximality**: a vector with real products against the images of a Lagrangian subgroup is a
real combination of them. -/
theorem mem_span_image_of_forall_im_inner_eq_zero
    (hβ : ∀ a b, (β a b : ℝ) = c * (⟪Θ a, Θ b⟫_ℂ).im) (hΘ : span ℝ (Set.range Θ) = ⊤)
    (hL : ∀ x, (∀ b ∈ L, β b x = 0) → x ∈ L) {x : V}
    (hx : ∀ w ∈ span ℝ (Θ '' (L : Set M)), (⟪w, x⟫_ℂ).im = 0) :
    x ∈ span ℝ (Θ '' (L : Set M)) := by
  obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hΘ.ge (mem_top : x ∈ ⊤))
  have hxl : (l.sum fun i r => r • Θ i) = ∑ k : l.support, l k • Θ (k : M) :=
    (Finset.sum_coe_sort l.support fun i => l i • Θ i).symm
  rw [hxl] at hx ⊢
  obtain ⟨m, q, t, hr, hq⟩ :=
    exists_integral_relations hβ (fun k : l.support => (k : M)) fun k => l k
  have hmem : ∀ j, ∑ k : l.support, q j k • (k : M) ∈ L := fun j => hL _ fun b hb =>
    hq b (hx _ (subset_span (Set.mem_image_of_mem Θ hb))) j
  have hexp : ∑ k : l.support, l k • Θ (k : M) =
      ∑ j, t j • Θ (∑ k : l.support, q j k • (k : M)) := by
    simp only [map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr k, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
  rw [hexp]
  exact sum_mem fun j _ => smul_mem _ _ (subset_span (Set.mem_image_of_mem Θ (hmem j)))

/-- With a nondegenerate pairing, independent classes have independent images. -/
theorem linearIndependent_real_of_nondegenerate
    (hβ : ∀ a b, (β a b : ℝ) = c * (⟪Θ a, Θ b⟫_ℂ).im)
    (hnd : ∀ x, (∀ b, β b x = 0) → x = 0) {ι : Type*} [Fintype ι] {a : ι → M}
    (ha : LinearIndependent ℤ a) : LinearIndependent ℝ fun i => Θ (a i) := by
  refine Fintype.linearIndependent_iff.2 fun r hr i => ?_
  obtain ⟨m, q, t, hrt, hq⟩ := exists_integral_relations hβ a r
  have hzero : ∀ j, ∑ k, q j k • a k = 0 := fun j => hnd _ fun b => hq b (by simp [hr]) j
  rw [hrt i]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Fintype.linearIndependent_iff.1 ha _ (hzero j) i, Int.cast_zero, zero_mul]

/-- A generating family of `L` spans the real span of its images. -/
theorem span_image_eq_span_range {ι : Type*} {a : ι → M} (ha : span ℤ (Set.range a) = L) :
    span ℝ (Θ '' (L : Set M)) = span ℝ (Set.range fun i => Θ (a i)) := by
  refine le_antisymm (span_le.2 ?_) (span_mono ?_)
  · rintro - ⟨x, hx, rfl⟩
    have h : Θ x ∈ span ℤ (Set.range fun i => Θ (a i)) := by
      rw [← ha] at hx
      have h' := mem_map_of_mem (f := Θ.toIntLinearMap) hx
      rwa [map_span, ← Set.range_comp] at h'
    exact span_le_restrictScalars ℤ ℝ _ h
  · rintro - ⟨i, rfl⟩
    exact ⟨a i, ha ▸ subset_span (Set.mem_range_self i), rfl⟩

end Lattice

end FarTopology.ConformalBlocks
