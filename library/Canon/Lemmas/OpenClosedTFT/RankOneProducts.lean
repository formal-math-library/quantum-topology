/-
Degrees of linear maps between tensor products of graded spaces, and rank-one products on the
superplane, for the tests of the degree axiom of open-closed topological field theories.
-/
import Canon.Lemmas.OpenClosedTFT.ScalarTheory

/-!
# Rank-one products on the superplane

The degree `OpenClosedTopologicalFieldTheory.HasDegree` of a linear map between tensor products
of graded spaces is read on tensors of homogeneous vectors.  On the superplane, the plane
`ℂ × ℂ` with an even and an odd axis, the rank-one maps
`x₁ ⊗ ⋯ ⊗ x_m ↦ (φ₁ x₁ ⋯ φ_m x_m) • e₁ ⊗ ⋯ ⊗ e_n` have a degree, or none, according to the
functionals `φᵢ` and the vectors `eⱼ`.

## Main definitions

* `OpenClosedTopologicalFieldTheory.superPlane`: the grading of `ℂ × ℂ` by its two axes.
* `OpenClosedTopologicalFieldTheory.rankOneProduct φ e`: the rank-one map of the functionals
  `φ` and the vectors `e`.

## Main statements

* `OpenClosedTopologicalFieldTheory.hasDegree_of_tprod`: the degree of a linear map is decided
  on tensors of homogeneous vectors.
* `OpenClosedTopologicalFieldTheory.hasDegree_rankOneProduct`: the rank-one map of the first
  coordinate functionals and of homogeneous vectors has the sum of their degrees as degree.
* `OpenClosedTopologicalFieldTheory.hasDegree_zero_rankOneProduct`: the rank-one map of
  functionals which kill the odd axis and of even vectors has degree zero.
* `OpenClosedTopologicalFieldTheory.smul_mem_of_hasDegree_rankOneProduct`,
  `OpenClosedTopologicalFieldTheory.mul_eq_zero_of_hasDegree_rankOneProduct`: what a degree of a
  rank-one map with one input and one output, or with two inputs and no output, asks.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory

open TensorProduct

section Degree

variable {ι κ : Type} [Fintype ι] [Fintype κ] {V : ι → Type} {V' : κ → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ j, AddCommGroup (V' j)]
  [∀ j, Module ℂ (V' j)] {G : ∀ i, SuperVectorSpace ℂ (V i)}
  {G' : ∀ j, SuperVectorSpace ℂ (V' j)} {f : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j} {δ : ZMod 2}

/-- A linear map has the degree `δ` as soon as it carries every tensor of homogeneous vectors
to the part whose degree is the sum of their degrees plus `δ`. -/
theorem hasDegree_of_tprod
    (h : ∀ (d : ι → ZMod 2) (x : ∀ i, V i), (∀ i, x i ∈ (G i).part (d i)) →
      f (⨂ₜ[ℂ] i, x i) ∈ tensorPart G' (∑ i, d i + δ)) : HasDegree G G' f δ := by
  intro e t ht
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht
  · rintro _ ⟨d, x, hx, rfl, rfl⟩
    exact h d x hx
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- A linear map of degree `δ` carries a tensor of homogeneous vectors to the part whose degree
is the sum of their degrees plus `δ`. -/
theorem HasDegree.apply_tprod (hf : HasDegree G G' f δ) {d : ι → ZMod 2} {x : ∀ i, V i}
    (hx : ∀ i, x i ∈ (G i).part (d i)) :
    f (⨂ₜ[ℂ] i, x i) ∈ tensorPart G' (∑ i, d i + δ) :=
  hf _ _ (tprod_mem_tensorPart G hx)

/-- The zero map has every degree. -/
theorem hasDegree_zero_map (δ : ZMod 2) :
    HasDegree G G' (0 : (⨂[ℂ] i, V i) →ₗ[ℂ] ⨂[ℂ] j, V' j) δ := fun _ _ _ =>
  Submodule.zero_mem _

end Degree

section Factors

/-- A tensor with a single factor which lies in the part of degree `e` is a vector of degree
`e`. -/
theorem subsingletonEquiv_mem_part {V : Fin 1 → Type} [∀ j, AddCommGroup (V j)]
    [∀ j, Module ℂ (V j)] (G : ∀ j, SuperVectorSpace ℂ (V j)) {e : ZMod 2}
    {t : ⨂[ℂ] j, V j} (ht : t ∈ tensorPart G e) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) t ∈ (G 0).part e := by
  refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht
  · rintro _ ⟨d, x, hx, rfl, rfl⟩
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, Fin.sum_univ_one]
    exact hx 0
  · rw [map_zero]
    exact Submodule.zero_mem _
  · rw [map_add]
    exact Submodule.add_mem _ ha hb
  · rw [map_smul]
    exact Submodule.smul_mem _ c ha

/-- In a tensor product without factors only zero has the degree one. -/
theorem eq_zero_of_mem_tensorPart_one {ι : Type} [Fintype ι] [IsEmpty ι] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (G : ∀ i, SuperVectorSpace ℂ (V i))
    {t : ⨂[ℂ] i, V i} (ht : t ∈ tensorPart G 1) : t = 0 := by
  have hbot : tensorPart G 1 = ⊥ := by
    rw [tensorPart, Submodule.span_eq_bot]
    rintro t ⟨d, x, -, hd, -⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hd
    exact absurd hd (by decide)
  rw [hbot] at ht
  exact (Submodule.mem_bot ℂ).1 ht

end Factors

section SuperPlane

/-- The superplane: the plane `ℂ × ℂ` whose even vectors are the `(z, 0)` and whose odd vectors
are the `(0, z)`. -/
def superPlane : SuperVectorSpace ℂ (ℂ × ℂ) where
  part e :=
    if e = 0 then LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) else LinearMap.ker (LinearMap.fst ℂ ℂ ℂ)
  isCompl := by
    simp only [if_true, show (1 : ZMod 2) ≠ 0 by decide, if_false]
    rw [← LinearMap.range_inl, ← LinearMap.range_inr]
    exact LinearMap.isCompl_range_inl_inr

/-- The even vectors of the superplane are those whose second coordinate vanishes. -/
theorem mem_superPlane_zero {z : ℂ × ℂ} : z ∈ superPlane.part 0 ↔ z.2 = 0 := by
  simp [superPlane]

/-- The odd vectors of the superplane are those whose first coordinate vanishes. -/
theorem mem_superPlane_one {z : ℂ × ℂ} : z ∈ superPlane.part 1 ↔ z.1 = 0 := by
  simp [superPlane]

/-- The rank-one map `x₁ ⊗ ⋯ ⊗ x_m ↦ (φ₁ x₁ ⋯ φ_m x_m) • e₁ ⊗ ⋯ ⊗ e_n` of the functionals `φᵢ`
and the vectors `eⱼ` of the plane. -/
def rankOneProduct {m n : ℕ} (φ : Fin m → (ℂ × ℂ →ₗ[ℂ] ℂ)) (e : Fin n → ℂ × ℂ) :
    (⨂[ℂ] _ : Fin m, ℂ × ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ × ℂ :=
  (LinearMap.toSpanSingleton ℂ _ (⨂ₜ[ℂ] j, e j)) ∘ₗ
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compLinearMap φ)

variable {m n : ℕ} (φ : Fin m → (ℂ × ℂ →ₗ[ℂ] ℂ)) (e : Fin n → ℂ × ℂ)

/-- The rank-one map on a tensor of vectors. -/
theorem rankOneProduct_tprod (x : Fin m → ℂ × ℂ) :
    rankOneProduct φ e (⨂ₜ[ℂ] i, x i) = (∏ i, φ i (x i)) • ⨂ₜ[ℂ] j, e j := by
  simp [rankOneProduct]

/-- The rank-one map vanishes when one of its vectors is zero. -/
theorem rankOneProduct_eq_zero {j : Fin n} (hj : e j = 0) : rankOneProduct φ e = 0 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change rankOneProduct φ e (⨂ₜ[ℂ] i, x i) = 0
  rw [rankOneProduct_tprod, (PiTensorProduct.tprod ℂ).map_coord_zero j hj, smul_zero]

/-- The rank-one map of the first coordinate functionals and of homogeneous vectors: its degree
is the sum of the degrees of the vectors, because the first coordinate kills the odd axis. -/
theorem hasDegree_rankOneProduct {d' : Fin n → ZMod 2}
    (he : ∀ j, e j ∈ superPlane.part (d' j)) :
    HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin n => superPlane)
      (rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) e) (∑ j, d' j) := by
  refine hasDegree_of_tprod fun d x hx => ?_
  rw [rankOneProduct_tprod]
  by_cases hd : ∃ i, d i = 1
  · obtain ⟨i, hi⟩ := hd
    have hxi := hx i
    rw [hi, mem_superPlane_one] at hxi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hxi, zero_smul]
    exact Submodule.zero_mem _
  · have h0 : ∀ i, d i = 0 := fun i =>
      (zmodTwo_eq_zero_or_one (d i)).resolve_right fun h1 => hd ⟨i, h1⟩
    rw [Finset.sum_congr rfl fun i _ => h0 i, Finset.sum_const_zero, zero_add]
    exact Submodule.smul_mem _ _ (tprod_mem_tensorPart (fun _ : Fin n => superPlane) he)

/-- The rank-one map of functionals `x ↦ x.1 + γ i * x.2` whose numbers `γ i` all vanish, and
of homogeneous vectors: its degree is the sum of the degrees of the vectors. -/
theorem hasDegree_rankOneProduct_of_eq_zero {γ : Fin m → ℂ} (hγ : ∀ i, γ i = 0)
    {d' : Fin n → ZMod 2} (he : ∀ j, e j ∈ superPlane.part (d' j)) :
    HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin n => superPlane)
      (rankOneProduct (fun i => LinearMap.fst ℂ ℂ ℂ + γ i • LinearMap.snd ℂ ℂ ℂ) e)
      (∑ j, d' j) := by
  have hφ : (fun i : Fin m => LinearMap.fst ℂ ℂ ℂ + γ i • LinearMap.snd ℂ ℂ ℂ) =
      fun _ => LinearMap.fst ℂ ℂ ℂ := by
    funext i
    rw [hγ i, zero_smul, add_zero]
  rw [hφ]
  exact hasDegree_rankOneProduct e he

/-- The rank-one map of functionals `x ↦ x.1 + γ i * x.2` whose numbers `γ i` all vanish, and
of even vectors, has degree zero. -/
theorem hasDegree_zero_rankOneProduct {γ : Fin m → ℂ} (hγ : ∀ i, γ i = 0)
    (he : ∀ j, (e j).2 = 0) :
    HasDegree (fun _ : Fin m => superPlane) (fun _ : Fin n => superPlane)
      (rankOneProduct (fun i => LinearMap.fst ℂ ℂ ℂ + γ i • LinearMap.snd ℂ ℂ ℂ) e) 0 := by
  have h := hasDegree_rankOneProduct_of_eq_zero e hγ (d' := fun _ => 0)
    fun j => mem_superPlane_zero.2 (he j)
  rwa [Finset.sum_const_zero] at h

/-- A rank-one map of degree zero with one input and one output: the value of the functional
on a homogeneous vector, times the output vector, has the degree of the input. -/
theorem smul_mem_of_hasDegree_rankOneProduct (φ : Fin 1 → (ℂ × ℂ →ₗ[ℂ] ℂ))
    (e : Fin 1 → ℂ × ℂ)
    (h : HasDegree (fun _ : Fin 1 => superPlane) (fun _ : Fin 1 => superPlane)
      (rankOneProduct φ e) 0) {d : ZMod 2} {x : ℂ × ℂ} (hx : x ∈ superPlane.part d) :
    φ 0 x • e 0 ∈ superPlane.part d := by
  have h1 := h.apply_tprod (d := fun _ => d) (x := fun _ => x) fun _ => hx
  rw [rankOneProduct_tprod, Fin.sum_univ_one, add_zero, Fin.prod_univ_one] at h1
  have h2 := subsingletonEquiv_mem_part (fun _ : Fin 1 => superPlane) h1
  rwa [map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod] at h2

/-- A rank-one map of degree `δ` with two inputs and no output: the values of the two
functionals on homogeneous vectors whose degrees do not add up to `δ` multiply to zero. -/
theorem mul_eq_zero_of_hasDegree_rankOneProduct (φ : Fin 2 → (ℂ × ℂ →ₗ[ℂ] ℂ))
    (e : Fin 0 → ℂ × ℂ) {δ : ZMod 2}
    (h : HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct φ e) δ) {d₀ d₁ : ZMod 2} {x₀ x₁ : ℂ × ℂ}
    (h₀ : x₀ ∈ superPlane.part d₀) (h₁ : x₁ ∈ superPlane.part d₁) (hd : d₀ + d₁ + δ = 1) :
    φ 0 x₀ * φ 1 x₁ = 0 := by
  have hx : ∀ i, (![x₀, x₁] : Fin 2 → ℂ × ℂ) i ∈
      superPlane.part ((![d₀, d₁] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
  have h1 := h.apply_tprod hx
  rw [rankOneProduct_tprod, Fin.sum_univ_two, Fin.prod_univ_two,
    show (![d₀, d₁] : Fin 2 → ZMod 2) 0 + (![d₀, d₁] : Fin 2 → ZMod 2) 1 + δ = 1 from hd] at h1
  have h2 := congrArg (PiTensorProduct.isEmptyEquiv (Fin 0))
    (eq_zero_of_mem_tensorPart_one (fun _ : Fin 0 => superPlane) h1)
  rw [map_smul, PiTensorProduct.isEmptyEquiv_apply_tprod, map_zero, smul_eq_mul, mul_one] at h2
  exact h2

end SuperPlane

end OpenClosedTopologicalFieldTheory

end
