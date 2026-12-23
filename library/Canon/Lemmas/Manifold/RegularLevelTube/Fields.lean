/-
Dual vector fields of several functions with independent differentials.
-/
import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Dual fields of independent functions

Let `f 1, …, f j` be smooth real functions on a manifold whose differentials are jointly onto
`ℝʲ` on a closed set.  There are smooth fields `X 1, …, X j` with `df l (X i) = δ l i` on that
set.

## Main results

* `Manifold.exists_local_fields_mfderiv_eq_single`: the fields near a point.
* `Manifold.exists_fields_mfderiv_eq_single`: the fields on a closed set.
-/

open scoped Manifold ContDiff Topology Bundle
open Set Function Bundle

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : ℕ} {f : Fin j → M → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The determinant of a matrix of smooth functions is smooth. -/
theorem contMDiffOn_matrix_det {D : M → Matrix (Fin j) (Fin j) ℝ} {U : Set M}
    (hD : ∀ a b, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => D y a b) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (D y).det) U := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ =>
    contMDiffOn_const.mul (contMDiffOn_finsetProd fun a _ => hD (σ a) a)

/-- Near a point where the differentials of `j` smooth functions are jointly onto there are `j`
smooth fields dual to them. -/
theorem exists_local_fields_mfderiv_eq_single (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) {x₀ : M}
    (h0 : ∀ w : Fin j → ℝ, ∃ v : TangentSpace I x₀, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x₀ v = w l) :
    ∃ U ∈ 𝓝 x₀, ∀ i : Fin j, ∃ Z : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) y (Z y) = (Pi.single i 1 : Fin j → ℝ) l := by
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  set b := Module.finBasis ℝ E with hb
  choose v hv using fun i : Fin j => h0 (Pi.single i 1)
  let c : Fin j → Fin (Module.finrank ℝ E) → ℝ := fun i k => (e.basisAt b hx₀).repr (v i) k
  let V : Fin j → (x : M) → TangentSpace I x := fun i x => ∑ k, c i k • e.localFrame b k x
  have hV : ∀ i, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, V i x⟩ : TangentBundle I M)) e.baseSet := fun i =>
    ContMDiffOn.sum_section fun k _ =>
      contMDiffOn_const.smul_section (e.contMDiffOn_localFrame_baseSet (I := I) ∞ b k)
  have hV0 : ∀ i, V i x₀ = v i := fun i => by
    simp only [V, e.localFrame_apply_of_mem_baseSet b hx₀]
    exact (e.basisAt b hx₀).sum_repr (v i)
  -- the matrix of the derivatives along these fields
  let D : M → Matrix (Fin j) (Fin j) ℝ := fun y l i => mfderiv I 𝓘(ℝ, ℝ) (f l) y (V i y)
  have hDs : ∀ l i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => D y l i) e.baseSet := fun l i =>
    contMDiffOn_mfderiv_apply_field (hf l) (hV i)
  have hdet : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => (D y).det) e.baseSet :=
    contMDiffOn_matrix_det hDs
  have hD0 : D x₀ = 1 := by
    ext l i
    show mfderiv I 𝓘(ℝ, ℝ) (f l) x₀ (V i x₀) = _
    rw [hV0, hv, Pi.single_apply, Matrix.one_apply]
  set U : Set M := e.baseSet ∩ {y | (D y).det ≠ 0}
  have hUn : U ∈ 𝓝 x₀ := Filter.inter_mem (e.open_baseSet.mem_nhds hx₀)
    (((hdet.continuousOn x₀ hx₀).continuousAt (e.open_baseSet.mem_nhds hx₀)).eventually_ne
      (by rw [hD0, Matrix.det_one]; exact one_ne_zero))
  refine ⟨U, hUn, fun i => ⟨fun y => ∑ k, ((D y).det⁻¹ * (D y).adjugate k i) • V k y, ?_, ?_⟩⟩
  · refine ContMDiffOn.sum_section fun k _ => ContMDiffOn.smul_section ?_
      ((hV k).mono inter_subset_left)
    refine ((hdet.mono inter_subset_left).inv₀ fun y hy => hy.2).mul ?_
    refine ContMDiffOn.mono ?_ inter_subset_left
    simp only [Matrix.adjugate_apply]
    refine contMDiffOn_matrix_det fun a a' => ?_
    rcases eq_or_ne a i with rfl | ha
    · simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact hDs a a'
  · intro y hy l
    have h1 : (D y * ((D y).det⁻¹ • (D y).adjugate)) l i = (1 : Matrix (Fin j) (Fin j) ℝ) l i := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hy.2, one_smul]
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h1
    rw [map_sum, Pi.single_apply]
    refine Eq.trans ?_ (h1.trans Matrix.one_apply)
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
    exact mul_comm ((D y).det⁻¹ * (D y).adjugate k i) (D y l k)

variable [T2Space M] [SigmaCompactSpace M]

/-- On a closed set where the differentials of `j` smooth functions are jointly onto there are
`j` smooth fields dual to them. -/
theorem exists_fields_mfderiv_eq_single (hf : ∀ l, ContMDiff I 𝓘(ℝ, ℝ) ∞ (f l)) {K : Set M}
    (hK : IsClosed K)
    (hreg : ∀ x ∈ K, ∀ w : Fin j → ℝ,
      ∃ v : TangentSpace I x, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = w l) (i : Fin j) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) ∧
      ∀ x ∈ K, ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x (X x) = (Pi.single i 1 : Fin j → ℝ) l := by
  let t : (x : M) → Set (TangentSpace I x) := fun x =>
    {v | x ∈ K → ∀ l, mfderiv I 𝓘(ℝ, ℝ) (f l) x v = (Pi.single i 1 : Fin j → ℝ) l}
  have ht : ∀ x, Convex ℝ (t x) := by
    intro x v₁ hv₁ v₂ hv₂ c₁ c₂ _ _ hc hx l
    rw [map_add, map_smul, map_smul, hv₁ hx l, hv₂ hx l]
    show c₁ * _ + c₂ * _ = _
    rw [← add_mul, hc, one_mul]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I M)) U ∧
      ∀ y ∈ U, s y ∈ t y := by
    intro x₀
    by_cases hx₀ : x₀ ∈ K
    · obtain ⟨U, hU, hZ⟩ := exists_local_fields_mfderiv_eq_single hf (hreg x₀ hx₀)
      obtain ⟨Z, hZs, hZ1⟩ := hZ i
      exact ⟨U, hU, Z, hZs, fun y hy _ => hZ1 y hy⟩
    · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx₀, fun _ => 0, ?_, fun y hy hyK => (hy hyK).elim⟩
      exact (contMDiff_zeroSection ℝ (TangentSpace I)).contMDiffOn
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (TangentSpace I)
    (n := ⊤) t ht hloc
  exact ⟨fun x => s x, s.contMDiff, fun x hx => hs x hx⟩

end Manifold
