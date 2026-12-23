/-
The blocks of the periods of a glued surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapReduction

/-!
# Periods of a glued surface in blocks

Classes of a pinched surface give vectors on the surface and on the glued surface.  When these
have the same imaginary pairings, the classes which die on the surface give isotropic vectors,
and reducing by them turns the vectors on the glued surface into those of the surface.  In bases
which contain them a ratio of periods is block triangular.

## Main results

* `FarTopology.ConformalBlocks.FrameCocycle.exists_symplectic_reduction`.
* `FarTopology.ConformalBlocks.FrameCocycle.exists_ratio_left_block`.
-/

noncomputable section

open Complex
open scoped Matrix InnerProductSpace ComplexConjugate

namespace FarTopology.ConformalBlocks.FrameCocycle

variable {n k : ℕ} {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℂ V']

/-- **Reduction of a pull-back to the glued surface**: a real map which keeps the pairings with the
classes becomes, after reduction by the vectors of the classes which die, a map which preserves
the imaginary part of the inner product and carries each vector of a class to its reduced one. -/
theorem exists_symplectic_reduction [FiniteDimensional ℂ V'] {M M' P : Type*} [AddCommGroup M]
    [AddCommGroup M'] (Θ : M →+ V) (Θ' : M' →+ V') (f : P → M) (g : P → M')
    (hf : Function.Surjective f) (hspan : Submodule.span ℝ (Set.range Θ) = ⊤) (L : V →ₗ[ℝ] V')
    (hfg : ∀ x y, (⟪Θ' (g x), Θ' (g y)⟫_ℂ).im = (⟪Θ (f x), Θ (f y)⟫_ℂ).im)
    (hL : ∀ x v, (⟪Θ' (g x), L v⟫_ℂ).im = (⟪Θ (f x), v⟫_ℂ).im) {α : Fin n → P} {s : Fin k → P}
    (hs : ∀ l, Θ (f (s l)) = 0) (hn : Module.finrank ℂ V' = n + k)
    (hu : LinearIndependent ℝ fun i => Θ (f (α i)))
    (hli : LinearIndependent ℂ (Sum.elim (fun i => Θ' (g (α i))) fun l => Θ' (g (s l))))
    (hmax : ∀ z : V', (∀ x, (⟪Θ' (g x), z⟫_ℂ).im = 0) → z ∈ Submodule.span ℝ
      (Set.range (Sum.elim (fun i => Θ' (g (α i))) fun l => Θ' (g (s l))))) :
    ∃ (U : Submodule ℂ V') (π : V' →ₗ[ℂ] U), Module.finrank ℂ U = n ∧
      (∀ l, π (Θ' (g (s l))) = 0) ∧ (∀ x, ‖π x‖ ≤ ‖x‖) ∧
      (∀ x y, (⟪π (L x), π (L y)⟫_ℂ).im = (⟪x, y⟫_ℂ).im) ∧
      ∀ x, π (L (Θ (f x))) = π (Θ' (g x)) := by
  obtain ⟨U, π, hU, hπ, hle, hred⟩ := exists_reduction hn hli fun l m => by
    rw [hfg, hs, inner_zero_left, Complex.zero_im]
  have hW : ∀ x l, (⟪Θ' (g (s l)), Θ' (g x)⟫_ℂ).im = 0 := fun x l => by
    rw [hfg, hs, inner_zero_left, Complex.zero_im]
  have hWL : ∀ v l, (⟪Θ' (g (s l)), L v⟫_ℂ).im = 0 := fun v l => by
    rw [hL, hs, inner_zero_left, Complex.zero_im]
  have hfix : ∀ x, π (L (Θ (f x))) = π (Θ' (g x)) := by
    intro x
    set z := L (Θ (f x)) - Θ' (g x)
    have hz : ∀ y, (⟪Θ' (g y), z⟫_ℂ).im = 0 := fun y => by
      rw [inner_sub_right, Complex.sub_im, hL, hfg, sub_self]
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmax z hz)
    rw [Fintype.sum_sum_type] at hr
    set a := ∑ i, r (Sum.inl i) • Θ (f (α i))
    have ha : ∀ v : V, (⟪v, a⟫_ℂ).im = 0 := by
      intro v
      induction (hspan.ge (Submodule.mem_top : v ∈ ⊤)) using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨c, rfl⟩ := hv
        obtain ⟨y, rfl⟩ := hf c
        have h := hz y
        rw [← hr] at h
        simpa [a, inner_add_right, inner_sum, inner_smul_right_eq_smul, Complex.im_sum, hfg, hs]
          using h
      | zero => simp
      | add v w _ _ hv hw => simp [inner_add_left, hv, hw]
      | smul t v _ hv => simp [inner_smul_left_eq_smul, hv]
    have ha0 : a = 0 := by
      have h := ha (Complex.I • a)
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K] at h
      simpa [← Complex.ofReal_pow] using h
    have hr0 : ∀ i, r (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.1 hu _ ha0
    rw [← sub_eq_zero, ← map_sub, show L (Θ (f x)) - Θ' (g x) = z from rfl, ← hr]
    simp [hr0, map_sum, LinearMap.map_smul_of_tower, hπ]
  refine ⟨U, π, hU, hπ, hle, fun x y => ?_, hfix⟩
  induction (hspan.ge (Submodule.mem_top : y ∈ ⊤)) using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hf c
    rw [hfix, hred _ _ (hWL x) (hW b), ← inner_conj_symm, Complex.conj_im, hL,
      ← inner_conj_symm (Θ (f b)) x, Complex.conj_im, neg_neg]
  | zero => simp
  | add y y' _ _ h h' => simp only [map_add, inner_add_right, Complex.add_im, h, h']
  | smul t y _ h =>
    simp only [map_smul, LinearMap.map_smul_of_tower, inner_smul_right_eq_smul, Complex.smul_im, h]

/-- **A ratio in bases with common vectors which a map kills** has the exponent of its first
block, and this block is the ratio of the images. -/
theorem exists_ratio_left_block {U : Type*} [AddCommGroup U] [Module ℂ U] (π : V' →ₗ[ℂ] U)
    {a b : Fin n ⊕ Fin k → V'} (ha : LinearIndependent ℂ a)
    (hab : ∀ l, b (Sum.inr l) = a (Sum.inr l)) (hπ : ∀ l, π (a (Sum.inr l)) = 0)
    {R : Matrix (Fin (n + k)) (Fin (n + k)) ℂ}
    (hR : ∀ i, b (finSumFinEquiv.symm i) =
      ∑ j, conj (R i j) • a (finSumFinEquiv.symm j)) :
    ∃ R' : Matrix (Fin n) (Fin n) ℂ,
      (∀ i, π (b (Sum.inl i)) = ∑ j, conj (R' i j) • π (a (Sum.inl j))) ∧
        (R'.det ≠ 0 → frameExponent R = frameExponent R') := by
  set e := finSumFinEquiv (m := n) (n := k)
  set M := Matrix.reindex e.symm e.symm R
  have hM : ∀ i, b i = ∑ j, conj (M i j) • a j := fun i => by
    have h := hR (e i)
    rw [Equiv.symm_apply_apply, ← Equiv.sum_comp e] at h
    simpa [M] using h
  refine ⟨M.toBlocks₁₁, fun i => ?_, fun hdet => ?_⟩
  · rw [hM, map_sum, Fintype.sum_sum_type]
    simp [hπ, Matrix.toBlocks₁₁]
  · have hrow : ∀ l j, M (Sum.inr l) j = if Sum.inr l = j then 1 else 0 := by
      intro l j
      have h : ∑ j, (conj (M (Sum.inr l) j) - if Sum.inr l = j then 1 else 0) • a j = 0 := by
        simp [sub_smul, ite_smul, Finset.sum_sub_distrib, ← hM, hab]
      have h' := sub_eq_zero.1 (Fintype.linearIndependent_iff.1 ha _ h j)
      have h'' := congrArg conj h'
      rw [Complex.conj_conj, apply_ite conj, map_one, map_zero] at h''
      exact h''
    have hMb : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ 0 1 := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, hrow, Matrix.one_apply]
    have h := frameExponent_reindex_fromBlocks_one e hdet M.toBlocks₁₂
    rw [← hMb] at h
    simpa [M] using h

end FarTopology.ConformalBlocks.FrameCocycle

end
