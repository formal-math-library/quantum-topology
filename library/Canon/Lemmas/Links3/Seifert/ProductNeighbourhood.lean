/-
Neighbourhoods of a fibre with the product fibration.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Tubes

/-!
# Product neighbourhoods of a fibre

A fibre of a Seifert fibred space without boundary that has a neighbourhood with the product
fibration is the core of an open solid torus with the product fibration.

## Main result

* `Published3.Seifert.exists_isTube_of_productNhds`.
-/

open Manifold3 Metric Set
open scoped Topology

namespace Published3.Seifert

variable {M : Type*} [TopologicalSpace M]

/-- In a Seifert fibred space without boundary a neighbourhood of a fibre with the product fibration
contains an open solid torus with the product fibration around the fibre. -/
theorem exists_isTube_of_productNhds (S : SeifertFibration M)
    (hM : TopManifold.boundary 3 M = ∅) {x : M} {N : Set M}
    {e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle} (hN : N ∈ 𝓝ˢ {y | S.fibres x y})
    (hsat : ∀ a ∈ N, ∀ b, S.fibres a b → b ∈ N)
    (he : Setoid.comap Subtype.val S.fibres = Setoid.comap e (fibredSolidTorus 0 1)) :
    ∃ φ : ℂ × Circle → M, S.IsTube 0 1 φ ∧ φ (0, 1) = x := by
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.mp hN
  have hxU : x ∈ U := hcU (S.fibres.refl x)
  have he' : ∀ a b : N, S.fibres.r a b ↔ ∃ θ, e b = solidTorusAct 0 ((1 : ℕ) : ℤ) θ (e a) :=
    fun a b => (Setoid.ext_iff.1 he a b).trans fibredSolidTorus_rel_iff
  set a₀ := e ⟨x, hUN hxU⟩ with ha₀
  have hlt : ‖(a₀.1 : ℂ)‖ < 1 := norm_fst_lt_one_of_boundary_eq_empty hM e hU hUN hxU
  have hG : IsOpen {b | (e.symm b : M) ∈ U} :=
    hU.preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨V, V', hV, -, hzV, huniv, hVG⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a₀.1)) (isCompact_univ (X := Circle)) hG (by
      rintro ⟨z, w⟩ ⟨hz, -⟩
      obtain rfl : z = a₀.1 := hz
      refine hcU ((he' ⟨x, hUN hxU⟩ (e.symm _)).2 ⟨w / a₀.2, ?_⟩)
      rw [e.apply_symm_apply]
      exact Prod.ext (Subtype.ext (by simp [solidTorusAct_fst, ← ha₀]))
        (by simp [solidTorusAct_snd, ← ha₀]))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hV _ (hzV rfl)
  obtain ⟨r, hr, hr1, hrr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 - ‖(a₀.1 : ℂ)‖ ∧ r ≤ r₀ :=
    ⟨min (1 - ‖(a₀.1 : ℂ)‖) r₀, lt_min (by linarith) hr₀, min_le_left _ _, min_le_right _ _⟩
  have hd : ∀ z, dist (discMap (a₀.1 : ℂ) r z) a₀.1 < r := fun z => discMap_mem_ball _ hr z
  let h : ℂ → closedBall (0 : ℂ) 1 := fun z => ⟨discMap (a₀.1 : ℂ) r z, by
    rw [mem_closedBall_zero_iff]
    have := hd z
    rw [dist_eq_norm] at this
    linarith [norm_le_norm_add_norm_sub' (discMap (a₀.1 : ℂ) r z) (a₀.1 : ℂ)]⟩
  let ψ : ℂ × Circle → closedBall (0 : ℂ) 1 × Circle := fun a => (h a.1, a.2 * a₀.2)
  refine ⟨fun a => e.symm (ψ a), S.isTube_of_model hsat he' hU hUN
    (isCoprime_zero_left.mpr (by simp)) one_ne_zero
    ((isOpenEmbedding_closedBall_of_lt (h := h) (isOpenEmbedding_discMap _ hr)).prodMap
      (Homeomorph.mulRight a₀.2).isOpenEmbedding) (fun a => ?_) fun a b => ?_, ?_⟩
  · exact hVG (⟨hball ((hd a.1).trans_le hrr), huniv (mem_univ _)⟩ : ψ a ∈ V ×ˢ V')
  · refine exists_congr fun θ => ?_
    have : solidTorusAct 0 ((1 : ℕ) : ℤ) θ (ψ a) = ψ (tubeAct 0 1 θ a) :=
      Prod.ext (Subtype.ext (by simp [ψ, solidTorusAct_fst, tubeAct]))
        (by simp [ψ, solidTorusAct_snd, tubeAct, mul_assoc])
    rw [this]
  · have : ψ (0, 1) = a₀ := Prod.ext (Subtype.ext (discMap_zero _ _)) (one_mul _)
    simp only [this, ha₀, Homeomorph.symm_apply_apply]

end Published3.Seifert
