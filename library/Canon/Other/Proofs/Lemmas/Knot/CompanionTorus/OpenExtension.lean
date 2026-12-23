import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.CoreImage

/-!
# Homeomorphisms of the solid torus extend over the open one

A homeomorphism of the closed solid torus keeps the boundary torus, so it extends along the rays
outside to a homeomorphism of `S¹ × ℂ`.

## Main results

* `Canon.exists_openEmbedding_extension`
-/

noncomputable section

open Set Metric Topology Function

namespace Canon

open SolidTorus
open Manifold.CollaredDisc (direction)

/-- A homeomorphism of the solid torus extends radially over the open one. -/
theorem exists_openEmbedding_extension (Φ : SolidTorus ≃ₜ SolidTorus) :
    ∃ F : Circle × ℂ → Circle × ℂ, IsOpenEmbedding F ∧
      ∀ p : SolidTorus, F (p.1, p.2) = ((Φ p).1, ((Φ p).2 : ℂ)) := by
  obtain ⟨β, hβ⟩ := exists_boundary_restriction Φ
  classical
  let ext : (SolidTorus ≃ₜ SolidTorus) → (Torus ≃ₜ Torus) → Circle × ℂ → Circle × ℂ :=
    fun Ψ b q => if h : ‖q.2‖ ≤ 1 then ((Ψ (q.1, ⟨q.2, mem_closedBall_zero_iff.2 h⟩)).1,
      ((Ψ (q.1, ⟨q.2, mem_closedBall_zero_iff.2 h⟩)).2 : ℂ))
    else ((b (q.1, direction q.2)).1, (‖q.2‖ : ℝ) • ((b (q.1, direction q.2)).2 : ℂ))
  have hbd : ∀ (Ψ : SolidTorus ≃ₜ SolidTorus) (b : Torus ≃ₜ Torus),
      (∀ x, Ψ (boundaryMap x) = boundaryMap (b x)) → Continuous (ext Ψ b) ∧
      (∀ q, ‖q.2‖ ≤ 1 → ‖(ext Ψ b q).2‖ ≤ 1) ∧
      ∀ q, ¬ ‖q.2‖ ≤ 1 → ‖(ext Ψ b q).2‖ = ‖q.2‖ := by
    intro Ψ b hb
    refine ⟨?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [← continuousOn_univ, show (univ : Set (Circle × ℂ)) =
        {q | ‖q.2‖ ≤ 1} ∪ {q | 1 ≤ ‖q.2‖} from (eq_univ_of_forall fun q : Circle × ℂ =>
          le_total ‖q.2‖ 1).symm]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le continuous_const (by fun_prop))
      · rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun q : {q : Circle × ℂ | ‖q.2‖ ≤ 1} =>
            Ψ (q.1.1, ⟨q.1.2, mem_closedBall_zero_iff.2 q.2⟩) := by fun_prop
        exact ((continuous_fst.comp h1).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp h1))).congr fun q => by
            simp only [domRestrict_apply, ext, show ‖q.1.2‖ ≤ 1 from q.2, dif_pos]
            rfl
      · have hne : ∀ q ∈ {q : Circle × ℂ | 1 ≤ ‖q.2‖}, q.2 ≠ 0 := fun q hq h0 => by
          rw [mem_ofPred_eq, h0, norm_zero] at hq
          norm_num at hq
        have hd : ContinuousOn (fun q : Circle × ℂ => b (q.1, direction q.2))
            {q | 1 ≤ ‖q.2‖} :=
          b.continuous.comp_continuousOn (continuousOn_fst.prodMk
            (Manifold.CollaredDisc.contMDiffOn_direction.continuousOn.comp continuousOn_snd hne))
        refine ContinuousOn.congr ((continuous_fst.comp_continuousOn hd).prodMk
          ((continuous_snd.norm.continuousOn).smul ((continuous_subtype_val.comp
            continuous_snd).comp_continuousOn hd))) fun q hq => ?_
        by_cases h : ‖q.2‖ ≤ 1
        · have h1 : ‖q.2‖ = 1 := le_antisymm h hq
          have hq' : (q.1, (⟨q.2, mem_closedBall_zero_iff.2 h⟩ : ClosedDisc)) =
              boundaryMap (q.1, direction q.2) := Prod.ext rfl (Subtype.ext (by
            show q.2 = direction q.2
            conv_lhs => rw [← SolidTorus.norm_smul_direction q.2, h1, one_smul]))
          rw [show ext Ψ b q = _ from dif_pos h, hq', hb]
          simp [boundaryMap, h1]
          rfl
        · simp only [ext, h, dif_neg, not_false_eq_true]
          rfl
    · simp only [ext, hq, dif_pos]
      exact mem_closedBall_zero_iff.1 (Ψ _).2.2
    · simp only [ext, hq, dif_neg, not_false_eq_true]
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hβ' : ∀ x, Φ.symm (boundaryMap x) = boundaryMap (β.symm x) := fun x => by
    rw [Homeomorph.symm_apply_eq, hβ, β.apply_symm_apply]
  have hinv : ∀ (Ψ : SolidTorus ≃ₜ SolidTorus) (b : Torus ≃ₜ Torus),
      (∀ x, Ψ (boundaryMap x) = boundaryMap (b x)) → ∀ q,
        ext Ψ.symm b.symm (ext Ψ b q) = q := by
    intro Ψ b hb q
    obtain ⟨-, hin, hout⟩ := hbd Ψ b hb
    by_cases hq : ‖q.2‖ ≤ 1
    · simp only [ext, hq, dif_pos, mem_closedBall_zero_iff.1 (Ψ _).2.2]
      simp
    · have hq' : ¬ ‖(ext Ψ b q).2‖ ≤ 1 := by rwa [hout q hq]
      have hpos : 0 < ‖q.2‖ := zero_lt_one.trans (not_le.1 hq)
      have he : ext Ψ b q = ((b (q.1, direction q.2)).1,
          (‖q.2‖ : ℝ) • ((b (q.1, direction q.2)).2 : ℂ)) := by
        simp only [ext, hq, dif_neg, not_false_eq_true]
      have hdir : direction (ext Ψ b q).2 = (b (q.1, direction q.2)).2 := by
        rw [he, Complex.real_smul]
        exact Manifold.PantsDomain.direction_smul_circle hpos _
      conv_lhs => simp only [ext, hq', dif_neg, not_false_eq_true]
      rw [hdir, hout q hq, show (ext Ψ b q).1 = (b (q.1, direction q.2)).1 by rw [he],
        Prod.mk.eta, b.symm_apply_apply]
      exact Prod.ext rfl (SolidTorus.norm_smul_direction q.2)
  let F : Circle × ℂ ≃ₜ Circle × ℂ :=
    { toFun := ext Φ β
      invFun := ext Φ.symm β.symm
      left_inv := hinv Φ β hβ
      right_inv := hinv Φ.symm β.symm hβ'
      continuous_toFun := (hbd Φ β hβ).1
      continuous_invFun := (hbd Φ.symm β.symm hβ').1 }
  refine ⟨F, F.isOpenEmbedding, fun p => ?_⟩
  show ext Φ β _ = _
  simp only [ext, mem_closedBall_zero_iff.1 p.2.2, dif_pos]

end Canon

end
