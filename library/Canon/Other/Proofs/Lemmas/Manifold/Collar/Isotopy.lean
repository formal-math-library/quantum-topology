import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SphereMotion
import Canon.Other.Proofs.Lemmas.Manifold.Slab.Isotopy

/-!
# Isotopies supported in a collar or in a tube

An ambient isotopy of a compact space, damped along the line, moves sets of the middle of an open
collar of it; and in an open solid torus the core moves to every parallel circle section.

## Main results

* `Canon.AreAmbientIsotopic.image_collar`
* `Canon.areAmbientIsotopic_core_section`
-/

noncomputable section

open Set Metric Function Topology
open scoped unitInterval NNReal

namespace Canon

/-- Ambient isotopic sets of a compact space stay ambient isotopic in the middle of an open collar
of that space. -/
theorem AreAmbientIsotopic.image_collar {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {e : X × ℝ → Y} (he : IsOpenEmbedding e) {A B : Set X}
    (h : AreAmbientIsotopic A B) :
    AreAmbientIsotopic ((fun x => e (x, 0)) '' A) ((fun x => e (x, 0)) '' B) := by
  obtain ⟨g, ⟨K, hK1, hK0, hKg⟩, rfl⟩ := h
  have hK1' : ∀ p, (K.symm p).1 = p.1 := fun p => by
    rw [← hK1 (K.symm p), K.apply_symm_apply]
  let m : I → ℝ → I := fun t s => ⟨(t : ℝ) * max 0 (1 - |s|), mul_nonneg t.2.1 (le_max_left _ _),
    mul_le_one₀ t.2.2 (le_max_left _ _) (max_le zero_le_one (by linarith [abs_nonneg s]))⟩
  have hmc : Continuous fun p : I × ℝ => m p.1 p.2 := by fun_prop
  let F : I × (X × ℝ) ≃ₜ I × (X × ℝ) :=
    { toFun := fun p => (p.1, (K (m p.1 p.2.2, p.2.1)).2, p.2.2)
      invFun := fun p => (p.1, (K.symm (m p.1 p.2.2, p.2.1)).2, p.2.2)
      left_inv := fun ⟨t, x, s⟩ => by
        have : (m t s, (K (m t s, x)).2) = K (m t s, x) := Prod.ext (hK1 (m t s, x)).symm rfl
        simp only [this, K.symm_apply_apply]
      right_inv := fun ⟨t, x, s⟩ => by
        have : (m t s, (K.symm (m t s, x)).2) = K.symm (m t s, x) :=
          Prod.ext (hK1' (m t s, x)).symm rfl
        simp only [this, K.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hm0 : ∀ s, m 0 s = 0 := fun s => Subtype.ext (by simp [m])
  have key := areAmbientIsotopic_of_supported he F (fun _ => rfl)
    (fun p => by show (_, (K (m 0 p.2, p.1)).2, p.2) = _; rw [hm0, hK0]; rfl)
    (isCompact_univ.prod (isCompact_closedBall (0 : ℝ) 1))
    (fun t p hp => by
      have hs : 1 ≤ |p.2| := by
        have := mem_closedBall_zero_iff.not.1 fun h => hp ⟨mem_univ _, h⟩
        rw [Real.norm_eq_abs, not_le] at this
        exact this.le
      have : m t p.2 = 0 := Subtype.ext (by simp [m, max_eq_left (sub_nonpos.2 hs)])
      show (_, (K (m t p.2, p.1)).2, p.2) = _
      rw [this, hK0]; rfl) ((fun x => (x, (0 : ℝ))) '' A)
  have hm1 : m 1 0 = 1 := Subtype.ext (by simp [m])
  have hF : ∀ x, (F (1, x, 0)).2 = (g x, (0 : ℝ)) := fun x => by
    show ((K (m 1 0, x)).2, (0 : ℝ)) = _
    rw [hm1, hKg]
  simp only [image_image, hF] at key
  simpa only [image_image] using key

/-- The core of an open solid torus is ambient isotopic to every circle section of the unit
disc. -/
theorem areAmbientIsotopic_core_section {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f : Circle × ℂ → Y} (hf : IsOpenEmbedding f) (c : C(Circle, ℂ)) (hc : ∀ z, ‖c z‖ ≤ 1) :
    AreAmbientIsotopic (range fun z : Circle => f (z, 0)) (range fun z : Circle => f (z, c z)) := by
  let μ : ℂ → ℝ := fun w => max 0 (1 - ‖w‖ / 3)
  let r : I × Circle × ℂ → I × Circle × ℂ := fun p =>
    (p.1, p.2.1, p.2.2 + μ p.2.2 • ((p.1 : ℝ) • c p.2.1))
  have hr : Continuous r := by fun_prop
  have hfib : ∀ v : ℂ, ‖v‖ ≤ 1 → Bijective fun w => w + μ w • v := fun v hv => by
    have happ : ApproximatesLinearOn (fun w => w + μ w • v)
        ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ (1 / 3 : ℝ≥0) := by
      intro u _ w _
      simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
        show ∀ a b : ℝ, (u + a • v) - (w + b • v) - (u - w) = (a - b) • v from fun a b => by
          rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _) hv).trans ?_
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [show (1 - ‖u‖ / 3) - (1 - ‖w‖ / 3) = (‖w‖ - ‖u‖) / 3 by ring, abs_div,
        norm_sub_rev u w]
      have := abs_norm_sub_norm_le w u
      push_cast
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    refine (ApproximatesLinearOn.toHomeomorph _ happ (.inr ?_)).bijective
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      show ‖ContinuousLinearMap.id ℝ ℂ‖₊ = 1 from NNReal.eq ContinuousLinearMap.norm_id, inv_one]
    norm_num
  have hv : ∀ (t : I) z, ‖(t : ℝ) • c z‖ ≤ 1 := fun t z => by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_one₀ t.2.2 (norm_nonneg _) (hc z)
  have hrb : Bijective r := by
    refine ⟨fun a b h => ?_, fun b => ?_⟩
    · simp only [r, Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1, h2] at h3
      exact Prod.ext h1 (Prod.ext h2 ((hfib _ (hv b.1 b.2.1)).1 h3))
    · obtain ⟨w, hw⟩ := (hfib _ (hv b.1 b.2.1)).2 b.2.2
      exact ⟨(b.1, b.2.1, w), Prod.ext rfl (Prod.ext rfl hw)⟩
  have hK : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 3) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hfix : ∀ (t : I), ∀ p ∉ (univ : Set Circle) ×ˢ closedBall (0 : ℂ) 3, r (t, p) = (t, p) :=
    fun t p hp => by
      have h3 : 3 < ‖p.2‖ := not_le.1 fun h => hp ⟨mem_univ _, mem_closedBall_zero_iff.2 h⟩
      simp [r, μ, max_eq_left (by linarith : 1 - ‖p.2‖ / 3 ≤ 0)]
  obtain ⟨F, hF⟩ := exists_homeomorph_of_eqOn_compl hr hrb (isCompact_univ.prod hK)
    (fun p hp => hfix p.1 p.2 fun h => hp ⟨mem_univ _, h⟩)
  have key := areAmbientIsotopic_of_supported hf F (fun p => by rw [hF])
    (fun x => by rw [hF]; simp [r]) hK (fun t x hx => by rw [hF]; exact hfix t x hx)
    (range fun z : Circle => (z, (0 : ℂ)))
  simp only [← range_comp, comp_def, hF] at key
  simpa [r, μ] using key

end Canon

end
