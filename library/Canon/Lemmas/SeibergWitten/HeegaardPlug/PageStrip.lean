/-
The lines through the pages of the plug near a curve of the diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Segment

/-!
# The pages as a strip of lines

Near a curve of a Heegaard diagram the lines of a field of the plug are given by the coordinates of
the surface and a time. The time can be changed along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.isLineStrip_page`: the pages with any monotone time are a
  strip of lines.
-/

open Complex Manifold Matrix Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {C : Set S} {w δ : ℝ} {P : ℂ → S}

/-- Multiples of the field do not change the value of the two-form. -/
theorem ExactField.extDeriv_add_smul (F : ExactField o) (x : M) (u v : TangentSpace (𝓡 3) x)
    (k l : ℝ) : extDeriv (𝓡 3) F.form x
      ![u + k • F.vector (F.field x) x, v + l • F.vector (F.field x) x] =
        extDeriv (𝓡 3) F.form x ![u, v] := by
  have h (u : TangentSpace (𝓡 3) x) (k : ℝ) :
      F.coord x (u + k • F.vector (F.field x) x) = F.coord x u + k • F.field x := by
    rw [map_add, map_smul, F.coord_vector]
  rw [F.extDeriv_form_apply, F.extDeriv_form_apply, h, h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, dotProduct_add,
    dotProduct_smul, dot_self_cross, dot_cross_self, smul_zero, add_zero]

/-- **The pages near a curve** are a strip of lines, with any time that is monotone on the lines. -/
theorem PlugField.isLineStrip_page (F : PlugField o ι a b c thin T L) (hP : IsCollar C w δ P)
    (hE : ∀ (z : ℂ) (t : ℝ), |z.im| < δ → (P z, t) ∈ F.page.source →
      let v (u : ℂ) : TangentSpace (𝓡 3) (F.page (P z, t)) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
      extDeriv (𝓡 3) F.form (F.page (P z, t)) ![v 1, v I] = 1)
    {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {D : Set (ℂ × ℝ)} (hD : IsOpen D)
    (hDδ : ∀ p ∈ D, |p.1.im| < δ) (hDw : ∀ p ∈ D, ∀ k : ℤ, (p.1 + k * w, p.2) ∈ D)
    (hDc : ∀ z, {t | (z, t) ∈ D}.OrdConnected) {θ : ℂ × ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ D)
    (hθw : ∀ z t, θ (z + w, t) = θ (z, t)) (hθF : ∀ p ∈ D, (P p.1, θ p) ∈ F.page.source)
    (hθτ : ∀ p ∈ D, 0 < τ * deriv (fun t => θ (p.1, t)) p.2) :
    F.IsLineStrip τ w D fun p => F.page (P p.1, θ p) := by
  have hθ' (p : ℂ × ℝ) (hp : p ∈ D) : ContDiffAt ℝ ∞ θ p := hθ.contDiffAt (hD.mem_nhds hp)
  have hP' (p : ℂ × ℝ) (hp : p ∈ D) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P p.1 :=
    hP.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hDδ p hp))
  have hF (q : S × ℝ) (hq : q ∈ F.page.source) :
      ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ F.page q :=
    F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hq)
  have hd (p : ℂ × ℝ) (hp : p ∈ D) : ∃ k : ℝ, 0 < k ∧ ∀ v : ℂ × ℝ,
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun p => F.page (P p.1, θ p)) p v =
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P p.1, θ p)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P p.1 v.1, (0 : ℝ)) + (fderiv ℝ θ p v * k) •
            F.vector (F.field (F.page (P p.1, θ p))) (F.page (P p.1, θ p)) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ) (fun p : ℂ × ℝ => P p.1) p
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P p.1).comp (.fst ℝ ℂ ℝ)) :=
      HasMFDerivAt.comp p ((hP' p hp).mdifferentiableAt (by simp)).hasMFDerivAt
        hasFDerivAt_fst.hasMFDerivAt
    have h2 := h1.prodMk ((hθ' p hp).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have h3 := (HasMFDerivAt.comp p
      ((hF _ (hθF p hp)).mdifferentiableAt (by simp)).hasMFDerivAt h2).mfderiv
    obtain ⟨k, hk, h⟩ := F.vector_page _ (hθF p hp)
    refine ⟨k⁻¹, inv_pos.2 hk, fun v => ?_⟩
    let A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P p.1, θ p)
    have h4 (u : ℂ) (s : ℝ) : A (u, s) = A (u, 0) + s • A (0, 1) := by
      rw [← map_smul, ← map_add]
      simp
    rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
    exact (congrArg (fun A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h3).trans (h4 _ _)
  have hk (z : ℂ) (t : ℝ) (k : ℤ) : θ (z + k * w, t) = θ (z, t) :=
    (show Function.Periodic (fun z => θ (z, t)) (w : ℂ) from fun z => hθw z t).int_mul k z
  have hτ' : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hdθ (p : ℂ × ℝ) (hp : p ∈ D) :
      HasDerivAt (fun t => θ (p.1, t)) (fderiv ℝ θ p (0, 1)) p.2 :=
    ((hθ' p hp).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
  refine ⟨hD, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p q hp hq => ⟨fun h => ?_, ?_⟩⟩
  · exact (hF _ (hθF p hp)).comp p (((hP' p hp).comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
      (hθ' p hp).contMDiffAt)
  · obtain ⟨k, hk, h⟩ := hd p hp
    refine ⟨τ * fderiv ℝ θ p (0, 1) * k, mul_pos ((hdθ p hp).deriv ▸ hθτ p hp) hk, ?_⟩
    rw [h, ← mul_assoc, ← mul_assoc, hτ', one_mul]
    have h1 : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P p.1 (0 : ℂ)) = 0 := map_zero _
    exact add_eq_right.2 ((congrArg (fun u : ℂ => mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page
      (P p.1, θ p) (u, (0 : ℝ))) h1).trans (map_zero _))
  · obtain ⟨k, hk, h⟩ := hd p hp
    rw [h, h]
    exact (F.extDeriv_add_smul _ _ _ _ _).trans (hE p.1 (θ p) (hDδ p hp) (hθF p hp))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (F.page.injOn (hθF p hp) (hθF q hq) h)
    obtain ⟨k, hk'⟩ := (hP.eq_iff p.1 q.1 (hDδ p hp) (hDδ q hq)).1 h1
    refine ⟨k, Prod.ext hk' ?_⟩
    have h3 : (p.1, q.2) ∈ D := by
      have h3 := hDw q hq (-k)
      rwa [hk', Int.cast_neg, neg_mul, add_neg_cancel_right] at h3
    have h4 : θ p = θ (p.1, q.2) := by
      rw [← hk p.1 q.2 k, ← hk']
      exact h2
    have h5 : StrictMonoOn (fun t => τ * θ (p.1, t)) {t | (p.1, t) ∈ D} := by
      refine strictMonoOn_of_deriv_pos (hDc p.1).convex (fun t ht =>
        ((hdθ _ ht).const_mul τ).continuousAt.continuousWithinAt) fun t ht => ?_
      replace ht := interior_subset ht
      rw [((hdθ _ ht).const_mul τ).deriv, ← (hdθ _ ht).deriv]
      exact hθτ _ ht
    exact (h5.injOn hp h3 (congrArg (τ * ·) h4)).symm
  · rintro ⟨k, rfl⟩
    simp only [hk]
    rw [(hP.eq_iff p.1 _ (hDδ p hp) (hDδ _ hq)).2 ⟨k, rfl⟩]

end SeibergWitten.HeegaardPlug
