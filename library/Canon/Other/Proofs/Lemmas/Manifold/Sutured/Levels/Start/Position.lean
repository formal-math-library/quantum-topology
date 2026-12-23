import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Morse
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Turn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# The surface of a turned spanning map in Morse position

The exterior moved along with a turned spanning map is a piece whose sheet is regular for the
height on its rim. A motion fixed outside it makes the height Morse on the sheet over the run. As
a smaller exterior only adds points of the surface near the knot, every piece whose sheet lies on
the moved surface then has Morse levels.

## Main results

* `Canon.Sutured.SpanningMap.IsTurned.exists_morse`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}

/-- Over a run a motion fixed about the complement of the moved exterior makes the height Morse on
the surface of a turned spanning map, with finitely many critical values inside the run. -/
theorem SpanningMap.IsTurned.exists_morse (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) {D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {hD hDK}
    {a b : ℝ} (hT : (S.transport D hD hDK).IsTurned a b) (hrun : IsRun K a b) :
    ∃ (Θ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) (C : Finset ℝ),
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) Θ ∧
      (∀ x ∈ K.1.sphereImage, Θ x = x) ∧
      (∀ z, ∀ w : ℂ, 3 * ‖w‖ ^ 2 ≤ 1 → Θ (D (S.tube (z, w))) = D (S.tube (z, w))) ∧
      (C : Set ℝ) ⊆ Ioo a b ∧
      ∀ (Q : Piece SphereThree) (ψ : SphereThree → ℂ),
        (∀ x ∈ Q.sheet ψ, x ∉ K.1.sphereImage ∧ ψ =ᶠ[𝓝 x] S.angle ∘ D.symm ∘ Θ.symm) →
        (∀ c ∈ Icc a b, Q.IsMorseLevel ψ levelHeight c) ∧
          ∀ x ∈ Q.sheet ψ, levelHeight x ∈ Icc a b \ (C : Set ℝ) →
            Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((ψ y).im, levelHeight y)) x) := by
  set P := E.comap D.symm
  set χ : SphereThree → ℂ := S.angle ∘ D.symm
  have hφ : P.IsSheet (φ ∘ D.symm) := hX.isSheet.comap D.symm
  have hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ levelHeight :=
    PropertyR.SurgerySphere.contMDiff_sphereHeight
  -- the sheet is the angle about the side, and the tube fills the rest
  have hev : ∀ x ∈ P.side, (φ ∘ D.symm) =ᶠ[𝓝 x] χ := fun x hx => by
    exact (D.symm.continuous.tendsto x).eventually (hX.eventuallyEq_angle hS hA hx)
  have htube : ∀ x, P.height x ≤ 0 → ∃ z w, 3 * ‖w‖ ^ 2 ≤ 1 ∧ x = D (S.tube (z, w)) :=
    fun x hx => by
      obtain ⟨z, w, hw, e⟩ := hX.exists_spanningTube_of_height_nonpos hS hx
      exact ⟨z, w, hw, by rw [← e, D.apply_symm_apply]⟩
  have hlow : ∀ z, ∀ w : ℂ, 3 * ‖w‖ ^ 2 ≤ 1 → P.height (D (S.tube (z, w))) ≤ 0 := fun z w hw => by
    show E.height (D.symm (D (S.tube (z, w)))) ≤ 0
    rw [D.symm_apply_apply, hX.height_spanningTube hS, div_le_iff₀ (by positivity), zero_mul,
      sub_nonpos]
    exact hw
  have hray : ∀ z, ∀ w : ℂ, 3 * ‖w‖ ^ 2 ≤ 1 → w ≠ 0 → χ (D (S.tube (z, w))) = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((χ y).im, levelHeight y))
        (D (S.tube (z, w)))) := fun z w hw hw0 h1 => by
    rw [show χ (D (S.tube (z, w))) = w / (‖w‖ : ℂ) by
      show S.angle (D.symm (D (S.tube (z, w)))) = _
      rw [D.symm_apply_apply, S.angle_tube z w hw0], div_eq_one_iff_eq (by simpa using hw0)] at h1
    rw [h1]
    exact hT.regular z ‖w‖ ⟨norm_pos_iff.2 hw0, by nlinarith [norm_nonneg w]⟩
  -- the motion
  have hpair : ∀ x ∈ P.side, (fun y => ((χ y).im, levelHeight y)) =ᶠ[𝓝 x]
      fun y => (((φ ∘ D.symm) y).im, levelHeight y) := fun x hx =>
    (hev x hx).mono fun y hy => by
      show ((χ y).im, levelHeight y) = (((φ ∘ D.symm) y).im, levelHeight y)
      rw [hy]
  obtain ⟨Θ, U, C, -, -, hU, hUsub, hfix, hsheet, hC, -, hmorse, hreg⟩ :=
    hφ.exists_morse_motion hz (a := a) (b := b)
      (fun x _ hx => PropertyR.SurgerySphere.mfderiv_sphereHeight_ne_zero fun h => by
        have := hrun.Icc_subset hx
        rcases (sq_eq_one_iff.1 h) with e | e <;> simp only [levelHeight, e] at this <;>
          linarith [this.1, this.2])
      (fun x hx _ => by
        obtain ⟨z, w, hw, rfl⟩ := htube x hx.1.le
        have hxs : D (S.tube (z, w)) ∈ P.side := hx.1.ge
        have hw0 : w ≠ 0 := by
          rintro rfl
          have h0 : P.height (D (S.tube (z, 0))) = 0 := hx.1
          rw [show P.height (D (S.tube (z, (0 : ℂ)))) = E.height (D.symm (D (S.tube (z, 0)))) from
            rfl, D.symm_apply_apply, hX.height_spanningTube hS] at h0
          norm_num at h0
        rw [← (hpair _ hxs).mfderiv_eq]
        exact hray z w hw hw0 ((hev _ hxs).self_of_nhds.symm.trans hx.2))
      (O := univ) isOpen_univ (fun x _ hx => absurd (mem_univ _) hx.2) ∅
  rw [univ_inter] at hC
  obtain ⟨x₀, hx₀⟩ : ∃ x, P.height x < 0 := by
    refine ⟨D (S.tube (1, 0)), ?_⟩
    show E.height (D.symm (D (S.tube (1, 0)))) < 0
    rw [D.symm_apply_apply, hX.height_spanningTube hS]
    norm_num
  have hfixK : ∀ x ∈ K.1.sphereImage, Θ 1 x = x := fun x hx => by
    refine hfix 1 x (hUsub ?_)
    obtain ⟨z, rfl⟩ := (S.transport D hD hDK).coreCircle_tube.symm ▸ hx
    exact hlow z 0 (by simp)
  have hsymm : ∀ x ∈ U, (Θ 1).symm x = x := fun x hx =>
    (congrArg (Θ 1).symm (hfix 1 x hx).symm).trans ((Θ 1).symm_apply_apply x)
  refine ⟨Θ 1, C, GordonLuecke.isOrientationPreserving_of_eqOn_id hU ⟨x₀, hUsub hx₀.le⟩
    (hfix 1), hfixK, fun z w hw => hfix 1 _ (hUsub (hlow z w hw)), hC, fun Q ψ hQ => ?_⟩
  -- a point of the surface in the moved exterior is on the moved sheet, else it is on a ray
  have hcase : ∀ x ∈ Q.sheet ψ,
      (x ∈ P.sheet ((φ ∘ D.symm) ∘ (Θ 1).symm) ∧
        ψ =ᶠ[𝓝 x] (φ ∘ D.symm) ∘ (Θ 1).symm) ∨
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((ψ y).im, levelHeight y)) x) := by
    intro x hx
    obtain ⟨hxK, hψ⟩ := hQ x hx
    have h1 : χ ((Θ 1).symm x) = 1 := hψ.self_of_nhds.symm.trans hx.2
    by_cases hxs : 0 ≤ P.height x
    · left
      have hys : (Θ 1).symm x ∈ P.side := by
        by_contra hy
        have e : Θ 1 ((Θ 1).symm x) = (Θ 1).symm x := hfix 1 _ (hUsub
          (show P.height ((Θ 1).symm x) ≤ 0 from le_of_lt (not_le.1 hy)))
        rw [(Θ 1).apply_symm_apply] at e
        exact hy (e ▸ hxs)
      refine ⟨⟨hxs, ((hev _ hys).self_of_nhds).trans h1⟩, ?_⟩
      filter_upwards [hψ, ((Θ 1).symm.continuous.tendsto x).eventually (hev _ hys)] with y h2 h3
      exact h2.trans h3.symm
    · right
      have hxU : x ∈ U := hUsub (le_of_not_ge hxs)
      obtain ⟨z, w, hw, rfl⟩ := htube x (le_of_not_ge hxs)
      have hw0 : w ≠ 0 := fun h => hxK <| by
        rw [h]
        exact ((S.transport D hD hDK).tube_mem_iff z 0).2 rfl
      have he : (fun y => ((ψ y).im, levelHeight y)) =ᶠ[𝓝 (D (S.tube (z, w)))]
          fun y => ((χ y).im, levelHeight y) := by
        filter_upwards [hψ, hU.mem_nhds hxU] with y hy hyU
        rw [hy]
        show ((χ ((Θ 1).symm y)).im, levelHeight y) = _
        rw [hsymm y hyU]
      rw [he.mfderiv_eq]
      rw [hsymm _ hxU] at h1
      exact hray z w hw hw0 h1
  refine ⟨fun c hc x hx hxc => ?_, fun x hx hzx => ?_⟩
  · rcases hcase x hx with ⟨hxP, heq⟩ | h
    swap
    · exact .inl h
    rcases hmorse c hc x hxP hxc with h | ⟨e, he0, hex, he, he', heq', hnd⟩
    · left
      have he'' : (fun y => ((ψ y).im, levelHeight y)) =ᶠ[𝓝 x]
          fun y => ((((φ ∘ D.symm) ∘ (Θ 1).symm) y).im, levelHeight y) :=
        heq.mono fun y hy => by
          show ((ψ y).im, levelHeight y) = ((((φ ∘ D.symm) ∘ (Θ 1).symm) y).im, levelHeight y)
          rw [hy]
      rw [he''.mfderiv_eq]
      exact h
    · right
      obtain ⟨O, hOsub, hO, hxO⟩ := _root_.mem_nhds_iff.1 heq
      have hs : IsOpen (e.source ∩ e ⁻¹' O) :=
        e.continuousOn.isOpen_inter_preimage e.open_source hO
      refine ⟨e.restrOpen _ hs, ⟨he0, he0, by rwa [mem_preimage, hex]⟩, hex,
        he.mono fun p hp => hp.1, he'.mono fun p hp => hp.1, fun p hp => ?_, hnd⟩
      show (ψ (e p)).im = p.2
      rw [hOsub hp.2.2]
      exact heq' p hp.1
  · rcases hcase x hx with ⟨hxP, heq⟩ | h
    swap
    · exact h
    have he'' : (fun y => ((ψ y).im, levelHeight y)) =ᶠ[𝓝 x]
        fun y => ((((φ ∘ D.symm) ∘ (Θ 1).symm) y).im, levelHeight y) :=
      heq.mono fun y hy => by
        show ((ψ y).im, levelHeight y) = ((((φ ∘ D.symm) ∘ (Θ 1).symm) y).im, levelHeight y)
        rw [hy]
    rw [he''.mfderiv_eq]
    exact hreg x hxP hzx

end Canon.Sutured

end
