/-
The trajectories through the points of a generator of a Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StaticStart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TangentCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticQuotient

/-!
# The lines of a generator

The surface of a generator of a Heegaard diagram is the product of the line and some lines of the
field. So the trajectories through the points of the generator stay on these lines. Off the handles
the lines are on the pages, at the points of the generator.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsTrajectory.eventually_apply_eq_zero`: a static section is
  zero along the trajectories through its simple zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_surface_of_isTrajectory`
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_page_eq_of_isTrajectory`
-/

open Complex Filter HeegaardFloer Manifold SeibergWitten.LargeField SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Section

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {v : M → Fin 3 → ℝ} {ι : Type*} [Finite ι]
  {T : ι → LinearTube e} {k : ι → ℕ} {Z : Set M} {s : M → ℍ[ℝ]} {γ : ℝ → M} {t : ℝ}

/-- **A static section is zero** along the trajectories through its simple zeros. -/
theorem ExactField.IsTrajectory.eventually_apply_eq_zero (hγ : G.IsTrajectory γ)
    (h : IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (0, γ t))
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hG : G.frame = e)
    (hv : ∀ᶠ y in 𝓝 (γ t), ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1 ∧
      ∃ l : ℝ, G.field y = l • v y) (hT : ∀ i t', k i ≠ 0 → γ t ≠ T i (t', 0))
    (ht : s (γ t) = 0) : ∀ᶠ t' in 𝓝 t, s (γ t') = 0 := by
  obtain ⟨τ, f, hf⟩ := h.exists_quotient hn hn1 (hv.mono fun y hy => ⟨hy.1, hy.2.1⟩) hT
  have h4 {y : M} (hy : ‖τ y‖ = 1)
      (hy' : s y = spinorSMul (direction he u y) (f y) (τ y)) : s y = 0 ↔ f y = 0 := by
    rw [← norm_eq_zero, hy', Cylinder.norm_spinorSMul_eq (VortexSurface.sum_sq_direction hn1 y), hy,
      mul_one, norm_eq_zero]
  have h5 := (h4 hf.self_of_nhds.2.1 hf.self_of_nhds.2.2.2.1).1 ht
  have h6 := hγ.eventually_eq_zero (hf.mono fun y hy => hy.2.2.1) ?_ h5 ?_
  · filter_upwards [h6, hγ.continuous.continuousAt.eventually hf] with t' h7 h8
      using (h4 h8.2.1 h8.2.2.2.1).2 h7
  · obtain ⟨L, hL, h6, -⟩ := hf.self_of_nhds.2.2.2.2 h5
    rwa [hL.mfderiv]
  · filter_upwards [hf, hv] with y hy hy0 hfy
    obtain ⟨L, hL, -, h6, -⟩ := hy.2.2.2.2 hfy
    obtain ⟨l, hl⟩ := hy0.2.2
    have h7 : G.vector (l • v y) y = l • ∑ k, v y k • e k y := by
      simp only [ExactField.vector, hG, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
    rw [hL.mfderiv, hl, h7]
    exact (map_smul L l _).trans ((congrArg (l • ·) h6).trans (smul_zero l))

end Section

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {K κ ℓ η : ℝ} {G : ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The lines of a generator are on the pages off the handles, at the points of the generator. -/
theorem AlignedField.IsGuided.exists_page_eq (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d)
    (hB : H.radius 0 < B) (hℓ : 0 < ℓ) (hG : N.IsGuided K κ ℓ η (fun _ => y) (fun _ => G) ξ V)
    {z : M} (hz : (0, z) ∈ N.surface (fun _ => y) ξ) (hzA : z ∉ A) :
    ∃ p ∈ points y, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = z := by
  obtain (⟨ζ, hζ, p, hp, -, h2⟩ | ⟨j, t, ht, h2⟩) | ⟨j, t, ht, h2⟩ := hz
  · exact ⟨p, hp, 2 - ζ.re, ⟨by linarith [hζ.2, hε.1], by linarith [hζ.1, hε.1]⟩,
      congrArg Prod.snd h2⟩
  · obtain rfl | ht0 := ht.1.eq_or_lt
    · refine ⟨P j (ξ j (0, 0)), (hG.points_eq j 0 0 ⟨by linarith, le_rfl⟩ _).2 ⟨j, rfl, rfl⟩,
        3 / 2 - zeroSign j * (1 / 2 - ε), ?_, (hG.line_zero_eq_page hμ hd j 0).symm.trans h2⟩
      obtain h3 | h3 := zeroSign_eq j <;> rw [h3] <;> constructor <;> linarith [hε.1, hε.2]
    · exact absurd (N.line_mem j _ (hG.curve_mem j hμ 0 ht).2 ht0) (h2 ▸ hzA)
  · exact absurd (N.handle_subset j ((N.handle j).map_source (N.axis_mem_source j
      (by rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hB)))) (by rwa [h2])

variable [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
  (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
    F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q)
  (hμ : 0 < μ) (hε : ε ∈ Ioo 0 (1 / 4)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B)
  (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (hℓ : 0 < ℓ)
  (hG : N.IsGuided K κ ℓ η (fun _ => y) (fun _ => G) ξ V)
  (hξ : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), ξ j (s, t) = ξ j (0, t))
  (hS : IsMovingCurve (fun _ => G) N.offAxes (N.surface (fun _ => y) ξ)) {γ : ℝ → M}
  (hγ : G.IsTrajectory γ)

include hD hF hμ hε hd hB hy hℓ hG hξ hS hγ

/-- **Trajectories through the points of a generator** stay on its lines. -/
theorem AlignedField.IsGuided.mem_surface_of_isTrajectory {t : ℝ} (h0 : G.field (γ t) ≠ 0)
    (ht : (0, γ t) ∈ N.surface (fun _ => y) ξ) (t' : ℝ) :
    (0, γ t') ∈ N.surface (fun _ => y) ξ := by
  have hR := H.strictMono_radius
  have hR1 : H.radius 1 < B := by
    linarith [hR.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hB0 : H.radius 0 < B := (hR zero_lt_one).trans hR1
  have h1 (r : ℝ) : G.field (γ r) ≠ 0 := by
    have h1 : G.IsTrajectory fun r => γ (r + t) := hγ.comp_add t
    simpa using h1.field_ne_zero (by simpa using h0) (r - t)
  have hn : direction N.isFrame (N.frame 0) = fun _ => Pi.single 0 1 := direction_frame_eq _ 0
  have h2 : IsClopen {t | (0, γ t) ∈ N.surface (fun _ => y) ξ} := by
    refine ⟨(hG.isClosed_slice hD hF hμ hε hd hB hy hℓ).preimage hγ.continuous,
      isOpen_iff_mem_nhds.2 fun r hr => ?_⟩
    obtain ⟨τ, hτ⟩ := hG.exists_isSectionAt hξ hμ hℓ hd hR1 ⟨hε.1, by linarith [hε.2]⟩
      (fun q hq hq' => (hF q hq hq').1) hS (u := N.frame 0) (hn ▸ contMDiff_const) (by simp [hn])
      (T' := fun i : Empty => i.elim) hr fun j hj => h1 r (by
        rw [← hj]
        have h4 : N.field (N.handle j 0) = 0 := by
          rw [(N.isScaled j).field_apply 0 (Metric.mem_ball_self ((H.radius_pos le_rfl).trans hB0)),
            H.field_zero, smul_zero]
        exact ((hG.field_eq_or 0 _).resolve_right fun h5 => by simp [h4] at h5).trans h4)
    have h3 := isSectionAt_slice hτ
    have h4 : ∀ᶠ z in 𝓝 (γ r), τ 0 z = 0 ↔ (0, z) ∈ N.surface (fun _ => y) ξ := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
        h3.eventually_eq_zero_iff] with z hz
      simpa using hz
    filter_upwards [hγ.eventually_apply_eq_zero h3 (hn ▸ contMDiff_const) (by simp [hn])
      (hG.frame_eq 0) ((G.contMDiff.continuous.continuousAt.eventually_ne (h1 r)).mono fun z hz =>
        let h5 := G.contMDiffAt_unit hz
        ⟨h5.2.1, h5.2.2, _, (smul_inv_smul₀ h5.1.ne' _).symm⟩) (fun i => i.elim)
      (h4.self_of_nhds.2 hr), hγ.continuous.continuousAt.eventually h4] with r' h5 h6
    exact h6.1 h5
  exact (h2.eq_univ ⟨t, ht⟩ ▸ mem_univ t' :
    t' ∈ {t | (0, γ t) ∈ N.surface (fun _ => y) ξ})

/-- Off the handles the trajectories through the points of a generator are on the pages, at these
points. -/
theorem AlignedField.IsGuided.exists_page_eq_of_isTrajectory {p : S} (hp : p ∈ points y)
    (h : G.field (F.page (p, 3 / 2)) ≠ 0) (hpγ : F.page (p, 3 / 2) ∈ range γ) (ht : γ 0 ∉ A) :
    ∃ p ∈ points y, ∃ t ∈ Icc (1 + ε) (2 - ε), F.page (p, t) = γ 0 := by
  obtain ⟨t, hpt⟩ := hpγ
  have hc := hD.ne_basepoint hy.1 hp
  have hB0 : H.radius 0 < B := by
    linarith [H.strictMono_radius (by linarith : 0 < d + 1)]
  refine hG.exists_page_eq hμ hε hd hB0 hℓ (hG.mem_surface_of_isTrajectory hD hF hμ hε hd hB hy hℓ
    hξ hS hγ (t := t) ?_ ?_ 0) ht
  · rwa [hpt]
  · rw [hpt]
    exact .inl (.inl ⟨⟨1 / 2, F.height p⟩, ⟨by linarith [hε.2], by linarith [hε.2]⟩, p, hp, hc,
      Prod.ext (sub_self _) (by norm_num [discMap])⟩)

end SeibergWitten.HeegaardPlug
