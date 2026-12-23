/-
The part of the linearised Seiberg-Witten equations that is not complex linear, along rigid
surfaces.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleStillSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAntilinear
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatBox
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCurrent

/-!
# Rigid surfaces off the handles

Off the handles the field of a rigid surface does not move, and the almost complex structure is
constant in coordinates. So the linearised equation of the surface is complex linear there. The
linearised Seiberg-Witten equations along the surface are complex linear up to terms whose products
with variations are small.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_mem_source_page_eq`: the surface runs in
  the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.spinor_eq_zero`: its linearised equation.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.exists_abs_integral_antilinearTerm_le`: the
  Seiberg-Witten equations.
-/

open Complex Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.VortexEnd
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}

/-- The points of the surface of a disc where the field does not change are in the pages. -/
theorem IsGuided.exists_mem_source_page_eq {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) (hA : IsClosed A)
    (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius 0 < B) (hε : 0 < ε) (hℓ : 0 < ℓ) {p : ℝ × M}
    (hp : p ∈ N.surface q ξ) (hpA : p.2 ∉ A) :
    ∃ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) ∧ F.page x = p.2 := by
  -- the lines begin in the closed set
  have hedge (j : Fin g ⊕ Fin g) (s : ℝ) : N.line j (ξ j (s, 0), 0) ∈ A := by
    have h1 := (h.curve_mem j hμ s ⟨le_rfl, N.delay_pos hμ hd j⟩).2
    have h2 : Continuous fun t : ℝ => (ξ j (s, 0), t) := by fun_prop
    refine hA.mem_of_tendsto ((((N.isLineStrip j).contMDiffAt _ h1).continuousAt.comp
      (f := fun t : ℝ => (ξ j (s, 0), t)) h2.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))) ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (h2.continuousAt.eventually ((isOpen_lineDomain _ _ _ _).mem_nhds h1))] with t ht h3
    exact N.line_mem j _ h3 ht
  obtain (⟨ζ, hζ, s, hs, hsc, rfl⟩ | ⟨j, t, ht, h1⟩) | ⟨j, r, hr, h1⟩ := hp
  · -- the points at the edges of the strip are on these lines
    have hne (j : Fin g ⊕ Fin g) : ζ.re ≠ 1 / 2 + zeroSign j * (1 / 2 - ε) := fun h1 => by
      have h2 : (⟨1 / 2 + zeroSign j * (1 / 2 - ε + 0), ζ.im⟩ : ℂ) = ζ :=
        Complex.ext (by rw [add_zero, h1]) rfl
      obtain ⟨i, hi, rfl⟩ := (h.points_eq j ζ.im 0 ⟨by linarith, le_rfl⟩ s).1 (h2 ▸ hs)
      have h3 := (h.curve_mem i hμ ζ.im ⟨le_rfl, N.delay_pos hμ hd i⟩).2
      have h4 : 0 < δ := by linarith [h3.1.1]
      have h5 := hedge i ζ.im
      rw [N.line_eq_page i _ 0 (h3.2.trans_le (mul_exp_max_le h4.le hμ _))
        ⟨by linarith, by linarith⟩, hi, add_zero] at h5
      refine hpA (show F.page (P i (ξ i (ζ.im, 0)), 2 - ζ.re) ∈ A from ?_)
      rwa [show 2 - ζ.re = 3 / 2 - zeroSign j * (1 / 2 - ε) by rw [h1]; ring]
    have hg : 0 < g := by
      rw [← SymmetricProductSpace.card_points (narrowDisc ε μ q ζ)]
      exact Multiset.card_pos_iff_exists_mem.2 ⟨s, hs⟩
    have h1 := hne (.inl ⟨0, hg⟩)
    have h2 := hne (.inr ⟨0, hg⟩)
    simp only [zeroSign, Sum.elim_inl, Sum.elim_inr] at h1 h2
    refine ⟨(s, 2 - ζ.re), PlugField.mem_page_source_of_mem_Ioo (q := (s, 2 - ζ.re)) hsc
      ⟨by linarith [hζ.2], by linarith [hζ.1]⟩, ⟨?_, ?_⟩, rfl⟩
    · have h3 := hζ.2.lt_of_ne (by contrapose! h1; linarith)
      linarith
    · have h3 := hζ.1.lt_of_ne' (by contrapose! h2; linarith)
      linarith
  · obtain rfl | h3 := eq_or_lt_of_le ht.1
    · exact absurd (h1 ▸ hedge j p.1) hpA
    · exact absurd (h1 ▸ N.line_mem j _ (h.curve_mem j hμ p.1 ht).2 h3) hpA
  · exact absurd (h1 ▸ N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      closedBall_subset_ball hB (axis_mem_closedBall hr)))) hpA

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℂ) ω S]
  {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
  {x : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ : ℝ} {σ₀ : Option ℂ}
  (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀) (hA : IsClosed A) (hμ : 0 < μ)
  (hd : 0 ≤ d) (hB : H.radius 0 < B) (hε : 0 < ε) (hℓ : 0 < ℓ)
  (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.IsProductAt F.height F.page x)
  {Ω : Set (ℝ × M)} {σ P' B' : ℝ → M → ℍ[ℝ]} {c₀ d' : ℝ} {foot : ℝ × M → ℝ × M}
  {R' : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} (hS : IsCurveSetting N.isFrame u R.unit Ω σ P' B' d' foot R')
  (hσ : IsPositiveMultiple Ω c₀ R.σ σ)
include hA hμ hd hB hε hℓ hF hS hσ

/-- **The spinor `B` along a rigid surface** vanishes where the field does not change. -/
theorem RigidSurface.spinor_eq_zero {p : ℝ × M} (hp : p ∈ interior Ω) (hpA : p.2 ∉ A)
    (hpR : p.2 ∉ R.ends) (h0 : σ p.1 p.2 = 0) : B' p.1 p.2 = 0 := by
  let W := (A ∪ R.ends)ᶜ
  have hW : IsOpen W := (hA.union (R.isFilled 0).isClosed).isOpen_compl
  have hpW : p.2 ∈ W := fun h => h.elim hpA hpR
  have hN {y : M} (hy : y ∈ W) : N.field y = F.field y ∧ F.field y ⬝ᵥ F.field y = 1 :=
    N.field_eq_of_notMem hA hB fun h => hy (.inl h)
  have hv : ∀ᶠ z in 𝓝 p, R.unit z.1 z.2 = F.field z.2 ∧ ∀ k, N.frame k z.2 = F.frame k z.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually (hW.mem_nhds hpW),
      continuous_snd.continuousAt.eventually
        (R.isGuided.eventually_field_eq_of_notMem hμ hpA)] with z hz h1
    have h2 := ((R.isFilled z.1).unit_eq fun h => hz (.inr h)).2
    rw [h1 z.1, (hN hz).1, (hN hz).2, Real.sqrt_one, inv_one, one_smul] at h2
    exact ⟨h2.symm, N.frame_eq _ fun h => hz (.inl h)⟩
  obtain h1 | ⟨-, t, -, h1⟩ := (R.hasSurface.isMovingSectionAt p
    hpR).eventually_eq_zero_iff.self_of_nhds.1 ((hσ.eq_zero_iff (interior_subset hp)).1 h0)
  · have h2 : p ∈ N.surface q R.curve ∨ ∃ s ∈ σ₀, p ∈ F.plane s := by
      cases σ₀
      · exact .inl h1
      · exact h1.imp_right fun h => ⟨_, rfl, h⟩
    obtain h2 | ⟨s, hs, h2⟩ := h2
    · obtain ⟨x, hx, hxε, h3⟩ := R.isGuided.exists_mem_source_page_eq hA hμ hd hB hε hℓ h2 hpA
      have h4 : IsOpen (F.page '' (F.page.source ∩ Prod.snd ⁻¹' Ioo (1 + ε) (2 - ε))) :=
        F.page.isOpen_image_source_inter (isOpen_Ioo.preimage continuous_snd)
      refine F.toExactField.spinor_eq_zero (h := F.height) F.isSmoothChart_page (hW.inter h4)
        (fun y hy hyW => ⟨?_, (hN hyW.1).2⟩) hS (h3 ▸ F.page.map_source hx)
        ⟨hpW, x, ⟨hx, hxε⟩, h3⟩ hv hp h0
      obtain ⟨z, hz, h5⟩ := hyW.2
      exact hF y hy (F.page.injOn hz.1 hy h5 ▸ hz.2)
    · exact F.toExactField.spinor_eq_zero F.isSmoothChart_back hW
        (fun y hy hyW => ⟨F.isProductAt_back y hy, (hN hyW).2⟩) hS
        (F.mem_back p.2 _ (by simpa using R.im_mem s hs) (PlugField.mem_plane_iff.1 h2)) hpW hv hp
        h0
  · obtain ⟨l, hl⟩ := F.short_rotation
    have h2 : F.short.flatBox (F.short.rotation 0) (⟨p.1, t⟩, 0) = p :=
      Prod.ext rfl (by rw [LinearTube.flatBox, mul_zero]; exact h1.symm)
    have hV : IsOpen {c : ℂ × ℂ | ‖c.2‖ < F.short.radius ∧ |c.1.im - t| < F.short.period / 2} :=
      (isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt ((continuous_im.comp continuous_fst).sub continuous_const).abs continuous_const)
    have h3 := hS.spinor_eq_zero hV (LinearTube.isBox_flatBox (he := F.isFrame)
      (fun t => ⟨(hl t).trans (hl 0).symm, F.short_shear t⟩) F.field_short t) (x := (⟨p.1, t⟩, 0))
      ⟨by simpa using F.short.radius_pos, by simpa using half_pos F.short.period_pos⟩
      (by rwa [h2]) (by rwa [h2]) (by rwa [h2])
    rwa [h2] at h3

/-- **The terms that are not complex linear, along rigid surfaces**: their products with variations
are small where the field does not change. -/
theorem RigidSurface.exists_abs_integral_antilinearTerm_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ y, u y ≠ 0) {κ' S' L' r : ℝ}
    {f : ℂ → ℝ} (hf : IsProfile κ' f) (hκ' : 0 < κ') (hL' : 0 < L') (hr : 0 < r)
    (hrR : 4 * r < R.radius)
    (hΩ : Ω = simpleRegion (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => m) (S' + L')
      r (1 / 2) \ {p | p.2 ∈ interior R.still.carrier})
    (hσ' : IsTransverseSection N.isFrame u R.unit σ) {θ : M → ℝ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ) (hθA : Disjoint (tsupport θ) A) :
    ∃ C ρ₀ : ℝ, ∀ (s ρ δ' ε' ε'' K' : ℝ) (Λ φ : ℝ → M → ℍ[ℝ]) (U V : ℝ → M → SpinorPair),
      s = 1 ∨ s = -1 → ρ₀ ≤ ρ → 0 ≤ δ' → δ' ≤ 1 →
      IsSurfaceStart R.still R.unit R.length (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
        (fun _ => m) (fun _ => F.short.rotation 0) κ' ρ S' L' r δ' ε' ε'' K' f σ P' B'
        (fun _ _ _ => 0) (fun _ => R.sheet) Λ φ → IsTestField univ U → IsTestField univ V →
        |∫ p : ℝ × M, θ p.2 * ⟪antilinearTerm N.isFrame u R.unit s Λ φ U p.1 p.2, V p.1 p.2⟫
            ∂(volume.prod (frameVolume N.frame))| ≤
          C * (δ' + ρ⁻¹) *
            (pathMean N.frame U + pathMean N.frame (pathHessian N.isFrame u s Λ φ U)) *
              (pathMean N.frame V + pathMean N.frame (pathHessian N.isFrame u (-s) Λ φ V)) := by
  refine R.hasSurface.exists_abs_integral_antilinearTerm_le hu hu0 hf hκ' hL' hr (fun _ => hrR) hΩ
    hS hσ' hσ hA.isOpen_compl (fun y hy => ?_) (fun p hp hpA h0 => ?_) hθ
    hθA.subset_compl_right
  · refine (R.still.carrier_subset hy.2).resolve_right fun h1 => hy.1 ?_
    obtain ⟨j, p, hp, h1⟩ := mem_iUnion.1 h1
    exact N.handle_subset j (R.chart_subset j ⟨p, subset_closure hp, h1⟩)
  · exact R.spinor_eq_zero hA hμ hd hB hε hℓ hF hS hσ hp hpA (fun h1 =>
      (hΩ ▸ interior_subset hp).2 (R.hasSurface.subset_interior h1)) h0

end SeibergWitten.HeegaardPlug.AlignedField
