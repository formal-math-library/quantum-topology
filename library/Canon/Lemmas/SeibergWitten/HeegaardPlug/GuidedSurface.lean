/-
The surface of a holomorphic disc, continued to the handles, is a holomorphic curve.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis

/-!
# The surface of a disc is a holomorphic curve

A moving field that follows a holomorphic disc of a Heegaard diagram makes the surface of the disc a
holomorphic curve: between the pages, behind them, and near the axes of the handles. The field has
length one along this surface, to second order.

## Main results

* `FloerAnalysis.GenericCurves.IsCleanAt.comp_affine`: a change of the parameter.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isCurveAt_page`: the surface in the pages.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.isMovingCurve`: the whole surface.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold Metric Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff Manifold Matrix

noncomputable section

/-- Clean curves stay clean if the parameter is changed by an affine map. -/
theorem FloerAnalysis.GenericCurves.IsCleanAt.comp_affine {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {d : ℕ} {z : S} {v : ℂ → SymmetricProductSpace S d} {k l ζ : ℂ}
    (hl : l ≠ 0) (h : IsCleanAt z v ((ζ - k) / l)) :
    IsCleanAt z (fun ζ => v ((ζ - k) / l)) ζ := fun p hp => by
  obtain ⟨φ, hφ, c, r, h1, h2, h3, h4, L, hL, hL0, hLz⟩ := h p hp
  let E : ℂ × ℂ →L[ℂ] ℂ × ℂ := (l⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (.snd ℂ ℂ ℂ)
  have hE : HasFDerivAt (fun a : ℂ × ℂ => ((a.1 - k) / l, a.2)) E (ζ, φ p) := by
    simp_rw [div_eq_inv_mul]
    exact ((hasFDerivAt_fst.sub_const k).const_smul l⁻¹).prodMk hasFDerivAt_snd
  refine ⟨φ, hφ, c, r, h1, h2, h3, h4, L.comp E,
    HasFDerivAt.comp (g := fun a : ℂ × ℂ => localPoly φ c r (v a.1) a.2) (ζ, φ p) hL hE,
    fun h5 => hL0 ?_, fun hpz => ?_⟩
  · refine ContinuousLinearMap.ext fun a => ?_
    have h6 := congrArg (fun A => A (l * a.1, a.2)) h5
    simpa [E, hl] using h6
  · obtain ⟨h5, h6⟩ := hLz hpz
    have h7 : L (l⁻¹, 0) = l⁻¹ * L (1, 0) := by rw [← smul_eq_mul, ← map_smul]; simp
    simp [E, h7, h5, h6, hl]

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

/-- Off the set `A` an aligned field is the field of the plug, and has length one. -/
theorem field_eq_of_notMem (N : AlignedField F A H P ν ε δ μ B) (hA : IsClosed A)
    (hB : H.radius 0 < B) {x : M} (hx : x ∉ A) :
    N.field x = F.field x ∧ F.field x ⬝ᵥ F.field x = 1 := by
  have h1 (y : M) (hy : y ∉ A) (j : Fin g ⊕ Fin g) : y ∉ N.handle j '' closedBall 0 H.core := by
    rintro ⟨p, hp, rfl⟩
    exact hy (N.handle_subset j ((N.handle j).map_source ((N.isScaled j).source_eq ▸
      closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB) hp)))
  have h2 : N.field x = F.field x := ExactField.field_eq_of_eventually
    (by filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy using N.form_eq y (h1 y hy))
    (N.frame_eq x hx)
  exact ⟨h2, h2 ▸ N.dotProduct_self x (h1 x hx)⟩

/-- Along the lines behind the pages an aligned field has length one. -/
theorem eventually_dotProduct_self_line [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    (hB : H.radius 0 < B) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∀ᶠ x in 𝓝 (N.line j p), N.field x ⬝ᵥ N.field x = 1 := by
  have hs (i : Fin g ⊕ Fin g) : closedBall 0 H.core ⊆ (N.handle i).source :=
    (N.isScaled i).source_eq ▸ closedBall_subset_ball ((H.le_radius 0 le_rfl).trans_lt hB)
  have h1 : IsCompact (⋃ i, N.handle i '' closedBall 0 H.core) := isCompact_iUnion fun i =>
    (isCompact_closedBall 0 _).image_of_continuousOn ((N.handle i).continuousOn.mono (hs i))
  refine (h1.isClosed.isOpen_compl.eventually_mem fun h2 => ?_).mono fun x hx =>
    N.dotProduct_self x fun i hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨i, p', hp', h3⟩ := mem_iUnion.1 h2
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p hp ⟨p', closedBall_subset_closedBall (H.le_radius 0 le_rfl) hp', h3⟩
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hs i hp')))
      (.inr ⟨p, hp, h3.symm⟩)

namespace IsGuided

variable {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) [T2Space M]

include h

variable [RiemannSurface S] [Nonempty S]

/-- The surface is holomorphic between the pages. -/
theorem isCurveAt_page (hA : IsClosed A) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page x ∉ A ∧ F.toExactField.IsProductAt F.height F.page x)
    (hq : ∀ ζ ∈ verticalStrip 0 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) ω q ζ)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) q ζ) {ζ : ℂ} (hζ : ζ.re ∈ Ioo ε (1 - ε))
    {p : S} (hp : p ∈ points (narrowDisc ε μ q ζ)) (hpc : p ≠ c.symm 0) :
    IsCurveAt G (N.surface q ξ) (discMap F.height F.page (ζ, p)) := by
  have h0 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2]
  have h1 : (ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ) ∈ verticalStrip 0 1 := by
    change ((ζ - (ε - μ : ℝ)) / (1 - 2 * ε + 2 * μ : ℝ)).re ∈ Ioo 0 1
    rw [div_ofReal_re, sub_re, ofReal_re]
    exact ⟨div_pos (by linarith [hζ.1]) h0, (div_lt_one h0).2 (by linarith [hζ.2])⟩
  have hs {p' : S} (hp' : p' ≠ c.symm 0) {ζ' : ℂ} (hζ' : ζ' ∈ verticalStrip 0 1) :
      (p', 2 - ζ'.re) ∈ F.page.source :=
    PlugField.mem_page_source_of_mem_Ioo hp' ⟨by linarith [hζ'.2], by linarith [hζ'.1]⟩
  have hζ1 : ζ ∈ verticalStrip 0 1 := ⟨by linarith [hζ.1, hε.1], by linarith [hζ.2, hε.1]⟩
  have h2 : ∀ᶠ x in 𝓝 (p, 2 - ζ.re), x ∈ F.page.source ∧ x.2 ∈ Ioo (1 + ε) (2 - ε) :=
    (F.page.open_source.eventually_mem (hs hpc hζ1)).and ((continuous_snd.tendsto _).eventually
      (isOpen_Ioo.mem_nhds ⟨by simp only; linarith [hζ.2], by simp only; linarith [hζ.1]⟩))
  have h3 := (hF _ (hs hpc hζ1) h2.self_of_nhds.2).1
  have h4 := (continuous_snd.tendsto (discMap F.height F.page (ζ, p))).eventually
    ((h.eventually_field_eq_of_notMem hμ h3).and (hA.isOpen_compl.mem_nhds h3))
  refine F.isCurveAt hζ1 ((hq _ h1).comp ζ ?_) ((hc _ h1).comp_affine (by exact_mod_cast h0.ne')) hp
    hpc ?_ ?_ ?_
  · exact ((contDiff_id.sub contDiff_const).div_const _).contMDiff.contMDiffAt
  · filter_upwards [h2] with x ⟨e1, e2⟩
    exact ⟨(hF x e1 e2).2, (N.field_eq_of_notMem hA hB (hF x e1 e2).1).2⟩
  · filter_upwards [h4] with x ⟨e1, e2⟩
    exact ⟨fun k => by rw [h.frame_eq, N.frame_eq x.2 e2],
      (e1 x.1).trans (N.field_eq_of_notMem hA hB e2).1⟩
  · have h5 : ∀ᶠ y in 𝓝 (F.page (p, 2 - ζ.re)), (F.page.symm y).2 ∈ Ioo (1 + ε) (2 - ε) := by
      have h5 := F.page.continuousAt_symm (F.page.map_source (hs hpc hζ1))
      rw [ContinuousAt, F.page.left_inv (hs hpc hζ1)] at h5
      exact (h5.eventually h2).mono fun y hy => hy.2
    filter_upwards [h4, (continuous_snd.tendsto (discMap F.height F.page (ζ, p))).eventually h5]
      with x ⟨_, e2⟩ e3
    constructor
    · rintro ((⟨ζ', hζ', p', hp', hpc', rfl⟩ | ⟨i, t, ht, hxi⟩) | ⟨i, r, hr, hxi⟩)
      · exact ⟨ζ', ⟨by linarith [hζ'.1, hε.1], by linarith [hζ'.2, hε.1]⟩, p', hp', hpc', rfl⟩
      · exfalso
        have h6 := (h.curve_mem i hμ x.1 ht).2
        obtain rfl | h7 := eq_or_lt_of_le ht.1
        · have hδ : 0 < δ := by linarith [h6.1.1]
          have h7 := h6.2.trans_le (mul_exp_max_le hδ.le hμ _)
          have h8 : (0 : ℝ) ∈ Ioo (-δ) (μ / 16) := ⟨by linarith, by linarith⟩
          rw [← hxi, N.line_eq_page i _ 0 h7 h8, F.page.left_inv (N.page_mem i _ 0 h7 h8)] at e3
          obtain h9 | h9 := zeroSign_eq i <;> rw [h9] at e3 <;> linarith [e3.1, e3.2]
        · exact e2 (hxi ▸ N.line_mem i _ h6 h7)
      · exact absurd (N.handle_subset i ((N.handle i).map_source ((N.isScaled i).source_eq ▸
          closedBall_subset_ball hB (axis_mem_closedBall hr)))) (hxi ▸ e2)
    · rintro ⟨ζ', hζ', p', hp', hpc', rfl⟩
      have h6 : (F.page.symm (F.page (p', 2 - ζ'.re))).2 ∈ Ioo (1 + ε) (2 - ε) := e3
      rw [F.page.left_inv (hs hpc' hζ')] at h6
      exact .inl (.inl ⟨ζ', ⟨by linarith [h6.2], by linarith [h6.1]⟩, p', hp', hpc', rfl⟩)

omit h

/-- **The surface of a disc is a holomorphic curve**, and the field has length one along it. -/
theorem isMovingCurve [CompactSpace S] (hD : IsPlugDiagram a b c T) (hA : IsClosed A)
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.page q ∉ A ∧ F.toExactField.IsProductAt F.height F.page q) {x y : SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u)
    (hc : ∀ ζ ∈ verticalStrip 0 1, IsCleanAt (c.symm 0) (fun ζ => stripForm u (ζ.re, ζ.im)) ζ)
    (h : N.IsGuided K κ ℓ η (fun ζ => stripForm u (ζ.re, ζ.im)) G ξ V) (hℓ : 0 < ℓ) (hμ : 0 < μ)
    (hε : ε ∈ Ioo 0 (1 / 2)) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B) :
    IsMovingCurve G N.offAxes (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ) := by
  have hB1 : H.radius 1 < B := by
    linarith [H.strictMono_radius.monotone (show (1 : ℝ) ≤ d + 1 by linarith)]
  have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB1
  have hF' (x : S × ℝ) (hx : x ∈ F.page.source) (hx' : x.2 ∈ Ioo (1 + ε) (2 - ε)) :=
    (hF x hx hx').1
  have h1 (p : ℝ × M) (hp : p ∈ N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ ∩ N.offAxes) :
      IsCurveAt G (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ) p ∧
        (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
          (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0 := by
    have hline (j : Fin g ⊕ Fin g) (t : ℝ) (ht : t ∈ Ico 0 (N.delay j))
        (hpt : N.line j (ξ j (p.1, t), t) = p.2) :
        IsCurveAt G (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) ξ) p ∧
          (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧ mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
            (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0 := by
      have h2 : (p.1, N.line j (ξ j (p.1, t), t)) = p := Prod.ext rfl hpt
      have h3 := (h.curve_mem j hμ p.1 ht).2
      obtain rfl | h0 := eq_or_lt_of_le ht.1
      · rw [← h2]
        exact ⟨h.isCurveAt_edge hμ hℓ hd hB0 hε hF' j p.1, dotProduct_self_of_eventually
          (h.eventually_field_eq_line hμ h3 fun h4 => absurd h4.1 (not_le.2 (by positivity)))
            (N.eventually_dotProduct_self_line hB0 h3)⟩
      · rw [← h2]
        exact ⟨h.isCurveAt_line hμ hℓ hd hB0 hε hF' j p.1 ⟨h0, ht.2⟩,
          h.dotProduct_self_line hμ j p.1 ⟨h0, ht.2⟩⟩
    obtain ⟨(⟨ζ, hζ, p', hp', hpc, rfl⟩ | ⟨j, t, ht, hpt⟩) | ⟨j, r, hr, hpr⟩, hp₀⟩ := hp
    · by_cases h2 : ζ.re = ε ∨ ζ.re = 1 - ε
      · obtain ⟨i, h3⟩ := h.exists_line_eq_edge hμ hℓ hd hp' h2
        exact hline i 0 ⟨le_rfl, N.delay_pos hμ hd i⟩ (by rw [h3])
      · rw [not_or] at h2
        have h3 : ζ.re ∈ Ioo ε (1 - ε) :=
          ⟨lt_of_le_of_ne hζ.1 (Ne.symm h2.1), lt_of_le_of_ne hζ.2 h2.2⟩
        have h4 : F.page (p', 2 - ζ.re) ∉ A := hF' _ (PlugField.mem_page_source_of_mem_Ioo hpc
          ⟨by linarith [h3.2, hε.1], by linarith [h3.1, hε.1]⟩)
            ⟨by linarith [h3.2], by linarith [h3.1]⟩
        refine ⟨h.isCurveAt_page hA hμ hB0 hε hF (fun ζ hζ => contMDiffAt_stripForm hJ hζ) hc h3
          hp' hpc, dotProduct_self_of_eventually (h.eventually_field_eq_of_notMem hμ h4) ?_⟩
        filter_upwards [hA.isOpen_compl.mem_nhds h4] with y hy
        obtain ⟨h5, h6⟩ := N.field_eq_of_notMem hA hB0 hy
        rwa [h5]
    · exact hline j t ht hpt
    · have h2 : H.speed r = 1 := (H.isRayProfile.length_le_one r).antisymm <| by
        by_contra h2
        exact hp₀ j r hr.1 (not_le.1 h2) hpr
      have h0 : r ≠ 0 := by
        rintro rfl
        have h0 := H.isRayProfile.odd 0
        rw [neg_zero, h2] at h0
        norm_num at h0
      have h3 : (p.1, N.handle j (spacePoint (r, 0))) = p := Prod.ext rfl hpr
      have h4 := lt_of_le_of_ne hr.1 h0.symm
      rw [← h3]
      exact ⟨h.isCurveAt_axis hμ hℓ hd hB1 hε hF' j p.1 ⟨h4, hr.2⟩, dotProduct_self_of_hasMFDerivAt
        (h.eventually_field_eq_axis hμ hB0 j hr) (N.hasMFDerivAt_dotProduct_self_axis j h4 h2
          ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB0 (axis_mem_closedBall hr)))⟩
  refine ⟨?_, fun p hp => (h1 p hp).1, fun p hp => (h1 p hp).2.1, fun p hp => (h1 p hp).2.2⟩
  rw [union_eq_self_of_subset_right fun x hx => ?_]
  · exact h.isClosed_surface hD hu hℓ hμ hε hd hB
  · simp only [offAxes, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hx
    obtain ⟨j, r, hr, hr1, hx⟩ := hx
    refine .inr ⟨j, r, ⟨hr, ?_⟩, hx⟩
    have h2 : r < H.tubeLength - 1 := by
      by_contra h2
      exact hr1.ne (H.isRayProfile.eq_of_le r (not_lt.1 h2)).1
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
