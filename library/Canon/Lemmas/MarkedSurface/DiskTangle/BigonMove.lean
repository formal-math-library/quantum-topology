/-
The bigon move: an outermost arc of a tangle in a disc is removed by moving the boundary circle
of the disc across it.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.Resolve
import Canon.Lemmas.MarkedSurface.DiskTangle.Tent
import Canon.Lemmas.MarkedSurface.StateSum.DiskTangle
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.PlanarImplant
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.Lemmas.MarkedSurface.PlaneSubspace

/-!
# The bigon move

Let `K₀` be a tangle in a disc `B` with boundary circle `Γ`, and let an arc `σ` of `K₀` cut off,
with an arc `Γ₁` of `Γ`, a disc `E` which contains nothing else of `K₀`: a bigon between the
tangle and the boundary circle.  In a planar chart around the bigon in which `K₀` is the real
axis, `Γ` the graph of the tent function and `B` the part below the graph, the boundary circle
is moved across the bigon: the graph of the tent is replaced by the line of height `-1`.  The
new disc is the preimage of `B` under a homeomorphism of the surface which is, in the chart, the
flattening of the tent (`MarkedSurface.exists_homeomorph_tent`) and does not move the points
outside the chart.

## Main results

* `MarkedSurface.exists_homeomorph_of_chart`: a homeomorphism of the plane with compact support
  is implanted into a space through a planar chart.
* `MarkedSurface.IsDisk.diff_subset_diff`: a disc inside a disc meets the boundary circle of
  the larger disc only on its own boundary circle.
* `MarkedSurface.notMem_source_of_isArc_of_image_eq`: an end point of an arc has no chart in
  which the arc is the graph of a continuous function.
* `MarkedSurface.IsCurveDiagram.of_chart_lines`: a set which agrees with a curve diagram off a
  compact part of a chart, and is two parallel lines in the chart, is a curve diagram.
* `MarkedSurface.IsDiskTangle.exists_bigon_move_of_chart`: the bigon move in a given chart.
* `MarkedSurface.IsDiskTangle.exists_bigon_move_of_chart_of_model`: the bigon move of a state
  sum, from the chart of a bigon and the value of the two pictures in the chart.
-/

open Set Topology Metric

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-! ### Implanting a homeomorphism of the plane -/

/-- A homeomorphism `k` of the plane which does not move the points outside a compact subset `C`
of the target of a planar chart `e` of a Hausdorff space `S` gives a homeomorphism of `S`: it is
`e.symm ∘ k ∘ e` on the source of the chart and the identity outside the compact set
`e.symm '' C`. -/
theorem exists_homeomorph_of_chart [T2Space S] (e : OpenPartialHomeomorph S ℂ) {C : Set ℂ}
    (hC : IsCompact C) (hCt : C ⊆ e.target) (k : ℂ ≃ₜ ℂ) (hsupp : ∀ z, z ∉ C → k z = z) :
    ∃ H : S ≃ₜ S, (∀ x, x ∉ e.symm '' C → H x = x) ∧
      ∀ x ∈ e.source, H x ∈ e.source ∧ e (H x) = k (e x) := by
  classical
  have hsupp' : ∀ z, z ∉ C → k.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hsupp z hz]
  have hkC : ∀ z, z ∈ C → k z ∈ C := fun z hz => by
    by_contra h
    have h1 := hsupp' _ h
    rw [k.symm_apply_apply] at h1
    exact h (h1 ▸ hz)
  have hk'C : ∀ z, z ∈ C → k.symm z ∈ C := fun z hz => by
    by_contra h
    have h1 := hsupp _ h
    rw [k.apply_symm_apply] at h1
    exact h (h1 ▸ hz)
  have hkt : ∀ z, z ∈ e.target → k z ∈ e.target := fun z hz => by
    by_cases h : z ∈ C
    · exact hCt (hkC z h)
    · rw [hsupp z h]
      exact hz
  have hk't : ∀ z, z ∈ e.target → k.symm z ∈ e.target := fun z hz => by
    by_cases h : z ∈ C
    · exact hCt (hk'C z h)
    · rw [hsupp' z h]
      exact hz
  have hcont := continuous_implant_of_chart e hC hCt (fun _ : Unit => k)
    (k.continuous.comp continuous_snd) (fun _ => hsupp) (fun _ => hkC)
  have hcont' := continuous_implant_of_chart e hC hCt (fun _ : Unit => k.symm)
    (k.symm.continuous.comp continuous_snd) (fun _ => hsupp') (fun _ => hk'C)
  refine ⟨{ toFun := fun x => if x ∈ e.source then e.symm (k (e x)) else x
            invFun := fun x => if x ∈ e.source then e.symm (k.symm (e x)) else x
            left_inv := fun x => by
              by_cases hx : x ∈ e.source
              · have h1 : k (e x) ∈ e.target := hkt _ (e.map_source hx)
                simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1,
                  k.symm_apply_apply, e.left_inv hx]
              · simp only [if_neg hx]
            right_inv := fun x => by
              by_cases hx : x ∈ e.source
              · have h1 : k.symm (e x) ∈ e.target := hk't _ (e.map_source hx)
                simp only [if_pos hx, if_pos (e.map_target h1), e.right_inv h1,
                  k.apply_symm_apply, e.left_inv hx]
              · simp only [if_neg hx]
            continuous_toFun := hcont.comp (Continuous.prodMk_right ())
            continuous_invFun := hcont'.comp (Continuous.prodMk_right ()) },
    fun x hx => ?_, fun x hx => ?_⟩
  · change (if x ∈ e.source then e.symm (k (e x)) else x) = x
    by_cases hxs : x ∈ e.source
    · have hxC : e x ∉ C := fun h => hx ⟨e x, h, e.left_inv hxs⟩
      rw [if_pos hxs, hsupp _ hxC, e.left_inv hxs]
    · rw [if_neg hxs]
  · have h1 : k (e x) ∈ e.target := hkt _ (e.map_source hx)
    change (if x ∈ e.source then e.symm (k (e x)) else x) ∈ e.source ∧
      e (if x ∈ e.source then e.symm (k (e x)) else x) = k (e x)
    rw [if_pos hx]
    exact ⟨e.map_target h1, e.right_inv h1⟩

/-! ### Discs and arcs -/

/-- A closed disc `E` inside a closed disc `B` of a Hausdorff space meets the boundary circle of
`B` only on its own boundary circle. -/
theorem IsDisk.diff_subset_diff [T2Space S] {E J B Γ : Set S} (hE : IsDisk E J)
    (hB : IsDisk B Γ) (hEB : E ⊆ B) : E \ J ⊆ B \ Γ := by
  obtain ⟨f, hf, rfl, rfl⟩ := hB
  obtain ⟨g, hg, rfl, rfl⟩ := hE
  have hcompact : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- the smaller disc in the parameters of the larger
  let θ : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun w =>
    hf.toHomeomorph.symm ⟨g w, hEB (mem_range_self w)⟩
  have hfθ : ∀ w, f (θ w) = g w := fun w =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨g w, hEB (mem_range_self w)⟩)
  have hθc : Continuous θ :=
    hf.toHomeomorph.symm.continuous.comp (hg.continuous.subtype_mk _)
  have hθi : Function.Injective θ := fun w w' h => by
    have h1 : g w = g w' := by rw [← hfθ w, ← hfθ w', h]
    exact hg.injective h1
  have hdisk : IsDisk (range θ) (θ '' {z | ‖(z : ℂ)‖ = 1}) :=
    ⟨θ, (hθc.isClosedEmbedding hθi).isEmbedding, rfl, rfl⟩
  rintro _ ⟨⟨w, rfl⟩, hwJ⟩
  refine ⟨hEB (mem_range_self w), ?_⟩
  rintro ⟨w', hw', hww'⟩
  have h1 : θ w ∈ range θ \ θ '' {z | ‖(z : ℂ)‖ = 1} := by
    refine ⟨mem_range_self w, ?_⟩
    rintro ⟨w'', hw'', h⟩
    exact hwJ ⟨w'', hw'', congrArg g (hθi h)⟩
  have h2 := hdisk.norm_lt_one_of_mem_diff h1
  have h3 : θ w = w' := hf.injective ((hfθ w).trans hww'.symm)
  rw [h3] at h2
  exact (ne_of_lt h2) hw'

/-- An end point of an arc of a Hausdorff space has no planar chart in which the arc is the
graph of a continuous function: near the end point the arc is on one side only. -/
theorem notMem_source_of_isArc_of_image_eq [T2Space S] {A : Set S} {a b : S}
    (hA : Jordan.IsArc A a b) (e : OpenPartialHomeomorph S ℂ) {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hAe : e '' (A ∩ e.source) = {z | z.im = τ z.re} ∩ e.target) : a ∉ e.source := by
  intro hae
  obtain ⟨γ, hγ, hγi, rfl, rfl, -⟩ := hA
  rw [image_inter_source_eq_iff] at hAe
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- an initial piece of the arc lies in the chart
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) δ, s ∈ Icc (0 : ℝ) 1 ∧ γ s ∈ e.source := by
    have hnhds : γ ⁻¹' e.source ∈ 𝓝[Icc 0 1] (0 : ℝ) := hγ 0 h0 (e.open_source.mem_nhds hae)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨ε, hε, hsub⟩ := hnhds
    refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos, fun s hs => ?_⟩
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    refine ⟨hs1, hsub ⟨?_, hs1⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    linarith [hs.2.trans (min_le_left _ _)]
  have h0δ : (0 : ℝ) ∈ Icc (0 : ℝ) δ := ⟨le_rfl, hδ0.le⟩
  -- on it the real part in the chart is a continuous injective function
  have hgraph : ∀ s ∈ Icc (0 : ℝ) δ, (e (γ s)).im = τ (e (γ s)).re := fun s hs =>
    (hAe _ (hδ s hs).2).1 (mem_image_of_mem γ (hδ s hs).1)
  have hφc : ContinuousOn (fun s => (e (γ s)).re) (Icc 0 δ) :=
    Complex.continuous_re.comp_continuousOn
      (e.continuousOn.comp (hγ.mono fun s hs => (hδ s hs).1) fun s hs => (hδ s hs).2)
  have hφi : InjOn (fun s => (e (γ s)).re) (Icc 0 δ) := by
    intro s hs s' hs' h
    have h1 : e (γ s) = e (γ s') :=
      Complex.ext h (by rw [hgraph s hs, hgraph s' hs']; exact congrArg τ h)
    exact hγi (hδ s hs).1 (hδ s' hs').1 (e.injOn (hδ s hs).2 (hδ s' hs').2 h1)
  -- the rest of the arc is closed and misses the end point
  have hV : IsClosed (γ '' Icc δ 1) :=
    (isCompact_Icc.image_of_continuousOn
      (hγ.mono (Icc_subset_Icc_left hδ0.le))).isClosed
  have haV : γ 0 ∉ γ '' Icc δ 1 := by
    rintro ⟨s, hs, hsa⟩
    have h1 := hγi ⟨hδ0.le.trans hs.1, hs.2⟩ h0 hsa
    linarith [hs.1]
  have hWimg : IsOpen (e '' (e.source ∩ (γ '' Icc δ 1)ᶜ)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hV.isOpen_compl) inter_subset_left
  -- the points of the graph near the image of the end point come from the initial piece
  have hζc : Continuous fun x : ℝ => (⟨x, τ x⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hτ)
  have hζ0 : (⟨(e (γ 0)).re, τ (e (γ 0)).re⟩ : ℂ) = e (γ 0) :=
    Complex.ext rfl (hgraph 0 h0δ).symm
  have hkey : ∀ᶠ x in 𝓝 (e (γ 0)).re, ∃ s ∈ Icc (0 : ℝ) δ, (e (γ s)).re = x := by
    have hev : ∀ᶠ x in 𝓝 (e (γ 0)).re,
        (⟨x, τ x⟩ : ℂ) ∈ e '' (e.source ∩ (γ '' Icc δ 1)ᶜ) :=
      hζc.continuousAt.preimage_mem_nhds
        (by rw [hζ0]; exact hWimg.mem_nhds (mem_image_of_mem e ⟨hae, haV⟩))
    filter_upwards [hev] with x hx
    obtain ⟨p, ⟨hps, hpV⟩, hpx⟩ := hx
    have hpA : p ∈ γ '' Icc 0 1 := (hAe p hps).2 (by rw [hpx]; rfl)
    obtain ⟨s, hs, rfl⟩ := hpA
    have hsδ : s ≤ δ := by
      by_contra hlt
      exact hpV ⟨s, ⟨(not_le.1 hlt).le, hs.2⟩, rfl⟩
    exact ⟨s, ⟨hs.1, hsδ⟩, by rw [hpx]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hkey
  obtain ⟨s₁, hs₁, hφ₁⟩ := hball (y := (e (γ 0)).re - ε / 2)
    (by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]; linarith)
  obtain ⟨s₂, hs₂, hφ₂⟩ := hball (y := (e (γ 0)).re + ε / 2)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
  -- but a continuous injective function on an interval is monotone
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hδ0.le hφc hφi with hmono | hanti
  · have h1 := hmono.monotoneOn h0δ hs₁ hs₁.1
    simp only [hφ₁] at h1
    linarith
  · have h1 := hanti.antitoneOn h0δ hs₂ hs₂.1
    simp only [hφ₂] at h1
    linarith

/-! ### A diagram changed inside a chart -/

private theorem line_iff {a c : ℝ} (hc : c = 0 ∨ c = -1) (h : |a - c| < 1 / 2) :
    a = 0 ∨ a = -1 ↔ a + -c = 0 := by
  rw [abs_lt] at h
  rcases hc with rfl | rfl
  · constructor
    · rintro (rfl | rfl)
      · norm_num
      · norm_num at h
    · intro h'
      left
      linarith
  · constructor
    · rintro (rfl | rfl)
      · norm_num at h
      · norm_num
    · intro h'
      right
      linarith

/-- A set `K'` which agrees with a curve diagram `K` off a compact part `e.symm '' C` of a
planar chart `e` without marked points, and is in the chart the union of the lines of heights
`0` and `-1`, is a curve diagram. -/
theorem IsCurveDiagram.of_chart_lines [T2Space S] {K K' : Set S} (hK : IsCurveDiagram M K)
    (e : OpenPartialHomeomorph S ℂ) {C : Set ℂ} (hC : IsCompact C) (hCt : C ⊆ e.target)
    (hM : e.source ∩ M = ∅) (hout : ∀ x, x ∉ e.symm '' C → (x ∈ K' ↔ x ∈ K))
    (hin : ∀ x ∈ e.source, (x ∈ K' ↔ (e x).im = 0 ∨ (e x).im = -1)) :
    IsCurveDiagram M K' := by
  have hQ : IsCompact (e.symm '' C) := hC.image_of_continuousOn (e.continuousOn_symm.mono hCt)
  have hQs : e.symm '' C ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hCt hz)
  have hW : IsOpen (e.symm '' C)ᶜ := hQ.isClosed.isOpen_compl
  have hKW : K ∩ (e.symm '' C)ᶜ = K' ∩ (e.symm '' C)ᶜ := by
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨(hout x hxW).2 hx, hxW⟩
    · rintro ⟨hx, hxW⟩
      exact ⟨(hout x hxW).1 hx, hxW⟩
  have hnotM : ∀ x ∈ e.source, x ∉ M := fun x hx hxM => by
    have h1 : x ∈ e.source ∩ M := ⟨hx, hxM⟩
    rw [hM] at h1
    exact h1
  -- the new set is closed
  have hclosed : IsClosed K' := by
    rw [← isOpen_compl_iff]
    have h1 : K'ᶜ = (e.source ∩ e ⁻¹' {z : ℂ | z.im ≠ 0 ∧ z.im ≠ -1}) ∪
        ((e.symm '' C)ᶜ ∩ Kᶜ) := by
      ext x
      constructor
      · intro hx
        by_cases hxs : x ∈ e.source
        · exact Or.inl ⟨hxs, fun h0 => hx ((hin x hxs).2 (Or.inl h0)),
            fun h1 => hx ((hin x hxs).2 (Or.inr h1))⟩
        · have hxW : x ∉ e.symm '' C := fun h => hxs (hQs h)
          exact Or.inr ⟨hxW, fun hxK => hx ((hout x hxW).2 hxK)⟩
      · rintro (⟨hxs, h0, h1⟩ | ⟨hxW, hxK⟩) hx
        · rcases (hin x hxs).1 hx with h | h
          · exact h0 h
          · exact h1 h
        · exact hxK ((hout x hxW).1 hx)
    rw [h1]
    exact (e.continuousOn.isOpen_inter_preimage e.open_source
      ((isOpen_ne_fun Complex.continuous_im continuous_const).inter
        (isOpen_ne_fun Complex.continuous_im continuous_const))).union
      (hW.inter hK.isCompact.isClosed.isOpen_compl)
  have hsub : K' ⊆ K ∪ e.symm '' C := fun x hx => by
    by_cases hxW : x ∈ e.symm '' C
    · exact Or.inr hxW
    · exact Or.inl ((hout x hxW).1 hx)
  refine ⟨(hK.isCompact.union hQ).of_isClosed_subset hclosed hsub, fun p hp hpM => ?_,
    fun p hp hpM => ?_, ?_⟩
  · by_cases hpW : p ∈ e.symm '' C
    · -- in the chart the new set is a line near every point
      have hps := hQs hpW
      have hline : ∀ x ∈ e.source, x ∈ e.source ∩ e ⁻¹' ball (e p) (1 / 2) →
          (x ∈ K' ↔ Homeomorph.addRight (-(e p)) (e x) ∈ {z : ℂ | z.im = 0}) := by
        rintro x hx ⟨-, hxb⟩
        have h2 : |(e x).im - (e p).im| < 1 / 2 := by
          have h3 := Complex.abs_im_le_norm (e x - e p)
          rw [Complex.sub_im] at h3
          have h4 : ‖e x - e p‖ < 1 / 2 := by
            rw [← dist_eq_norm]
            exact hxb
          linarith
        rw [hin x hx]
        simp only [Homeomorph.coe_addRight, mem_ofPred_eq, Complex.add_im, Complex.neg_im]
        exact line_iff ((hin p hps).1 hp) h2
      obtain ⟨e', hpe', hp0, h1, -⟩ := exists_chart_of_forall_of_isOpen e hps
        (e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball)
        ⟨hps, mem_ball_self (by norm_num)⟩ (Homeomorph.addRight (-(e p))) hline hline
      exact Or.inl ⟨e', hpe', by rw [hp0]; simp, h1⟩
    · -- elsewhere it has the charts of the given diagram
      have hpK : p ∈ K := (hout p hpW).1 hp
      rcases hK.unmarked p hpK hpM with h | h
      · exact Or.inl (PlanarAt.of_inter_eq h hW hpW hKW)
      · exact Or.inr (PlanarAt.of_inter_eq h hW hpW hKW)
  · have hpW : p ∉ e.symm '' C := fun h => hnotM p (hQs h) hpM
    have hpK : p ∈ K := (hout p hpW).1 hp
    obtain ⟨dirs, hne, hnorm, h | ⟨hpos, h⟩⟩ := hK.marked p hpK hpM
    · exact ⟨dirs, hne, hnorm, Or.inl (PlanarAt.of_inter_eq h hW hpW hKW)⟩
    · exact ⟨dirs, hne, hnorm, Or.inr ⟨hpos, h.of_inter_eq hW hpW hKW⟩⟩
  · refine hK.finite_marked.subset fun x hx => ?_
    have hxW : x ∉ e.symm '' C := fun h => hnotM x (hQs h) hx.2
    exact ⟨(hout x hxW).1 hx.1, hx.2⟩

/-! ### The bigon move -/

/-- **The bigon move in a chart.**  Let `K₀` be a tangle in the disc `B` with boundary circle
`Γ` and room `D`, and let `e` be a planar chart inside the room, without marked points and
corners, whose target contains the closed ball of radius `3`, in which `K₀` is the real axis,
`Γ` the graph of the tent function and `B` the part below the graph; let `u`, `v` be the two
points of `K₀ ∩ Γ` in the chart.  Let `A` be a part of `Γ` which contains `Γ` in the chart, with
`K₀ ∪ A` a curve diagram.  Then the boundary circle can be moved across the bigon: there are a
disc `B'` in `B` with boundary circle `Γ'`, and `A'` in `Γ'`, which agree with `B`, `Γ`, `A`
outside the chart, such that in the chart `Γ'` and `A'` are the line of height `-1` and `B'` is
the part below it. -/
theorem IsDiskTangle.exists_bigon_move_of_chart [T2Space S] {D C B Γ K₀ F A : Set S} {u v : S}
    (h : IsDiskTangle M B Γ K₀ F) (hD : IsRoom M D C B Γ F) (hA : A ⊆ Γ)
    (hAd : IsCurveDiagram M (K₀ ∪ A)) (huv : u ≠ v) (hu : u ∈ K₀ ∩ Γ) (hv : v ∈ K₀ ∩ Γ)
    (e : OpenPartialHomeomorph S ℂ) (he : closedBall (0 : ℂ) 3 ⊆ e.target)
    (heD : e.source ⊆ D \ C) (heA : Γ ∩ e.source ⊆ A) (heM : e.source ∩ M = ∅)
    (hue : u ∈ e.source) (hve : v ∈ e.source)
    (hK₀e : e '' (K₀ ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (hΓe : e '' (Γ ∩ e.source) = {z | z.im = tent z.re} ∩ e.target)
    (hBe : e '' (B ∩ e.source) = {z | z.im ≤ tent z.re} ∩ e.target) :
    ∃ Γ' B' A' : Set S, IsDiskTangle M B' Γ' K₀ F ∧ IsRoom M D C B' Γ' F ∧ B' ⊆ B ∧
      B' \ Γ' ⊆ B \ Γ ∧ (B \ Γ) ∩ M ⊆ B' \ Γ' ∧ A' ⊆ Γ' ∧ Γ' \ A' = Γ \ A ∧
      K₀ ∩ Γ' = (K₀ ∩ Γ) \ {u, v} ∧ (∀ a b, Jordan.IsArc A a b → Jordan.IsArc A' a b) ∧
      (Jordan.IsJordanCurve A → Jordan.IsJordanCurve A') ∧ IsCurveDiagram M (K₀ ∪ A') ∧
      (K₀ ∪ A') \ e.source = (K₀ ∪ A) \ e.source ∧
      e '' ((K₀ ∪ A) ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = tent z.re}) ∩ e.target ∧
      e '' ((K₀ ∪ A') ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = -1}) ∩ e.target := by
  rw [image_inter_source_eq_iff] at hK₀e hΓe hBe
  -- the flattening of the tent, implanted through the chart
  obtain ⟨k, hkre, hkid, hkeq, hkle⟩ := exists_homeomorph_tent
  have hksupp : ∀ z, z ∉ closedBall (0 : ℂ) 3 → k z = z := fun z hz => hkid z (by
    by_contra hcon
    rw [not_or, not_le, not_le, abs_lt, abs_lt] at hcon
    refine hz (mem_closedBall_zero_iff.2 ?_)
    have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [norm_nonneg z, hcon.1.1, hcon.1.2, hcon.2.1, hcon.2.2])
  obtain ⟨H, hHout, hHin⟩ := exists_homeomorph_of_chart e (isCompact_closedBall 0 3) he k hksupp
  have hQs : e.symm '' closedBall (0 : ℂ) 3 ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (he hz)
  have hW : IsOpen (e.symm '' closedBall (0 : ℂ) 3)ᶜ :=
    ((isCompact_closedBall (0 : ℂ) 3).image_of_continuousOn
      (e.continuousOn_symm.mono he)).isClosed.isOpen_compl
  have hHfix : ∀ x, x ∉ e.source → H x = x := fun x hx => hHout x fun hxQ => hx (hQs hxQ)
  have hnotM : ∀ x ∈ e.source, x ∉ M := fun x hx hxM => by
    have h1 : x ∈ e.source ∩ M := ⟨hx, hxM⟩
    rw [heM] at h1
    exact h1
  -- the new sets in the chart
  have hΓ' : ∀ x ∈ e.source, (H x ∈ Γ ↔ (e x).im = -1) := fun x hx => by
    obtain ⟨h1, h2⟩ := hHin x hx
    rw [hΓe _ h1, mem_ofPred_eq, h2, hkre]
    exact hkeq (e x)
  have hB' : ∀ x ∈ e.source, (H x ∈ B ↔ (e x).im ≤ -1) := fun x hx => by
    obtain ⟨h1, h2⟩ := hHin x hx
    rw [hBe _ h1, mem_ofPred_eq, h2, hkre]
    exact hkle (e x)
  have hAΓ : ∀ x ∈ e.source, (x ∈ A ↔ x ∈ Γ) := fun x hx =>
    ⟨fun hxA => hA hxA, fun hxΓ => heA ⟨hxΓ, hx⟩⟩
  have hA' : ∀ x ∈ e.source, (H x ∈ A ↔ (e x).im = -1) := fun x hx => by
    rw [hAΓ _ (hHin x hx).1]
    exact hΓ' x hx
  -- the new disc lies in the old one
  have hsub : H ⁻¹' B ⊆ B := fun x hxB => by
    by_cases hx : x ∈ e.source
    · exact (hBe x hx).2 (((hB' x hx).1 hxB).trans (neg_one_le_tent _))
    · have h1 : H x ∈ B := hxB
      rwa [hHfix x hx] at h1
  have hint : H ⁻¹' B \ H ⁻¹' Γ ⊆ B \ Γ := by
    rintro x ⟨hxB, hxΓ⟩
    by_cases hx : x ∈ e.source
    · have h1 : (e x).im ≤ -1 := (hB' x hx).1 hxB
      have h2 : (e x).im ≠ -1 := fun h2 => hxΓ ((hΓ' x hx).2 h2)
      refine ⟨hsub hxB, fun hxΓ' => h2 (le_antisymm h1 ?_)⟩
      have h3 : (e x).im = tent (e x).re := (hΓe x hx).1 hxΓ'
      rw [h3]
      exact neg_one_le_tent _
    · have h1 : H x ∈ B := hxB
      have h2 : H x ∉ Γ := hxΓ
      rw [hHfix x hx] at h1 h2
      exact ⟨h1, h2⟩
  have hmarked : (B \ Γ) ∩ M ⊆ H ⁻¹' B \ H ⁻¹' Γ := by
    rintro x ⟨⟨hxB, hxΓ⟩, hxM⟩
    have hx : x ∉ e.source := fun hx => hnotM x hx hxM
    refine ⟨?_, ?_⟩
    · change H x ∈ B
      rwa [hHfix x hx]
    · change H x ∉ Γ
      rwa [hHfix x hx]
  have hdiff : H ⁻¹' Γ \ H ⁻¹' A = Γ \ A := by
    ext x
    by_cases hx : x ∈ e.source
    · constructor
      · rintro ⟨hxΓ, hxA⟩
        exact (hxA ((hA' x hx).2 ((hΓ' x hx).1 hxΓ))).elim
      · rintro ⟨hxΓ, hxA⟩
        exact (hxA ((hAΓ x hx).2 hxΓ)).elim
    · change H x ∈ Γ ∧ H x ∉ A ↔ x ∈ Γ ∧ x ∉ A
      rw [hHfix x hx]
  -- the points of the tangle on the boundary circle
  have hpm : ∀ y ∈ e.source, y ∈ K₀ → y ∈ Γ → e y = 1 ∨ e y = -1 := fun y hy hyK hyΓ => by
    have h1 : (e y).im = 0 := (hK₀e y hy).1 hyK
    have h2 : (e y).im = tent (e y).re := (hΓe y hy).1 hyΓ
    have h3 : |(e y).re| = 1 := tent_eq_zero_iff.1 (h2.symm.trans h1)
    rcases eq_or_eq_neg_of_abs_eq h3 with h4 | h4
    · exact Or.inl (Complex.ext (by simpa using h4) (by simpa using h1))
    · exact Or.inr (Complex.ext (by simpa using h4) (by simpa using h1))
  have hinter : K₀ ∩ H ⁻¹' Γ = (K₀ ∩ Γ) \ {u, v} := by
    ext x
    by_cases hx : x ∈ e.source
    · constructor
      · rintro ⟨hxK, hxΓ⟩
        have h1 : (e x).im = 0 := (hK₀e x hx).1 hxK
        have h2 : (e x).im = -1 := (hΓ' x hx).1 hxΓ
        linarith
      · rintro ⟨⟨hxK, hxΓ⟩, hxuv⟩
        refine (hxuv ?_).elim
        by_contra hcon
        have h1 : e x ≠ e u := fun h1 => hcon (Or.inl (e.injOn hx hue h1))
        have h2 : e x ≠ e v := fun h2 => hcon (Or.inr (e.injOn hx hve h2))
        have h3 : e u ≠ e v := fun h3 => huv (e.injOn hue hve h3)
        rcases hpm x hx hxK hxΓ with h4 | h4 <;> rcases hpm u hue hu.1 hu.2 with h5 | h5 <;>
          rcases hpm v hve hv.1 hv.2 with h6 | h6 <;> simp_all
    · have hxu : x ≠ u := fun h1 => hx (h1 ▸ hue)
      have hxv : x ≠ v := fun h1 => hx (h1 ▸ hve)
      change x ∈ K₀ ∧ H x ∈ Γ ↔ (x ∈ K₀ ∧ x ∈ Γ) ∧ x ∉ ({u, v} : Set S)
      rw [hHfix x hx]
      exact ⟨fun h1 => ⟨h1, fun h2 => h2.elim hxu hxv⟩, fun h1 => h1.1⟩
  -- the new tangle and its room
  have htangle : IsDiskTangle M (H ⁻¹' B) (H ⁻¹' Γ) K₀ F := by
    refine ⟨?_, ?_, h.closed, h.finite_corners, ?_, fun x hx hxF => ?_, ?_⟩
    · simpa only [H.image_symm] using h.disk.image H.symm
    · rw [← preimage_sdiff]
      exact h.isOpen.preimage H.continuous
    · rw [hinter]
      exact h.finite_inter.subset sdiff_subset
    · have hx' : x ∈ (K₀ ∩ Γ) \ {u, v} := hinter ▸ hx
      have hxs : x ∉ e.source := fun hxs => by
        have h1 : (e x).im = 0 := (hK₀e x hxs).1 hx.1
        have h2 : (e x).im = -1 := (hΓ' x hxs).1 hx.2
        linarith
      have hxW : x ∈ (e.symm '' closedBall (0 : ℂ) 3)ᶜ := fun hxQ => hxs (hQs hxQ)
      refine (h.crosses x hx'.1 hxF).of_inter_eq hW hxW rfl ?_
      ext y
      constructor
      · rintro ⟨hy, hyW⟩
        refine ⟨?_, hyW⟩
        change H y ∈ Γ
        rwa [hHout y hyW]
      · rintro ⟨hy, hyW⟩
        have h1 : H y ∈ Γ := hy
        rw [hHout y hyW] at h1
        exact ⟨h1, hyW⟩
    · obtain ⟨K, hK, hKeq⟩ := h.diagram
      refine ⟨K, hK, ?_⟩
      ext x
      constructor
      · rintro ⟨hxK, hx⟩
        have h1 : x ∈ K ∩ (B \ Γ) := ⟨hxK, hint hx⟩
        rw [hKeq] at h1
        exact ⟨h1.1, hx⟩
      · rintro ⟨hxK, hx⟩
        have h1 : x ∈ K₀ ∩ (B \ Γ) := ⟨hxK, hint hx⟩
        rw [← hKeq] at h1
        exact ⟨h1.1, hx⟩
  have hroom : IsRoom M D C (H ⁻¹' B) (H ⁻¹' Γ) F := by
    refine ⟨hD.disk, hD.isOpen, hsub.trans hD.subset, ?_, fun x hx => ?_⟩
    · rw [← hD.boundary]
      ext x
      constructor
      · rintro ⟨hxΓ, hxC⟩
        have hxs : x ∉ e.source := fun hxs => (heD hxs).2 hxC
        have h1 : H x ∈ Γ := hxΓ
        rw [hHfix x hxs] at h1
        exact ⟨h1, hxC⟩
      · rintro ⟨hxΓ, hxC⟩
        have hxs : x ∉ e.source := fun hxs => (heD hxs).2 hxC
        refine ⟨?_, hxC⟩
        change H x ∈ Γ
        rwa [hHfix x hxs]
    · rcases hD.marked hx with h1 | h1
      · exact Or.inl (hmarked ⟨h1, hx.2⟩)
      · exact Or.inr h1
  -- arcs and Jordan curves
  have hend : ∀ a b, Jordan.IsArc A a b → a ∉ e.source := fun a b hab =>
    notMem_source_of_isArc_of_image_eq hab e continuous_tent (by
      rw [image_inter_source_eq_iff]
      intro x hx
      rw [hAΓ x hx]
      exact hΓe x hx)
  have harcs : ∀ a b, Jordan.IsArc A a b → Jordan.IsArc (H ⁻¹' A) a b := fun a b hab => by
    have h1 := hab.image (f := H.symm) H.symm.continuous.continuousOn H.symm.injective.injOn
    rw [H.image_symm] at h1
    have ha : H.symm a = a := by
      rw [Homeomorph.symm_apply_eq, hHfix a (hend a b hab)]
    have hb : H.symm b = b := by
      rw [Homeomorph.symm_apply_eq, hHfix b (hend b a hab.symm)]
    rwa [ha, hb] at h1
  have hjordan : Jordan.IsJordanCurve A → Jordan.IsJordanCurve (H ⁻¹' A) := by
    rintro ⟨γ, hγ, hγi, rfl⟩
    refine ⟨H.symm ∘ γ, H.symm.continuous.comp hγ, H.symm.injective.comp hγi, ?_⟩
    rw [range_comp, H.image_symm]
  -- the new diagram
  have hdiag : IsCurveDiagram M (K₀ ∪ H ⁻¹' A) := by
    refine hAd.of_chart_lines e (isCompact_closedBall 0 3) he heM (fun x hx => ?_) fun x hx => ?_
    · simp only [mem_union, mem_preimage, hHout x hx]
    · simp only [mem_union, mem_preimage]
      rw [hK₀e x hx, hA' x hx]
      rfl
  refine ⟨H ⁻¹' Γ, H ⁻¹' B, H ⁻¹' A, htangle, hroom, hsub, hint, hmarked, preimage_mono hA,
    hdiff, hinter, harcs, hjordan, hdiag, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxs⟩
      simp only [mem_union, mem_preimage, hHfix x hxs] at hx
      exact ⟨hx, hxs⟩
    · rintro ⟨hx, hxs⟩
      refine ⟨?_, hxs⟩
      simp only [mem_union, mem_preimage, hHfix x hxs]
      exact hx
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [mem_union, hK₀e x hx, hAΓ x hx, hΓe x hx]
    rfl
  · rw [image_inter_source_eq_iff]
    intro x hx
    rw [mem_union, hK₀e x hx, mem_preimage, hA' x hx]
    rfl

/-- **The bigon move.**  An outermost arc `σ` of a tangle with room, which cuts off the disc `E`
with the arc `Γ₁` of the boundary circle `Γ`, is removed from the disc by moving the boundary
circle across it: the new disc `B'` lies in `B`, its boundary circle `Γ'` agrees with `Γ` off
the part `A` of the diagram, the tangle meets `Γ'` in two points less, and the state sum does
not change.  Here the chart of the bigon (`hchart`) and the value of the two pictures in such a
chart (`hmodel`) are hypotheses. -/
theorem IsDiskTangle.exists_bigon_move_of_chart_of_model [T2Space S]
    {N : Set S → StateModule M} {D C B Γ K₀ F A σ Γ₁ E : Set S} {u v : S}
    (h : IsDiskTangle M B Γ K₀ F) (hD : IsRoom M D C B Γ F) (hA : A ⊆ Γ)
    (hAd : IsCurveDiagram M (K₀ ∪ A)) (hAU : ∃ U : Set S, IsOpen U ∧ Γ₁ ⊆ U ∧ Γ ∩ U ⊆ A)
    (hσ : Jordan.IsArc σ u v) (hσK : σ ⊆ K₀ ∩ B) (hσΓ : σ ∩ Γ = {u, v})
    (hΓ₁ : Jordan.IsArc Γ₁ u v) (hE : IsDisk E (σ ∪ Γ₁)) (hEB : E ⊆ B)
    (hchart : ∀ U : Set S, IsOpen U → E ⊆ U → ∃ e : OpenPartialHomeomorph S ℂ,
      closedBall (0 : ℂ) 3 ⊆ e.target ∧ e.source ⊆ U ∩ (D \ C) ∧ e.source ∩ M = ∅ ∧
      e.source ∩ F = ∅ ∧ E ⊆ e.source ∧ e '' (K₀ ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (Γ ∩ e.source) = {z | z.im = tent z.re} ∩ e.target ∧
      e '' (B ∩ e.source) = {z | z.im ≤ tent z.re} ∩ e.target)
    (hmodel : ∀ (K K' : Set S) (e : OpenPartialHomeomorph S ℂ),
      closedBall (0 : ℂ) 3 ⊆ e.target → (∀ x ∈ e.source ∩ M, 3 < ‖e x‖) →
      K' \ e.source = K \ e.source →
      e '' (K ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = tent z.re}) ∩ e.target →
      e '' (K' ∩ e.source) = ({z | z.im = 0} ∪ {z | z.im = -1}) ∩ e.target →
      IsCurveDiagram M K → IsCurveDiagram M K' → N K = N K') :
    ∃ Γ' B' A' : Set S, IsDiskTangle M B' Γ' K₀ F ∧ IsRoom M D C B' Γ' F ∧ B' ⊆ B ∧
      B' \ Γ' ⊆ B \ Γ ∧ (B \ Γ) ∩ M ⊆ B' \ Γ' ∧ A' ⊆ Γ' ∧ Γ' \ A' = Γ \ A ∧
      K₀ ∩ Γ' = (K₀ ∩ Γ) \ {u, v} ∧ (∀ a b, Jordan.IsArc A a b → Jordan.IsArc A' a b) ∧
      (Jordan.IsJordanCurve A → Jordan.IsJordanCurve A') ∧ IsCurveDiagram M (K₀ ∪ A') ∧
      N (K₀ ∪ A) = N (K₀ ∪ A') := by
  obtain ⟨U₀, hU₀, hΓ₁U, hU₀A⟩ := hAU
  have hJE : σ ∪ Γ₁ ⊆ E := by
    obtain ⟨g, -, hg1, hg2⟩ := hE
    rw [← hg1, ← hg2]
    exact image_subset_range _ _
  have huσ : u ∈ σ ∩ Γ := by
    rw [hσΓ]
    exact Or.inl rfl
  have hvσ : v ∈ σ ∩ Γ := by
    rw [hσΓ]
    exact Or.inr rfl
  -- the bigon lies in the open set on which the boundary circle belongs to the diagram
  have hEU : E ⊆ U₀ ∪ (B \ Γ) := by
    intro x hx
    by_cases hxJ : x ∈ σ ∪ Γ₁
    · rcases hxJ with hxσ | hxΓ₁
      · by_cases hxΓ : x ∈ Γ
        · have h1 : x ∈ σ ∩ Γ := ⟨hxσ, hxΓ⟩
          rw [hσΓ] at h1
          rcases h1 with rfl | rfl
          · exact Or.inl (hΓ₁U hΓ₁.left_mem)
          · exact Or.inl (hΓ₁U hΓ₁.right_mem)
        · exact Or.inr ⟨(hσK hxσ).2, hxΓ⟩
      · exact Or.inl (hΓ₁U hxΓ₁)
    · exact Or.inr (hE.diff_subset_diff h.disk hEB ⟨hx, hxJ⟩)
  obtain ⟨e, he, hes, heM, -, hEe, hK₀e, hΓe, hBe⟩ := hchart _ (hU₀.union h.isOpen) hEU
  have heA : Γ ∩ e.source ⊆ A := by
    rintro x ⟨hxΓ, hxs⟩
    rcases (hes hxs).1 with hxU | hxB
    · exact hU₀A ⟨hxΓ, hxU⟩
    · exact (hxB.2 hxΓ).elim
  obtain ⟨Γ', B', A', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hout, hpic, hpic'⟩ :=
    h.exists_bigon_move_of_chart hD hA hAd hσ.ne ⟨(hσK huσ.1).1, huσ.2⟩
      ⟨(hσK hvσ.1).1, hvσ.2⟩ e he (fun x hx => (hes hx).2) heA heM
      (hEe (hJE (Or.inl huσ.1))) (hEe (hJE (Or.inl hvσ.1))) hK₀e hΓe hBe
  exact ⟨Γ', B', A', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    hmodel _ _ e he (fun x hx => by rw [heM] at hx; exact hx.elim) hout hpic hpic' hAd h11⟩

end MarkedSurface
