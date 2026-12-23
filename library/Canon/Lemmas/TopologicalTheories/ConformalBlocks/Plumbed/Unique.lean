/-
Two curves plumbed with one parameter are images of each other under an isotopy of the identity.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommStructure
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueAnnulus
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueTwist
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Plumbed curves are unique up to isotopy

Two curves plumbed from one adapted curve with one parameter have, at a common radius, two
coordinates on the band which agree on the collars and do not twist against each other.  The
change between them is an isotopy of the identity of the annulus, so the diffeomorphism which
carries the first curve to the second is isotopic to the identity of the glued surface.

## Main results

* `FarTopology.ConformalBlocks.exists_isotopy_of_chart`: an isotopy of a chart, extended.
* `FarTopology.ConformalBlocks.PointedCurve.IsPlumbed.exists_isImage_isotopic`: uniqueness.
-/

open BordismB BordismB.MarkedSurface Metric Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

/-- A smooth family with compact support inside the target of a chart, extended by the identity,
is a smooth family on the manifold. -/
theorem contMDiff_extend_of_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (e : OpenPartialHomeomorph M ℂ) (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target) {K : ℝ × ℂ → ℂ} (hK : ContDiff ℝ ∞ K)
    {C : Set ℂ} (hC : IsCompact C) (hCA : C ⊆ e.target) (hfix : ∀ s, ∀ z ∉ C, K (s, z) = z)
    (hmaps : ∀ s, ∀ z ∈ e.target, K (s, z) ∈ e.target) {F : ℝ → M → M}
    (hin : ∀ s, ∀ y ∈ e.source, F s y = e.symm (K (s, e y)))
    (hout : ∀ s, ∀ y ∉ e.source, F s y = y) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun x : ℝ × M => F x.1 x.2 := by
  rintro ⟨s, y⟩
  by_cases hy : y ∈ e.source
  · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℂ) ∞
        (fun x : ℝ × M => (x.1, e x.2)) (s, y) :=
      contMDiffAt_fst.prodMk_space
        ((he.contMDiffAt (e.open_source.mem_nhds hy)).comp (s, y) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun x : ℝ × M => e.symm (K (x.1, e x.2))) (s, y) :=
      (hes.contMDiffAt (e.open_target.mem_nhds (hmaps s _ (e.map_source hy)))).comp (s, y)
        (hK.contMDiff.contMDiffAt.comp (s, y) h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hy)] with x hx using hin x.1 x.2 hx
  · have hK' : IsClosed (e.symm '' C) :=
      (hC.image_of_continuousOn (e.continuousOn_symm.mono hCA)).isClosed
    have hy' : y ∉ e.symm '' C := fun ⟨z, hz, h⟩ => hy (h ▸ e.map_target (hCA hz))
    refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hK'.isOpen_compl.mem_nhds hy')] with x hx
    by_cases hx' : x.2 ∈ e.source
    · rw [hin x.1 x.2 hx', hfix x.1 _ fun h => hx ⟨e x.2, h, e.left_inv hx'⟩, e.left_inv hx']
    · exact hout x.1 x.2 hx'

/-- **An isotopy of a chart extends by the identity** to an isotopy of the manifold. -/
theorem exists_isotopy_of_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (e : OpenPartialHomeomorph M ℂ) (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hes : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target) {Ψ : ℂ → ℂ}
    (hΨ : BordismPresentation.IsotopicToIdIn e.target Ψ) :
    ∃ F : ℝ → M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun x : ℝ × M => F x.1 x.2) ∧
      F 0 = Diffeomorph.refl (𝓡 2) M ∞ ∧ (∀ y ∈ e.source, F 1 y = e.symm (Ψ (e y))) ∧
      ∃ C, IsClosed C ∧ C ⊆ e.source ∧ ∀ s, ∀ y ∉ C, F s y = y := by
  classical
  obtain ⟨K, K', hK, hK', hinv, h0, h1, C, hC, hCA, hfix⟩ := hΨ
  have hfix' : ∀ s, ∀ z ∉ C, K' (s, z) = z := fun s z hz => by
    conv_lhs => rw [← hfix s z hz, (hinv s z).1]
  have hmaps : ∀ {L L' : ℝ × ℂ → ℂ}, (∀ s z, L' (s, L (s, z)) = z) →
      (∀ s, ∀ z ∉ C, L' (s, z) = z) → ∀ s, ∀ z ∈ e.target, L (s, z) ∈ e.target :=
    fun {L L'} hl hf s z hz => by
      by_contra h
      exact h (((hf s _ fun hc => h (hCA hc)).symm.trans (hl s z)).symm ▸ hz)
  have hKA := hmaps (fun s z => (hinv s z).1) hfix'
  have hKA' := hmaps (fun s z => (hinv s z).2) hfix
  let F : (ℝ × ℂ → ℂ) → ℝ → M → M := fun L s y =>
    if y ∈ e.source then e.symm (L (s, e y)) else y
  have hin : ∀ L s, ∀ y ∈ e.source, F L s y = e.symm (L (s, e y)) := fun L s y hy => if_pos hy
  have hout : ∀ L s, ∀ y ∉ e.source, F L s y = y := fun L s y hy => if_neg hy
  have hsm := contMDiff_extend_of_chart e he hes hK hC hCA hfix hKA (hin K) (hout K)
  have hsm' := contMDiff_extend_of_chart e he hes hK' hC hCA hfix' hKA' (hin K') (hout K')
  have hFF : ∀ {L L' : ℝ × ℂ → ℂ}, (∀ s z, L' (s, L (s, z)) = z) →
      (∀ s, ∀ z ∈ e.target, L (s, z) ∈ e.target) → ∀ s y, F L' s (F L s y) = y :=
    fun {L L'} hl hm s y => by
      by_cases hy : y ∈ e.source
      · have h := hm s _ (e.map_source hy)
        rw [hin L s y hy, hin L' s _ (e.map_target h), e.right_inv h, hl, e.left_inv hy]
      · rw [hout L s y hy, hout L' s y hy]
  let Φ : ℝ → M ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M := fun s =>
    { toFun := F K s
      invFun := F K' s
      left_inv := hFF (fun s z => (hinv s z).1) hKA s
      right_inv := hFF (fun s z => (hinv s z).2) hKA' s
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hsm'.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨Φ, hsm, Diffeomorph.ext fun y => ?_, fun y hy => ?_, e.symm '' C,
    (hC.image_of_continuousOn (e.continuousOn_symm.mono hCA)).isClosed,
    image_subset_iff.2 fun z hz => e.map_target (hCA hz), fun s y hy => ?_⟩
  · show F K 0 y = y
    by_cases hy : y ∈ e.source
    · rw [hin K 0 y hy, h0, e.left_inv hy]
    · exact hout K 0 y hy
  · show F K 1 y = _
    rw [hin K 1 y hy, h1]
  · show F K s y = y
    by_cases hy' : y ∈ e.source
    · rw [hin K s y hy', hfix s _ fun h => hy ⟨e y, h, e.left_inv hy'⟩, e.left_inv hy']
    · exact hout K s y hy'

/-- Near a point, two complex structures in which one coordinate is holomorphic agree. -/
theorem mdifferentiableAt_id_of_common {S : BordismB.ClosedOrientedManifold 2}
    {C₁ C₂ : ComplexStructure S} {f : S.carrier → ℂ} {y : S.carrier}
    (h₁ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) f y)
    (h₂ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₂.Curve) f y)
    (hf : Function.Bijective (coordinateDifferential f y)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (M' := C₂.Curve) id y := by
  have hsm : ∀ C : ComplexStructure S,
      MDifferentiableAt (M := S.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (M := C.Curve) y) y := fun C =>
    (ContMDiffOn.contMDiffAt (M := S.carrier)
      (C.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C.Curve) y))
      ((chartAt ℂ (M := C.Curve) y).open_source.mem_nhds
        (mem_chart_source ℂ (M := C.Curve) y))).mdifferentiableAt (by simp)
  set χ₁ := chartAt ℂ (M := C₁.Curve) y
  set χ₂ := chartAt ℂ (M := C₂.Curve) y
  obtain ⟨a, ha⟩ := ComplexStructure.exists_eq_mul_of_mdifferentiableAt _
    (IsManifold.chart_mem_maximalAtlas (M := C₁.Curve) y) (mem_chart_source ℂ (M := C₁.Curve) y)
    (hsm C₁) h₁
  obtain ⟨b, hb⟩ := ComplexStructure.exists_eq_mul_of_mdifferentiableAt _
    (IsManifold.chart_mem_maximalAtlas (M := C₂.Curve) y) (mem_chart_source ℂ (M := C₂.Curve) y)
    (hsm C₂) h₂
  have hb0 : b ≠ 0 := fun h => by
    obtain ⟨v, hv⟩ := hf.2 1
    rw [hb v, h, zero_mul] at hv
    exact zero_ne_one hv
  have hχ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := C₁.Curve) (χ₂ : S.carrier → ℂ) y :=
    ComplexStructure.mdifferentiableAt_of_eq_mul _
      (IsManifold.chart_mem_maximalAtlas (M := C₁.Curve) y) (mem_chart_source ℂ (M := C₁.Curve) y)
      (C₁.contMDiffOn_chart _ (chart_mem_atlas ℂ (M := C₁.Curve) y)) (hsm C₂) (a := a / b)
      fun v => by
        rw [div_mul_eq_mul_div, eq_div_iff hb0, mul_comm _ b]
        exact (hb v).symm.trans (ha v)
  have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M' := C₂.Curve) χ₂.symm (χ₂ y) :=
    mdifferentiableAt_atlas_symm (M := C₂.Curve) (chart_mem_atlas ℂ (M := C₂.Curve) y)
      (χ₂.map_source (mem_chart_source ℂ (M := C₂.Curve) y))
  refine (MDifferentiableAt.comp (M := C₁.Curve) (M'' := C₂.Curve) y hsymm hχ).congr_of_eventuallyEq
    ?_
  filter_upwards [χ₂.open_source.mem_nhds (mem_chart_source ℂ (M := C₂.Curve) y)] with z hz
  exact (χ₂.left_inv hz).symm

/-- Two coordinates of one band which agree on the collars and differ by an angle vanishing
there differ by an isotopy of the identity of the annulus. -/
theorem exists_isotopicToIdIn_change {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {e₁ e₂ : OpenPartialHomeomorph M ℂ} {δ ρ t : ℝ} (ht : 0 < t) (hρ : 0 < ρ) (hρδ : ρ < δ)
    (htρ : t ≤ ρ ^ 2)
    (hs : e₂.source = e₁.source) (hA₁ : e₁.target = {z | t / δ < ‖z‖ ∧ ‖z‖ < δ})
    (hA₂ : e₂.target = {z | t / δ < ‖z‖ ∧ ‖z‖ < δ})
    (h₁ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e₁ e₁.source)
    (h₁' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₁.symm e₁.target)
    (h₂ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e₂ e₂.source)
    (h₂' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e₂.symm e₂.target)
    (hcollar : ∀ z ∈ e₁.target, (‖z‖ < t / ρ ∨ ρ < ‖z‖) →
      ∃ y ∈ e₁.source, e₁ y = z ∧ e₂ y = z)
    {D : M → ℝ} (hD : ContinuousOn D e₁.source) (hD0 : ∀ y ∈ e₁.source, e₁ y = e₂ y → D y = 0)
    (hphase : ∀ y ∈ e₁.source,
      (‖e₂ y‖ : ℂ) * e₁ y = ‖e₁ y‖ * Complex.exp (D y * Complex.I) * e₂ y) :
    ∃ Ψ : ℂ → ℂ, BordismPresentation.IsotopicToIdIn e₂.target Ψ ∧
      ∀ y ∈ e₁.source, Ψ (e₂ y) = e₁ y := by
  classical
  set A := {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ} with hA
  have hδ : 0 < δ := hρ.trans hρδ
  let U : Set ℂ := {z | ‖z‖ < t / ρ ∨ ρ < ‖z‖}
  have hlo : t / δ < t / ρ := div_lt_div_of_pos_left ht hρ hρδ
  have hU : ∀ z, z ∉ A → z ∈ U := fun z hz => by
    by_contra h
    simp only [U, mem_ofPred_eq, not_or, not_lt] at h
    exact hz ⟨hlo.trans_le h.1, h.2.trans_lt hρδ⟩
  let T : OpenPartialHomeomorph M ℂ → OpenPartialHomeomorph M ℂ → ℂ → ℂ := fun e f z =>
    if z ∈ A then f (e.symm z) else z
  have hTU : ∀ {e f : OpenPartialHomeomorph M ℂ},
      (∀ z ∈ A, (‖z‖ < t / ρ ∨ ρ < ‖z‖) → ∃ y ∈ e.source, e y = z ∧ f y = z) →
      ∀ z ∈ U, T e f z = z := fun {e f} hc z hz => by
    simp only [T]
    split_ifs with h
    · obtain ⟨y, hy, he, hf⟩ := hc z h hz
      rw [← he, e.left_inv hy, hf, he]
    · rfl
  have hTsmooth : ∀ {e f : OpenPartialHomeomorph M ℂ}, e.target = A → f.source = e.source →
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target →
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ f f.source → (∀ z ∈ U, T e f z = z) →
      ContDiff ℝ ∞ (T e f) := fun {e f} he hf hes hfs hid => by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ A
    · have hzt : z ∈ e.target := he ▸ hz
      have h := contMDiffAt_iff_contDiffAt.1
        ((hfs.contMDiffAt (f.open_source.mem_nhds (hf ▸ e.map_target hzt))).comp z
          (hes.contMDiffAt (e.open_target.mem_nhds hzt)))
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [(he ▸ e.open_target : IsOpen A).mem_nhds hz] with x hx using if_pos hx
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_norm continuous_const).union
        (isOpen_lt continuous_const continuous_norm)).mem_nhds (hU z hz)] with x hx using hid x hx
  have hc₁ : ∀ z ∈ A, (‖z‖ < t / ρ ∨ ρ < ‖z‖) →
      ∃ y ∈ e₂.source, e₂ y = z ∧ e₁ y = z := fun z hz h => by
    obtain ⟨y, hy, he, he'⟩ := hcollar z (hA₁ ▸ hz) h
    exact ⟨y, hs ▸ hy, he', he⟩
  have hΨU := hTU hc₁
  have hΨU' := hTU (e := e₁) (f := e₂) fun z hz h => hcollar z (hA₁ ▸ hz) h
  have hin : ∀ y ∈ e₁.source, T e₂ e₁ (e₂ y) = e₁ y := fun y hy => by
    have hy' : y ∈ e₂.source := hs ▸ hy
    simp only [T]
    rw [if_pos (hA₂ ▸ e₂.map_source hy'), e₂.left_inv hy']
  have hlinv : ∀ z, T e₁ e₂ (T e₂ e₁ z) = z := fun z => by
    by_cases hz : z ∈ A
    · have hy : e₂.symm z ∈ e₁.source := hs ▸ e₂.map_target (hA₂ ▸ hz)
      simp only [T, if_pos hz]
      rw [if_pos (hA₁ ▸ e₁.map_source hy), e₁.left_inv hy, e₂.right_inv (hA₂ ▸ hz)]
    · rw [hΨU z (hU z hz), hΨU' z (hU z hz)]
  obtain ⟨r₁, hρr₁, hr₁δ⟩ := exists_between hρδ
  obtain ⟨r₂, hr₁₂, hr₂δ⟩ := exists_between hr₁δ
  have hr₁ : 0 < r₁ := hρ.trans hρr₁
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hlo₂ : t / δ < t / r₂ := div_lt_div_of_pos_left ht hr₂ hr₂δ
  have hlo₁ : t / r₂ < t / r₁ := div_lt_div_of_pos_left ht hr₁ hr₁₂
  have hlo₀ : t / r₁ < t / ρ := div_lt_div_of_pos_left ht hρ hρr₁
  have hmem : ∀ r ∈ Icc (t / r₂) r₂, (r : ℂ) ∈ A ∧ 0 < r := fun r hr => by
    have h0 : 0 < r := lt_of_lt_of_le (by positivity) hr.1
    refine ⟨?_, h0⟩
    show t / δ < ‖(r : ℂ)‖ ∧ ‖(r : ℂ)‖ < δ
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]
    exact ⟨hlo₂.trans_le hr.1, hr.2.trans_lt hr₂δ⟩
  have hab : t / r₁ ≤ r₁ := by rw [div_le_iff₀ hr₁]; nlinarith
  have hθ : ∀ r ∈ Icc (t / r₂) r₂, (r : ℂ) ∈ U → D (e₂.symm r) = 0 :=
    fun r hr h => by
      obtain ⟨y, hy, he, he'⟩ := hc₁ r (hmem r hr).1 h
      exact hD0 _ (hs ▸ e₂.map_target (hA₂ ▸ (hmem r hr).1))
        (by rw [← he, e₂.left_inv hy, he', he])
  have hle : t / r₂ ≤ r₂ := by linarith
  refine ⟨T e₂ e₁, (isotopicToIdIn_annulus (a := t / r₂) (a' := t / r₁)
    (b' := r₁) (b := r₂) (by positivity) hlo₁ hab hr₁₂
    (hTsmooth hA₂ hs.symm h₂' h₁ hΨU) (hTsmooth hA₁ hs h₁' h₂ hΨU') hlinv (fun z hz => ?_)
    (θ := fun r => D (e₂.symm r)) ?_ ?_ ?_ fun r hr => ?_).mono ?_, hin⟩
  · exact hΨU z (hz.imp (fun h => h.trans_lt hlo₀) fun h => hρr₁.trans_le h)
  · refine hD.comp (e₂.continuousOn_symm.comp Complex.continuous_ofReal.continuousOn
      fun r hr => hA₂ ▸ (hmem r hr).1) fun r hr => hs ▸ e₂.map_target (hA₂ ▸ (hmem r hr).1)
  · refine hθ _ (left_mem_Icc.2 hle) (Or.inl ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact hlo₁.trans hlo₀
  · refine hθ _ (right_mem_Icc.2 hle) (Or.inr ?_)
    rw [Complex.norm_real, Real.norm_of_nonneg hr₂.le]
    exact hρr₁.trans hr₁₂
  · obtain ⟨hrA, hr0⟩ := hmem r hr
    have hy : e₂.symm (r : ℂ) ∈ e₁.source := hs ▸ e₂.map_target (hA₂ ▸ hrA)
    have h := hphase _ hy
    rw [e₂.right_inv (hA₂ ▸ hrA), Complex.norm_real, Real.norm_of_nonneg hr0.le] at h
    simp only [T, if_pos hrA]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') ?_
    linear_combination h
  · rw [hA₂]
    exact fun z hz => ⟨hlo₂.trans hz.1, hz.2.trans hr₂δ⟩

namespace PointedCurve

variable {S S' : MarkedSurface} {m : ℕ} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}

/-- **Two curves plumbed from one adapted curve with one parameter** are images of each other
under a diffeomorphism isotopic to the identity. -/
theorem IsPlumbed.exists_isImage_isotopic {G : S.Glueing p q g S'} {c : PointedCurve S m}
    (hc : c.IsAdapted g) {t : ℝ} {c₁ c₂ : PointedCurve S' m}
    (h₁ : PointedCurve.IsPlumbed G c t c₁) (h₂ : PointedCurve.IsPlumbed G c t c₂) :
    ∃ φ : Morphism.MarkedDiffeo S' S',
      Morphism.Isotopic φ ⟨_, Morphism.isMarkedDiffeo_refl S'⟩ ∧ IsImage φ c₁ c₂ := by
  classical
  obtain ⟨ht, δ₁, ρ₁, hr₁, hρ₀, hρ₁, hq₁, hd₁⟩ := h₁.exists_data
  obtain ⟨-, δ₂, ρ₂, hr₂, -, hρ₂, -, hd₂⟩ := h₂.exists_data
  obtain ⟨-, _, _, _, -, -, -, -, -, -, -, -, hp₁, hk₁⟩ := h₁
  obtain ⟨-, _, _, _, -, -, -, -, -, -, -, -, hp₂, hk₂⟩ := h₂
  obtain ⟨δ, hrad, hδ₁, hδ₂⟩ : ∃ δ, c.IsPlumbingRadius p q δ ∧ δ₁ ≤ δ ∧ δ₂ ≤ δ := by
    rcases le_total δ₁ δ₂ with h | h
    · exact ⟨δ₂, hr₂, h, le_rfl⟩
    · exact ⟨δ₁, hr₁, le_rfl, h⟩
  have hδ : 0 < δ := hrad.1
  set ρ := max ρ₁ ρ₂
  have hρ : 0 < ρ := hρ₀.trans_le (le_max_left _ _)
  have hρδ : ρ < δ := max_lt (hρ₁.trans_le hδ₁) (hρ₂.trans_le hδ₂)
  have htρ : t ≤ ρ ^ 2 := hq₁.trans (pow_le_pow_left₀ hρ₀.le (le_max_left _ _) 2)
  obtain ⟨w₁, hhol₁, ⟨hb₁, hw₁⟩, hcp₁, hcq₁, hsl₁, hsm₁⟩ :=
    hd₁ δ ρ hδ₁ (le_max_left _ _) hρδ hrad
  obtain ⟨w₂, hhol₂, ⟨hb₂, hw₂⟩, hcp₂, hcq₂, hsl₂, hsm₂⟩ :=
    hd₂ δ ρ hδ₂ (le_max_right _ _) hρδ hrad
  set band := G.collapse ⁻¹' (c.coordPreimage (Sum.inl p) (ball 0 δ) ∪
      c.coordPreimage (Sum.inl q) (ball 0 δ))
  have hband : IsOpen band := isOpen_band G c hδ
  have : Nonempty S'.surface.carrier := by
    obtain ⟨y, -⟩ := hrad.exists_collapse_left G (z := (δ : ℂ)) (by simp [hδ.ne'])
      (by simp [abs_of_pos hδ])
    exact ⟨y⟩
  obtain ⟨e₁, hs₁, ht₁, he₁, hsm₁', hinv₁, -⟩ :=
    exists_bandChart c₁.complexStructure hband hb₁ hw₁
  obtain ⟨e₂, hs₂, ht₂, he₂, hsm₂', hinv₂, hhinv₂⟩ :=
    exists_bandChart c₂.complexStructure hband hb₂ hw₂
  obtain ⟨D, hD, hphase, hD0⟩ := exists_bandAngle G hc hrad ![w₁, w₂]
    (Fin.forall_fin_two.2 ⟨fun y hy => (hw₁ y hy).continuousAt.continuousWithinAt,
      fun y hy => (hw₂ y hy).continuousAt.continuousWithinAt⟩)
    (Fin.forall_fin_two.2 ⟨hsl₁, hsl₂⟩) (Fin.forall_fin_two.2 ⟨hsm₁, hsm₂⟩)
  have hcollar : ∀ z ∈ e₁.target, (‖z‖ < t / ρ ∨ ρ < ‖z‖) →
      ∃ y ∈ e₁.source, e₁ y = z ∧ e₂ y = z := fun z hz hU => by
    rw [ht₁] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by positivity) hz1
    rcases hU with hU | hU
    · have hn : ‖(t : ℂ) / z‖ = t / ‖z‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
      have hlt : t / ‖z‖ < δ := by
        rw [div_lt_iff₀ hz0]; linarith [(div_lt_iff₀ hδ).1 hz1]
      have hgt : ρ < t / ‖z‖ := (lt_div_comm₀ hz0 hρ).1 hU
      obtain ⟨y, -, hy, hyz⟩ := hrad.exists_collapse_right G (z := (t : ℂ) / z)
        (div_ne_zero (by simp [ht.ne']) (norm_pos_iff.1 hz0)) (by rw [hn]; exact hlt.le)
      have hyc : G.collapse y ∈
          c.coordPreimage (Sum.inl q) (ball 0 δ \ closedBall 0 ρ) :=
        ⟨hy, by simp only [mem_preimage, hyz, Set.mem_sdiff, mem_ball_zero_iff,
          mem_closedBall_zero_iff, hn, not_le]; exact ⟨hlt, hgt⟩⟩
      have hyb : y ∈ band := Or.inr ⟨hy, hyc.2.1⟩
      refine ⟨y, hs₁ ▸ hyb, ?_, ?_⟩
      · rw [he₁ y hyb, hcq₁ y hyc, hyz, div_div_cancel₀ (by simp [ht.ne'])]
      · rw [he₂ y hyb, hcq₂ y hyc, hyz, div_div_cancel₀ (by simp [ht.ne'])]
    · obtain ⟨y, -, hy, hyz⟩ := hrad.exists_collapse_left G (z := z) (norm_pos_iff.1 hz0) hz2.le
      have hyc : G.collapse y ∈
          c.coordPreimage (Sum.inl p) (ball 0 δ \ closedBall 0 ρ) :=
        ⟨hy, by simp only [mem_preimage, hyz, Set.mem_sdiff, mem_ball_zero_iff,
          mem_closedBall_zero_iff, not_le]; exact ⟨hz2, hU⟩⟩
      have hyb : y ∈ band := Or.inl ⟨hy, hyc.2.1⟩
      exact ⟨y, hs₁ ▸ hyb, by rw [he₁ y hyb, hcp₁ y hyc, hyz],
        by rw [he₂ y hyb, hcp₂ y hyc, hyz]⟩
  obtain ⟨Ψ, hΨ, hΨe⟩ := exists_isotopicToIdIn_change (e₁ := e₁) (e₂ := e₂) ht hρ hρδ htρ
    (hs₂.trans hs₁.symm) ht₁ ht₂ (hs₁ ▸ hsm₁') (ht₁ ▸ hinv₁) (hs₂ ▸ hsm₂') (ht₂ ▸ hinv₂)
    hcollar (hs₁.symm ▸ hD) (fun y hy he => hD0 y (by
      simpa [← he₁ y (hs₁ ▸ hy), ← he₂ y (hs₁ ▸ hy)] using he))
    (fun y hy => by
      have hy' : y ∈ band := hs₁ ▸ hy
      simpa [he₁ y hy', he₂ y hy'] using hphase y hy')
  obtain ⟨F, hF, hF0, hF1, C, hC, hCb, hfix⟩ :=
    exists_isotopy_of_chart e₂ (hs₂ ▸ hsm₂') (ht₂ ▸ hinv₂) hΨ
  rw [hs₂] at hCb
  have hptp : ∀ y : S'.points, (y : S'.surface.carrier) ∉ band := fun y hy => by
    set x : S.points := ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩
    obtain ⟨hxp, hxq⟩ := G.ne_left_and_ne_right (y := y) (x := x) rfl
    refine hrad.2.2.2.2 (Sum.inl x) (fun h => hxp (Sum.inl_injective h))
      (fun h => hxq (Sum.inl_injective h)) ?_
    rw [show c.point (Sum.inl x) = G.collapse y from c.point_inl x]
    exact hy.imp (fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
      fun h => ⟨h.1, ball_subset_closedBall h.2⟩
  have hptk : ∀ k, c₁.point (Sum.inr k) ∉ band := fun k hy => by
    refine hrad.2.2.2.2 (Sum.inr k) (by simp) (by simp) ?_
    rw [← (hk₁ k).2.1]
    exact hy.imp (fun h => ⟨h.1, ball_subset_closedBall h.2⟩)
      fun h => ⟨h.1, ball_subset_closedBall h.2⟩
  have hid : ∀ {y}, y ∉ band → ∀ s, ⇑(F s) =ᶠ[𝓝 y] id := fun {y} hy s =>
    eventually_of_mem (hC.isOpen_compl.mem_nhds fun h => hy (hCb h)) fun z hz => hfix s z hz
  have hpt : ∀ s (y : S'.points), F s (y : S'.surface.carrier) = y := fun s y =>
    (hid (hptp y) s).eq_of_nhds
  have hMD : ∀ s, Morphism.IsMarkedDiffeo S' S' (F s) := fun s => by
    refine ⟨S'.surface.orientation.preserves_of_diffeomorph_family F hF hF0 s, ?_, fun y hy => ?_⟩
    · exact (image_congr fun y hy => hpt s ⟨y, hy⟩).trans (image_id _)
    · refine (Morphism.ray_congr S' (hpt s y) hy y.2).trans ?_
      generalize S'.ray y = V
      induction V using Module.Ray.ind with
      | h v hv =>
        rw [Module.Ray.map_apply]
        congr 1
        refine (?_ : mfderiv (𝓡 2) (𝓡 2) (F s) (y : S'.surface.carrier) v = v).symm
        rw [(hid (hptp y) s).mfderiv_eq, mfderiv_id]
        rfl
  refine ⟨⟨F 1, hMD 1⟩, ⟨fun s => ⟨F (1 - s), hMD (1 - s)⟩, ?_, ?_, ?_⟩,
    fun (y : S'.surface.carrier) => ?_, fun k => ?_, fun k => ?_, fun y => ?_⟩
  · exact hF.comp ((contMDiff_iff_contDiff.2 (contDiff_const.sub contDiff_id)).comp
      contMDiff_fst |>.prodMk contMDiff_snd)
  · exact Subtype.ext (by simp)
  · refine Subtype.ext ?_
    show F (1 - 1) = _
    rw [sub_self, hF0]
  · by_cases hy : y ∈ band
    · have hev : ⇑(F 1) =ᶠ[𝓝 (y : S'.surface.carrier)] fun z => e₂.symm (w₁ z) := by
        filter_upwards [hband.mem_nhds hy] with z hz
        rw [hF1 z (hs₂ ▸ hz), hΨe z (hs₁ ▸ hz), he₁ z hz]
      refine (MDifferentiableAt.comp (M := c₁.complexStructure.Curve)
        (M'' := c₂.complexStructure.Curve) y ?_ (hw₁ y hy)).congr_of_eventuallyEq hev
      have hA : w₁ y ∈ {z : ℂ | t / δ < ‖z‖ ∧ ‖z‖ < δ} := hb₁.mapsTo hy
      exact (hhinv₂ _ hA).mdifferentiableAt ((ht₂ ▸ e₂.open_target).mem_nhds hA)
    · refine MDifferentiableAt.congr_of_eventuallyEq ?_ (hid hy 1)
      have hout : G.collapse y ∉ c.coordPreimage (Sum.inl p) (closedBall 0 ρ) ∪
          c.coordPreimage (Sum.inl q) (closedBall 0 ρ) := fun h =>
        hy (h.imp (fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
          fun h => ⟨h.1, closedBall_subset_ball hρδ h.2⟩)
      have hys : y ∉ range G.seam := fun h => hy (Or.inl (by
        rw [(G.mem_range_seam_iff y).1 h]; exact c.marked_mem_coordPreimage p (mem_ball_self hδ)))
      set χ := chartAt ℂ (M := c.complexStructure.Curve) (G.collapse y)
      have hχy : G.collapse y ∈ χ.source := mem_chart_source ℂ (M := c.complexStructure.Curve) _
      have hχ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M := c.complexStructure.Curve) χ (G.collapse y) :=
        mdifferentiableAt_atlas (M := c.complexStructure.Curve)
          (chart_mem_atlas ℂ (M := c.complexStructure.Curve) _) hχy
      refine mdifferentiableAt_id_of_common (f := (χ : S.surface.carrier → ℂ) ∘ G.collapse)
        (MDifferentiableAt.comp (M := c₁.complexStructure.Curve)
          (M' := c.complexStructure.Curve) y hχ (hhol₁ y hout))
        (MDifferentiableAt.comp (M := c₂.complexStructure.Curve)
          (M' := c.complexStructure.Curve) y hχ (hhol₂ y hout)) ?_
      rw [show (coordinateDifferential ((χ : S.surface.carrier → ℂ) ∘ G.collapse) y : _ → ℂ) =
          coordinateDifferential (X := S.surface.carrier) (χ : S.surface.carrier → ℂ)
            (G.collapse y) ∘ mfderiv (𝓡 2) (𝓡 2) G.collapse y from
        funext (coordinateDifferential_comp G hys
          (mdifferentiableAt_chartAt c.complexStructure _ hχy))]
      obtain ⟨L, hL, -⟩ := G.preservesAt_collapse y hys
      refine (bijective_coordinateDifferential_of_preservesAt
        (c.complexStructure.preservesAt_chart χ
          (chart_mem_atlas ℂ (M := c.complexStructure.Curve) _) _ hχy)).comp ?_
      rw [show (mfderiv (𝓡 2) (𝓡 2) G.collapse y : _ → _) = L from funext fun v => (hL v).symm]
      exact L.bijective
  · show c₂.point (Sum.inr k) = F 1 (c₁.point (Sum.inr k))
    rw [(hid (hptk k) 1).eq_of_nhds]
    exact G.bijOn_collapse.injOn (hk₂ k).1 (hk₁ k).1 ((hk₂ k).2.1.trans (hk₁ k).2.1.symm)
  · have he : c₂.point (Sum.inr k) = c₁.point (Sum.inr k) :=
      G.bijOn_collapse.injOn (hk₂ k).1 (hk₁ k).1 ((hk₂ k).2.1.trans (hk₁ k).2.1.symm)
    have h2 := (hk₂ k).2.2
    rw [he] at h2
    filter_upwards [hid (hptk k) 1, h2, (hk₁ k).2.2] with y hy h2 h1
    show c₂.coord (Sum.inr k) (F 1 y) = c₁.coord (Sum.inr k) y
    rw [hy, id_eq, h2, h1]
  · set x : S.points := ⟨G.collapse y, ((G.mem_points_iff _).1 y.2).2⟩
    have e : (⟨F 1 y, ((hMD 1).apply_mem_points_iff _).2 y.2⟩ : S'.points) = y :=
      Subtype.ext (hpt 1 y)
    filter_upwards [hid (hptp y) 1, hp₂ y x rfl, hp₁ y x rfl] with z hz h2 h1
    show c₂.coord (Sum.inl ⟨F 1 y, _⟩) (F 1 z) = c₁.coord (Sum.inl y) z
    rw [e, hz, id_eq, h2, h1]

end PointedCurve

end FarTopology.ConformalBlocks

end
