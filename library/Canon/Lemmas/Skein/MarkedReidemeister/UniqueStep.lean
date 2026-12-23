/-
One step of the isotopy between two families of bands realising one marked diagram.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.ChartMix
import Canon.Lemmas.Skein.IsotopyExtension.ThinCarries
import Canon.Lemmas.Diagram.MarkedRealization.Shadow

/-!
# Moving a family of bands to another one, in one fibre chart

Let `G` and `g'` be two families of germs of bands whose cores lie over the curves of one marked
diagram `D`, both with `D` as marked shadow, with the same types of bands and with shadows which
lie on the same side of the curves of `D` (`Diagram.MarkedDiagram.IsCompatible`).  In a fibre
chart, with a cut-off on the base, the germs `G` are mixed with the germs `g'`
(`Skein.ChartMix.chartMix`).  The mixed germs are compatible with `g'` again: the cores stay on
their fibres, at a vertex both cores are moved by the same fraction, so that their order in the
fibre is kept, and the mixed bands are immersed since the shadows of the two bands lie on the
same side.  By the isotopy extension theorem the thin bands of `G` are carried to the thin bands
of the mixed germs, which agree with `g'` where the cut-off is `1`.

## Main definitions and results

* `Diagram.MarkedDiagram.IsCompatible D o p G g'`: compatible families of germs of bands.
* `Diagram.MarkedDiagram.isCompatible_chartMix`: the mixed germs are compatible with `g'`.
* `Diagram.MarkedDiagram.baseCutoff`: a cut-off on the plane, read along the curves of `D`.
* `Diagram.MarkedDiagram.exists_step`: the step.
-/

open scoped ContDiff Manifold Topology

open Set

noncomputable section

namespace Diagram

namespace MarkedDiagram

open Skein Skein.Fibred Skein.ChartMix

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {G g' : Fin n → ℝ × ℝ → M}

/-- The families `G` and `g'` of germs of bands are **compatible** over the marked diagram `D`:
both are germs of families of annuli and Möbius bands, the `i`-th bands are both annuli or both
Möbius bands, `D` is a marked shadow of the cores of both, and in every fibre chart the twist
functions of the `i`-th bands have the same sign at every parameter: the shadows of the two
bands lie on the same side of the `i`-th curve of `D`. -/
def IsCompatible (D : MarkedDiagram J F n) (o : Manifold.Orientation I M) (p : M → F)
    (G g' : Fin n → ℝ × ℝ → M) : Prop :=
  IsTwistedBandGerm I G ∧ IsTwistedBandGerm I g' ∧
  (∀ i, ((∀ s u, G i (s + 2 * Real.pi, u) = G i (s, u)) ∧
        ∀ s u, g' i (s + 2 * Real.pi, u) = g' i (s, u)) ∨
      ((∀ s u, G i (s + 2 * Real.pi, u) = G i (s, -u)) ∧
        ∀ s u, g' i (s + 2 * Real.pi, u) = g' i (s, -u))) ∧
  D.IsMarkedShadow o p (fun i s => G i (s, 0)) ∧
  D.IsMarkedShadow o p (fun i s => g' i (s, 0)) ∧
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, D i s ∈ e.source →
    0 < twistDet p e G i s * twistDet p e g' i s

omit [IsManifold I ∞ M] in
/-- Two points of the cores of a germ of a family of bands coincide only at the same parameter
point. -/
theorem sameParam_of_core_eq {b : Fin n → ℝ × ℝ → M} (hb : IsTwistedBandGerm I b) {i j : Fin n}
    {s t : ℝ} (h : b i (s, 0) = b j (t, 0)) : SameParam i j s t := by
  obtain ⟨hij, m, hm⟩ := hb.eq_of_core_eq h
  exact ⟨hij, m, by linarith⟩

/-- A convex combination of two positive numbers is positive. -/
theorem convex_pos {a b w : ℝ} (ha : 0 < a) (hb : 0 < b) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    0 < (1 - w) * a + w * b := by
  rcases hw0.eq_or_lt with rfl | hw
  · simpa using ha
  · have h1 := mul_pos hw hb
    have h2 := mul_nonneg (sub_nonneg.2 hw1) ha.le
    linarith

/-- **The mixed germs are compatible.**  Let the families `G` and `g'` be compatible over `D`.
Mix them in a fibre chart, with a cut-off `W i s * θ t` where `W` is read from the base, so that
it takes the same value at the two parameters of a vertex, and `θ` is even with `θ 0 = 1`.  Then
at every time in `[0, 1]` the mixed germs are compatible with `g'`. -/
theorem isCompatible_chartMix (hp : IsFibred o p) (hc : IsCompatible D o p G g')
    (hψ : IsFibreChart o p e ψ) {W : Fin n → ℝ → ℝ} {θ : ℝ → ℝ} (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hWper : ∀ i s, W i (s + 2 * Real.pi) = W i s) (hW01 : ∀ i s, W i s ∈ Icc (0 : ℝ) 1)
    (hWbase : ∀ i j s t, D i s = D j t → W i s = W j t) (hθ : ContDiff ℝ ∞ θ) (hθ0 : θ 0 = 1)
    (hθeven : ∀ t, θ (-t) = θ t)
    (hR : ∀ i, ∀ q ∈ tsupport (fun q : ℝ × ℝ => W i q.1 * θ q.2),
      G i q ∈ range ψ ∧ g' i q ∈ range ψ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsCompatible D o p (fun i => chartMix ψ (fun q => W i q.1 * θ q.2) (G i) (g' i) u) g' := by
  obtain ⟨hG, hg', htype, hsh, hsh', hside⟩ := hc
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin n → ℝ × ℝ → ℝ, φ = fun i q => W i q.1 * θ q.2 := ⟨_, rfl⟩
  obtain ⟨Gm, hGmdef⟩ : ∃ Gm : Fin n → ℝ × ℝ → M,
      Gm = fun i => chartMix ψ (φ i) (G i) (g' i) u := ⟨_, rfl⟩
  have hGmapp : ∀ i q, Gm i q = chartMix ψ (φ i) (G i) (g' i) u q := fun i q => by rw [hGmdef]
  have hφapp : ∀ i q, φ i q = W i q.1 * θ q.2 := fun i q => by rw [hφdef]
  have hφcore : ∀ i s, φ i (s, 0) = W i s := fun i s => by rw [hφapp, hθ0, mul_one]
  have hφsm : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => by
    rw [hφdef]
    exact ((hW i).comp contDiff_fst).mul (hθ.comp contDiff_snd)
  have hR' : ∀ i, ∀ q ∈ tsupport (φ i), G i q ∈ range ψ ∧ g' i q ∈ range ψ := fun i => by
    rw [hφdef]
    exact hR i
  have hRq : ∀ i q, φ i q ≠ 0 → G i q ∈ range ψ ∧ g' i q ∈ range ψ :=
    fun i q h => hR' i q (subset_tsupport _ h)
  suffices hsuff : IsCompatible D o p Gm g' by
    rw [hGmdef, hφdef] at hsuff
    exact hsuff
  have hcoreG : ∀ i s, p (G i (s, 0)) = D i s := hsh.1
  have hcoreg' : ∀ i s, p (g' i (s, 0)) = D i s := hsh'.1
  have hintG : ∀ i s, I.IsInteriorPoint (G i (s, 0)) := hG.2.2.2.2
  have hintg' : ∀ i s, I.IsInteriorPoint (g' i (s, 0)) := hg'.2.2.2.2
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun τ : ℝ => ((τ, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  -- the mixed germs are smooth
  have hGmsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Gm i) := fun i => by
    have h1 := contMDiff_chartMix hψ (hG.1 i) (hg'.1 i) (hφsm i) (hR' i)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q : ℝ × ℝ => (u, q) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    rw [hGmdef]
    exact h1.comp h2
  -- their cores lie over the diagram, in the interior
  have hcorem : ∀ i s, p (Gm i (s, 0)) = D i s := fun i s => by
    rw [hGmapp, proj_chartMix hψ (hRq i (s, 0)) ((hcoreg' i s).trans (hcoreG i s).symm) u,
      hcoreG]
  have hintm : ∀ i s, I.IsInteriorPoint (Gm i (s, 0)) := fun i s => by
    rw [hGmapp]
    exact isInteriorPoint_chartMix hψ (hintG i s) u
  -- the vertices
  have hvert : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ ∧ D i s ∈ e₁.source ∧
        0 < planeDet (D.markedDir e₁ i s) (D.markedDir e₁ j t) *
          (chartHeight ψ₁ (Gm i (s, 0)) - chartHeight ψ₁ (Gm j (t, 0))) := by
    intro i j s t hst hne
    have hWeq : W j t = W i s := (hWbase i j s t hst).symm
    by_cases hW0 : W i s = 0
    · obtain ⟨e₁, ψ₁, h₁, hsrc⟩ := hp (G i (s, 0)) (hintG i s)
      rw [hcoreG] at hsrc
      refine ⟨e₁, ψ₁, h₁, hsrc, ?_⟩
      rw [hGmapp, hGmapp, chartMix_of_eq_zero (by rw [hφcore, hW0]),
        chartMix_of_eq_zero (by rw [hφcore, hWeq, hW0])]
      exact hsh.planeDet_mul_chartHeight_sub_pos hintG (fun k l a b h => sameParam_of_core_eq hG h)
        h₁ hst hne hsrc
    · have hφi : φ i (s, 0) ≠ 0 := by rw [hφcore]; exact hW0
      have hφj : φ j (t, 0) ≠ 0 := by rw [hφcore, hWeq]; exact hW0
      obtain ⟨hri, hri'⟩ := hRq i _ hφi
      obtain ⟨hrj, hrj'⟩ := hRq j _ hφj
      have hsrc : D i s ∈ e.source := by
        rw [← hcoreG i s]
        obtain ⟨y, hy⟩ := hri
        rw [← hy]
        exact hψ.proj_mem_source y
      refine ⟨e, ψ, hψ, hsrc, ?_⟩
      have ha := hsh.planeDet_mul_chartHeight_sub_pos hintG
        (fun k l a b h => sameParam_of_core_eq hG h) hψ hst hne hsrc
      have hb := hsh'.planeDet_mul_chartHeight_sub_pos hintg'
        (fun k l a b h => sameParam_of_core_eq hg' h) hψ hst hne hsrc
      have hw0 : 0 ≤ u * W i s := mul_nonneg hu.1 (hW01 i s).1
      have hw1 : u * W i s ≤ 1 := by
        calc u * W i s ≤ 1 * 1 := mul_le_mul hu.2 (hW01 i s).2 (hW01 i s).1 zero_le_one
          _ = 1 := one_mul 1
      have key := convex_pos ha hb hw0 hw1
      rw [hGmapp, hGmapp, chartHeight_chartMix hψ hri hri', chartHeight_chartMix hψ hrj hrj',
        hφcore, hφcore, hWeq]
      calc (0 : ℝ) < (1 - u * W i s) * (planeDet (D.markedDir e i s) (D.markedDir e j t) *
              (chartHeight ψ (G i (s, 0)) - chartHeight ψ (G j (t, 0)))) +
            u * W i s * (planeDet (D.markedDir e i s) (D.markedDir e j t) *
              (chartHeight ψ (g' i (s, 0)) - chartHeight ψ (g' j (t, 0)))) := key
        _ = _ := by ring
  -- the twist functions
  have hsidem : ∀ e₁ ψ₁, IsFibreChart o p e₁ ψ₁ → ∀ i s, D i s ∈ e₁.source →
      0 < twistDet p e₁ Gm i s * twistDet p e₁ g' i s := by
    intro e₁ ψ₁ h₁ i s hsrc₁
    by_cases hts : ((s, 0) : ℝ × ℝ) ∈ tsupport (φ i)
    · obtain ⟨hr, hr'⟩ := hR' i _ hts
      have hsrc : D i s ∈ e.source := by
        rw [← hcoreG i s]
        obtain ⟨y, hy⟩ := hr
        rw [← hy]
        exact hψ.proj_mem_source y
      have hmix := twistDet_chartMix hψ hG.1 hg'.1 i (hφsm i) hr hr'
        (Filter.Eventually.of_forall fun τ => (hcoreg' i τ).trans (hcoreG i τ).symm) u
      rw [← hGmdef, hφcore] at hmix
      have hab := hside e ψ hψ i s hsrc
      have hb0 : twistDet p e g' i s ≠ 0 := right_ne_zero_of_mul hab.ne'
      have hw0 : 0 ≤ u * W i s := mul_nonneg hu.1 (hW01 i s).1
      have hw1 : u * W i s ≤ 1 := by
        calc u * W i s ≤ 1 * 1 := mul_le_mul hu.2 (hW01 i s).2 (hW01 i s).1 zero_le_one
          _ = 1 := one_mul 1
      have hpos : 0 < twistDet p e Gm i s * twistDet p e g' i s := by
        rw [hmix]
        have key := convex_pos hab (mul_self_pos.2 hb0) hw0 hw1
        calc (0 : ℝ) < (1 - u * W i s) * (twistDet p e G i s * twistDet p e g' i s) +
              u * W i s * (twistDet p e g' i s * twistDet p e g' i s) := key
          _ = _ := by ring
      obtain ⟨κ, hκ, hκeq⟩ := hψ.exists_twistDet_eq_mul (n := n) h₁ hsrc hsrc₁
      rw [hκeq Gm i s (hGmsm i) (hintm i s) (hcorem i s),
        hκeq g' i s (hg'.1 i) (hintg' i s) (hcoreg' i s)]
      calc (0 : ℝ) < κ * κ * (twistDet p e Gm i s * twistDet p e g' i s) :=
            mul_pos (mul_self_pos.2 hκ) hpos
        _ = _ := by ring
    · have hev : Gm i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] G i := by
        filter_upwards [(isClosed_tsupport (φ i)).isOpen_compl.mem_nhds hts] with q hq
        rw [hGmapp]
        exact chartMix_of_eq_zero (image_eq_zero_of_notMem_tsupport hq) u
      rw [twistDet_eq_of_eventuallyEq hev]
      exact hside e₁ ψ₁ h₁ i s hsrc₁
  -- the types
  have htypem : ∀ i, ((∀ s t, Gm i (s + 2 * Real.pi, t) = Gm i (s, t)) ∧
        ∀ s t, g' i (s + 2 * Real.pi, t) = g' i (s, t)) ∨
      ((∀ s t, Gm i (s + 2 * Real.pi, t) = Gm i (s, -t)) ∧
        ∀ s t, g' i (s + 2 * Real.pi, t) = g' i (s, -t)) := by
    intro i
    rcases htype i with ⟨hA, hA'⟩ | ⟨hB, hB'⟩
    · refine Or.inl ⟨fun s t => ?_, hA'⟩
      rw [hGmapp, hGmapp]
      exact chartMix_congr (by rw [hφapp, hφapp, hWper]) (hA s t) (hA' s t) u
    · refine Or.inr ⟨fun s t => ?_, hB'⟩
      rw [hGmapp, hGmapp]
      exact chartMix_congr (by rw [hφapp, hφapp, hWper, hθeven]) (hB s t) (hB' s t) u
  refine ⟨⟨hGmsm, fun i => (htypem i).imp (fun h => h.1) (fun h => h.1), fun i s => ?_, ?_, hintm⟩,
    hg', htypem, ?_, hsh', hsidem⟩
  · -- immersed along the cores
    obtain ⟨e₁, ψ₁, h₁, hsrc⟩ := hp (Gm i (s, 0)) (hintm i s)
    have hsrc' : D i s ∈ e₁.source := by rwa [hcorem] at hsrc
    exact h₁.injective_mfderiv_of_twistDet_ne_zero hGmsm i (h₁.mem_range _ (hintm i s) hsrc)
      (left_ne_zero_of_mul (hsidem e₁ ψ₁ h₁ i s hsrc').ne')
  · -- the cores are embedded and disjoint
    rintro ⟨i, s⟩ hs ⟨j, t⟩ ht heq
    have heq' : Gm i (s, 0) = Gm j (t, 0) := heq
    have hD : D i s = D j t := by rw [← hcorem i s, ← hcorem j t, heq']
    by_contra hne
    have hne' : ¬ SameParam i j s t := by
      rintro ⟨hij, k, hk⟩
      have hs1 : (0 : ℝ) ≤ s ∧ s < 2 * Real.pi := hs
      have ht1 : (0 : ℝ) ≤ t ∧ t < 2 * Real.pi := ht
      have h1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have h2 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      have hk0 : k = 0 := by omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact hne (by rw [hij, sub_eq_zero.1 hk])
    obtain ⟨e₁, ψ₁, -, -, hpos⟩ := hvert i j s t hD hne'
    rw [heq', sub_self, mul_zero] at hpos
    exact lt_irrefl _ hpos
  · -- the marked shadow
    exact isMarkedShadow_of_forall_exists_chart (fun k => (hGmsm k).comp hline) hintm hcorem hvert

/-! ### A cut-off read from the base -/

open Classical in
/-- The function `lam` on the plane, read along the `i`-th curve of `D` in the chart `e`: the
value of `lam` at the point `e (D i s)` of the plane, and `0` where the curve runs outside the
domain of the chart. -/
def baseCutoff (D : MarkedDiagram J F n) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (lam : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin n) (s : ℝ) : ℝ :=
  if D i s ∈ e.source then lam (e (D i s)) else 0

variable {lam : EuclideanSpace ℝ (Fin 2) → ℝ}

theorem baseCutoff_of_mem {i : Fin n} {s : ℝ} (h : D i s ∈ e.source) :
    baseCutoff D e lam i s = lam (e (D i s)) := by
  simp [baseCutoff, h]

theorem baseCutoff_add_two_pi (i : Fin n) (s : ℝ) :
    baseCutoff D e lam i (s + 2 * Real.pi) = baseCutoff D e lam i s := by
  have h : D i (s + 2 * Real.pi) = D i s := D.periodic i s
  unfold baseCutoff
  rw [h]

theorem baseCutoff_eq_of_eq {i j : Fin n} {s t : ℝ} (h : D i s = D j t) :
    baseCutoff D e lam i s = baseCutoff D e lam j t := by
  unfold baseCutoff
  rw [h]

theorem baseCutoff_mem_Icc (hlam : ∀ v, lam v ∈ Icc (0 : ℝ) 1) (i : Fin n) (s : ℝ) :
    baseCutoff D e lam i s ∈ Icc (0 : ℝ) 1 := by
  unfold baseCutoff
  split_ifs
  · exact hlam _
  · simp

/-- Where the cut-off does not vanish, the curve runs in the image of the support of `lam`. -/
theorem mem_symm_image_of_baseCutoff_ne_zero {i : Fin n} {s : ℝ}
    (h : baseCutoff D e lam i s ≠ 0) : D i s ∈ e.symm '' tsupport lam := by
  by_cases hs : D i s ∈ e.source
  · rw [baseCutoff_of_mem hs] at h
    exact ⟨e (D i s), subset_tsupport _ h, e.left_inv hs⟩
  · exact absurd (by simp [baseCutoff, hs]) h

/-- The parameters at which the `i`-th curve runs in the image of a compact set of the plane form
a closed set. -/
theorem isClosed_preimage_symm_image [T2Space F] (hψ : IsFibreChart o p e ψ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) (i : Fin n) :
    IsClosed (D i ⁻¹' (e.symm '' K)) :=
  (hψ.isCompact_symm_image hK).isClosed.preimage (D.contMDiff i).continuous

/-- The cut-off read along the curves of a marked diagram which is the shadow of cores is
smooth. -/
theorem contDiff_baseCutoff [T2Space F] (hG : IsTwistedBandGerm I G)
    (hcore : ∀ i s, p (G i (s, 0)) = D i s) (hψ : IsFibreChart o p e ψ)
    (hlam : ContDiff ℝ ∞ lam) (hlamc : HasCompactSupport lam) (i : Fin n) :
    ContDiff ℝ ∞ (baseCutoff D e lam i) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : D i s ∈ e.symm '' tsupport lam
  · have hsrc : D i s ∈ e.source := (hψ.mem_symm_image_iff.1 hs).1
    have hr : G i (s, 0) ∈ range ψ := hψ.mem_range _ (hG.2.2.2.2 i s) (by rw [hcore]; exact hsrc)
    have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun τ : ℝ => ((τ, 0) : ℝ × ℝ) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    have hσ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun τ : ℝ => G i (τ, 0) := (hG.1 i).comp hline
    have h1 := (hψ.deriv_chart_shadow (σ := fun τ : ℝ => G i (τ, 0)) hσ.contMDiffAt hr).1
    have h2 : ContDiffAt ℝ ∞ (fun τ : ℝ => lam (Reidemeister.shadowL (fibreInv ψ (G i (τ, 0))))) s :=
      hlam.contDiffAt.comp s (Reidemeister.shadowL.contDiff.contDiffAt.comp s h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hσ.continuous.continuousAt.preimage_mem_nhds
      (hψ.isOpen_range.mem_nhds hr)] with τ hτ
    have hτ' : G i (τ, 0) ∈ range ψ := hτ
    have hτsrc : D i τ ∈ e.source := by
      rw [← hcore i τ]
      obtain ⟨y, hy⟩ := hτ'
      rw [← hy]
      exact hψ.proj_mem_source y
    rw [baseCutoff_of_mem hτsrc, ← hcore i τ, hψ.chart_proj_fibreInv hτ']
  · have h0 : baseCutoff D e lam i =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_preimage_symm_image hψ hlamc i).isOpen_compl.mem_nhds hs] with τ hτ
      by_contra hne
      exact hτ (mem_symm_image_of_baseCutoff_ne_zero hne)
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-! ### The bands near the cores lie in the chart -/

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ f i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, h⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, h⟩

/-- Over the image of a compact set of the plane under the inverse of the base chart, the two
families of bands map a neighbourhood of uniform width of the cores into the fibre chart. -/
theorem exists_pos_forall_mem_range [T2Space F] (hG : IsTwistedBandGerm I G)
    (hg' : IsTwistedBandGerm I g') (hcore : ∀ i s, p (G i (s, 0)) = D i s)
    (hcore' : ∀ i s, p (g' i (s, 0)) = D i s) (hψ : IsFibreChart o p e ψ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i s t, D i s ∈ e.symm '' K → |t| ≤ ε →
      G i (s, t) ∈ range ψ ∧ g' i (s, t) ∈ range ψ := by
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hstep : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ s t, D i s ∈ e.symm '' K → |t| ≤ ε →
      G i (s, t) ∈ range ψ ∧ g' i (s, t) ∈ range ψ := by
    intro i
    have hcomp : IsCompact (D i ⁻¹' (e.symm '' K) ∩ Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.inter_left (isClosed_preimage_symm_image hψ hK i)
    have hopen : IsOpen {q : ℝ × ℝ | G i q ∈ range ψ ∧ g' i q ∈ range ψ} :=
      (hψ.isOpen_range.preimage (hG.1 i).continuous).inter
        (hψ.isOpen_range.preimage (hg'.1 i).continuous)
    have hsub : (D i ⁻¹' (e.symm '' K) ∩ Icc 0 (2 * Real.pi)) ×ˢ ({0} : Set ℝ) ⊆
        {q : ℝ × ℝ | G i q ∈ range ψ ∧ g' i q ∈ range ψ} := by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      have ht0 : t = 0 := ht
      subst ht0
      have hsrc : D i s ∈ e.source := (hψ.mem_symm_image_iff.1 hs.1).1
      exact ⟨hψ.mem_range _ (hG.2.2.2.2 i s) (by rw [hcore]; exact hsrc),
        hψ.mem_range _ (hg'.2.2.2.2 i s) (by rw [hcore']; exact hsrc)⟩
    obtain ⟨U, V, -, hV, hU, h0V, hUV⟩ := generalized_tube_lemma hcomp isCompact_singleton hopen hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
    refine ⟨ε / 2, by positivity, fun s t hs ht => ?_⟩
    -- reduce the parameter to the fundamental interval
    have hs0 : s = toIcoMod hT 0 s + (toIcoDiv hT 0 s : ℤ) * (2 * Real.pi) := by
      have := toIcoMod_add_toIcoDiv_zsmul hT 0 s
      rw [zsmul_eq_mul] at this
      exact this.symm
    have hmem : toIcoMod hT 0 s ∈ Ico (0 : ℝ) (0 + 2 * Real.pi) := toIcoMod_mem_Ico hT 0 s
    rw [zero_add] at hmem
    have hDs : D i (toIcoMod hT 0 s) = D i s := by
      conv_rhs => rw [hs0]
      exact ((D.periodic i).int_mul (toIcoDiv hT 0 s) (toIcoMod hT 0 s)).symm
    obtain ⟨a, ha, hGa⟩ := exists_sign_forall_apply_add_int_mul (hG.2.1 i) (toIcoDiv hT 0 s)
    obtain ⟨a', ha', hGa'⟩ := exists_sign_forall_apply_add_int_mul (hg'.2.1 i) (toIcoDiv hT 0 s)
    have hin : ∀ c : ℝ, (c = 1 ∨ c = -1) → ((toIcoMod hT 0 s, c * t) : ℝ × ℝ) ∈
        {q : ℝ × ℝ | G i q ∈ range ψ ∧ g' i q ∈ range ψ} := by
      intro c hc
      refine hUV ⟨hU ⟨?_, ⟨hmem.1, hmem.2.le⟩⟩, hball ?_⟩
      · show D i (toIcoMod hT 0 s) ∈ e.symm '' K
        rw [hDs]
        exact hs
      · rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul]
        have hc1 : |c| = 1 := by rcases hc with rfl | rfl <;> simp
        rw [hc1, one_mul]
        linarith
    constructor
    · have h1 := hGa (toIcoMod hT 0 s) t
      rw [← hs0] at h1
      rw [h1]
      exact (hin a ha).1
    · have h1 := hGa' (toIcoMod hT 0 s) t
      rw [← hs0] at h1
      rw [h1]
      exact (hin a' ha').2
  choose ε hε hεP using hstep
  obtain ⟨ε₀, hε₀, hle⟩ := exists_pos_forall_le hε
  exact ⟨ε₀, hε₀, fun i s t hs ht => hεP i s t hs (ht.trans (hle i))⟩

/-! ### The step -/

variable [T2Space M] [T2Space F]

/-- **One step.**  Let the families `G` and `g'` of germs of bands be compatible over `D`, and
let `lam` be a smooth function with compact support on the plane of a fibre chart, with values
in `[0, 1]`.  Then there is a family `G₁`, compatible with `g'`, to whose thin bands the thin
bands of `G` are carried by ambient isotopies, which agrees with `g'` wherever `G` does, and
which agrees with `g'` near the points of the cores over which `lam` is `1`. -/
theorem exists_step (hE : Module.finrank ℝ E = 3) (hp : IsFibred o p)
    (hc : IsCompatible D o p G g') (hψ : IsFibreChart o p e ψ) (hlam : ContDiff ℝ ∞ lam)
    (hlamc : HasCompactSupport lam) (hlam01 : ∀ v, lam v ∈ Icc (0 : ℝ) 1) :
    ∃ G₁ : Fin n → ℝ × ℝ → M, IsCompatible D o p G₁ g' ∧ ThinCarries I G G₁ ∧
      (∀ i q, G i q = g' i q → G₁ i q = g' i q) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ i s t, |t| ≤ δ → D i s ∈ e.source → lam (e (D i s)) = 1 →
        G₁ i (s, t) = g' i (s, t) := by
  have hG := hc.1
  have hg' := hc.2.1
  have hcore : ∀ i s, p (G i (s, 0)) = D i s := hc.2.2.2.1.1
  have hcore' : ∀ i s, p (g' i (s, 0)) = D i s := hc.2.2.2.2.1.1
  obtain ⟨ε, hε, hεR⟩ := exists_pos_forall_mem_range hG hg' hcore hcore' hψ hlamc
  let θ : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have hθ1 : ∀ t : ℝ, |t| ≤ ε / 2 → θ t = 1 := fun t ht =>
    θ.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact ht)
  have hθsupp : ∀ t : ℝ, θ t ≠ 0 → |t| ≤ ε := by
    intro t ht
    have h1 : t ∈ Function.support θ := ht
    rw [θ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h1
    exact h1.le
  obtain ⟨φ, hφdef⟩ : ∃ φ : Fin n → ℝ × ℝ → ℝ,
      φ = fun i q => baseCutoff D e lam i q.1 * θ q.2 := ⟨_, rfl⟩
  have hφapp : ∀ i q, φ i q = baseCutoff D e lam i q.1 * θ q.2 := fun i q => by rw [hφdef]
  have hW : ∀ i, ContDiff ℝ ∞ (baseCutoff D e lam i) :=
    contDiff_baseCutoff hG hcore hψ hlam hlamc
  have hφsm : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => by
    rw [hφdef]
    exact ((hW i).comp contDiff_fst).mul (θ.contDiff.comp contDiff_snd)
  -- the bands map the support of the cut-off into the chart
  have hR : ∀ i, ∀ q ∈ tsupport (φ i), G i q ∈ range ψ ∧ g' i q ∈ range ψ := by
    intro i q hq
    have hclosed : IsClosed {q : ℝ × ℝ | D i q.1 ∈ e.symm '' tsupport lam ∧ |q.2| ≤ ε} :=
      ((isClosed_preimage_symm_image hψ hlamc i).preimage continuous_fst).inter
        (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)
    have hsub : Function.support (φ i) ⊆
        {q : ℝ × ℝ | D i q.1 ∈ e.symm '' tsupport lam ∧ |q.2| ≤ ε} := by
      intro q hq
      have hq' : baseCutoff D e lam i q.1 * θ q.2 ≠ 0 := by
        rw [← hφapp]
        exact hq
      exact ⟨mem_symm_image_of_baseCutoff_ne_zero (left_ne_zero_of_mul hq'),
        hθsupp _ (right_ne_zero_of_mul hq')⟩
    have hq2 := closure_minimal hsub hclosed hq
    exact hεR i q.1 q.2 hq2.1 hq2.2
  have hRq : ∀ i q, φ i q ≠ 0 → G i q ∈ range ψ ∧ g' i q ∈ range ψ :=
    fun i q h => hR i q (subset_tsupport _ h)
  -- the family of germs
  obtain ⟨Gf, hGfdef⟩ : ∃ Gf : ℝ → Fin n → ℝ × ℝ → M,
      Gf = fun u i => chartMix ψ (φ i) (G i) (g' i) u := ⟨_, rfl⟩
  have hGfapp : ∀ u i q, Gf u i q = chartMix ψ (φ i) (G i) (g' i) u q :=
    fun u i q => by rw [hGfdef]
  have hcompat : ∀ u ∈ Icc (0 : ℝ) 1, IsCompatible D o p (Gf u) g' := by
    intro u hu
    have h1 := isCompatible_chartMix hp hc hψ hW (θ := θ) baseCutoff_add_two_pi
      (baseCutoff_mem_Icc hlam01) (fun i j s t h => baseCutoff_eq_of_eq h) θ.contDiff
      (hθ1 0 (by rw [abs_zero]; positivity)) θ.neg
      (fun i => by have h2 := hR i; rw [hφdef] at h2; exact h2) hu
    rw [hGfdef, hφdef]
    exact h1
  have hjoint : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => Gf z.1 i z.2 := by
    intro i
    rw [hGfdef]
    exact contMDiff_chartMix hψ (hG.1 i) (hg'.1 i) (hφsm i) (hR i)
  have hthin := thinCarries_of_germ_family hE hjoint fun u hu => (hcompat u hu).1
  have h0 : Gf 0 = G := by
    funext i q
    rw [hGfapp]
    exact chartMix_zero hψ fun h => (hRq i q h).1
  rw [h0] at hthin
  refine ⟨Gf 1, hcompat 1 ⟨zero_le_one, le_rfl⟩, hthin, fun i q heq => ?_, ε / 2, by positivity,
    fun i s t ht hsrc hlam1 => ?_⟩
  · rw [hGfapp, chartMix_of_eq hψ (fun h => (hRq i q h).1) heq, heq]
  · have hφ1 : φ i (s, t) = 1 := by
      rw [hφapp, baseCutoff_of_mem hsrc, hlam1, hθ1 t ht, one_mul]
    rw [hGfapp]
    exact chartMix_one_of_eq_one hψ (hRq i (s, t) (by rw [hφ1]; exact one_ne_zero)).2 hφ1

end MarkedDiagram

end Diagram
