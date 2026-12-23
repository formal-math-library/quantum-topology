/-
Joined lines with necks of different lengths.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Longer
import Canon.Lemmas.MonopoleFloer.Lines.NeckOff
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Carried

/-!
# Longer necks

The perturbation in the neck of a joined line may be switched off near the end of the neck.  Then
the neck becomes longer if the metric changes there.  So the continuation maps for joined lines with
necks of different lengths are homotopic up to a sign.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.Line.KeepsJoints.exists_longer`: the maps of joined lines
  with necks of different lengths.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Equations with further forms which correspond to each other. -/
theorem SpincBundle.Transport.Relates.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {S : SpincBundle T} {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ V' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {T' : MetricFrame I' M' 4} {S' : SpincBundle T'} {F : S'.Transport S}
    {Q' : Equation T'} {Q : Equation T} (h : F.Relates Q' Q) (c : ℝ) (η : M → PairSpace) :
    F.Relates (Q'.add fun _ => c • fun x => F.value x (η (F.map x))) (Q.add fun _ => c • η) where
  metric_eq_one := h.metric_eq_one
  metric_eq := h.metric_eq
  term_eq x hu :=
    (congrArg₂ (· + ·) (h.term_eq x hu) (map_smul _ _ _).symm).trans (map_add _ _ _).symm

namespace SliceDatum.Line

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {N N' N'' : CountedDatum} {f : N.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {f' : N'.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y}
  {f'' : N''.Slice ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y} {V : N.Line N'.toSliceDatum f f'}
  {V' : N'.Line N''.toSliceDatum f' f''} {E : Set (N.CriticalClass × N''.CriticalClass)}
  {c : N'.Slice → Fin 3 → ℝ} {hc : IsTame N'.isLocalFrameOn N'.field fun _ => (c, 0)}
  {B B' : Set (ℝ × Y → PairSpace)} {r : ℝ}

namespace KeepsJoints

open SpincBundle.Continuation (IsMapOf)

/-- **Joined lines with longer necks** have the same map up to a homotopy and the sign of an
isomorphism. -/
theorem exists_longer (h : V.KeepsJoints V' E hc B B' r 42) (hr : 21 ≤ r)
    (hB : V.bundle.IsFormRange V.core B) (hB' : V'.bundle.IsFormRange V'.core B') (J : V.Joint V')
    (hJ : r ≤ J.radius) :
    ∃ (J' : V.Joint V') (F : J'.line.bundle.Transport J.line.bundle) (θ : _),
      J'.radius = J.radius + 1 / 2 ∧ F.IsFlat J'.line.ends J.line.ends θ ∧ F.rotation = 1 ∧
      ∀ {χ}, F.HasSign J'.line.ends J.line.ends χ → ∀ {g g'},
        IsMapOf J.line.ends (J.equation hc (J.weight 0 0)) (J.forms B B') g →
        IsMapOf J'.line.ends (J'.equation hc (J'.weight 0 0)) (J'.forms B B') g' →
          CountedDatum.AreHomotopic E g (χ • g') := by
  obtain ⟨G, hG, hG0, hG1, hGK, hGJ⟩ := J.exists_longer hc (by linarith) hB hB'
  obtain ⟨J', F, θ, hJ', hF, hF', hFe, hF1, -⟩ := hGJ 1
  rw [one_pow] at hJ' hFe
  refine ⟨J', F, θ, hJ', hF, hF', fun {χ} hχ {g g'} hg hg' => ?_⟩
  have h1 : r ≤ J'.radius := by linarith
  have h5 := J.isFormRange_forms hB hB'
  -- the perturbation is switched off near the end of the neck
  obtain ⟨g₁, hg₁⟩ := h.exists_isMapOf hB hB' J hJ (a := 41) (by norm_num) (.inr rfl)
  obtain ⟨g₂, hg₂⟩ := h.exists_isMapOf hB hB' J' h1 (a := 41 + 1) (by norm_num) (.inr rfl)
  have h6 (J : V.Joint V') (a : ℝ) : J.weight 0 0 = J.weight a 0 := by
    ext t
    simp [Joint.weight]
  rw [h6 J 41] at hg
  rw [h6 J' (41 + 1)] at hg'
  -- the metric changes there
  set K := J.middle.map '' (Icc (2 * J.radius - 15) (2 * J.radius - 5) ×ˢ univ)
  have hw := J.tsupport_weight_subset (a := 41) (.inr rfl)
  have hs : Icc (1 : ℝ) (2 * J.radius + 5) ×ˢ (univ : Set N'.Slice) ⊆ J.middle.map.source := by
    rw [J.middle.source_map]
    exact prod_mono_left fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hK : Icc (2 * J.radius - 15) (2 * J.radius - 5) ⊆ Icc 1 (2 * J.radius + 5) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hw' : tsupport (J.weight 41 1) ⊆ Icc 1 (2 * J.radius + 5) :=
    hw.trans (Icc_subset_Icc_right (by linarith))
  have hKn : Disjoint K (J.middle.map '' ((tsupport (J.weight 41 1) ∪ tsupport (J.weight 41 1)) ×ˢ
      univ)) := by
    rw [union_self]
    refine Disjoint.image (disjoint_prod.2 (.inl (disjoint_left.2 fun t ht ht' => ?_)))
      J.middle.map.injOn ((prod_mono_left hK).trans hs) ((prod_mono_left hw').trans hs)
    linarith [ht.1, (hw ht').2]
  obtain ⟨P, hP, hPK, hPe, hQ⟩ := J.exists_family hc (b := fun _ : ℝ => 0) (J.contDiff_weight 41 1)
    (J.contDiff_weight 41 1) hw' hw' contDiff_const hG hG0 (K := K)
    ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (J.middle.map.continuousOn.mono ((prod_mono_left hK).trans hs))) hGK hKn fun k =>
        (J.disjoint_middle_endTerm k).mono_left (image_mono (prod_mono_left hK))
  simp only [zero_mul, add_zero] at hPe hQ
  obtain ⟨Q, hQ1, hQ2, -⟩ := hQ 1 (J.ordConnected_tsupport_weight (.inr rfl))
  have h2 : IsMapOf J.line.ends (P.equation 1) (J.forms B B') (χ • g₂) := by
    rw [← hQ2]
    refine hχ.isMapOf hF ?_ hQ1 (fun η => h5.isForm) hF1 hg₂
    rwa [hQ2, hPe]
  have h3 : IsMapOf J.line.ends (P.equation 0) (J.forms B B') g₁ := by
    rw [hPe, hG1]
    exact hg₁
  have h4 : CountedDatum.AreHomotopic E g₁ (χ • g₂) := by
    refine h3.areHomotopic (by simp) J.isCompact_cores
      (fun U => J.nonempty_inter_interior_cores) (fun U => J.line.exists_time_pos) h5 hP hPK
      (fun z hz η hη => ?_) h2
    rw [segment_eq_Icc zero_le_one] at hz
    obtain ⟨J₂, F₂, θ₂, h6, h7, -, h8, -, h9⟩ := hGJ z
    have h10 : 0 ≤ z ^ 2 := sq_nonneg z
    have h11 := h J₂ (by linarith) (41 + z ^ 2) ⟨by linarith, by nlinarith [hz.1, hz.2]⟩ 1 (by simp)
      _ (h9 η hη)
    rw [hPe]
    exact h7.keeps (h8.add 2 η) h11
  exact (h.areHomotopic hB hB' J hJ (by norm_num) (by norm_num) (by norm_num) hg hg₁).trans
    (h4.trans ((h.areHomotopic hB hB' J' h1 (by norm_num) (by norm_num) (by norm_num) hg₂
      hg').smul χ))

end KeepsJoints

end SliceDatum.Line

end FurtherProofs.MonopoleKnot
