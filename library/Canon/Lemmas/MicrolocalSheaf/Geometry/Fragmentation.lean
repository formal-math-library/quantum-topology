/-
A family near the identity is a composition of fragments over a compact set.
-/
import Canon.Lemmas.MicrolocalSheaf.Geometry.ChartFragment

/-!
# Fragmentation of a family near the identity

A family of transformations that is the identity at the parameters of a compact set is, near those
parameters and over a compact set of the manifold, a composition of finitely many chart fragments.

## Main statements

* `MicrolocalSheaf.IsCotangentFamily.exists_composeFragments`.
-/

open Filter Topology Set Bundle
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

namespace IsCotangentFamily

variable {A : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M}
  {Ω Z : Set P}

omit [T2Space M] in
/-- One fragment: it follows the family near the parameters where that is the identity, over the
points where a cut-off is one, and stays the identity over the points where the family is. -/
theorem exists_chartFragment (h : IsCotangentFamily A Ω) {e : OpenPartialHomeomorph M E}
    (he : IsChartOntoModel e) (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω)
    (hid : ∀ p ∈ Z, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A (p, q) = q) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ (W : Set P) (a : ChartFragment P E M), IsOpen W ∧ Z ⊆ W ∧ W ⊆ Ω ∧
      (∀ p ∈ Z, ∀ x w, a.profile (p, x, w) = 0) ∧
      (∀ p ∈ W, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ e.source →
        (∀ᶠ y in 𝓝 (e q.proj), φ y = 1) → a.toMap (p, q) = A (p, q)) ∧
      ∀ p ∈ W, ∀ x : M, (∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj = x → A (p, q) = q) →
        ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj = x → a.toMap (p, q) = q := by
  obtain ⟨r, hr⟩ := hφc.isBounded.subset_ball (0 : E)
  have hF := h.isHomogeneousFamilyOn_coordFamily he
  set U : Set (P × E × E) := {z | z.1 ∈ Ω ∧ z.2.2 ≠ 0 ∧
    (A (z.1, cotangentCoordInv e z.2)).proj ∈ e.source} with hUdef
  have hsub : Z ×ˢ (Metric.closedBall (0 : E) r ×ˢ Metric.sphere (0 : E) 1) ⊆ U := by
    rintro ⟨p, y, η⟩ ⟨hp, -, hη⟩
    have hη0 : η ≠ 0 := ne_zero_of_mem_unit_sphere ⟨η, hη⟩
    refine ⟨hZΩ hp, hη0, ?_⟩
    rw [hid p hp _ (he.cotangentCoordInv_snd_ne_zero hη0)]
    exact he.symm_mem_source y
  obtain ⟨N, T, hN, -, hZN, hT, hNT⟩ := generalized_tube_lemma hZ
    ((isCompact_closedBall (0 : E) r).prod (isCompact_sphere (0 : E) 1)) hF.isOpen hsub
  have hU : ∀ p ∈ N ∩ Ω, ∀ y ∈ Metric.ball (0 : E) r, ∀ η : E, η ≠ 0 → (p, y, η) ∈ U := by
    intro p hp y hy η hη
    have h1 : (p, y, direction η) ∈ U := hNT ⟨hp.1, hT ⟨Metric.ball_subset_closedBall hy,
      by simp [norm_direction hη]⟩⟩
    have h2 := hF.conic _ h1 ‖η‖ (norm_pos_iff.2 hη)
    rwa [norm_smul_direction] at h2
  have hidF : ∀ p ∈ Z, ∀ y ∈ Metric.ball (0 : E) r, ∀ η : E, η ≠ 0 →
      coordFamily e A (p, y, η) = (y, η) := fun p hp y _ η hη => by
    simp [coordFamily, hid p hp _ (he.cotangentCoordInv_snd_ne_zero (v := (y, η)) hη),
      he.cotangentCoord_cotangentCoordInv]
  obtain ⟨W, χ, hW, hZW, hWN, hχ, hχoff, hχZ, hoff, -, hone, hkeep⟩ :=
    hF.exists_smallProfile (hN.inter h.isOpen) Metric.isOpen_ball hU hZ
      (subset_inter hZN hZΩ) hidF hφ hφc hr
  refine ⟨W, ⟨e, χ, tsupport φ, he, hχ, hφc, hχoff⟩, hW, hZW, fun p hp => (hWN hp).2, hχZ,
    fun p hp q hq hqe hq1 => ?_, fun p hp x hx q hq hqx => ?_⟩
  · change chartMap e (fragment χ) (p, q) = _
    have hne := he.cotangentCoord_snd_ne_zero hqe hq
    have hyV : e q.proj ∈ Metric.ball (0 : E) r :=
      hr (subset_tsupport _ (by simp [hq1.self_of_nhds]))
    have hmem : (p, cotangentCoord e q) ∈ U := hU p (hWN hp) _ hyV _ hne
    have hA : (A (p, q)).proj ∈ e.source := by
      have h1 := hmem.2.2
      rwa [he.cotangentCoordInv_cotangentCoord hqe] at h1
    rw [chartMap_of_mem (z := (p, q)) hqe,
      show fragment χ (p, cotangentCoord e q) = coordFamily e A (p, cotangentCoord e q) from
        hone p hp (e q.proj) hq1 _ hne]
    simp only [coordFamily]
    rw [he.cotangentCoordInv_cotangentCoord hqe, he.cotangentCoordInv_cotangentCoord hA]
  · refine he.chartMap_eq_self (z := (p, q)) fun hqe => ?_
    have hne := he.cotangentCoord_snd_ne_zero hqe hq
    by_cases hy : e q.proj ∈ tsupport φ
    · refine hkeep p hp (e q.proj) (hr hy) (fun η hη => ?_) _ hne
      have h1 := hx (cotangentCoordInv e (e q.proj, η)) (he.cotangentCoordInv_snd_ne_zero hη)
        ((e.left_inv hqe).trans hqx)
      simp [coordFamily, h1, he.cotangentCoord_cotangentCoordInv]
    · exact hoff p _ hy _ hne

/-- A family that is the identity at the parameters of a compact set is a composition of fragments
over a compact set of the manifold, at nearby parameters. -/
theorem exists_composeFragments (h : IsCotangentFamily A Ω) (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω)
    (hid : ∀ p ∈ Z, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), A (p, q) = q) {C : Set M}
    (hC : IsCompact C) :
    ∃ (W : Set P) (L : List (ChartFragment P E M)), IsOpen W ∧ Z ⊆ W ∧ W ⊆ Ω ∧
      (∀ a ∈ L, ∀ p ∈ Z, ∀ x w, a.profile (p, x, w) = 0) ∧
      ∀ p ∈ W, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ C →
        A (p, q) = composeFragments L (p, q) := by
  choose e he hxe using fun x : M => exists_isChartOntoModel (E := E) x
  choose φ hφ hφc _ hφ1 _ using fun x : M =>
    exists_cutoff_eq_one_nhdsSet (isCompact_singleton (x := e x x)) isOpen_univ (subset_univ _)
  set O : M → Set M := fun x => (e x).source ∩ e x ⁻¹' interior {y | φ x y = 1} with hO
  have hOo : ∀ x, IsOpen (O x) := fun x =>
    (e x).continuousOn.isOpen_inter_preimage (e x).open_source isOpen_interior
  have hxO : ∀ x, x ∈ O x := fun x => ⟨hxe x, mem_interior_iff_mem_nhds.2
    ((hφ1 x).filter_mono (nhds_le_nhdsSet (mem_singleton _)))⟩
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover O fun x _ => (hOo x).mem_nhds (hxO x)
  classical
  suffices hstep : ∀ s : Finset M, ∃ (W : Set P) (L : List (ChartFragment P E M))
      (R : P × Manifold.CotangentBundle 𝓘(ℝ, E) M → Manifold.CotangentBundle 𝓘(ℝ, E) M),
      Z ⊆ W ∧ W ⊆ Ω ∧ IsCotangentFamily R W ∧
        (∀ a ∈ L, ∀ p ∈ Z, ∀ x w, a.profile (p, x, w) = 0) ∧
        (∀ p ∈ Z, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), R (p, q) = q) ∧
        (∀ p ∈ W, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E),
          A (p, q) = composeFragments L (p, R (p, q))) ∧
        ∀ p ∈ W, ∀ q ∈ puncturedCotangent 𝓘(ℝ, E), q.proj ∈ ⋃ x ∈ s, O x → R (p, q) = q by
    obtain ⟨W, L, R, hZW, hWΩ, hR, hL, -, hA, hRs⟩ := hstep s
    exact ⟨W, L, hR.isOpen, hZW, hWΩ, hL, fun p hp q hq hqC => by
      rw [hA p hp q hq, hRs p hp q hq (hs hqC)]⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Ω, [], A, hZΩ, subset_rfl, h, by simp, hid, fun _ _ _ _ => rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨W, L, R, hZW, hWΩ, hR, hL, hRZ, hA, hRs⟩ := ih
    obtain ⟨W', a, hW', hZW', hW'W, haZ, haone, hakeep⟩ :=
      hR.exists_chartFragment (he x) hZ hZW hRZ (hφ x) (hφc x)
    refine ⟨W', L ++ [a], fun z => a.invMap (z.1, R z), hZW', hW'W.trans hWΩ, ?_, ?_,
      fun p hp q hq => ?_, fun p hp q hq => ?_, fun p hp q hq hqs => ?_⟩
    · exact (a.isCotangentFamily_invMap.comp hR).mono hW' (subset_inter (subset_univ _) hW'W)
    · intro b hb
      rcases List.mem_append.1 hb with hb | hb
      · exact hL b hb
      · rw [List.mem_singleton.1 hb]; exact haZ
    · change a.invMap (p, R (p, q)) = q
      rw [hRZ p hp q hq]
      exact a.invMap_eq_self hq (a.toMap_eq_self (haZ p hp) hq)
    · change A (p, q) = composeFragments (L ++ [a]) (p, a.invMap (p, R (p, q)))
      rw [composeFragments_append, composeFragments_cons, composeFragments_nil,
        a.toMap_invMap (hR.mapsTo p (hW'W hp) q hq)]
      exact hA p (hW'W hp) q hq
    · change a.invMap (p, R (p, q)) = q
      by_cases hqs' : q.proj ∈ ⋃ y ∈ s, O y
      · have hfix : a.toMap (p, q) = q := hakeep p hp q.proj
          (fun r hr hrq => hRs p (hW'W hp) r hr (hrq ▸ hqs')) q hq rfl
        rw [hRs p (hW'W hp) q hq hqs', a.invMap_eq_self hq hfix]
      · have hqO : q.proj ∈ O x := by
          rw [Finset.set_biUnion_insert] at hqs
          exact hqs.resolve_right hqs'
        rw [← haone p hp q hq hqO.1
          (mem_interior_iff_mem_nhds.1 hqO.2)]
        exact a.invMap_toMap hq

end IsCotangentFamily

end MicrolocalSheaf
