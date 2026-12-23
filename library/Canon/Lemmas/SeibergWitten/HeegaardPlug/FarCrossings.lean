/-
The ends of the limits of solutions that leave a generator of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.EmptyDisc
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FarLimit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelPolynomials
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripLimit

/-!
# Far up and far down the limits tend to crossings

The solutions on a manifold with a plug that are near a generator of the Floer complex of a Heegaard
diagram on long intervals of time have limits: holomorphic curves over the strip, and curves outside
the plug. At both ends of the strip the limit tends to crossings of the curves of the diagram, and
it leaves the part outside the plug.

## Main result

* `SeibergWitten.HeegaardPlug.IsLevelSequence.tendsToCrossings`
-/

open Complex Filter FloerAnalysis Metric Set
open Manifold3 (circleSet)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [ConnectedSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)} {T L : ℝ}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}
  {δ : ℝ} {η : ℂ → ℂ} {k₀ : ℂ} {f : ℂ → Polynomial ℂ}

/-- **Far up and far down** the limit tends to crossings. -/
theorem IsLevelSequence.tendsToCrossings (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E)
    (hf : HasPolynomials (F 0) B E k δ η k₀ f) (hN : IsStripLimit (F 0) N (f 0)) {l : Filter ℝ}
    (hl : l = atTop ∨ l = atBot) : TendsToCrossings a b N l ∧
      ∀ C : Set (ℂ × ℝ), IsCompact C → C ⊆ (F 0).back.source →
        ∀ᶠ s : ℝ in l, ∀ q ∈ C, B (2 - q.2 + s * I) q.1 = 0 := by
  have hlc : l ≤ cofinite := by
    obtain rfl | rfl := hl
    exacts [atTop_le_cofinite, atBot_le_cofinite]
  have h1 := (hN.eventually_ne_top hL hD (hf.monic 0 (by simp)).1.ne_zero).filter_mono hlc
  have h2 := (hf.eventually_ne_top (by linarith [hD.lt]) hL.back).filter_mono hlc
  refine ⟨fun C hC hCq => ?_, fun C hC hCs => h.eventually_back_eq_zero (by linarith [hD.lt]) hL hl
    (h2.mono fun s hs ζ hζ hζr w => (h.eq_zero_or_eq_top hD hL hζr w).resolve_right
      (hs ζ hζ hζr w)) hC hCs⟩
  have h3 {C : Set (S × ℝ)} (hC : IsCompact C) (hCs : C ⊆ (F 0).page.source)
      (hab : ∀ q ∈ C, q.1 ∉ circleSet a ∩ circleSet b) :=
    h.eventually_page_eq_zero hL hl (h1.mono fun s hs ζ hζ p hp hζr =>
      have h4 := (F 0).mem_page_source.1 hp
      (hN.eq_zero_or_eq_top ζ p hp hζr).resolve_right (hs ζ hζ h4.2.1 p h4.2.2.1 h4.2.2.2)) hC hCs
      hab
  have hct := hD.closedBall_subset
  have hca : Disjoint (circleSet a) (c.symm '' closedBall 0 2) :=
    disjoint_iUnion_left.2 hD.disjoint_lower
  have hcb : Disjoint (circleSet b) (c.symm '' closedBall 0 2) :=
    disjoint_iUnion_left.2 hD.disjoint_upper
  have hO : IsOpen (c.symm '' ball 0 2) :=
    c.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hct)
  have hs : c.symm '' sphere 0 2 ⊆ c.symm '' closedBall 0 2 := image_mono sphere_subset_closedBall
  have h4 := h3 (C := (fun q : ℝ × S => (q.2, 2 - q.1)) '' (C \ univ ×ˢ (c.symm '' ball 0 2)))
    ((hC.diff (isOpen_univ.prod hO)).image (by fun_prop)) (by
      rintro _ ⟨q, ⟨hq, hqO⟩, rfl⟩
      obtain ⟨hqI, -, hqb, hqa⟩ := hCq q hq
      refine (F 0).mem_page_source (ζ := q.1).2 ⟨fun h4 => hqO ⟨mem_univ _, ?_⟩, ?_,
        fun h4 => hqa (hqI.2.antisymm h4), fun h4 => hqb (hqI.1.antisymm' h4)⟩
      · exact h4 ▸ mem_image_of_mem _ (by simp)
      · exact ⟨(by norm_num : (-1 / 4 : ℝ) < 0).trans_le hqI.1,
          hqI.2.trans_lt (by norm_num : (1 : ℝ) < 5 / 4)⟩)
    (forall_mem_image.2 fun q hq => (hCq q hq.1).2.1)
  have h5 := h3 (C := (c.symm '' sphere 0 2) ×ˢ Icc 1 2)
    (((isCompact_sphere 0 2).image_of_continuousOn
      (c.continuousOn_symm.mono (sphere_subset_closedBall.trans hct))).prod isCompact_Icc) (by
      rintro ⟨_, t⟩ ⟨⟨w, hw, rfl⟩, ht⟩
      have h5 := (F 0).mem_page_source (ζ := (2 - t : ℝ)) (q := c.symm w)
      rw [ofReal_re, sub_sub_cancel] at h5
      refine h5.2 ⟨fun h6 => ?_, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun _ h6 => disjoint_left.1 hca h6 (hs ⟨w, hw, rfl⟩),
        fun _ h6 => disjoint_left.1 hcb h6 (hs ⟨w, hw, rfl⟩)⟩
      have h7 := c.symm.injOn (hct (sphere_subset_closedBall hw)) (hct (by simp)) h6
      simp [h7] at hw) fun q hq h6 => disjoint_left.1 hca h6.1 (hs hq.1)
  filter_upwards [h1, h4, h5] with t h1 h4 h5 q hq
  by_cases hqO : q.2 ∈ c.symm '' ball 0 2
  swap
  · simpa using h4 _ (mem_image_of_mem _ ⟨hq, by simp [hqO]⟩)
  obtain ⟨hqI, -, hqb, hqa⟩ := hCq q hq
  have h6 : (q.1 + t * I : ℂ).re = q.1 := by simp
  by_cases hq0 : q.1 ∈ Ioo 0 1
  · obtain ⟨w, hw, hwq⟩ := hqO
    rw [← hwq]
    refine eq_zero_of_forall_norm_eq two_pos hct hcb (fun ζ hζ p => hN.isSheetCurveAt hL
      ⟨by linarith [hζ.1], by linarith [hζ.2]⟩ (fun h6 => absurd hζ.2 (not_lt.2 h6))
      fun h6 => absurd hζ.1 (not_lt.2 h6))
      (fun p hp => hN.eventually_eq_zero_or_eq_top_upper hL hD t hp) (fun ρ hρ w hw => ?_) hq0
      (mem_ball_zero_iff.1 hw).le
    simpa using h5 (c.symm w, 2 - ρ) ⟨mem_image_of_mem _ (by simpa using hw),
      by linarith [hρ.2], by linarith [hρ.1]⟩
  · have h7 : q.1 ≤ 0 ∧ q.2 ∉ circleSet b ∨ 1 ≤ q.1 ∧ q.2 ∉ circleSet a := by
      obtain h7 | h7 := hqI.1.eq_or_lt
      · exact .inl ⟨h7.ge, hqb h7.symm⟩
      · have h8 : 1 ≤ q.1 := not_lt.1 fun h8 => hq0 ⟨h7, h8⟩
        exact .inr ⟨h8, hqa (hqI.2.antisymm h8)⟩
    have h8 : (q.1 + t * I : ℂ).re ∈ Ioo (-1 / 4) (5 / 4) := by
      constructor <;> linarith [hqI.1, hqI.2]
    exact (hN.eq_zero_or_eq_top_of_notMem hL hD h8 (by rwa [h6])).resolve_right
      (h1 _ (by simp) h8 _ (fun h9 => hqa (hqI.2.antisymm (h9.trans_eq h6)))
        fun h9 => hqb (hqI.1.antisymm' (h6.symm.trans_le h9)))

end SeibergWitten.HeegaardPlug
