/-
The second top of a frame for the surgery triangle is the top generator of its families.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.Supplements.ContactIndependence.Proofs.IntegralTriples
import Canon.Lemmas.Links2.Proofs.SurgeryTriangle.Quadruple
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameTops

/-!
# The second top of a frame

In the tunnels of a frame the circles of the middle family and of the third one are two graphs.  In
bands about the first graph the second one is a wave.  So the lenses of the two families are those
of these bands, and for generic paths the second top is the top generator.

## Main results

* `RefinedNotions.ClosedTwist.exists_table_topSecond`: the table of the lenses.
* `RefinedNotions.ClosedTwist.holdsForGenericPath_isTopGenerator_topSecond`: the top generator.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open FurtherProofs.ContactClass FurtherProofs.OpenBook
open Supplements.ContactIndependence (IsSignedTop exists_nhds_signedTop)
open scoped Manifold ContDiff ENNReal Real Topology

noncomputable section

namespace RefinedNotions.ClosedTwist

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {ε : ℝ}

/-- The band about the graph of the middle family in a tunnel, with the angle shifted. -/
def graphBand (F : TriangleFrame S t) (ε : ℝ) (i : Fin t) (p : ℝ × ℝ) : S :=
  F.topBand (π / 2) (1 / 2) i
    (p.1, 2 * ε * Real.sin (p.1 + π / 2) + 8 * (√3 * ε) * p.2)

/-- These bands are inside the shifted bands. -/
theorem abs_sin_add_le (hε : 0 < ε) (hε16 : ε < 1 / 16) (s : ℝ) :
    |2 * ε * Real.sin (s + π / 2)| + 8 * (√3 * ε) ≤ 1 := by
  have h3 : √3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
  nlinarith [Real.abs_sin_le_one (s + π / 2)]

/-- The bands about the middle graphs avoid the cross and the basepoint. -/
theorem isBandFamily_graphBand (F : TriangleFrame S t) (hε : 0 < ε) (hε16 : ε < 1 / 16) :
    IsBandFamily (F.torus '' cross F.radius ∪ {F.base}) (graphBand F ε) := by
  have hG := F.isBandFamily_topBand (a := π / 2) (k := 1 / 2) (by norm_num) le_rfl
  have hb (p : ℝ × ℝ) (hp : |p.2| < 1) :
      |2 * ε * Real.sin (p.1 + π / 2) + 8 * (√3 * ε) * p.2| < 1 := by
    refine (abs_add_le _ _).trans_lt (lt_of_lt_of_le ?_ (abs_sin_add_le hε hε16 p.1))
    rw [abs_mul (8 * (√3 * ε)), abs_of_pos (by positivity : 0 < 8 * (√3 * ε))]
    have := mul_lt_mul_of_pos_left hp (by positivity : 0 < 8 * (√3 * ε))
    linarith
  exact ⟨fun i => isBand_shear (hG.isBand i) (v := fun s => 2 * ε * Real.sin (s + π / 2))
      (by fun_prop) (fun s => by simp [add_right_comm s]) (by positivity)
      (abs_sin_add_le hε hε16),
    fun i j p q hp hq h => hG.eq_of_apply_eq i j _ _ (hb p hp) (hb q hq) h,
    fun i p hp => hG.notMem i _ (hb p hp)⟩

variable [RiemannSurface S]

/-- The bands about the middle graphs are positive. -/
theorem isPositiveAt_graphBand (F : TriangleFrame S t) (hε : 0 < ε) (hε16 : ε < 1 / 16)
    (i : Fin t) : IsPositiveAt (graphBand F ε i) 0 := by
  have hG := F.isBandFamily_topBand (a := π / 2) (k := 1 / 2) (by norm_num) le_rfl
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).prodMk
    ((((Real.hasDerivAt_sin _).comp_hasFDerivAt ((0 : ℝ), (0 : ℝ))
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).add_const (π / 2))).const_mul
        (2 * ε)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).const_mul
          (8 * (√3 * ε))))
  refine ((hG.isBand i).isPositiveAt_comp hd.differentiableAt ?_ ?_).2
    (F.isPositiveAt_topBand (by norm_num) i)
  · simp [abs_of_pos hε]
    linarith
  · rw [hd.fderiv]
    simpa using hε

variable [Nonempty S] {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2)

omit [Nonempty S] in
include h hε16 hεr in
/-- **The table of the middle family and the third family** in bands about the middle graphs. -/
theorem exists_table_topSecond [CompactSpace S] :
    ∃ T : RegionTable (range ∘ F.middleSystem hε hε') (range ∘ F.longitudeSystem ε)
        (range fun _ : Fin 1 => F.base) (Fin t × Bool) ((Fin t × Bool) ⊕ Unit),
      (∀ c : Fin t × Bool, T.region c = bandLenses (graphBand F ε c.1) c.2) ∧
      (∀ c : Fin t × Bool,
        (T.crossing (.inl c) : S) = graphBand F ε c.1 (Isotopy.cornerAngle c.2, 0)) ∧
      (T.crossing (.inr ()) : S) = F.torus (3 / 10 * ε, 0) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hd := F.isSmoothEmbedding_middleSystem hε (by linarith) h.le_radius
  have hl := F.isSmoothEmbedding_longitudeSystem hε h.lt_half
  have hsmall : ∀ s, |ε * Real.sin s| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos hε]
    nlinarith [Real.abs_sin_le_one s, abs_nonneg (Real.sin s)]
  have hsmall' : ∀ s, |2 * ε * Real.sin (s - π / 3)| < 1 / 2 := fun s => by
    rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ε)]
    nlinarith [Real.abs_sin_le_one (s - π / 3), abs_nonneg (Real.sin (s - π / 3))]
  have hper : Periodic (fun s => 2 * ε * Real.sin (s - π / 3)) (2 * π) := fun s => by
    simp [show s + 2 * π - π / 3 = s - π / 3 + 2 * π by ring]
  have hsurj : Surjective fun u : ℝ => u + π / 2 := fun v => ⟨v - π / 2, by simp⟩
  obtain ⟨-, hq₂⟩ := F.torus_mem_middle hε hε'
  simp only [middleSystem, Fin.snoc_last] at hq₂
  rw [F.range_longitude_graph fun u => ⟨-1, by
    have := diagonalHeight_add_intCast (η := 1 / 8) (by norm_num) (by norm_num) hε hε' (3 / 10) u 1
    push_cast at this ⊢
    linarith⟩] at hq₂
  refine F.exists_lensTable_of_bands (Diag.isCurveFamily_of_isSmoothEmbedding hd
      (F.disjoint_middleSystem hε (by linarith) h.le_radius))
    (Diag.isCurveFamily_of_isSmoothEmbedding hl (F.disjoint_longitudeSystem hε h.lt_half))
    (h.crosses 2 3 (by decide))
    (fun k => ((hd k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun k => ((hl k).contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (f := fun s => ε * Real.sin s) (g := fun s => 2 * ε * Real.sin (s - π / 3))
    (fun s => by simp) hper hsmall hsmall' ?_ ?_ (F.circleSet_middleSystem hε hε')
    (F.circleSet_longitudeSystem ε) ((isClosed_graphGrid (contDiff_diagonalHeight _ _ hε hε'
      _).continuous).preimage continuous_swap)
    (fun z hz => (F.torus_mem_iff_graphGrid hε hε' h.le_radius hz).2)
    (fun z hz => exists_cell_swap (contDiff_diagonalHeight _ _ hε hε' _).continuous F.radius_lt hz)
    (q := F.torus (3 / 10 * ε, 0)) ⟨hq₂, ⟨_, rfl⟩⟩ (fun x hx => ?_)
    (isBandFamily_graphBand F hε hε16) (isPositiveAt_graphBand F hε hε16) (fun i => ?_)
    (fun i => ?_) fun i s y hy => ?_
  · exact range_subset_iff.2 fun u => ⟨_, diagonalHeight_mem_cross _ _ hε hε' (by norm_num)
      (by norm_num) hεr u, rfl⟩
  · exact range_subset_iff.2 fun u =>
      ⟨_, mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩), rfl⟩
  · rcases F.mem_middle_longitude hε h.lt_half h.le_radius hx with ⟨i, s, hs, rfl⟩ | rfl
    · refine Or.inl ⟨i, s, ?_, rfl⟩
      have h3 := longitudeGraph_sub_middleGraph ε s
      rw [Real.sin_sub_pi_div_two, hs, neg_zero, mul_zero] at h3
      linarith
    · exact Or.inr rfl
  · rw [← Surjective.range_comp hsurj fun s => F.band i (s, ε * Real.sin s)]
    refine congrArg range (funext fun u => ?_)
    simp only [graphBand, topBand, comp_apply]
    ring_nf
  · rw [← Surjective.range_comp hsurj fun s => F.band i (s, 2 * ε * Real.sin (s - π / 3))]
    refine congrArg range (funext fun u => ?_)
    have h3 := longitudeGraph_sub_middleGraph ε (u + π / 2)
    rw [add_sub_cancel_right] at h3
    simp only [graphBand, topBand, lensHeight, comp_apply]
    rw [show 2 * ε * Real.sin (u + π / 2 - π / 3) =
      ε * Real.sin (u + π / 2) + √3 * ε * Real.sin u by linarith]
    ring_nf
  · refine ⟨(s - π / 2, (y - ε * Real.sin s) / (4 * (√3 * ε))), ?_, ?_⟩
    · have h1 := abs_sub_left_of_mem_uIcc hy
      rw [longitudeGraph_sub_middleGraph, abs_mul, abs_of_pos (by positivity : 0 < √3 * ε)] at h1
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * (√3 * ε)), div_lt_iff₀ (by positivity)]
      have h2 : 0 < √3 * ε := by positivity
      nlinarith [Real.abs_sin_le_one (s - π / 2)]
    · simp only [graphBand, topBand, sub_add_cancel]
      congr 2
      have h2 : √3 * ε ≠ 0 := by positivity
      field_simp
      ring

variable (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  [Fact ((1 : ℝ≥0∞) ≤ 3)]

omit [Fact ((1 : ℝ≥0∞) ≤ 3)] in
include hε16 hεr in
/-- **The table of the last two families of the quadruple**, with the second top at the upper
corners. -/
theorem exists_lensTable_topSecond : ∃ T : RegionTable (range ∘ (F.quadruple h hS hc).curve 2)
      (range ∘ (F.quadruple h hS hc).curve 3) (range (F.quadruple h hS hc).w) (Fin t × Bool)
        ((Fin t × Bool) ⊕ Unit),
    (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
    (∀ j, T.quarter (.inr ()) j = none) ∧
    (∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
    ∀ x : (F.quadruple h hS hc).Generator 2 3, IsBandChoice T Sum.inl x.1 ∧
      (lowerCount T Sum.inl x.1 = 0 ↔ x = h.topSecond hS hc) := by
  have : CompactSpace S := hS.compactSpace
  have := hS.t2Space
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := exists_table_topSecond h hε16 hεr
  have hcr' (c : Fin t × Bool) : (T.crossing (.inl c) : S) = F.band c.1
      (Isotopy.cornerAngle c.2 + π / 2, ε * Real.sin (Isotopy.cornerAngle c.2 + π / 2)) := by
    rw [hcr, graphBand, topBand]
    ring_nf
  have hmiddle (c : Fin t × Bool) :
      (T.crossing (.inl c) : S) ∈ range (F.middleSystem hε hε' c.1.castSucc) := by
    rw [hcr']
    simp only [middleSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band c.1 (fun s => by simp) rfl
  have hlast : (T.crossing (.inr ()) : S) ∈ range (F.middleSystem hε hε' (Fin.last t)) :=
    hcq ▸ (F.torus_mem_middle hε hε').2
  have htop : F.topSecond ε = choiceTuple T fun _ => true := by
    simp [choiceTuple, topSecond, hcr', hcq, Isotopy.cornerAngle]
  refine ⟨T, hT, hT', fun c => hreg c ▸ ((isBandFamily_graphBand F hε hε16).isBand
    c.1).nonempty_homeomorph_closure_lenses c.2, fun x => ?_⟩
  obtain ⟨s, hs⟩ := exists_eq_choiceTuple T (a := range ∘ F.middleSystem hε hε')
    (fun k l hkl => (F.quadruple h hS hc).curve_disjoint 2 hkl) hmiddle hlast x.2
  exact ⟨hs ▸ isBandChoice_choiceTuple T s,
    (lowerCount_eq_zero_iff_of_eq_choiceTuple T ⟨s, hs⟩).trans
      ⟨fun e => Subtype.ext (e.trans htop.symm), fun e => e ▸ htop⟩⟩

include hε16 in
/-- The last two families of the quadruple have a top generator. -/
theorem hasTopClass_second (hadm : (F.quadruple h hS hc).IsAdmissible)
    (m : Fin (F.quadruple h hS hc).k) :
    FurtherProofs.FloerNaturality.HasTopClass ((F.quadruple h hS hc).pair 2 3 (by decide)) m :=
  hasTopClass_of_hasSubordinatePosition rfl (hadm.pair (by decide)) m
    (Published2.Links.SurgeryTriangle.isSurgeryQuadruple_quadruple h hS hc (by linarith)).2.1.2

include hε16 hεr in
/-- **The second top is the top generator** for generic paths. -/
theorem holdsForGenericPath_isTopGenerator_topSecond (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k) :
    (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      Δ.IsRegularPath 3 2 3 (by decide) J → IsTopGenerator (range ∘ (F.quadruple h hS hc).curve 2)
        (range ∘ (F.quadruple h hS hc).curve 3) ((F.quadruple h hS hc).w m) J
        (Finsupp.single (h.topSecond hS hc, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  obtain ⟨T, hT, hT', hcl, hx⟩ := exists_lensTable_topSecond h hε16 hεr hS hc
  obtain ⟨G, hG, hdense, hP⟩ := holdsForGenericPath_isTopGenerator Δ rfl hadm
    (hasTopClass_second h hε16 hS hc hadm m) T hT hT' (top := h.topSecond hS hc)
    (fun hn => Nat.succ_le_succ (Fin.pos_iff_nonempty.2 hn)) hcl (fun x => (hx x).1)
    fun x => (hx x).2
  exact ⟨G, hG, hdense, fun J hJ => (hP J hJ).2⟩

include hε16 hεr in
/-- **The second top is the top generator over the integers** for generic paths near the complex
structure. -/
theorem exists_nhds_isSignedTop_topSecond (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k) :
    ∃ V ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J => J ∈ V →
        Δ.IsRegularPath 3 2 3 (by decide) J ∧
          ∃ o₂, IsSignedTop Δ (by decide) m J (h.topSecond hS hc) o₂ := by
  obtain ⟨T, hT, hT', hcl, hx⟩ := exists_lensTable_topSecond h hε16 hεr hS hc
  exact exists_nhds_signedTop Δ (i := 0) (j := 2) (l := 3) (by decide) (by decide) (by decide) rfl m
    hadm (hasTopClass_second h hε16 hS hc hadm m) T hT hT'
    (fun hn => Nat.succ_le_succ (Fin.pos_iff_nonempty.2 hn)) hcl (fun x => (hx x).1)
    ((hx _).2.2 rfl) fun x => (hx x).2.1

end RefinedNotions.ClosedTwist
