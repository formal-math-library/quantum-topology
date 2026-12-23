/-
Transverse measured foliations and pairs given by natural coordinates.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.OfMeasured

/-!
# Transverse measured foliations and natural coordinates

Two measured foliations of a closed surface with marked points, given by Borel measures on the
transverse arcs, are transverse exactly when they are the two foliations of a pair given by natural
coordinates. They determine the natural coordinates up to signs and constants.

## Main results

* `Surface.isTransverseTo_iff_exists_transverseMeasuredFoliations`: the comparison.
* `Surface.TransverseMeasuredFoliations.exists_eq_of_isCarriedTo`: natural coordinates are unique.
-/

open Filter Manifold Set Topology

namespace Surface

section Carried

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F F' G G' : MeasuredFoliation P} {c : ℝ}

/-- Measured foliations with the same leaves have the same functions with the leaves as level
sets. -/
theorem MeasuredFoliation.IsCarriedTo.hasLevels (h : F.IsCarriedTo F' (.refl S) c) {Y : S → ℝ}
    {x : S} (hY : F.HasLevels Y x) : F'.HasLevels Y x := by
  obtain ⟨e, he, hx⟩ := F.exists_chart x hY.1
  refine ⟨fun hs => hY.1 ?_, fun e' he' hx' => ?_⟩
  · rw [← h.image_singular] at hs
    simpa using hs
  · exact (h.sameLevels e he e' he' x hx hx').symm.trans (hY.2 e he hx)

/-- Measured foliations with the same leaves have the same numbers of prongs. -/
theorem MeasuredFoliation.IsCarriedTo.hasProngs [T1Space S] (h : F.IsCarriedTo F' (.refl S) c)
    {q : S} {k : ℕ} (hk : F.HasProngs q k) : F'.HasProngs q k := by
  refine hk.map (φ := .refl S) ?_
  filter_upwards [nhdsNE_le_cofinite q F.finite_singular.compl_mem_cofinite] with x hx
  obtain ⟨e, he, hxe⟩ := F.exists_chart x hx
  have hl := SingularFoliation.hasLevels_im he hxe
  exact ⟨fun w => (e w).im, hl, h.hasLevels hl⟩

/-- Whether two measured foliations are transverse depends only on their leaves. -/
theorem SingularFoliation.IsTransverseTo.of_isCarriedTo [T1Space S]
    (h : F.IsTransverseTo G.toSingularFoliation) {d : ℝ} (hF : F.IsCarriedTo F' (.refl S) c)
    (hG : G.IsCarriedTo G' (.refl S) d) : F'.IsTransverseTo G'.toSingularFoliation where
  singular_eq := by
    rw [← hF.image_singular, ← hG.image_singular, h.singular_eq]
  exists_hasProngs q hq := by
    rw [← hF.image_singular] at hq
    obtain ⟨k, hk, hk'⟩ := h.exists_hasProngs q (by simpa using hq)
    exact ⟨k, hF.hasProngs hk, hG.hasProngs hk'⟩
  exists_chart x hx := by
    rw [← hF.image_singular] at hx
    obtain ⟨e, hxe, he, he'⟩ := h.exists_chart x (by simpa using hx)
    exact ⟨e, hxe, hF.hasLevels he, hG.hasLevels he'⟩

end Carried

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

namespace TransverseMeasuredFoliations

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] [IsManifold (𝓡 2) 1 Sbar] [T2Space Sbar]
  (o : Manifold.Orientation (𝓡 2) Sbar) {F G : MeasuredFoliation (range ι)ᶜ}

/-- The natural charts of two transverse measured foliations are natural coordinates of their
pair. -/
theorem mem_naturalCharts_ofMeasured (hι : IsOpenEmbedding ι) (hP : (range ι)ᶜ.Finite)
    (h : F.IsTransverseTo G.toSingularFoliation) {N : OpenPartialHomeomorph Sbar ℂ}
    (hN : IsNaturalChart o F G N) : N ∈ (ofMeasured o hι hP h).naturalCharts := by
  rintro e ⟨N', hN', he, heN'⟩ x hx hxN
  obtain ⟨σ, c, hc⟩ := hN'.exists_eq hN (he hx) hxN
  exact ⟨σ, c, (hι.continuous.continuousAt.eventually hc).mono fun w hw => by rw [hw, heN']⟩

/-- The two foliations of the pair of two transverse measured foliations are the given ones. -/
theorem isCarriedTo_ofMeasured (hι : IsOpenEmbedding ι) (hP : (range ι)ᶜ.Finite)
    (h : F.IsTransverseTo G.toSingularFoliation) :
    (ofMeasured o hι hP h).measured.IsCarriedTo F (.refl Sbar) 1 ∧
      (ofMeasured o hι hP h).rotate.measured.IsCarriedTo G (.refl Sbar) 1 := by
  have key : ∀ x ∉ F.singular, ∃ N, IsNaturalChart o F G N ∧ x ∈ N.source ∧
      N ∈ (ofMeasured o hι hP h).naturalCharts := fun x hx => by
    obtain ⟨N, hN, hxN⟩ := exists_isNaturalChart o h hx
    exact ⟨N, hN, hxN, mem_naturalCharts_ofMeasured o hι hP h hN⟩
  constructor
  · refine MeasuredFoliation.isCarriedTo_of_isHeight one_pos F.finite_singular fun x hx => ?_
    obtain ⟨N, hN, hxN, hN'⟩ := key x hx
    refine ⟨fun w => (N w).im, hN.isHeight_im x hxN, ?_⟩
    simp only [one_mul]
    exact MeasuredFoliation.isHeight_ofHeights hN' hxN
  · refine MeasuredFoliation.isCarriedTo_of_isHeight one_pos F.finite_singular fun x hx => ?_
    obtain ⟨N, hN, hxN, hN'⟩ := key x hx
    refine ⟨fun w => (N w).re, hN.isHeight_re x hxN, ?_⟩
    have h' : (ofMeasured o hι hP h).rotate.measured.IsHeight (fun w => (turn N w).im) x :=
      MeasuredFoliation.isHeight_ofHeights (turn_mem_rotate hN') hxN
    simp only [turn_apply, Complex.I_mul_im] at h'
    simp only [one_mul]
    exact h'

end TransverseMeasuredFoliations

/-- Natural coordinates of two pairs with the same horizontal measured foliation have the same
imaginary parts up to a sign and a constant. -/
theorem TransverseMeasuredFoliations.exists_eq_im_of_isCarriedTo
    {T T' : TransverseMeasuredFoliations ι}
    (h : T.measured.IsCarriedTo T'.measured (.refl Sbar) 1) {e e' : OpenPartialHomeomorph S ℂ}
    (he : e ∈ T.charts) (he' : e' ∈ T'.charts) {x : S} (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ∃ (τ : ℤˣ) (b : ℝ), ∀ᶠ w in 𝓝 x, (e' w).im = (τ : ℤ) * (e w).im + b := by
  have h1 : T.measured.IsHeight _ (ι x) := MeasuredFoliation.isHeight_ofHeights
    (lift_mem_naturalCharts he) (mem_image_of_mem ι hx)
  have h2 : T'.measured.IsHeight _ (ι x) := MeasuredFoliation.isHeight_ofHeights
    (lift_mem_naturalCharts he') (mem_image_of_mem ι hx')
  obtain ⟨τ, b, hb⟩ := h1.exists_eq (h.isHeight one_pos h2)
  refine ⟨τ, b, (T.eventually_nhds_iff.1 hb).mono fun w hw => ?_⟩
  simpa only [one_mul, Homeomorph.refl_apply, id, OpenPartialHomeomorph.lift_openEmbedding_apply]
    using hw

/-- **Natural coordinates are unique.** Two pairs with the same horizontal and the same vertical
measured foliation have the same natural coordinates up to signs and constants. -/
theorem TransverseMeasuredFoliations.exists_eq_of_isCarriedTo
    {T T' : TransverseMeasuredFoliations ι}
    (hF : T.measured.IsCarriedTo T'.measured (.refl Sbar) 1)
    (hG : T.rotate.measured.IsCarriedTo T'.rotate.measured (.refl Sbar) 1)
    {e e' : OpenPartialHomeomorph S ℂ} (he : e ∈ T.charts) (he' : e' ∈ T'.charts) {x : S}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) : ∃ (σ τ : ℤˣ) (a b : ℝ), ∀ᶠ w in 𝓝 x,
      (e' w).re = (σ : ℤ) * (e w).re + a ∧ (e' w).im = (τ : ℤ) * (e w).im + b := by
  obtain ⟨τ, b, hb⟩ := exists_eq_im_of_isCarriedTo hF he he' hx hx'
  obtain ⟨σ, a, ha⟩ := exists_eq_im_of_isCarriedTo hG (mem_image_of_mem turn he)
    (mem_image_of_mem turn he') hx hx'
  refine ⟨σ, τ, a, b, (ha.and hb).mono fun w hw => ⟨?_, hw.2⟩⟩
  simpa only [turn_apply, Complex.I_mul_im] using hw.1

/-- **Transverse pairs in terms of two measured foliations.** Two measured foliations of a closed
surface with marked points, given by Borel measures on the transverse arcs, are transverse exactly
when some pair given by natural coordinates has the one as its horizontal and the other as its
vertical foliation, with the same leaves and the same measures. -/
theorem isTransverseTo_iff_exists_transverseMeasuredFoliations {g n : ℕ}
    (hι : IsPuncturedSurface ι g n) {F G : MeasuredFoliation (range ι)ᶜ} :
    F.IsTransverseTo G.toSingularFoliation ↔ ∃ T : TransverseMeasuredFoliations ι,
      T.measured.IsCarriedTo F (.refl Sbar) 1 ∧
        T.rotate.measured.IsCarriedTo G (.refl Sbar) 1 := by
  refine ⟨fun h => ?_, fun ⟨T, hF, hG⟩ => ?_⟩
  · obtain ⟨e⟩ := FurtherTheory.nonempty_homeomorph_standard hι.1
    have := e.symm.t2Space
    obtain ⟨_, _, o, -⟩ := e.exists_orientation_pullback (standardOrientation g)
    exact ⟨_, TransverseMeasuredFoliations.isCarriedTo_ofMeasured o hι.2.1 hι.2.2.1 h⟩
  · have := T.t2Space
    exact SingularFoliation.IsTransverseTo.of_isCarriedTo (F := T.measured)
      (G := T.rotate.measured) T.isTransverseTo_rotate hF hG

end Surface
