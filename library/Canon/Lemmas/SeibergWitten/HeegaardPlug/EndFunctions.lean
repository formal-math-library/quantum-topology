/-
Functions near the ends of a surface which vanish where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FallFunction
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceRoom
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceAtRest

/-!
# Functions near the ends of a surface

The surface of a moving field meets the set where nothing moves only on the axes of the handles,
near the zeros of the field. So the functions that are one along the surface behind the pages, and
those that are one where the zeros are cut off, may be changed such that they vanish near this set.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.SolvableSurface.HasRoom.exists_functions`
-/

open Manifold Metric FurtherProofs.MonopoleKnot Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ} {H : Handle w d}
  {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℝ} {A : Set M} {μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {k m n : ℕ} {δ₁ η₁ : ℝ}
  {R : N.SolvableSurface he u G₁ G₂ k m n δ₁ η₁} {s : FineScale w d}

section Axes

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The axis of a ray in the flat coordinates. -/
private theorem toFun_axis {F' : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F'}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ l δ' : ℝ} (h : IsRayChart Z φ k σ μ l δ')
    (hσ : σ * σ = 1) (hμ : 0 < μ) (r : ℝ) :
    Z.toFun (σ * (μ * r), 0) = φ (spacePoint (r, 0)) := by
  have h1 : ((σ : ℂ) * (σ * (μ * r) : ℝ)) / μ = r := by
    rw [← Complex.ofReal_mul, ← mul_assoc, hσ, one_mul, ← Complex.ofReal_div,
      mul_div_cancel_left₀ _ hμ.ne']
  rw [h.toFun_eq]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_zero, zero_mul, add_zero,
    mul_zero, zero_div]
  rw [h1]

/-- The part of the axis of a ray in the closed flat region. -/
private theorem mem_closure_region {F' : M → Fin 3 → ℝ} {Z : VortexEnd.FlatChart he u F'}
    {φ : EuclideanSpace ℝ (Fin 3) → M} {k : ℝ → ℝ} {σ l δ' r : ℝ} (h : IsRayChart Z φ k σ μ l δ')
    (hσ : σ * σ = 1) (hμ : 0 < μ) (hδ' : 0 < δ') (hr : r ∈ Icc 0 l) (hl : 0 < l) :
    (σ * (μ * r), 0) ∈ closure Z.region := by
  have hcont : Continuous fun r : ℝ => ((σ * (μ * r), 0) : ℝ × ℂ) := by fun_prop
  rw [← closure_Ico hl.ne] at hr
  refine map_mem_closure (f := fun r : ℝ => ((σ * (μ * r), 0) : ℝ × ℂ)) hcont hr fun r hr => ?_
  rw [h.region_eq]
  refine ⟨?_, by simpa using mul_pos hμ hδ'⟩
  rw [← mul_assoc, hσ, one_mul]
  exact ⟨by nlinarith [hr.1], by gcongr; exact hr.2⟩

private theorem norm_spacePoint_axis {r : ℝ} (hr : 0 ≤ r) : ‖spacePoint (r, 0)‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, norm_spacePoint_sq, Complex.norm_real,
    Real.norm_of_nonneg hr]
  simp

/-- The axes of the rays do not meet. -/
private theorem axis_inj (hB : H.radius 0 < B) {i j : Fin g ⊕ Fin g} {r r' : ℝ}
    (hr : r ∈ Icc 0 (H.radius 0)) (hr' : r' ∈ Icc 0 (H.radius 0))
    (h : N.handle i (spacePoint (r, 0)) = N.handle j (spacePoint (r', 0))) : r = r' := by
  have habs {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) : |r| < B :=
    (abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt hB)
  have h4 := N.axis_mem_source i (habs hr)
  have h5 := N.axis_mem_source j (habs hr')
  obtain rfl | hij := eq_or_ne i j
  · rw [← norm_spacePoint_axis hr.1, (N.handle i).injOn h4 h5 h, norm_spacePoint_axis hr'.1]
  · exact (disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source h4))
      (.inl (h ▸ (N.handle j).map_source h5))).elim

end Axes

private theorem zeroSign_mul_self (j : Fin g ⊕ Fin g) : (zeroSign j * zeroSign j : ℝ) = 1 := by
  rcases zeroSign_eq j with h | h <;> rw [h] <;> norm_num

omit [T2Space M] [CompactSpace M] in
/-- **Something moves** at the outer points of the axes. -/
private theorem notMem_carrier (h : R.HasRoom s) (hμ : 0 < μ) (hB : H.radius 0 < B)
    (hs : 0 ≤ s.start) (hs' : 0 < s.room) (hrad : s.start + s.room + 3 / 2 ≤ H.radius 0)
    (hpos : ∀ r, s.start + s.room / 2 + 3 / 2 < r → 0 < H.speed r) (j : Fin g ⊕ Fin g) {r : ℝ}
    (hr : r ∈ Ioc (s.start + s.room / 2 + 3 / 2) (s.start + s.room + 3 / 2)) :
    N.handle j (spacePoint (r, 0)) ∉ R.still.carrier := by
  set l := s.start + s.room + 3 / 2 with hl
  have hj := h.isRayChart j
  have hσ := zeroSign_mul_self j
  have hcl {r : ℝ} (hr : r ∈ Ioc (s.start + s.room / 2 + 3 / 2) l) :
      (zeroSign j * (μ * r), 0) ∈ closure (R.still.chart j).region :=
    mem_closure_region hj hσ hμ (by norm_num) ⟨by linarith [hr.1], hr.2⟩ (by linarith)
  have hlen {r : ℝ} (hr : r ∈ Ioc (s.start + s.room / 2 + 3 / 2) l) :
      0 < (R.still.chart j).length (zeroSign j * (μ * r)) := by
    rw [hj.length_eq, ← mul_assoc, hσ, one_mul, mul_div_cancel_left₀ _ hμ.ne']
    exact hpos r hr.1
  obtain ⟨W, -, hW, hWs⟩ := h.exists_isOpen
  have hdom {r : ℝ} (hr : r ∈ Ioc (s.start + s.room / 2 + 3 / 2) l) :
      N.handle j (spacePoint (r, 0)) ∈ R.still.domain :=
    .inr (mem_iUnion.2 ⟨j, _, hcl hr, toFun_axis hj hσ hμ r⟩)
  -- still points are near the zeros
  have hends {r : ℝ} (hr : r ∈ Ioc (s.start + s.room / 2 + 3 / 2) l)
      (hc : N.handle j (spacePoint (r, 0)) ∈ R.still.carrier) :
      N.handle j (spacePoint (r, 0)) ∈ R.ends := by
    by_contra hV
    have hS := R.hasSurface
    obtain ⟨c, hc₀, h2⟩ := hS.exists_pos
    have h3 : R.σ 0 (N.handle j (spacePoint (r, 0))) = 0 := by
      rw [← toFun_axis hj hσ hμ] at hV ⊢
      exact hS.toIsContinued.eq_zero_of_mem_closure (fun t y => hc₀.trans_le (h2 t y))
        hS.dotProduct_self (hcl hr) (hlen hr) hV 0
    obtain h3 | ⟨i, t, -, h3⟩ := ((hS.isMovingSectionAt (0, _) hV).eventually_eq_zero_iff
      |>.self_of_nhds).1 h3
    · obtain ⟨i, r', hr', h4⟩ := hWs _ h3 (hW hc)
      have h5 := axis_inj hB ⟨hr'.1, by linarith [hr'.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩
        h4
      linarith [hr.1, hr'.2]
    · exact disjoint_left.1 (hS.disjoint_domain i) (.inr (hdom hr))
        ⟨(t, 0), show ‖(0 : ℂ)‖ < _ from norm_zero.trans_lt R.tube.radius_pos, h3.symm⟩
  -- the last point of the flat region
  have hlast : N.handle j (spacePoint (l, 0)) ∉ R.still.carrier := by
    intro hc
    have hl' : l ∈ Ioc (s.start + s.room / 2 + 3 / 2) l := ⟨by linarith, le_rfl⟩
    have h1 := (R.still.chart j).closure_subset (hcl hl')
    obtain ⟨i, hi⟩ := R.areCutoffs.exists_eventually_eq _ hc fun h2 =>
      R.still.notMem_core_of_mem_source h1 (hlen hl') (toFun_axis hj hσ hμ l ▸ interior_subset h2)
    obtain ⟨p, hp, hpy⟩ := R.areCutoffs.tsupport_subset i (subset_tsupport _ (by
      rw [Function.mem_support, hi.self_of_nhds]
      exact one_ne_zero))
    rw [← toFun_axis hj hσ hμ] at hpy
    have h2 := (R.still.chart i).closure_subset (subset_closure hp)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (R.still.disjoint hij) ⟨p, h2, hpy⟩ ⟨_, h1, rfl⟩
    obtain rfl := (R.still.chart i).isFlatLine.injOn h2 h1 hpy
    rw [hj.region_eq] at hp
    have h3 := hp.1.2
    rw [← mul_assoc, hσ, one_mul] at h3
    exact lt_irrefl _ h3
  -- the points between
  intro hc
  have hpre : IsPreconnected ((fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc r l) :=
    isPreconnected_Icc.image _ fun t ht => (N.continuousAt_axis j (by
      rw [abs_of_nonneg] <;> linarith [hr.1, ht.1, ht.2])).continuousWithinAt
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hpre R.ends (interior R.still.carrier)ᶜ
    R.hasSurface.isClosed isOpen_interior.isClosed_compl (by
      rintro _ ⟨t, ht, rfl⟩
      by_cases h1 : N.handle j (spacePoint (t, 0)) ∈ R.still.carrier
      exacts [.inl (hends ⟨hr.1.trans_le ht.1, ht.2⟩ h1), .inr fun h2 => h1 (interior_subset h2)])
    ⟨_, ⟨r, ⟨le_rfl, hr.2⟩, rfl⟩, hends hr hc⟩
    ⟨_, ⟨l, ⟨hr.2, le_rfl⟩, rfl⟩, fun h1 => hlast (interior_subset h1)⟩
  exact hy' (R.hasSurface.subset_interior hy)

/-- **Functions near the ends of a surface**, and a neighbourhood `W` of the set where nothing
moves, on which they vanish. Near the ray of the handle `j` the function that cuts off the zero
falls only where `ψ j` is positive. Near the surface `θ'` agrees with `θ`. -/
theorem AlignedField.SolvableSurface.HasRoom.exists_functions (h : R.HasRoom s) {a₁' b₁' : ℝ}
    (hH : s.handle.IsRaised H a₁' b₁') (hs : 156 ≤ s.room) (hμ : 0 < μ) (hB : H.radius 0 < B)
    {η₀ : ℝ} (hη : 2 * η₁ ≤ η₀) {θ : M → ℝ} {x' r' : ℝ}
    (hθ : N.IsEdgeFunction x' (s.right + s.room / 4) r' θ) :
    ∃ (W O : Set M) (ψ : Fin g ⊕ Fin g → M → ℝ) (θ' : M → ℝ),
      -- the neighbourhoods
      IsOpen W ∧ R.still.carrier ⊆ W ∧ (∀ p ∈ R.surface, p.2 ∈ W →
        ∃ j, ∃ r ∈ Icc 0 (s.start + s.room / 2 + 3 / 2), N.handle j (spacePoint (r, 0)) = p.2) ∧
      IsOpen O ∧ closure (Prod.snd '' R.surface) ⊆ O ∧
      -- the functions on the rays
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (ψ j) ∧ (∀ y, ψ j y ∈ Icc 0 1) ∧
        tsupport (ψ j) ⊆ (R.still.chart j).toFun '' (R.still.chart j).source ∧
        ∃ c > 0, ∀ p ∈ (R.still.chart j).region,
          (R.still.chart j).toFun p ∈ tsupport (R.cutoff j) →
            |(R.still.chart j).length p.1| ≤ 4 * μ * ‖(R.still.chart j).rate‖ ∧
            (‖p.2‖ < c → 0 < (R.still.chart j).length p.1 → ∀ i,
              |frameDeriv e i (R.cutoff j) ((R.still.chart j).toFun p)| ≤
                η₀ / (4 * μ) * ψ j ((R.still.chart j).toFun p))) ∧
      (∀ y, ∑ j, ψ j y ≠ 0 → ∃ j, ∃ p ∈ closedBall 0 (H.radius 0),
        p 0 ∈ Icc (s.start + 5 * s.room / 8 + 4) (s.right + 3 * s.room / 4 - 4) ∧
          N.handle j p = y) ∧
      -- the function at the edges
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ θ' ∧ (∀ y, θ' y ∈ Icc 0 1) ∧ (∀ y, θ' y ≠ 0 → θ y ≠ 0) ∧
      EqOn θ' θ O ∧ ∀ y ∈ W, ∑ j, ψ j y = 0 ∧ θ' y = 0 := by
  have hl := s.hasLongRay
  have h1 := hl.one_le
  have h2 := hl.add_le
  have h3 := hl.lt
  have hrad : s.right + s.room + 1 ≤ H.radius 0 := by
    have h4 := H.tubeLength_le_core.trans (H.le_radius 0 le_rfl)
    have h5 := hl.add_le_tubeLength
    rw [← hH.tubeLength_eq] at h5
    linarith
  set r₀ := s.start + 5 * s.room / 8 + 4 with hr₀
  set l := s.start + s.room + 3 / 2 with hl'
  have hspeed (r : ℝ) (hr : s.start + s.room / 2 + 3 / 2 < r) : H.speed r = 1 := by
    rw [hH.speed_eq]
    exact hl.speed_eq _ (by linarith)
  -- the functions where the cut-off functions fall
  have hψ (j : Fin g ⊕ Fin g) := (h.isRayChart j).exists_fallFunction (zeroSign_eq j) hμ (r₀ := r₀)
    (by linarith) (by linarith) (by linarith) (hspeed _ (by linarith))
    (R.areCutoffs.tsupport_subset j) (h.cutoff_eq_one j) (R.areCutoffs.exists_slow j)
  choose ψ hψ hψI hψs c₀ hc₀ hψc using hψ
  -- the axes
  have habs {r : ℝ} (hr : r ∈ Icc 0 (H.radius 0)) : |r| < B :=
    (abs_of_nonneg hr.1).trans_lt (hr.2.trans_lt hB)
  let ray (r r' : ℝ) : Set M := ⋃ j, (fun r : ℝ => N.handle j (spacePoint (r, 0))) '' Icc r r'
  have hray {r r' : ℝ} (hr : 0 ≤ r) (hr' : r' ≤ H.radius 0) : IsClosed (ray r r') :=
    isClosed_iUnion_of_finite fun j => (isCompact_Icc.image_of_continuousOn fun t ht =>
      (N.continuousAt_axis j (habs ⟨hr.trans ht.1, ht.2.trans hr'⟩)).continuousWithinAt).isClosed
  -- the surface near the still set
  obtain ⟨W, hWo, hW, hWs⟩ := h.exists_isOpen
  replace hWs : W ∩ Prod.snd '' R.surface ⊆ ray 0 (s.start + s.room / 2 + 3 / 2) := by
    rintro _ ⟨hp, p, hps, rfl⟩
    exact mem_iUnion.2 (hWs p hps hp)
  let V : Set M := ⋃ j, N.handle j '' ball 0 (s.right + s.room / 4)
  have hV : IsOpen V := isOpen_iUnion fun j => (N.handle j).isOpen_image_of_subset_source
    isOpen_ball (by rw [(N.isScaled j).source_eq]; exact ball_subset_ball (by linarith))
  have hdisj : Disjoint R.still.carrier (closure (Prod.snd '' R.surface) \ V ∪ ray r₀ l) := by
    refine disjoint_left.2 fun y hy h4 => ?_
    obtain ⟨h4, h5⟩ | h4 := h4
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 (closure_minimal hWs (hray le_rfl (by linarith))
        (hWo.inter_closure ⟨hW hy, h4⟩))
      refine h5 (mem_iUnion.2 ⟨j, _, ?_, rfl⟩)
      rw [mem_ball_zero_iff, norm_spacePoint_axis hr.1]
      linarith [hr.2]
    · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 h4
      exact notMem_carrier h hμ hB (by linarith) (by linarith) (by linarith)
        (fun r hr => zero_lt_one.trans_eq (hspeed r hr).symm) j ⟨by linarith [hr.1], hr.2⟩ hy
  obtain ⟨χ, h0, h1', hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    R.still.isClosed_carrier ((isClosed_closure.sdiff hV).union
      (hray (by linarith) (by linarith))) hdisj
  rw [Filter.Eventually, ← subset_interior_iff_mem_nhdsSet] at h0 h1'
  have hone {y : M} (hy : y ∈ interior {y | χ y = 1}) : χ y = 1 :=
    interior_subset (s := {y | χ y = 1}) hy
  have hmul {f : M → ℝ} (hf : ∀ y, f y ∈ Icc (0 : ℝ) 1) (y : M) : χ y * f y ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hχ y).1 (hf y).1, mul_le_one₀ (hχ y).2 (hf y).1 (hf y).2⟩
  have hbox (j : Fin g ⊕ Fin g) :
      rayBox (zeroSign j) μ r₀ l (1 / 8) ⊆ (R.still.chart j).region := fun p hp => by
    rw [(h.isRayChart j).region_eq]
    exact ⟨⟨by nlinarith [hp.1.1], hp.1.2⟩, hp.2⟩
  have hrs (j : Fin g ⊕ Fin g) : (R.still.chart j).region ⊆ (R.still.chart j).source :=
    subset_closure.trans (R.still.chart j).closure_subset
  refine ⟨W ∩ interior {y | χ y = 0}, interior {y | χ y = 1} ∪ V, fun j y => χ y * ψ j y,
    fun y => χ y * θ y, hWo.inter isOpen_interior, subset_inter hW h0, fun p hp hpW => mem_iUnion.1
      (hWs ⟨hpW.1, p, hp, rfl⟩), isOpen_interior.union hV, fun y hy => ?_, fun j =>
    ⟨χ.contMDiff.mul (hψ j), hmul (hψI j), (tsupport_mul_subset_right.trans (hψs j)).trans
      (image_mono ((hbox j).trans (hrs j))), ?_⟩, fun y hy => ?_, χ.contMDiff.mul hθ.contMDiff,
    hmul hθ.mem_Icc, fun y hy => right_ne_zero_of_mul hy, fun y hy => ?_, fun y hy => ?_⟩
  · by_cases h4 : y ∈ V
    exacts [.inr h4, .inl (h1' (.inl ⟨hy, h4⟩))]
  · set Z := R.still.chart j
    have hZ := h.isRayChart j
    have hf := Z.isFlatLine.isFlatRegion
    have hcont : Continuous fun r : ℝ => ((zeroSign j * (μ * r), 0) : ℝ × ℂ) := by fun_prop
    obtain ⟨δ', hδ', hthick⟩ := (isCompact_Icc.image hcont).exists_thickening_subset_open
      (hf.contMDiffOn.continuousOn.isOpen_inter_preimage hf.isOpen
        (isOpen_interior (s := {y | χ y = 1}))) (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨Z.closure_subset (mem_closure_region hZ (zeroSign_mul_self j) hμ (by norm_num)
        ⟨by linarith [hr.1], hr.2⟩ (by linarith)), h1' (.inr (mem_iUnion.2 ⟨j, r, hr,
          (toFun_axis hZ (zeroSign_mul_self j) hμ r).symm⟩))⟩)
    refine ⟨min (c₀ j) δ', lt_min (hc₀ j) hδ', fun p hp hpb =>
      ⟨(hψc j p hp hpb).1.trans (by gcongr; norm_num), fun hp2 hp1 i => ?_⟩⟩
    have h4 : χ (Z.toFun p) * ψ j (Z.toFun p) = ψ j (Z.toFun p) := by
      by_cases h5 : ψ j (Z.toFun p) = 0
      · rw [h5, mul_zero]
      · obtain ⟨p', hp', h6⟩ := hψs j (subset_tsupport _ h5)
        obtain rfl := Z.isFlatLine.injOn (hrs j (hbox j hp')) (hrs j hp) h6
        have h7 : p' ∈ thickening δ' ((fun r : ℝ => ((zeroSign j * (μ * r), 0) : ℝ × ℂ)) ''
            Icc r₀ l) := by
          refine mem_thickening_iff.2 ⟨_, ⟨zeroSign j * p'.1 / μ, ⟨((lt_div_iff₀' hμ).2 hp'.1.1).le,
            ((div_lt_iff₀' hμ).2 hp'.1.2).le⟩, rfl⟩, ?_⟩
          simp only
          rw [mul_div_cancel₀ _ hμ.ne', ← mul_assoc, zeroSign_mul_self, one_mul]
          simpa [Prod.dist_eq] using hp2.trans_le (min_le_right _ _)
        rw [hone (hthick h7).2, one_mul]
    rw [show (fun j y => χ y * ψ j y) j (Z.toFun p) = ψ j (Z.toFun p) from h4]
    refine ((hψc j p hp hpb).2 (hp2.trans_le (min_le_left _ _)) hp1 i).trans
      (mul_le_mul_of_nonneg_right ?_ (hψI j _).1)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨p, hp, rfl⟩ := hψs j (subset_tsupport _ (right_ne_zero_of_mul hj))
    have h4 : zeroSign j * p.1 / μ ∈ Ioo r₀ l :=
      ⟨(lt_div_iff₀' hμ).2 hp.1.1, (div_lt_iff₀' hμ).2 hp.1.2⟩
    have h5 : ‖p.2‖ / μ < 1 / 8 := (div_lt_iff₀' hμ).2 hp.2
    refine ⟨j, _, ?_, ?_, ((h.isRayChart j).toFun_eq p).symm⟩
    · have h6 : ‖((zeroSign j * p.1 + p.2.re * Complex.I) / μ : ℂ)‖ ^ 2 +
          (zeroSign j * p.2.im / μ) ^ 2 = (zeroSign j * p.1 / μ) ^ 2 + (‖p.2‖ / μ) ^ 2 := by
        rw [← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_div, Complex.normSq_add_mul_I,
          Complex.normSq_ofReal, div_pow ‖p.2‖, Complex.sq_norm, Complex.normSq_apply]
        field_simp
        linear_combination p.2.im ^ 2 * zeroSign_mul_self j
      rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) (by linarith), norm_spacePoint_sq,
        h6]
      have h7 : 0 ≤ ‖p.2‖ / μ := by positivity
      nlinarith [h4.1, h4.2]
    · change ((zeroSign j * p.1 + p.2.re * Complex.I) / μ : ℂ).re ∈ Icc _ _
      rw [show ((zeroSign j * p.1 + p.2.re * Complex.I) / μ : ℂ).re = zeroSign j * p.1 / μ by simp]
      exact ⟨h4.1.le, by linarith [h4.2]⟩
  · obtain hy | hy := hy
    · simp [hone hy]
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hy
      simp [hθ.ball_eq (ball_subset_closedBall hp)]
  · have h4 : χ y = 0 := interior_subset (s := {y | χ y = 0}) hy.2
    simp [h4]

end SeibergWitten.HeegaardPlug
