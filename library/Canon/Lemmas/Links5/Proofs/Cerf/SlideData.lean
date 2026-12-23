/-
The chart about the band of an official handle slide.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.Isotopies
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Links5.Proofs.Cerf.SlideChart
import Canon.Lemmas.Links5.Proofs.Cerf.SquareChart
import Canon.Published5.Cerf.HandleMove

/-!
# The chart of a handle slide

The middle slice of the thickened square of a handle slide of attaching links has a chart of the
level about it in which the slide is read on the nodes of the proof.

## Main results

* `Links5.Cerf.isSlideChart_of_square`: the chart for tubes in a level.
* `Links5.Cerf.exists_isSlideChart`: the chart for attaching links.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

section Tubes

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {h : M → ℝ} {m : ℕ} {T : Fin m → ℝ × ℂ → M}

/-- **The chart about the thickened square of a slide.**  The parallels of the tube `U i` at the
small real numbers run over parallels of two tubes and over slices of the square. -/
theorem isSlideChart_of_square (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    {i j : Fin m} (hij : i ≠ j) {U : Fin m → ℝ × ℂ → M} (hU : IsTubeSystem {x | h x = 0} U)
    {β : ℝ × ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 1 / 2)
    (hβ : IsLevelChart h β (squareBox (1 / 2) δ))
    (hq : ∀ q ∈ squareBox (1 / 2) δ,
      (q.2.1 = 0 → ∃ t : ℝ, β q = T i (t, q.1)) ∧
      (q.2.1 = 1 → ∃ t : ℝ, β q = T j (t, (2 + q.1) / 3)) ∧
      (∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T i (t, u) → q.2.1 = 0) ∧
      (∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, β q = T j (t, u) → q.2.1 = 1) ∧
      ∀ k, k ≠ i → k ≠ j → ∀ t : ℝ, β q ≠ T k (t, 0))
    -- the thickened square
    {b : ℝ × ℝ × ℝ → M} (hb : ContinuousOn b (Icc 0 1)) (hβb : EqOn β b (Icc 0 1))
    (hbi : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, b p = T i (t, (1 / 2 : ℝ)) → p.1 = 1 / 2)
    (hbj : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, b p = T j (t, (5 / 6 : ℝ)) → p.1 = 1 / 2)
    -- the parallels of the new core
    (hUw : ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ t : ℝ,
      (∃ s : ℝ, U i (t, w) = T i (s, (1 / 2 + w : ℝ))) ∨
      (∃ x ∈ Icc (0 : ℝ × ℝ) 1, U i (t, w) = b (1 / 2 + w, x)) ∨
      ∃ s : ℝ, U i (t, w) = T j (s, (5 / 6 + w / 3 : ℝ)))
    (hUi : ∀ s : ℝ, (∃ t : ℝ, U i (t, 0) = T i (s, (1 / 2 : ℝ))) ∨
      ∃ τ ∈ Ioo (0 : ℝ) 1, T i (s, (1 / 2 : ℝ)) = b (1 / 2, 0, τ))
    (hUj : ∀ s : ℝ, (∃ t : ℝ, U i (t, 0) = T j (s, (5 / 6 : ℝ))) ∨
      ∃ τ ∈ Ioo (0 : ℝ) 1, T j (s, (5 / 6 : ℝ)) = b (1 / 2, 1, τ))
    (hUb : ∀ t : ℝ, ∀ τ ∈ Ioo (0 : ℝ) 1,
      U i (t, 0) ≠ b (1 / 2, 0, τ) ∧ U i (t, 0) ≠ b (1 / 2, 1, τ)) :
    IsSlideChart h T i j (U i) β δ := by
  have hplate : ∀ x ∈ Icc (0 : ℝ × ℝ) 1, ((1 / 2, x) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    fun x hx => ⟨⟨by norm_num, hx.1⟩, by norm_num, hx.2⟩
  have hcube : ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ x ∈ Icc (0 : ℝ × ℝ) 1,
      ((1 / 2 + w, x) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun w hw x hx =>
    ⟨⟨show 0 ≤ 1 / 2 + w by linarith [hw.1], hx.1⟩, show 1 / 2 + w ≤ 1 by linarith [hw.2], hx.2⟩
  have hside : ∀ s ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, ((s, τ) : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun s hs τ hτ => ⟨⟨hs.1, hτ.1.le⟩, hs.2, hτ.2.le⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw0 : (0 : ℝ) ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by norm_num
  have hUs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ (U i) := contMDiff_prod_iff.1 (hU.contMDiff i)
  have hι : ∀ t : ℝ, Tendsto (fun p : ℝ × ℝ => ((p.1, (p.2 : ℂ)) : ℝ × ℂ)) (𝓝 (t, 0)) (𝓝 (t, 0)) :=
    fun t => (continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)).tendsto' _ _
      (by simp)
  have hsmall : ∀ t : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), p.2 ∈ Icc (-1 / 2 : ℝ) (1 / 2) := fun t =>
    continuous_snd.continuousAt.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  -- near a point of the new core off a compact set the parallels are off this set
  have hoff : ∀ (t : ℝ) {K : Set M}, IsCompact K → U i (t, 0) ∉ K →
      ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), U i (p.1, p.2) ∉ K := fun t K hK ht =>
    (hι t).eventually (hUs.continuous.continuousAt.eventually
      (hK.isClosed.isOpen_compl.eventually_mem ht))
  have hpar : ∀ k, IsCompact (T k '' (univ ×ˢ (Complex.ofReal '' Icc (0 : ℝ) 1))) := fun k =>
    isCompact_image_tube hT k (isCompact_Icc.image Complex.continuous_ofReal)
  have hbK : IsCompact (b '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hb
  refine ⟨hδ, hδ2, hβ.contMDiffOn, hβ.injOn, hβ.mfderiv_injective, hβ.level, fun q h => (hq q h).1,
    fun q h => (hq q h).2.1, fun q h => (hq q h).2.2.1, fun q h => (hq q h).2.2.2.1,
    fun q h => (hq q h).2.2.2.2, fun t => ?_, fun s => ?_, fun s => ?_, fun t τ hτ => ?_,
    fun t x hx e => ?_, fun t s e hn => ?_, fun t s e hn => ?_⟩
  · have := hUw 0 hw0 t
    simp only [Complex.ofReal_zero, add_zero, zero_div] at this
    exact this.imp_right (Or.imp_left fun ⟨x, hx, e⟩ => ⟨x, hx, e.trans (hβb (hplate x hx)).symm⟩)
  · exact (hUi s).imp_right fun ⟨τ, hτ, e⟩ =>
      ⟨τ, hτ, e.trans (hβb (hplate _ (hside 0 h0 τ hτ))).symm⟩
  · exact (hUj s).imp_right fun ⟨τ, hτ, e⟩ =>
      ⟨τ, hτ, e.trans (hβb (hplate _ (hside 1 h1 τ hτ))).symm⟩
  · rw [hβb (hplate _ (hside 0 h0 τ hτ)), hβb (hplate _ (hside 1 h1 τ hτ))]
    exact hUb t τ hτ
  · obtain ⟨c, hc0, hc⟩ := hβ.exists_coord hh hreg (by simp) hx (Eventually.of_forall fun p =>
      ⟨hUs p, hU.mem i p⟩) e
    have hcs := hc.self_of_nhds.1.differentiableAt (by simp)
    have hd := mfderiv_eq_of_coord ((hβ.eventually hx).self_of_nhds.1.mdifferentiableAt (by simp))
      hcs hc0 (hc.mono fun p hp => hp.2.2)
    -- the depth of the parallel at `w` is `1 / 2 + w`
    have hdepth : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), (c (p.1, p.2)).1 = 1 / 2 + p.2 := by
      have hpδ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, 0), p.2 ∈ Ioo (-δ) δ :=
        continuous_snd.continuousAt.eventually (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
      filter_upwards [hsmall t, (hι t).eventually hc, hpδ] with p hp ⟨_, hcp, hβp⟩ hpδ
      obtain ⟨q1, q2, q3, q4, -⟩ := hq _ hcp
      rcases hUw p.2 hp p.1 with ⟨s, e'⟩ | ⟨x', hx', e'⟩ | ⟨s, e'⟩
      · obtain ⟨t', ht'⟩ := q1 (q3 s _ ⟨by linarith [hp.1], by linarith [hp.2]⟩ (hβp.trans e'))
        exact Complex.ofReal_injective
          (hT.injective i i _ _ _ _ (ht'.symm.trans (hβp.trans e'))).2.1
      · have hbox : ((1 / 2 + p.2, x') : ℝ × ℝ × ℝ) ∈ squareBox (1 / 2) δ :=
          ⟨⟨by linarith [hpδ.1], by linarith [hpδ.2]⟩,
            ⟨(neg_lt_zero.2 hδ).trans_le hx'.1.1, hx'.2.1.trans_lt (lt_add_of_pos_right _ hδ)⟩,
            (neg_lt_zero.2 hδ).trans_le hx'.1.2, hx'.2.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
        exact congrArg Prod.fst (hβ.injOn hcp hbox
          (hβp.trans (e'.trans (hβb (hcube _ hp x' hx')).symm)))
      · obtain ⟨t', ht'⟩ := q2 (q4 s _ ⟨by linarith [hp.1], by linarith [hp.2]⟩ (hβp.trans e'))
        have h4 : (((2 + (c (p.1, p.2)).1) / 3 : ℝ) : ℂ) = ((5 / 6 + p.2 / 3 : ℝ) : ℂ) := by
          rw [← (hT.injective j j _ _ _ _ (ht'.symm.trans (hβp.trans e'))).2.1]
          simp
        linarith [Complex.ofReal_injective h4]
    refine ⟨fderiv ℝ c (t, 0) (0, 1), ?_, ?_⟩
    · have e0 : HasDerivAt (fun x : ℝ => ((t, (x : ℂ)) : ℝ × ℂ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) t).prodMk
          (by simpa only [id, Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
      have e1 : HasDerivAt (fun x : ℝ => (c (t, x)).1) (fderiv ℝ c (t, 0) (0, 1)).1 0 :=
        HasFDerivAt.comp_hasDerivAt (l := fun p => (c p).1)
          (l' := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ c (t, 0))) 0
          (by simpa only [Complex.ofReal_zero] using hcs.hasFDerivAt.fst) e0
      have e2 : (fderiv ℝ c (t, 0) (0, 1)).1 = 1 := by
        refine e1.unique (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).congr_of_eventuallyEq ?_)
        filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hdepth]
          with x hx using hx
      rw [e2]
      exact one_pos
    · rw [← hd]
      have := isFramed_frameVec (U i) t
      rwa [frameVec, mfderiv_prod_eq] at this
  · refine isFramed_of_eventually hh hreg hT i (hU.contMDiff i) (hU.mem i)
      (hU.mfderiv_injective i _) one_pos e ?_
    have h2 : U i (t, 0) ∉ b '' Icc 0 1 := fun ⟨p, hp, e'⟩ => by
      have hp1 := hbi p hp s (e'.trans e)
      have hp2 : p = (1 / 2, p.2) := Prod.ext hp1 rfl
      refine hn p.2 ⟨hp.1.2, hp.2.2⟩ ?_
      rw [← hp2, hβb hp, e']
    have h3 : U i (t, 0) ∉ T j '' (univ ×ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)) := fun ⟨p, _, e'⟩ =>
      hij (hT.injective i j _ _ _ _ (e.symm.trans e'.symm)).1
    filter_upwards [hsmall t, hoff t hbK h2, hoff t (hpar j) h3] with p hp hpb hpj
    rcases hUw p.2 hp p.1 with h | ⟨x, hx, e'⟩ | ⟨s', e'⟩
    · simpa using h
    · exact absurd ⟨_, hcube _ hp x hx, e'.symm⟩ hpb
    · exact absurd ⟨(s', ((5 / 6 + p.2 / 3 : ℝ) : ℂ)), ⟨mem_univ _, _,
        ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩, e'.symm⟩ hpj
  · refine isFramed_of_eventually hh hreg hT j (hU.contMDiff i) (hU.mem i)
      (hU.mfderiv_injective i _) (r := 1 / 3) (by norm_num) e ?_
    have h2 : U i (t, 0) ∉ b '' Icc 0 1 := fun ⟨p, hp, e'⟩ => by
      have hp1 := hbj p hp s (e'.trans e)
      have hp2 : p = (1 / 2, p.2) := Prod.ext hp1 rfl
      refine hn p.2 ⟨hp.1.2, hp.2.2⟩ ?_
      rw [← hp2, hβb hp, e']
    have h3 : U i (t, 0) ∉ T i '' (univ ×ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)) := fun ⟨p, _, e'⟩ =>
      hij (hT.injective i j _ _ _ _ (e'.trans e)).1
    filter_upwards [hsmall t, hoff t hbK h2, hoff t (hpar i) h3] with p hp hpb hpj
    rcases hUw p.2 hp p.1 with ⟨s', e'⟩ | ⟨x, hx, e'⟩ | ⟨s', e'⟩
    · exact absurd ⟨(s', ((1 / 2 + p.2 : ℝ) : ℂ)), ⟨mem_univ _, _,
        ⟨by linarith [hp.1], by linarith [hp.2]⟩, rfl⟩, e'.symm⟩ hpj
    · exact absurd ⟨_, hcube _ hp x hx, e'.symm⟩ hpb
    · exact ⟨s', by rw [e', show 5 / 6 + p.2 / 3 = 5 / 6 + 1 / 3 * p.2 by ring]⟩

end Tubes

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [CompactSpace M] {A B : Node M} {N N' : Published5.Cerf.AttachingLink M}

omit [CompactSpace M] in
/-- The slice of the thickened square of a slide at a depth `u`: its two sides run over parallels,
and the parallel of the new core runs over these parallels and over the slice. -/
theorem isSlideAlong_slice {e : Fin N.numTubes ≃ Fin N'.numTubes} {i j : Fin N.numTubes}
    {b : ℝ × ℝ × ℝ → M} (hb : N.IsSlideAlong N' e i j b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∀ x ∈ Icc (0 : ℝ × ℝ) 1, x.1 = 0 → ∃ s : ℝ, b (u, x) = N.tube i (s, u)) ∧
    (∀ x ∈ Icc (0 : ℝ × ℝ) 1, x.1 = 1 → ∃ s : ℝ, b (u, x) = N.tube j (s, (2 + u) / 3)) ∧
    (∀ t : ℝ, (∃ s : ℝ, N'.tube (e i) (t, u) = N.tube i (s, u)) ∨
      (∃ x ∈ Icc (0 : ℝ × ℝ) 1, N'.tube (e i) (t, u) = b (u, x)) ∨
      ∃ s : ℝ, N'.tube (e i) (t, u) = N.tube j (s, (2 + u) / 3)) ∧
    (∀ s : ℝ, (∃ t : ℝ, N'.tube (e i) (t, u) = N.tube i (s, u)) ∨
      ∃ τ ∈ Ioo (0 : ℝ) 1, N.tube i (s, u) = b (u, 0, τ)) ∧
    (∀ s : ℝ, (∃ t : ℝ, N'.tube (e i) (t, u) = N.tube j (s, (2 + u) / 3)) ∨
      ∃ τ ∈ Ioo (0 : ℝ) 1, N.tube j (s, (2 + u) / 3) = b (u, 1, τ)) ∧
    ∀ t : ℝ, ∀ τ ∈ Ioo (0 : ℝ) 1, N'.tube (e i) (t, u) ≠ b (u, 0, τ) ∧
      N'.tube (e i) (t, u) ≠ b (u, 1, τ) := by
  have hw : (u : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact hu.2
  have hw' : ((2 + u) / 3 : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [show ((2 + u) / 3 : ℂ) = ((2 + u) / 3 : ℝ) by simp, mem_closedBall_zero_iff,
      Complex.norm_real, Real.norm_of_nonneg (by linarith [hu.1])]
    linarith [hu.2]
  have hmem : ∀ {L : Published5.Cerf.AttachingLink M} {k : Fin L.numTubes}
      {w : closedBall (0 : ℂ) 1} {x : M},
      x ∈ (L.parallel k w).carrier ↔ ∃ t : ℝ, L.tube k (t, w) = x := by
    simp [Knot.Link.carrier, Published5.Cerf.AttachingLink.parallel]
  obtain ⟨⟨-, -, -, h1, h2⟩, -, h3, h4, h5, h6⟩ := hb.isBandSum u ⟨u, hw⟩ ⟨_, hw'⟩ hu.1 rfl rfl
  refine ⟨fun x hx h => ?_, fun x hx h => ?_, fun t => ?_, fun s => ?_, fun s => ?_, fun t τ hτ =>
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact (hmem.1 ((h1 x hx).2 h)).imp fun _ => Eq.symm
  · exact (hmem.1 ((h2 x hx).2 h)).imp fun _ => Eq.symm
  · rcases h3 (hmem.2 ⟨t, rfl⟩) with (h | ⟨x, hx, h⟩) | h
    exacts [.inl ((hmem.1 h).imp fun _ => Eq.symm), .inr (.inl ⟨x, hx, h.symm⟩),
      .inr (.inr ((hmem.1 h).imp fun _ => Eq.symm))]
  · by_cases h : N.tube i (s, u) ∈ (fun p => b (u, p)) '' {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1}
    · obtain ⟨⟨x, τ⟩, ⟨rfl, hτ⟩, h⟩ := h
      exact .inr ⟨τ, hτ, h.symm⟩
    · exact .inl (hmem.1 (h4 ⟨hmem.2 ⟨s, rfl⟩, h⟩))
  · by_cases h : N.tube j (s, (2 + u) / 3) ∈ (fun p => b (u, p)) '' {p | p.1 = 1 ∧ p.2 ∈ Ioo 0 1}
    · obtain ⟨⟨x, τ⟩, ⟨rfl, hτ⟩, h⟩ := h
      exact .inr ⟨τ, hτ, h.symm⟩
    · exact .inl (hmem.1 (h5 ⟨hmem.2 ⟨s, rfl⟩, h⟩))
  · exact disjoint_left.1 h6 (hmem.2 ⟨t, rfl⟩) ⟨(0, τ), ⟨.inl rfl, hτ⟩, h.symm⟩
  · exact disjoint_left.1 h6 (hmem.2 ⟨t, rfl⟩) ⟨(1, τ), ⟨.inr rfl, hτ⟩, h.symm⟩

/-- **A handle slide of attaching links is read in a chart about its band.** -/
theorem exists_isSlideChart (hA : Shows A N) (hB : Shows B N')
    {e : Fin N.numTubes ≃ Fin N'.numTubes} {i j : Fin N.numTubes} {b : ℝ × ℝ × ℝ → M}
    (hb : N.IsSlideAlong N' e i j b) :
    ∃ (T U : Fin N.numTubes → ℝ × ℂ → M) (β : ℝ × ℝ × ℝ → M) (δ : ℝ),
      IsTubeSystem {x | N.cut x = 0} T ∧ IsTubeSystem {x | N.cut x = 0} U ∧
      Relation.EqvGen IsProofIsotopy A ⟨N.cut, N.numTubes, T⟩ ∧
      Relation.EqvGen IsProofIsotopy ⟨N.cut, N.numTubes, U⟩ B ∧
      (∀ k, k ≠ i → ∀ t, U k (t, 0) = T k (t, 0) ∧ IsFramed (U k) t (frameVec (T k) t)) ∧
      IsSlideChart N.cut T i j (U i) β δ := by
  obtain ⟨a, ha⟩ := hA.exists_equiv
  obtain ⟨c, hc⟩ := hB.exists_equiv
  have hreg : ∀ x, N.cut x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut x ≠ 0 := by
    obtain ⟨A', hA', hAN⟩ := exists_shows N
    exact hAN ▸ hA'.isRegular.mfderiv_ne_zero
  have hT : IsTubeSystem {x | N.cut x = 0} fun k => A.tube (a k) :=
    hA.level_eq ▸ hA.isRegular.isTubeSystem.reindex a
  have hBlow : B.low = {x | N.cut x < 0} := hB.low_eq.trans (by rw [hb.cut_eq])
  have hBlev : B.level = {x | N.cut x = 0} := hB.level_eq.trans (by rw [hb.cut_eq])
  have hU₀ : IsTubeSystem {x | N.cut x = 0} fun k => B.tube (c (e k)) :=
    hBlev ▸ hB.isRegular.isTubeSystem.reindex (e.trans c)
  have hU := areIsotopicTubes_comp_affine hU₀ (a := fun _ => 1) (fun _ => one_ne_zero)
    fun k => if k = i then 1 / 2 else 0
  simp only [one_mul] at hU
  -- the tubes are those of the attaching links over the unit disc
  have hTi : ∀ k (t : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, A.tube (a k) (t, u) = N.tube k (t, u) :=
    fun k t u hu => ha k t u (by rw [Complex.norm_real, Real.norm_of_nonneg hu.1]; exact hu.2)
  have hUi : ∀ t : ℝ, ∀ w ∈ Icc (-1 / 2 : ℝ) (1 / 2), B.tube (c (e i)) (t, w + 1 / 2) =
      N'.tube (e i) (t, (1 / 2 + w : ℝ)) := fun t w hw => by
    rw [show (w + 1 / 2 : ℂ) = (1 / 2 + w : ℝ) by simp [add_comm]]
    refine hc (e i) t _ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hw.1])]
    linarith [hw.2]
  have hthird : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → (2 + u) / 3 ∈ Icc (0 : ℝ) 1 := fun hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcast : ∀ u : ℝ, ((2 + u) / 3 : ℂ) = ((2 + u) / 3 : ℝ) := fun u => by simp
  have hslice := fun (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => isSlideAlong_slice hb hu
  have hdep : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ × ℝ) 1 :=
    fun p hp => ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩
  have hl : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2.1 = 0 → ∃ t : ℝ, b p = A.tube (a i) (t, p.1) :=
    fun p hp h => ((hslice _ (hdep p hp).1).1 p.2 (hdep p hp).2 h).imp fun t e =>
      e.trans (hTi i t _ (hdep p hp).1).symm
  have hr : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p.2.1 = 1 →
      ∃ t : ℝ, b p = A.tube (a j) (t, (2 + p.1) / 3) := fun p hp h =>
    ((hslice _ (hdep p hp).1).2.1 p.2 (hdep p hp).2 h).imp fun t e => by
      rw [hcast, hTi j t _ (hthird (hdep p hp).1), ← hcast]
      exact e
  have hl' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      b p = A.tube (a i) (t, u) → p.2.1 = 0 := fun p hp t u hu h =>
    hb.left p hp t u hu (h.trans (hTi i t u hu))
  have hr' : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
      b p = A.tube (a j) (t, u) → p.2.1 = 1 := fun p hp t u hu h =>
    hb.right p hp t u hu (h.trans (hTi j t u hu))
  obtain ⟨β, δ, hδ, hδ2, hβb, hβ, hq⟩ := exists_square_chart N.contMDiff_cut hreg hT
    hb.contMDiff hb.injOn hb.mfderiv_injective hb.cut_apply hl hr hl' hr' fun p hp k hki _ t h =>
      hb.apply_ne_tube p hp k hki t 0 (by simp) (h.trans (ha k t 0 (by simp)))
  refine ⟨_, _, β, δ, hT, hU.right, .rel _ _ ⟨hA.isRegular, ⟨N.contMDiff_cut, hreg, hT⟩, .inr (.inl
    (isTubeIsotopy_of_areIsotopicTubes hA.low_eq.symm hA.level_eq.symm a (Equiv.refl _)
      (.refl (hA.level_eq ▸ hT))))⟩, .symm _ _ (.rel _ _ ⟨hB.isRegular, ⟨N.contMDiff_cut, hreg,
      hU.right⟩, .inr (.inl (isTubeIsotopy_of_areIsotopicTubes hBlow.symm hBlev.symm (e.trans c)
        (Equiv.refl _) (hBlev ▸ hU)))⟩), fun k hk t => ?_, ?_⟩
  · obtain ⟨r, hr, hr1, hrt⟩ := hb.tube_eq k hk
    have hΓ : ∀ (s : ℝ) (w : ℂ), ‖w‖ < 1 →
        A.tube (a k) (s, r * w) = B.tube (c (e k)) (s, w + if k = i then 1 / 2 else 0) := by
      intro s w hw
      have hrw : ‖r * w‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
        exact mul_le_one₀ hr1 (norm_nonneg _) hw.le
      rw [if_neg hk, add_zero, hc (e k) s w hw.le, hrt s w hw.le, ha k s _ hrw]
    have hd := mfderiv_tube_eq (T := A.tube (a k))
      (T' := fun p => B.tube (c (e k)) (p.1, p.2 + if k = i then 1 / 2 else 0)) (hT.contMDiff k)
      (Γ := fun p : ℝ × ℂ => (p.1, r * p.2)) (by fun_prop) one_pos (fun t => by simp) hΓ t
    have hΓd : fderiv ℝ (fun p : ℝ × ℂ => (p.1, (r : ℂ) * p.2)) (t, 0) (0, 1) =
        r • ((0 : ℝ), (1 : ℂ)) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (r : ℂ) * p.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((r : ℂ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul (r : ℂ))
      rw [h1.fderiv]
      simp
    refine ⟨by simpa using (hΓ t 0 (by simp)).symm, r⁻¹, 0, inv_pos.2 hr, ?_⟩
    obtain ⟨L, hL⟩ : ∃ L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4), ∀ v : ℝ × ℂ,
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (A.tube (a k)) (t, 0) v = L v := ⟨_, fun _ => rfl⟩
    have h2 : frameVec (fun p => B.tube (c (e k)) (p.1, p.2 + if k = i then 1 / 2 else 0)) t =
        r • frameVec (A.tube (a k)) t := by
      refine (congrFun hd ((0 : ℝ), (1 : ℂ))).trans ?_
      rw [frameVec, hL, ← map_smul L, ← hΓd]
      exact hL _
    rw [h2, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, zero_smul, add_zero]
  · have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have hV0 : ∀ t : ℝ, B.tube (c (e i)) (t, 0 + 1 / 2) = N'.tube (e i) (t, (1 / 2 : ℝ)) :=
      fun t => by simpa using hUi t 0 (by norm_num)
    have h56 : ((2 + (1 / 2 : ℝ)) / 3 : ℂ) = (5 / 6 : ℝ) := by norm_num
    refine isSlideChart_of_square N.contMDiff_cut hreg hT hb.ne hU.right hδ hδ2 hβ hq
      hb.contMDiff.continuous.continuousOn hβb (fun p hp t h => ?_) (fun p hp t h => ?_)
      (fun w hw t => ?_) (fun s => ?_) (fun s => ?_) fun t τ hτ => ?_
    · obtain ⟨s, e⟩ := hl p hp (hl' p hp t _ (by norm_num) h)
      exact Complex.ofReal_injective (hT.injective i i _ _ _ _ (e.symm.trans h)).2.1
    · obtain ⟨s, e⟩ := hr p hp (hr' p hp t _ (by norm_num) h)
      rw [hcast] at e
      linarith [Complex.ofReal_injective (hT.injective j j _ _ _ _ (e.symm.trans h)).2.1]
    · have hu : 1 / 2 + w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.1], by linarith [hw.2]⟩
      simp only [if_true]
      rw [hUi t w hw]
      refine ((hslice _ hu).2.2.1 t).imp (fun ⟨s, e⟩ => ⟨s, e.trans (hTi i s _ hu).symm⟩)
        (Or.imp_right fun ⟨s, e⟩ => ⟨s, e.trans ?_⟩)
      rw [hcast, ← hTi j s _ (hthird hu), show (2 + (1 / 2 + w)) / 3 = 5 / 6 + w / 3 by ring]
    · simp only [if_true, hV0]
      rw [hTi i s _ hhalf]
      exact (hslice _ hhalf).2.2.2.1 s
    · simp only [if_true, hV0]
      rw [hTi j s _ (by norm_num), ← h56]
      exact (hslice _ hhalf).2.2.2.2.1 s
    · simp only [if_true, hV0]
      exact (hslice _ hhalf).2.2.2.2.2 t τ hτ

end Links5.Cerf
