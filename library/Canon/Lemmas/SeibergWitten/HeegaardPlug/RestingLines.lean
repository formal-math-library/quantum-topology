/-
The lines that slide, where nothing moves.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSurface
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideNeck

/-!
# Lines that slide, where nothing moves

A slide moves the lines that lead points to the handles. Their points off the moving part of one
line rest, and near them the fields of the slide do not change. So the surface of the lines is a
holomorphic curve there, because it is one for the field that does not move.

## Main results

* `SeibergWitten.HeegaardPlug.IsCurveAt.congr`: holomorphic curves for fields that agree near a
  point.
* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isMovingCurve_or`: the lines that slide.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- Holomorphic curves for moving fields that agree near a point. -/
theorem IsCurveAt.congr {G G' : ℝ → ExactField o} {X X' : Set (ℝ × M)} {p : ℝ × M}
    (h : IsCurveAt G X p) (hG : ∀ᶠ q in 𝓝 p, (∀ k, (G' q.1).frame k q.2 = (G q.1).frame k q.2) ∧
      (G' q.1).field q.2 = (G q.1).field q.2) (hX : ∀ᶠ q in 𝓝 p, q ∈ X' ↔ q ∈ X) :
    IsCurveAt G' X' p := by
  obtain ⟨f, rfl, h1, h2, h3, h4⟩ := h
  refine ⟨f, rfl, h1, h2, ?_, fun r hr => ?_⟩
  · filter_upwards [h3, h1.self_of_nhds.continuousAt.eventually hG] with z hz hz' u
    obtain ⟨v, hv⟩ := hz u
    exact ⟨v, hv.trans (DFunLike.congr_fun
      (EmbeddedContact.Flat.leftMul_congr (fun k => (hz'.1 k).symm) hz'.2.symm) _)⟩
  · filter_upwards [h4 r hr, hX] with q hq hq' using hq'.trans hq

/-- If the handle `j` contains a tube about a line in the neck, then its ball contains the
coordinates of the tube. -/
theorem AlignedField.neckPoint_mem_ball {j : Fin g ⊕ Fin g} {k : ℝ → ℝ}
    (hk : Continuous k) {r s ζ : ℝ} (hζ : 0 < ζ) (hr : ζ ≤ r) (hrs : r ≤ s) (hB : H.radius r < B)
    (hc : ContinuousOn (fun p => N.neck j (p.1 + k p.2, p.2)) (lineBox r s ζ))
    (h : MapsTo (fun p => N.neck j (p.1 + k p.2, p.2)) (lineBox r s ζ) (N.handle j).target)
    {p : ℂ × ℝ} (hp : p ∈ lineBox r s ζ) : neckPoint w H.radius (p.1 + k p.2, p.2) ∈ ball 0 B := by
  let m (p : ℂ × ℝ) := neckPoint w H.radius (p.1 + k p.2, p.2)
  have hs : (N.handle j).source = ball 0 B := (N.isScaled j).source_eq
  have h1 : IsOpen (lineBox r s ζ) := isOpen_ball.prod isOpen_Ioo
  have h2 : ContinuousOn m (lineBox r s ζ) := fun p hp =>
    (ContinuousAt.comp (f := fun p : ℂ × ℝ => (p.1 + (k p.2 : ℂ), p.2)) (contDiffAt_neckPoint w
      H.contDiff_radius (H.radius_pos (by linarith [hp.2.1])).ne').continuousAt
        (by fun_prop)).continuousWithinAt
  have h3 : (0, r) ∈ lineBox r s ζ := ⟨mem_ball_self hζ, by linarith, by linarith⟩
  refine ((((convex_ball 0 ζ).prod (convex_Ioo _ _)).isPreconnected.subset_of_closure_inter_subset
    (h2.isOpen_inter_preimage h1 isOpen_ball) ⟨(0, r), h3, h3, ?_⟩ ?_) hp).2
  · have h4 : 0 < H.radius r := H.radius_pos (hζ.le.trans hr)
    rw [mem_preimage, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (h4.trans hB).le,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neckPoint_sq_add_sq]
    simpa [m, neckPoint_eq] using (sq_lt_sq₀ h4.le (h4.trans hB).le).2 hB
  · rintro p ⟨hp, hp'⟩
    refine ⟨hp', ?_⟩
    have h4 : m p = (N.handle j).symm (N.neck j (p.1 + k p.2, p.2)) := by
      have h5 := h1.mem_nhds hp'
      exact tendsto_nhds_unique_of_frequently_eq (h2.continuousAt h5)
        (((N.handle j).continuousAt_symm (h hp')).tendsto.comp (hc.continuousAt h5))
        ((mem_closure_iff_frequently.1 hp).mono fun q hq =>
          ((N.handle j).left_inv (hs ▸ hq.2)).symm)
    rw [mem_preimage, h4, ← hs]
    exact (N.handle j).map_target (h hp')

variable [T2Space M] [CompactSpace M]

/-- **The surface of the lines that slide** is a holomorphic curve where nothing moves. -/
theorem AlignedField.IsSlide.isMovingCurve_or {E : Slide} {j : Fin g ⊕ Fin g}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (hK : N.IsSlide j E Θ K) (hμ : 0 < μ)
    (hδ : 0 < δ) (hε : ε ∈ Ioo 0 (1 / 2)) (hB : H.radius d + 1 ≤ B)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hline : ∀ p ∈ ball 0 B, ∀ r : ℝ, ∀ t ∈ Ico 0 (N.delay j),
      N.line j (r, t) = N.handle j p → p 2 = 0) {s₁ : ℝ} {x : SymmetricProductSpace S g}
    {x' : Fin g ⊕ Fin g → ℝ} {G₁ : ExactField o} (hG₁ : G₁.frame = N.frame)
    (hKG : N.IsStillAt j E K x x' G₁ s₁)
    (hS₁ : IsMovingCurve (fun _ => G₁) N.offAxes (univ ×ˢ N.stillLines x x')) {f : ℂ × ℝ → M}
    (hf : f = fun p => N.neck j (p.1 + E.curve (0, p.2), p.2)) {Z : ℝ → M → Fin 3 → ℝ} {ζ : ℝ}
    (hζ : ζ ∈ Ioc 0 1) (hfN : MapsTo f (lineBox E.first E.last ζ) (N.handle j).target)
    (hZ : IsSlidingLine K Θ Z f E.first E.last ζ) {Γ : ℝ → ℝ → ExactField o}
    (hΓ : IsSpeedFamily K Θ Z f E.first E.last ζ Γ) {c : ℝ → ℝ} (hc : Continuous c) :
    let X := {p : ℝ × M | p.2 ∈ (fun y => Θ (c p.1) ((Θ s₁).symm y)) '' N.stillLines x x'}
    let G (t : ℝ) := Γ (c t) (deriv c t)
    IsClosed (X ∪ N.offAxesᶜ) ∧ ∀ p ∈ X ∩ N.offAxes,
      (∃ t ∈ Ioo (E.first - ζ) (E.last + ζ), p.2 = Θ (c p.1) (f (0, t))) ∨
        IsCurveAt G X p ∧ (G p.1).field p.2 ⬝ᵥ (G p.1).field p.2 = 1 ∧
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
            (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) p = 0 := by
  intro X G
  have hR := H.strictMono_radius
  have hE := hK.isFlat
  have h1 := hE.one_le
  have h2 := hE.lt
  have h3 := hE.le_sub
  have hB0 : H.radius 0 < B := by linarith [hR (by linarith : 0 < d)]
  have hs : ball 0 B ⊆ (N.handle j).source := (N.isScaled j).source_eq.ge
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hcont' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  -- the part of the handle in which the line moves
  have hEB := hE.part_subset hB
  have hD : IsClosed (N.handle j '' E.part H) := ((isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage hcont).inter (isClosed_le hcont' continuous_const))
    (isBounded_ball.subset hEB)).image_of_continuousOn
      ((N.handle j).continuousOn.mono (hEB.trans hs))).isClosed
  have hDΘ (s : ℝ) {y : M} (hy : y ∈ N.handle j '' E.part H) :
      Θ s y ∈ N.handle j '' E.part H := by
    by_contra h4
    exact h4 (by rwa [(Θ s).injective ((hK.eq_of_notMem _ h4).1 s)])
  -- the box in which the field changes
  have hbox : closedBall (0 : ℂ) (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2) ⊆
      lineBox E.first E.last ζ :=
    prod_mono (closedBall_subset_ball (by linarith [hζ.1]))
      (Icc_subset_Ioo (by linarith [hζ.1]) (by linarith [hζ.1]))
  have hfc : ContinuousOn f (lineBox E.first E.last ζ) := fun p hp =>
    (hZ.isLocalDiffeomorphAt p hp).contMDiffAt.continuousAt.continuousWithinAt
  have hC : IsClosed (f '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))) :=
    (((isCompact_closedBall 0 _).prod isCompact_Icc).image_of_continuousOn fun p hp =>
      (hfc p (hbox hp)).mono hbox).isClosed
  -- points of the lines in the neck
  have hneck {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 B) (hpL : N.handle j p ∈
      N.stillLines x x') {b : ℝ} (hb : b < d) (h0 : H.radius 0 < √(p 0 ^ 2 + p 1 ^ 2))
      (hpb : √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius b) : ∃ t ∈ Ioc 0 b,
      √(p 0 ^ 2 + p 1 ^ 2) = H.radius t ∧ N.handle j p = Θ s₁ (f (0, t)) := by
    obtain ⟨r, hr, rfl⟩ | ⟨t, ht, rfl⟩ :=
      AlignedField.eq_of_mem_stillLines hμ hδ hB0 hε hF hline hp hb hpb hpL
    · refine (h0.not_ge ?_).elim
      simpa [spacePoint, Real.sqrt_sq hr.1] using hr.2
    refine ⟨t, ht, ?_, ?_⟩
    · rw [neckPoint_sq_add_sq]
      exact Real.sqrt_sq (H.radius_pos ht.1.le).le
    have ht' : t ∈ Ioo 0 d := ⟨ht.1, ht.2.trans_lt hb⟩
    obtain ⟨r, hr, -, h4⟩ := hK.exists_pos
    obtain ⟨⟨y, hy, h5⟩, -⟩ := h4 s₁ (E.curve (0, t) : ℂ) t ht' (by simpa using hr)
    have h6 := hKG.neck_eq t ht'
    simp only [ofReal_im, ofReal_re, add_sub_cancel_left, forall_const] at hy h5
    simp only [hf, zero_add]
    rw [h5, hy, mul_comm]
    exact h6.symm
  -- the axes rest
  have haxis {p : ℝ × M} (hp : p ∉ N.offAxes) : p.2 ∈ N.stillLines x x' ∧ ∀ s, Θ s p.2 = p.2 := by
    simp only [AlignedField.offAxes, mem_ofPred_eq, not_forall, not_not] at hp
    obtain ⟨i, r, hr, hr1, h4⟩ := hp
    have hr0 : r ≤ H.radius 0 := le_of_not_gt fun h5 => hr1.ne (H.isRayProfile.eq_of_le r (by
      linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl])).1
    have hrs (i : Fin g ⊕ Fin g) :=
      N.axis_mem_source i (r := r) (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine ⟨.inr ⟨i, r, ⟨hr, hr0⟩, h4⟩, (hK.eq_of_notMem _ ?_).1⟩
    rintro ⟨q, hq, hqp⟩
    rw [← h4] at hqp
    obtain rfl | hij := eq_or_ne i j
    · obtain rfl := (N.handle i).injOn (hs (hEB hq)) (hrs i) hqp
      refine (hR (by linarith : 0 < E.first)).not_ge (hq.1.1.trans ?_)
      simpa [spacePoint, Real.sqrt_sq hr] using hr0
    · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source (hrs i)))
        (.inl (hqp ▸ (N.handle j).map_source (hs (hEB hq))))
  have hL : IsClosed (N.stillLines x x') := by
    have h4 : N.offAxesᶜ ⊆ univ ×ˢ N.stillLines x x' := fun p hp => ⟨trivial, (haxis hp).1⟩
    have h5 := (union_eq_left.2 h4 ▸ hS₁.isClosed).preimage (Continuous.prodMk_right (0 : ℝ))
    rwa [mk_preimage_prod_right (mem_univ _)] at h5
  have hX : IsClosed X := by
    have h4 : IsClosed {q : M × ℝ × M | q.1 ∈ N.stillLines x x' ∧
        Θ (c q.2.1) ((Θ s₁).symm q.1) = q.2.2} :=
      (hL.preimage continuous_fst).inter (isClosed_eq (hK.isIsotopy.1.continuous.comp
        ((hc.comp (continuous_fst.comp continuous_snd)).prodMk
          ((Θ s₁).symm.continuous.comp continuous_fst))) (continuous_snd.comp continuous_snd))
    convert isClosedMap_snd_of_compactSpace _ h4 using 1
    ext p
    simp [X]
  have hXA : N.offAxesᶜ ⊆ X := fun p hp => ⟨p.2, (haxis hp).1, (congrArg _
    ((Θ s₁).toEquiv.symm_apply_eq.2 ((haxis hp).2 s₁).symm)).trans ((haxis hp).2 _)⟩
  refine ⟨(union_eq_left.2 hXA).symm ▸ hX, ?_⟩
  rintro ⟨t₀, z⟩ ⟨⟨y, hy, hyz⟩, hp⟩
  obtain ⟨y₀, rfl⟩ : ∃ y₀, Θ s₁ y₀ = y := ⟨_, (Θ s₁).apply_symm_apply y⟩
  replace hyz : Θ (c t₀) y₀ = z := by simpa using hyz
  by_cases h4 : y₀ ∈ N.handle j '' E.part H ∪
    f '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))
  · left
    suffices ∃ t ∈ Ioo (E.first - ζ) (E.last + ζ), Θ s₁ y₀ = Θ s₁ (f (0, t)) by
      obtain ⟨t, ht, h5⟩ := this
      exact ⟨t, ht, by rw [← (Θ s₁).injective h5, hyz]⟩
    by_cases h5 : y₀ ∈ N.handle j '' E.part H
    · obtain ⟨p, hp, h6⟩ := hDΘ s₁ h5
      rw [← h6] at hy ⊢
      obtain ⟨t, -, ht, h7⟩ := hneck (hEB hp) hy (b := E.last) (by linarith)
        ((hR (by linarith)).trans_le hp.1.1) hp.1.2
      have h8 := hp.1
      rw [ht] at h8
      exact ⟨t, ⟨by linarith [hR.le_iff_le.1 h8.1, hζ.1], by linarith [hR.le_iff_le.1 h8.2, hζ.1]⟩,
        h7⟩
    · obtain ⟨p, hp, rfl⟩ := h4.resolve_left h5
      obtain ⟨h6, h7⟩ := hp
      have h8 : f p = N.handle j (neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2)) := by
        rw [hf]
        rfl
      rw [(hK.eq_of_notMem _ h5).1 s₁, h8] at hy ⊢
      have h9 : √(neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2) 0 ^ 2 +
          neckPoint w H.radius (p.1 + E.curve (0, p.2), p.2) 1 ^ 2) = H.radius p.2 := by
        rw [neckPoint_sq_add_sq]
        exact Real.sqrt_sq (H.radius_pos (by linarith [h7.1, hζ.2])).le
      have h10 := N.neckPoint_mem_ball (j := j) (k := fun t => E.curve (0, t))
        (hE.contDiff_curve.continuous.comp (by fun_prop)) hζ.1 (hζ.2.trans h1) h2.le
        (by linarith [hR (by linarith : E.first < d)]) (hf ▸ hfc) (hf ▸ hfN) (hbox ⟨h6, h7⟩)
      obtain ⟨t, -, ht, h11⟩ := hneck h10 hy
        (b := E.last + ζ / 2) (by linarith [hζ.2]) (h9 ▸ hR (by linarith [h7.1, hζ.2]))
        (h9 ▸ hR.monotone h7.2)
      obtain rfl := hR.injective (h9.symm.trans ht)
      exact ⟨p.2, ⟨by linarith [h7.1, hζ.1], by linarith [h7.2, hζ.1]⟩, h11⟩
  · right
    have hV := (hD.union hC).isOpen_compl
    have hΘV {y : M} (hy : y ∉ N.handle j '' E.part H ∪
        f '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))) (s : ℝ) :
        Θ s y = y := (hK.eq_of_notMem y fun h => hy (.inl h)).1 s
    rw [hΘV h4] at hy hyz
    subst hyz
    have hform {y : M} (hy : y ∉ N.handle j '' E.part H ∪
        f '' (closedBall 0 (ζ / 2) ×ˢ Icc (E.first - ζ / 2) (E.last + ζ / 2))) (s r : ℝ) :
        (Γ s r).form y = (K 0).form y := by
      have h5 := hΓ.form_eq s r y fun h => hy (.inr h)
      rw [hΘV hy] at h5
      rw [h5, ← hK.pullback_form s, pullback_congr (g := id), pullback_id]
      filter_upwards [hV.mem_nhds hy] with y hy using hΘV hy s
    have h5 : ∀ᶠ y in 𝓝 y₀, ∀ s r, (∀ k, (Γ s r).frame k y = G₁.frame k y) ∧
        (Γ s r).field y = G₁.field y := by
      filter_upwards [hV.mem_nhds h4,
        hKG.eventually_eq.filter_mono (nhds_le_nhdsSet (.inl (.inl hy)))] with y hy h6 s r
      refine ⟨fun k => by rw [hΓ.frame_eq, h6.2, hG₁], (ExactField.field_eq_of_eventually ?_
        fun k => by rw [hΓ.frame_eq, hK.frame_eq s₁]).trans h6.1⟩
      filter_upwards [hV.mem_nhds hy] with y hy
      rw [hform hy, ← hΓ.eq_static s₁, hform hy]
    have h6 : ∀ᶠ y in 𝓝 y₀, ∀ t, (t, y) ∈ X ↔ y ∈ N.stillLines x x' := by
      filter_upwards [hV.mem_nhds h4] with y hy t
      have h7 : (Θ s₁).symm y = y := (Θ s₁).toEquiv.symm_apply_eq.2 (hΘV hy s₁).symm
      refine ⟨?_, fun h => ⟨y, h, (congrArg _ h7).trans (hΘV hy _)⟩⟩
      rintro ⟨y', hy', h8⟩
      have h9 := (Θ (c t)).injective (h8.trans (hΘV hy _).symm)
      rwa [← (Θ s₁).symm.injective (h9.trans h7.symm)]
    have h7 := hS₁.isCurveAt (t₀, y₀) ⟨⟨trivial, hy⟩, hp⟩
    have h8 : ∀ᶠ q in 𝓝 (t₀, y₀), (∀ k, (G q.1).frame k q.2 = G₁.frame k q.2) ∧
        (G q.1).field q.2 = G₁.field q.2 :=
      ((continuous_snd.tendsto (t₀, y₀)).eventually h5).mono fun q hq => hq _ _
    refine ⟨h7.congr h8 ?_, ?_, ?_⟩
    · filter_upwards [(continuous_snd.tendsto (t₀, y₀)).eventually h6] with q hq
      exact (hq q.1).trans (by simp)
    · rw [h8.self_of_nhds.2]
      exact hS₁.dotProduct_self (t₀, y₀) ⟨⟨trivial, hy⟩, hp⟩
    · have h9 : (fun q : ℝ × M => (G q.1).field q.2 ⬝ᵥ (G q.1).field q.2) =ᶠ[𝓝 (t₀, y₀)]
          fun q => G₁.field q.2 ⬝ᵥ G₁.field q.2 := h8.mono fun q hq => by simp only [hq.2]
      exact h9.mfderiv_eq.trans (hS₁.mfderiv_dotProduct_self (t₀, y₀) ⟨⟨trivial, hy⟩, hp⟩)

end SeibergWitten.HeegaardPlug
