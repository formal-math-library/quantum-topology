/-
Pictures of isotopic ribbon tangles can be deformed into each other.
-/
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonTangleFunctor.Picture
import Canon.Lemmas.RibbonTangleFunctor.Proofs.IsotopyEdges

/-!
# Pictures of isotopic ribbon tangles

An isotopy carries the edges of a ribbon tangle and a normal field through framed strands, so that
the pictures of the two ribbon tangles can be deformed into each other.

## Main results

* `RibbonTangle.IsPicture.isDeformableTo_of_isotopic`
-/

open Set Topology RibbonGraphB CategoryTheory MonoidalCategory
open scoped ContDiff

noncomputable section

universe v u

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

section Motion

variable {V : Type u} {T T' : RibbonTangle V} {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {φ : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ} {ε : ℝ}

/-- A map that is the identity near the levels has there the identity as derivative. -/
theorem fderiv_eq_id_of_levels {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 < ε ∨ 1 - ε < p.2.2) : fderiv ℝ F p = ContinuousLinearMap.id ℝ _ := by
  have h1 : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < ε ∨ 1 - ε < q.2.2} :=
    ((isOpen_Iio (a := ε)).union (isOpen_Ioi (a := 1 - ε))).preimage
      (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2)
  have h2 : F =ᶠ[𝓝 p] _root_.id := by
    filter_upwards [h1.mem_nhds hp] with q hq using hfix q hq
  rw [h2.fderiv_eq, fderiv_id]

/-- A motion of space that fixes the points near the levels carries the edges with a normal field to
framed strands. -/
theorem IsNormalField.isFramedStrands_motion (hN : T.IsNormalField N) {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (hF' : ∀ p, Function.Injective (fderiv ℝ F p))
    (hinj : Function.Injective F) (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p) :
    T.IsFramedStrands (fun c t => F (T.edge c t))
      fun c t => fderiv ℝ F (T.edge c t) (N (T.edge c t)) := by
  have h := hN.isFramedStrands
  have hd : ∀ c t, deriv (fun t => F (T.edge c t)) t =
      fderiv ℝ F (T.edge c t) (deriv (T.edge c) t) := fun c t =>
    ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((T.contDiff_edge c).differentiable (by simp) t).hasDerivAt).deriv
  refine ⟨fun c => hF.comp (T.contDiff_edge c), fun c => ((hF.fderiv_right (m := ∞) (by simp)).comp
    (T.contDiff_edge c)).clm_apply (h.contDiff_normal c), fun j => ⟨fun t => ?_, fun t => ?_⟩,
    fun c t ht => ?_, fun c c' t ht t' ht' he => h.injective c c' t ht t' ht' (hinj he),
    fun c t ht => ?_, fun b e => ?_⟩
  · simp only [T.periodic_edge j t]
  · simp only [T.periodic_edge j t]
  · rw [hd]
    exact linearIndependent_pair_map (hF' _) (h.independent c t ht)
  · refine (h.height c t ht).imp_left fun h1 => ?_
    by_cases h2 : (T.edge c t).2.2 < ε ∨ 1 - ε < (T.edge c t).2.2
    · rw [hfix _ h2]
      exact h1
    · have h3 : ¬ ((F (T.edge c t)).2.2 < ε ∨ 1 - ε < (F (T.edge c t)).2.2) := fun h3 => by
        have h4 := hinj (hfix _ h3)
        rw [h4] at h3
        exact h2 h3
      push Not at h3
      exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := h.ends b e
    have he : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
    have h3 : ∀ᶠ t in 𝓝[Icc 0 1] level e, (T.edge (.inl b) t).2.2 < ε ∨
        1 - ε < (T.edge (.inl b) t).2.2 := by
      have h4 : IsOpen {q : ℝ | q < ε ∨ 1 - ε < q} := isOpen_Iio.union isOpen_Ioi
      refine mem_nhdsWithin_of_mem_nhds ((T.contDiff_edge (.inl b)).continuous.snd.snd.continuousAt
        (h4.mem_nhds ?_))
      rw [h1]
      cases T.endTop b e
      · exact Or.inl (by simpa [level] using hε)
      · exact Or.inr (by simpa [level] using hε)
    refine ⟨?_, ?_⟩
    · rw [hfix _ (h3.self_of_nhdsWithin he), h1]
    · filter_upwards [h2, h3] with t h5 h6
      rw [hfix _ h6, fderiv_eq_id_of_levels hfix h6]
      exact h5

/-- The maps of a motion of space preserve the orientation. -/
theorem det3_motion_pos (hφ : ContDiff ℝ ∞ φ) (h0 : ∀ p, φ (0, p) = p)
    (hinj : ∀ s p, Function.Injective (fderiv ℝ (fun p => φ (s, p)) p)) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (fun p => φ (1, p)) p (1, 0, 0)) (fderiv ℝ (fun p => φ (1, p)) p (0, 1, 0))
      (fderiv ℝ (fun p => φ (1, p)) p (0, 0, 1)) := by
  let J : ℝ → ℝ := fun s => det3 (fderiv ℝ (fun p => φ (s, p)) p (1, 0, 0))
    (fderiv ℝ (fun p => φ (s, p)) p (0, 1, 0)) (fderiv ℝ (fun p => φ (s, p)) p (0, 0, 1))
  have hc : ∀ v, Continuous fun s => fderiv ℝ (fun p => φ (s, p)) p v := fun v =>
    (ContDiff.clm_apply (ContDiff.fderiv (m := ∞) (n := ∞) (f := fun s p => φ (s, p)) hφ
      (contDiff_const (c := p)) (by simp)) contDiff_const).continuous
  have hJ : Continuous J := by
    have h1 := hc (1, 0, 0)
    have h2 := hc (0, 1, 0)
    have h3 := hc (0, 0, 1)
    simp only [J, det3]
    fun_prop
  have hJ0 : J 0 = 1 := by
    have h1 : (fun p => φ (0, p)) = fun p => p := funext h0
    simp [J, h1, det3]
  have hJs : ∀ s, J s ≠ 0 := fun s hs => by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
      (fderiv ℝ (fun p => φ (s, p)) p).toLinearMap (LinearMap.ker_eq_bot.2 (hinj s p))
    have h1 : ∀ v, L.toContinuousLinearMap (fderiv ℝ (fun p => φ (s, p)) p v) = v := fun v =>
      LinearMap.congr_fun hL v
    have h2 := det3_map L.toContinuousLinearMap (fderiv ℝ (fun p => φ (s, p)) p (1, 0, 0))
      (fderiv ℝ (fun p => φ (s, p)) p (0, 1, 0)) (fderiv ℝ (fun p => φ (s, p)) p (0, 0, 1))
    rw [h1, h1, h1, show det3 _ _ _ = 0 from hs, mul_zero] at h2
    norm_num [det3] at h2
  by_contra h
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc' zero_le_one hJ.continuousOn
    (show (0 : ℝ) ∈ Icc (J 1) (J 0) from ⟨not_lt.1 h, by rw [hJ0]; exact zero_le_one⟩)
  exact hJs s hs

/-- A diffeomorphism of space that carries edges to edges and preserves the orientation carries
normal fields to normal fields. -/
theorem IsNormalField.map (hN : T.IsNormalField N) {F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hGF : ∀ p, G (F p) = p)
    (hpos : ∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
      (fderiv ℝ F p (0, 0, 1)))
    (hE : T'.edgeFigure = mapPoint F '' T.edgeFigure) (hε : 0 < ε)
    (hfix : ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → F p = p) :
    T'.IsNormalField fun q => fderiv ℝ F (G q) (N (G q)) where
  contDiff := ((hF.fderiv_right (m := ∞) (by simp)).comp hG).clm_apply (hN.contDiff.comp hG)
  det_neg z hz := by
    rw [hE] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    simp only [mapPoint, hGF]
    rw [det3_map]
    exact mul_neg_of_pos_of_neg (hpos _) (hN.det_neg z hz)
  levels := by
    obtain ⟨δ, hδ, h⟩ := hN.levels
    refine ⟨min ε δ, lt_min hε hδ, fun p hp => ?_⟩
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have h3 : p.2.2 < ε ∨ 1 - ε < p.2.2 := by
      rcases hp with hp | hp
      exacts [Or.inl (by linarith), Or.inr (by linarith)]
    have h4 : p.2.2 < δ ∨ 1 - δ < p.2.2 := by
      rcases hp with hp | hp
      exacts [Or.inl (by linarith), Or.inr (by linarith)]
    have h5 : G p = p := by
      conv_lhs => rw [← hfix p h3]
      exact hGF p
    rw [h5, fderiv_eq_id_of_levels hfix h3, h p h4]
    rfl

end Motion

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {T T' : RibbonTangle V} {A B : Boundary V} {D D' : Diagram A B}

/-- The figure of the diagram of the edges after a motion of space. -/
theorem figure_diagram_map {u : ℝ × ℝ → ℝ} {N N' F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : IsChart T.source T.target A B u) (hF : Differentiable ℝ F)
    (hN' : ∀ p, N' (F p) = fderiv ℝ F p (N p))
    (h : T.IsFramedStrands (fun c t => F (T.edge c t))
      fun c t => fderiv ℝ F (T.edge c t) (N (T.edge c t))) :
    (T.diagram hu h).figure = (slabFigure u N' (mapPoint F '' T.edgeFigure), ∅) := by
  have hd : ∀ c t, deriv (fun t => F (T.edge c t)) t =
      fderiv ℝ F (T.edge c t) (deriv (T.edge c) t) := fun c t =>
    ((hF _).hasFDerivAt.comp_hasDerivAt t
      ((T.contDiff_edge c).differentiable (by simp) t).hasDerivAt).deriv
  rw [strandFigure_diagram]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨c, t, ht, a, ha, b, hb, r, rfl⟩
    refine ⟨_, ⟨_, ⟨c, t, ht, a, ha, 1, one_pos, 0, rfl⟩, rfl⟩, b, hb, r / a, ?_⟩
    simp only [mapPoint, hN', hd, map_smul, smul_smul, div_mul_cancel₀ _ ha.ne']
  · rintro ⟨_, ⟨_, ⟨c, t, ht, x, hx, y, hy, r, rfl⟩, rfl⟩, b, hb, r', rfl⟩
    refine ⟨c, t, ht, x, hx, b, hb, r' * x, ?_⟩
    simp only [mapPoint, hN', hd, map_smul, smul_smul]

/-- **Pictures of isotopic ribbon tangles can be deformed into each other.** -/
theorem IsPicture.isDeformableTo_of_isotopic (hD : T.IsPicture D) (hD' : T'.IsPicture D')
    (h : T.Isotopic T') : D.IsDeformableTo D' := by
  obtain ⟨hs, ht, φ, eb, ea, ρb, ρa, hφ, hinv, h0, ⟨ε, hε, hfix⟩, hl, hb, ha, hann⟩ := h
  obtain ⟨u, N, hu, hN, hDf⟩ := hD
  choose G hG hGF hFG using hinv
  have hF : ∀ s, ContDiff ℝ ∞ fun p => φ (s, p) := fun s =>
    hφ.comp (contDiff_const.prodMk contDiff_id)
  have hF' : ∀ s p, Function.Injective (fderiv ℝ (fun p => φ (s, p)) p) := fun s p =>
    TangleStacking.injective_fderiv_of_leftInverse ((hF s).differentiable (by simp) p)
      ((hG s).differentiable (by simp) _) (hGF s)
  have hst := fun s => hN.isFramedStrands_motion (hF s) (hF' s)
    (Function.LeftInverse.injective (hGF s)) hε (hfix s)
  have hE := edgeFigure_of_isotopy hs ht ((hF 1).differentiable (by simp)) (hF' 1) hε (hfix 1) eb ea
    hl hb ha hann
  have h1 := isDeformableTo_of_step (T.isDeformationStep_diagram (u := fun _ => u)
    (γ := fun s c t => φ (s, T.edge c t))
    (ν := fun s c t => fderiv ℝ (fun p => φ (s, p)) (T.edge c t) (N (T.edge c t)))
    (hu.contDiff.comp contDiff_snd)
    (fun c => hφ.comp (contDiff_fst.prodMk ((T.contDiff_edge c).comp contDiff_snd)))
    (fun c => ContDiff.clm_apply (ContDiff.fderiv (m := ∞) (n := ∞)
      (f := fun (q : ℝ × ℝ) p => φ (q.1, p))
      (hφ.comp (contDiff_fst.fst.prodMk contDiff_snd)) ((T.contDiff_edge c).comp contDiff_snd)
      (by simp)) (hN.contDiff.comp ((T.contDiff_edge c).comp contDiff_snd)))
    (fun _ _ => hu) (fun s _ => hst s))
  have h2 := figure_diagram_map (N' := N) hu ((hF 0).differentiable (by simp))
    (fun p => by simp only [h0, fderiv_fun_id, ContinuousLinearMap.id_apply]) (hst 0)
  have h3 := figure_diagram_map
    (N' := fun q => fderiv ℝ (fun p => φ (1, p)) (G 1 q) (N (G 1 q))) hu
    ((hF 1).differentiable (by simp)) (fun p => by simp only [hGF]) (hst 1)
  have h4 : mapPoint (fun p => φ (0, p)) '' T.edgeFigure = T.edgeFigure := by
    have h5 : mapPoint (V := V) (fun p => φ (0, p)) = _root_.id := by
      funext z
      simp [mapPoint, h0]
    rw [h5, image_id]
  rw [h4] at h2
  rw [← hE] at h3
  refine (Diagram.isDeformableTo_of_figure_eq (hDf.trans h2.symm)).trans
    (h1.trans (IsPicture.isDeformableTo ⟨u, _, ?_, ?_, h3⟩ hD'))
  · rwa [← hs, ← ht]
  · exact hN.map (hF 1) (hG 1) (hGF 1) (det3_motion_pos hφ h0 hF') hE hε (hfix 1)

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
