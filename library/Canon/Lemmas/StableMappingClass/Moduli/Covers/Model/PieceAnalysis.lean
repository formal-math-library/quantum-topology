/-
Analyticity and openness of the local models, jointly in the parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Piece

/-!
# The models vary analytically

For parameters that depend analytically on a point of a normed space, without changing which nodes
are smoothed, the maps between annuli and models are analytic in the point and the variable, and
the models form an open set.
-/

open Set Metric Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c N n : ℕ}

section Coord

variable {w : E → Param c N n} {b : E} (hw : AnalyticAt ℂ w b) {z : ℂ}
include hw

/-- The critical value, as a function of the point and the variable. -/
theorem analyticAt_crit_fst (j : Fin c) :
    AnalyticAt ℂ (fun p : E × ℂ => (w p.1).1 j) (b, z) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin c => ℂ) j).analyticAt _).comp
    (analyticAt_fst.comp (hw.comp (f := Prod.fst) (x := (b, z)) analyticAt_fst))

/-- The two numbers at a node, as functions of the point and the variable. -/
theorem analyticAt_node_fst (k : Fin N) :
    AnalyticAt ℂ (fun p : E × ℂ => (w p.1).2.1 k) (b, z) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ × ℂ) k).analyticAt _).comp
    (analyticAt_fst.comp (analyticAt_snd.comp
      (hw.comp (f := Prod.fst) (x := (b, z)) analyticAt_fst)))

/-- The maps to the models are analytic while the same nodes are smoothed. -/
theorem analyticAt_toPiece (hb : ‖w b‖ < 1 / 8) (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b))
    (s : Cut c N) (hz : 1 < ‖z‖) :
    AnalyticAt ℂ (fun p : E × ℂ => toPiece (w p.1) s p.2) (b, z) := by
  rcases s with j | ⟨k, e⟩
  · exact (analyticAt_critRoot (norm_crit_lt_sq hb j hz)).comp₂
      (analyticAt_crit_fst hw j).neg analyticAt_snd
  · have hk := analyticAt_node_fst hw (z := z) k
    have h₁ : AnalyticAt ℂ (fun p : E × ℂ => ((w p.1).2.1 k).1) (b, z) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hk
    have h₂ : AnalyticAt ℂ (fun p : E × ℂ => ((w p.1).2.1 k).2) (b, z) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hk
    have hr : AnalyticAt ℂ (fun p : E × ℂ =>
        neckRoot (p.2 - ((w p.1).2.1 k).1) ((w p.1).2.1 k).2) (b, z) :=
      (analyticAt_neckRoot (four_norm_lt_sub_sq hb k hz)).comp₂ (analyticAt_snd.sub h₁) h₂
    have hn' : ∀ᶠ p : E × ℂ in 𝓝 (b, z), SameNodes (w p.1) (w b) :=
      (continuous_fst.continuousAt (x := (b, z))).eventually hn
    by_cases hs : e = true ∧ ((w b).2.1 k).2 ≠ 0
    · refine (h₂.div hr (neckRoot_ne_zero (four_norm_lt_sub_sq hb k hz))).congr ?_
      filter_upwards [hn'] with p hp
      exact (if_pos ⟨hs.1, fun h0 => hs.2 ((hp k).1 h0)⟩).symm
    · refine hr.congr ?_
      filter_upwards [hn'] with p hp
      exact (if_neg fun h => hs ⟨h.1, fun h0 => h.2 ((hp k).2 h0)⟩).symm

/-- The maps back from the models are analytic. -/
theorem analyticAt_fromPiece (hb : ‖w b‖ < 1 / 8) (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b))
    (q : Cut c N) (hu : z ∈ pieceRoom (w b) q) (hr : 1 < pieceRadius (w b) q z) :
    AnalyticAt ℂ (fun p : E × ℂ => fromPiece (w p.1) q p.2) (b, z) := by
  rcases q with j | ⟨k, e⟩
  · simp only [pieceRadius] at hr
    have h : ‖(w b).1 j‖ < ‖z‖ ^ 2 := by
      have h4 : 1 < ‖z ^ 2 + (w b).1 j‖ := by
        by_contra h
        have := Real.sqrt_le_sqrt (not_lt.1 h)
        rw [Real.sqrt_one] at this
        linarith
      have := norm_add_le (z ^ 2) ((w b).1 j)
      rw [norm_pow] at this
      linarith [Param.norm_crit_lt hb j]
    exact (analyticAt_critRoot h).comp₂ (analyticAt_crit_fst hw j) analyticAt_snd
  · have hk := analyticAt_node_fst hw (z := z) k
    have h₁ : AnalyticAt ℂ (fun p : E × ℂ => ((w p.1).2.1 k).1) (b, z) :=
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hk
    have h₂ : AnalyticAt ℂ (fun p : E × ℂ => ((w p.1).2.1 k).2) (b, z) :=
      ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hk
    by_cases ht : ((w b).2.1 k).2 = 0
    · refine (analyticAt_snd.add h₁).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually hn] with p hp
      simp [fromPiece, (hp k).2 ht]
    · exact (analyticAt_snd.add (h₂.div analyticAt_snd (hu.resolve_left ht).1)).add h₁

omit z in
/-- The disc to which a point of a model is glued is locally constant off the critical values. -/
theorem eventually_fromSide_eq (hb : ‖w b‖ < 1 / 8)
    (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b)) (q : Cut c N) {u : ℂ}
    (hu : u ∈ pieceRoom (w b) q) (hr : 1 < pieceRadius (w b) q u) :
    ∀ᶠ p : E × ℂ in 𝓝 (b, u), fromSide (w p.1) q p.2 = fromSide (w b) q u := by
  rcases q with j | ⟨k, e⟩
  · exact Eventually.of_forall fun _ => rfl
  have hn' : ∀ᶠ p : E × ℂ in 𝓝 (b, u), SameNodes (w p.1) (w b) :=
    (continuous_fst.continuousAt (x := (b, u))).eventually hn
  by_cases ht : ((w b).2.1 k).2 = 0
  · filter_upwards [hn'] with p hp
    simp [fromSide, ht, (hp k).2 ht]
  · have hne : ‖u‖ ^ 2 ≠ ‖((w b).2.1 k).2‖ := by
      refine norm_sq_ne_of_lt ?_
      obtain ⟨hd, ht'⟩ := Param.norm_node_lt hb k
      simp only [pieceRadius] at hr
      have := norm_add_le (u + ((w b).2.1 k).2 / u) ((w b).2.1 k).1
      nlinarith
    have hc₁ : ContinuousAt (fun p : E × ℂ => ‖p.2‖ ^ 2) (b, u) := by fun_prop
    have hc₂ : ContinuousAt (fun p : E × ℂ => ‖((w p.1).2.1 k).2‖) (b, u) :=
      (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp
        (analyticAt_node_fst hw (z := u) k)).continuousAt.norm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [hn', hc₁.eventually_lt hc₂ hlt] with p hp hp'
      simp [fromSide, ht, (hp k).not.2 ht, hp', hlt]
    · filter_upwards [hn', hc₂.eventually_lt hc₁ hgt] with p hp hp'
      simp [fromSide, ht, (hp k).not.2 ht, hp'.not_gt, hgt.not_gt]

omit z in
/-- The radius is continuous on the models. -/
theorem continuousAt_pieceRadius (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b))
    (q : Cut c N) {u : ℂ} (hu : u ∈ pieceRoom (w b) q) :
    ContinuousAt (fun p : E × ℂ => pieceRadius (w p.1) q p.2) (b, u) := by
  rcases q with j | ⟨k, e⟩
  · exact Real.continuous_sqrt.continuousAt.comp
      (((analyticAt_snd.pow 2).add (analyticAt_crit_fst hw j)).continuousAt.norm)
  · have hk := analyticAt_node_fst hw (z := u) k
    have h₁ := (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp hk).continuousAt
    have h₂ := (((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp hk).continuousAt
    by_cases ht : ((w b).2.1 k).2 = 0
    · refine (((continuous_snd.continuousAt).add h₁).norm).congr ?_
      filter_upwards [continuous_fst.continuousAt.eventually hn] with p hp
      simp [pieceRadius, (hp k).2 ht]
    · exact ((continuous_snd.continuousAt.add
        (h₂.div continuous_snd.continuousAt (hu.resolve_left ht).1)).add h₁).norm

omit z [NormedSpace ℂ E] hw in
/-- The room of a model is open. -/
theorem eventually_mem_pieceRoom (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b)) (q : Cut c N)
    {u : ℂ} (hu : u ∈ pieceRoom (w b) q) :
    ∀ᶠ p : E × ℂ in 𝓝 (b, u), p.2 ∈ pieceRoom (w p.1) q := by
  rcases q with j | ⟨k, e⟩
  · exact Eventually.of_forall fun _ => trivial
  rcases hu with ht | ⟨hu, he⟩
  · filter_upwards [continuous_fst.continuousAt.eventually hn] with p hp
    exact Or.inl ((hp k).2 ht)
  · filter_upwards [continuous_snd.continuousAt.eventually_ne hu] with p hp
    exact Or.inr ⟨hp, he⟩

omit z in
/-- The models form an open set in the point and the variable. -/
theorem eventually_mem_pieceDom (hn : ∀ᶠ b' in 𝓝 b, SameNodes (w b') (w b)) (q : Cut c N)
    {u : ℂ} (hu : u ∈ pieceDom (w b) q) :
    ∀ᶠ p : E × ℂ in 𝓝 (b, u), p.2 ∈ pieceDom (w p.1) q :=
  (eventually_mem_pieceRoom hn q hu.1).and
    ((continuousAt_pieceRadius hw hn q hu.1).eventually_lt continuousAt_const hu.2)

end Coord

/-- A model is open. -/
theorem isOpen_pieceDom (w : Param c N n) (q : Cut c N) : IsOpen (pieceDom w q) := by
  refine isOpen_iff_mem_nhds.2 fun u hu => ?_
  have h := eventually_mem_pieceDom (w := fun _ : ℂ => w) (b := 0) analyticAt_const
    (Eventually.of_forall fun _ _ => Iff.rfl) q hu
  exact (Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually h

end StableMappingClass.Moduli
