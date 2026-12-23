/-
The diagram of a link with an unknotted component in which this component is one ring.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.GatherDraws
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Straighten

/-!
# A diagram with one ring

A link of at least two components whose first component is unknotted has a diagram that consists
of a word, one ring at the left of a bundle, and a word, the ring being the first component.

* `SkeinStructure.LoopExpansion.card_le_one_of_isWordIn_cup_cap`: one minimum and one maximum
  make one component.
* `SkeinStructure.LoopExpansion.exists_presents_ringBundle`: the diagram.
-/

open Set Autonomous.WordCat TangleB TangleB.RibbonCat Kontsevich Kontsevich.Plat Kontsevich.CutWalk

namespace SkeinStructure.LoopExpansion

variable {k : ℕ}

/-- A closed curve takes a height at which it is regular at two parameters of one period. -/
theorem exists_two_hits (T : TangleB 0 k) (c : Fin k) {τ η : ℝ}
    (hτ : circleHeight T c τ = η) (hne : (deriv (T.circle c) τ).2.2 ≠ 0) :
    ∃ a t t', a < t ∧ t < t' ∧ t' < a + 1 ∧ circleHeight T c t = η ∧ circleHeight T c t' = η := by
  have hper := T.circleHeight_periodic c
  have hcont := (T.contDiff_circleHeight c).continuous
  obtain ⟨a, ha⟩ : ∃ a, circleHeight T c a < η := by
    by_contra! h
    exact hne (IsLocalMin.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall fun σ => hτ.symm ▸ h σ) (hasDerivAt_circleHeight T c τ))
  obtain ⟨b, hb⟩ : ∃ b, η < circleHeight T c b := by
    by_contra! h
    exact hne (IsLocalMax.hasDerivAt_eq_zero
      (Filter.Eventually.of_forall fun σ => hτ.symm ▸ h σ) (hasDerivAt_circleHeight T c τ))
  obtain ⟨b', hb', he⟩ := hper.exists_mem_Ico zero_lt_one b a
  rw [he] at hb
  obtain ⟨t, ht, htη⟩ := intermediate_value_Ioo hb'.1 hcont.continuousOn ⟨ha, hb⟩
  obtain ⟨t', ht', ht'η⟩ := intermediate_value_Ioo' hb'.2.le hcont.continuousOn
    ⟨(hper a).symm ▸ ha, hb⟩
  exact ⟨a, t, t', ht.1, ht.2.trans ht'.1, ht'.2, htη, ht'η⟩

/-- A closed tangle cut into one minimum and one maximum has at most one component. -/
theorem card_le_one_of_isWordIn_cup_cap {T : TangleB 0 k} {b b' : Bool} {η : ℝ}
    (h0 : 0 < η) (h1 : η < T.height)
    (hlo : T.IsWordIn 0 T.width 0 η [] [⟨[], .cup b, []⟩])
    (hhi : T.IsWordIn 0 T.width η T.height [] [⟨[], .cap b', []⟩]) : k ≤ 1 := by
  obtain ⟨ζ, hζ0, hζ1, hlay, hreg⟩ := hlo.exists_layer_of_singleton
  obtain ⟨ζ', hζ0', hζ1', hlay', hreg'⟩ := hhi.exists_layer_of_singleton
  obtain ⟨l, hl⟩ := hreg' η ⟨le_rfl, h1.le⟩ hζ0'.ne
  obtain ⟨lt, hlt⟩ := hreg' T.height ⟨h1.le, le_rfl⟩ hζ1'.ne'
  obtain ⟨lb, hlb⟩ := hreg 0 ⟨le_rfl, h0.le⟩ hζ0.ne
  obtain rfl : lt = [] := hlt.eq_topWord.trans (TangleB.faceWord_of_no_arcs _ true)
  obtain rfl : lb = [] := hlb.eq_botWord.trans (TangleB.faceWord_of_no_arcs _ false)
  have hpath := hlo.isPath h0.le le_rfl h1.le hlb hl
  obtain rfl : l = [b, !b] := by
    obtain ⟨-, h⟩ := hpath
    simpa [IsPath, Slab.tgt, Gen.cod, sig] using h.symm
  have hC : IsCutBy T (fun j => if j = 0 then T.height else if j = 1 then η else 0)
      [slabRow (⟨[], .cap b', []⟩ : Slab RibbonCat.sig),
        slabRow (⟨[], .cup b, []⟩ : Slab RibbonCat.sig)] [[], [!b, b]] := by
    refine ⟨fun j hj => ?_, fun p hp => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rcases j with _ | _ | j <;> simp at hj ⊢ <;> linarith
    · obtain ⟨c, σ, rfl⟩ : ∃ c σ, T.circle c σ = p := by
        rw [carrier_eq_image_jets] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨c, σ, rfl⟩ := exists_circle_of_mem_jets hq
        exact ⟨c, σ, rfl⟩
      simpa using height_circle_mem_Ioo T c σ
    · rcases j with _ | _ | j <;> simp at hj ⊢
      exacts [hlt, hl]
    · rcases j with _ | _ | j <;> simp at hj ⊢ <;> rfl
    · rcases j with _ | _ | j <;> simp at hj ⊢
      exacts [Or.inr ⟨ζ', hζ0', hζ1', _, hlay', fun y hy hy' hne => hreg' y ⟨hy, hy'⟩ hne, rfl⟩,
        Or.inr ⟨ζ, hζ0, hζ1, _, hlay, fun y hy hy' hne => hreg y ⟨hy, hy'⟩ hne, rfl⟩]
  have hhit : ∀ c, ∃ a t t', a < t ∧ t < t' ∧ t' < a + 1 ∧
      circleHeight T c t = η ∧ circleHeight T c t' = η := fun c => by
    obtain ⟨τ, j, hj, hτ⟩ := hC.exists_hit_cut c
    have hτ' := height_circle_mem_Ioo T c τ
    change circleHeight T c τ ∈ Ioo 0 T.height at hτ'
    rcases j with _ | _ | j <;> simp at hj hτ
    · exact absurd hτ hτ'.2.ne
    · exact exists_two_hits T c hτ (vert_ne_zero_of_isLevelWord (hτ.symm ▸ hl))
    · exact absurd hτ hτ'.1.ne'
  choose a t t' hat htt ht' ht hte using hhit
  obtain ⟨g, hg⟩ : ∃ g : Fin k × Bool → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), ∀ c s, g (c, s) =
      (T.circle c (bif s then t' c else t c), deriv (T.circle c) (bif s then t' c else t c)) :=
    ⟨fun p => (T.circle p.1 (bif p.2 then t' p.1 else t p.1),
      deriv (T.circle p.1) (bif p.2 then t' p.1 else t p.1)), fun _ _ => rfl⟩
  have hgr : range g ⊆ T.levelJets 0 T.width η := by
    rintro - ⟨⟨c, s⟩, rfl⟩
    rw [hg]
    have h := jet_mem_levelJets T c (bif s then t' c else t c)
    cases s
    · simp only [cond_false, ht] at h ⊢; exact h
    · simp only [cond_true, hte] at h ⊢; exact h
  have hinj : g.Injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ e
    rw [hg, hg] at e
    obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp (congrArg Prod.fst e)
    have h₁ : a c < (bif s then t' c else t c) ∧ (bif s then t' c else t c) < a c + 1 := by
      cases s <;> constructor <;> dsimp <;> linarith [hat c, htt c, ht' c]
    have h₂ : a c < (bif s' then t' c else t c) ∧ (bif s' then t' c else t c) < a c + 1 := by
      cases s' <;> constructor <;> dsimp <;> linarith [hat c, htt c, ht' c]
    obtain rfl : n = 0 := by
      have u : (n : ℝ) < 1 := by linarith
      have v : (-1 : ℝ) < n := by linarith
      have u' : n < 1 := by exact_mod_cast u
      have v' : -1 < n := by exact_mod_cast v
      omega
    cases s <;> cases s' <;> simp at hn <;> first | rfl | linarith [htt c]
  have h := Set.ncard_le_ncard hgr hl.2.finite_levelJets
  rw [Set.ncard_range_of_injective hinj, hl.2.ncard_levelJets] at h
  simp at h
  omega

/-- **The diagram with one ring.** A link of at least two components whose first component is
unknotted is presented, with the writhes of the components as framings, by a diagram that has the
levels of one ring at the left of a bundle between left-normed levels of two words, the first
component being this ring with its first leg directed upwards. -/
theorem exists_presents_ringBundle {m : ℕ} (hm : 0 < m) (L : Link3 (m + 1))
    (hL : (L.component 0).IsotopicB Knot.unknot) :
    ∃ (D : ParenthesizedDiagram (m + 1)) (P R : List Bool) (up down : List Level.Shape)
      (H G : List (Slab RibbonCat.sig)),
      P ≠ [] ∧ D.Presents ⟨L, fun c => D.selfWrithe c⟩ ∧
      D.levels = up ++ (ringBundleLeftShapes true (leftComb (P.length - 1)) (leftComb R.length) 0
        (FreeMagma.length_pos _) ++ down) ∧
      DrawsLevels up G.reverse [] (P ++ R) ∧ DrawsLevels down H.reverse (P ++ R) [] ∧
      IsChain 1 up (leftNormed (P ++ R).length) ∧
      IsChain (leftNormed (P ++ R).length) down 1 ∧
      (∀ y, y ∈ D.walk 0 ↔ IsRingPlace up.length (ringBundleLeftMiddle true
        (leftComb (P.length - 1)) (leftComb R.length) 0 (FreeMagma.length_pos _)) y) ∧
      D.isUp (up.length + 1, 0) = true := by
  obtain ⟨S, W, ζ, hW, hw, hζ0, hζ1, hlo, hhi, hu, hLS⟩ :=
    exists_isLineWord_of_isotopicB_unknot L hL
  obtain ⟨P, R, H, G, T, η, hH, hG, hP, hη0, hη1, hT, hTlo, hThi, hTu, -, hiso⟩ :=
    exists_gathered_tangle hW hw hζ0 hζ1 hlo hhi hu
  have hne : P ≠ [] := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := hP.resolve_left fun h => h rfl
    obtain rfl : R = [] := by simpa [IsPath] using hH.symm
    have := card_le_one_of_isWordIn_cup_cap hη0 hη1 hTlo
      (by simpa [windingWord, strandOver, braidSlabs] using hThi)
    omega
  obtain ⟨D, up, down, hD, hlev, hup, hdown, hcup, hcdown, hwalk, hleg⟩ :=
    exists_draws_gathered hne hH hG hT hη0 hη1 hTlo hThi hTu
  refine ⟨D, P, R, up, down, H, G, hne, ⟨fun _ => rfl, T, circleLink3 T, hD, fun c t => ?_,
    hLS.trans (hiso.map ofBoxSpace ofBoxSpace.contDiff.contMDiff ofBoxSpace_injective fun x => ?_)⟩,
    hlev, hup, hdown, hcup, hcdown, hwalk, hleg⟩
  · exact ofBoxSpace_apply _
  · rw [mfderiv_eq_fderiv, ofBoxSpace.fderiv]
    exact ofBoxSpace_injective

end SkeinStructure.LoopExpansion
