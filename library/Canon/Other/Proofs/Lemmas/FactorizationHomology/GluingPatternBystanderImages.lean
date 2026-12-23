import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.BesideRows

/-!
# Images of the loop of two discs when the waiting disc is split or the moving one forgotten

When the moving disc is forgotten the loop of the standard pair becomes trivial. When the waiting
disc is split into any row of smaller discs it becomes the loop of the first point of a larger
standard family round the handle.

## Main definitions

* `Canon.GluingPattern.bystanderPair`: the second disc split in halves.

## Main results

* `Canon.GluingPattern.map_drop_discFrontLoop`: forgetting the moving disc.
* `Canon.GluingPattern.map_shadow_precomp_discFrontLoop`: a row in the waiting disc.
* `Canon.GluingPattern.map_shadow_bystanderPair_discFrontLoop`: the waiting disc split in halves.
-/

open CategoryTheory Set Topology Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ModuleCocone (standard)

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- With the others in a row to the right of all bands the crossing of the first point is, between
the canonical classes, the loop round the handle. -/
theorem crossingPath_comp_canonicalHom_of_row (a : Fin n) {w : Fin (r + 1) → ℂ}
    (hre : ∀ i : Fin r, 4 * (n : ℝ) ≤ (w i.succ).re) (him : ∀ i : Fin r, 0 < (w i.succ).im)
    (hmono : StrictMono fun i : Fin r => (w i.succ).re) :
    ∃ (hw : IsBystander (0 : Fin (r + 1)) w)
      (h : ∀ s, P.order (P.crossingFamily a hw s) = 1),
      pathHom (P.crossingPath a hw) ≫ P.canonicalHom _ (h 1) =
        P.canonicalHom _ (h 0) ≫ pathHom (P.frontLoop a r) := by
  obtain ⟨β, hval⟩ : ∃ β : Path w (frontBystanders n r),
      ∀ x i, β x i = lineMapPoint (w i) (frontBystanders n r i) x :=
    ⟨{ toFun := fun x i => lineMapPoint (w i) (frontBystanders n r i) x
       continuous_toFun := by simp only [lineMapPoint]; fun_prop
       source' := by funext i; simp [lineMapPoint]
       target' := by funext i; simp [lineMapPoint] }, fun _ _ => rfl⟩
  have hre' (x : I) (i : Fin r) : 4 * (n : ℝ) ≤ (β x i.succ).re := by
    have h₁ := hre i
    have h₂ : 4 * (n : ℝ) ≤ (frontBystanders n r i.succ).re := by
      simp [frontBystanders]
      linarith
    rw [hval]
    simp only [lineMapPoint, add_re, re_ofReal_mul]
    nlinarith [x.2.1, x.2.2, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 x.2.2),
      mul_le_mul_of_nonneg_left h₂ x.2.1]
  have hmono' (x : I) : StrictMono fun i : Fin r => (β x i.succ).re := fun i j hij => by
    have h₁ : (w i.succ).re < (w j.succ).re := hmono hij
    have h₂ : (frontBystanders n r i.succ).re < (frontBystanders n r j.succ).re := by
      simpa [frontBystanders] using Fin.lt_def.1 hij
    show (β x i.succ).re < (β x j.succ).re
    rw [hval, hval]
    simp only [lineMapPoint, add_re, re_ofReal_mul]
    rcases x.2.1.eq_or_lt with e | e
    · simpa [← e] using h₁
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.2 x.2.2))
        (mul_lt_mul_of_pos_left h₂ e)
  have hβ (x : I) : IsBystander (0 : Fin (r + 1)) (β x) := by
    refine ⟨fun i hi j hj e => ?_, fun i hi => ?_⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
      exact congrArg Fin.succ ((hmono' x).injective (congrArg re e))
    · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hi
      rw [hval]
      exact im_lineMapPoint_pos (him k) (by simp [frontBystanders]) x
  have hord' (x s : I) : P.order (P.crossingFamily a (hβ x) s) = 1 := by
    refine P.order_eq_iff.2 fun i j hij => lexKey_lt_lexKey.2 (.inl ?_)
    simp only [Equiv.Perm.coe_one, id]
    revert hij
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij
    · exact absurd hij (lt_irrefl _)
    · rw [point_crossingFamily_self, P.position_crossingFamily_of_ne a _ s (Fin.succ_ne_zero l)]
      exact (P.re_position_bandMiddle_lt a s).trans_le (hre' x l)
    · exact absurd hij (Fin.not_lt_zero _)
    · rw [P.position_crossingFamily_of_ne a _ s (Fin.succ_ne_zero k),
        P.position_crossingFamily_of_ne a _ s (Fin.succ_ne_zero l)]
      exact hmono' x (Fin.succ_lt_succ_iff.1 hij)
  have hw : IsBystander (0 : Fin (r + 1)) w := β.source ▸ hβ 0
  have hws (s : I) : P.order (P.crossingFamily a hw s) = 1 := by
    simpa only [β.source] using hord' 0 s
  refine ⟨hw, hws, ?_⟩
  have hB (s : I) : pathHom (P.bystanderPath a β hβ s) ≫
      P.canonicalHom _ (P.order_crossingFamily_front a s) = P.canonicalHom _ (hws s) := by
    refine P.pathHom_comp_canonicalHom _ (fun i => ?_) (fun _ _ => one_mem_slitPlane)
      (fun x => (congrArg P.order (show P.bystanderPath a β hβ s x =
        P.crossingFamily a (hβ x) s from rfl)).trans (hord' x s)) _ _
    rcases eq_or_ne i 0 with rfl | hi
    · exact (continuous_const (y := P.position (P.bandMap (a, bandMiddle s)))).congr
        fun x => (congrArg P.position (P.point_crossingFamily_self a (hβ x) s)).symm
    · exact ((continuous_apply i).comp β.continuous).congr fun x =>
        (P.position_crossingFamily_of_ne a (hβ x) s hi).symm
  have e := pathHom_eq (P.homotopic_crossingPath a β hβ)
  rw [pathHom_trans, pathHom_trans] at e
  rw [← hB 1, reassoc_of% e, P.crossingPath_comp_canonicalHom, ← hB 0, Category.assoc]

/-- Beside a row with the looping disc first the discs are in the order of their numbers. -/
theorem order_beside_standard_zero {K : DiscConfiguration (r + 1) 2} (hK : K.IsBesideRow 0) :
    P.order (P.shadow (r + 1) (K.precomp (standard P.frontDisc 2).as)) = 1 :=
  (order_beside_standard hK).trans (by rw [Fin.cycleRange_zero]; rfl)

/-- The loop of the pair, with the waiting disc split into a row, is the loop of the first point
round the handle. -/
theorem map_shadow_precomp_discFrontLoop (a : Fin n) {K : DiscConfiguration (r + 1) 2}
    (hK : K.IsBesideRow 0) :
    (FundamentalGroupoid.map (P.shadow (r + 1))).map
          ((FundamentalGroupoid.map K.precomp).map (P.discFrontLoop a)) ≫
        P.canonicalHom _ (P.order_beside_standard_zero hK) =
      P.canonicalHom _ (P.order_beside_standard_zero hK) ≫ pathHom (P.frontLoop a r) := by
  obtain ⟨L, -⟩ := P.nonempty_frontLift a one_pos
  have hone : (0 : Fin (r + 1)).cycleRange.symm = 1 := by rw [Fin.cycleRange_zero]; rfl
  have straight {c c' : P.PointFamily (r + 1)} (e : P.order c = P.order c')
      (h : P.order c = 1) (h' : P.order c' = 1) :
      P.straightHom c c' e ≫ P.canonicalHom c' h' = P.canonicalHom c h := by
    rw [straightHom_eq h h', Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [L.eq_discFrontLoop]
  refine (congrArg (· ≫ _) (P.map_map_pieces K.precomp L.shrink L.lower L.cross L.upper)).trans ?_
  have key := comp_eq_comp_of_squares (C := FundamentalGroupoid (P.PointFamily (r + 1)))
    (k := P.canonicalHom _ (P.order_beside_standard_zero hK))
    (k' := P.canonicalHom _ ((L.order_beside_base hK).trans hone))
    (k₀ := P.canonicalHom _ ((L.order_beside_start hK).trans hone))
    (k₁ := P.canonicalHom _ ((L.order_beside_stop hK).trans hone))
    (X := pathHom (P.frontLoop a r)) (Y := 𝟙 _)
    (f := pathHom ((L.shrink.map K.precomp.continuous).map (P.shadow (r + 1)).continuous))
    (g₀ := pathHom ((L.lower.map K.precomp.continuous).map (P.shadow (r + 1)).continuous))
    (m := pathHom ((L.cross.map K.precomp.continuous).map (P.shadow (r + 1)).continuous))
    (g₁ := pathHom ((L.upper.map K.precomp.continuous).map (P.shadow (r + 1)).continuous))
    ?_ ?_ ?_ ?_
  · rw [Category.comp_id] at key
    exact key
  · rw [L.pathHom_beside_shrink hK]
    exact straight _ _ _
  · rw [L.pathHom_beside_lower hK]
    exact straight _ _ _
  · have hb (i : Fin r) : |(K.centre i.succ).re| ≤ 1 := (abs_re_le_norm _).trans
      (by linarith [K.inside i.succ, norm_nonneg (K.scale i.succ)])
    obtain ⟨_, hws, hcross⟩ := P.crossingPath_comp_canonicalHom_of_row a
      (w := besidePlaces n L.ε K)
      (fun i => by
        have := abs_le.1 (hb i)
        simp [besidePlaces, frontBystanders]
        nlinarith [L.pos, L.ε_le_half])
      (fun i => (isBystander_besidePlaces (n := n) hK L.pos).2 i.succ (Fin.succ_ne_zero i))
      fun i l hil => by
        simp only [besidePlaces, add_re, re_ofReal_mul]
        exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left
          (hK.re_centre_lt _ _ (Fin.succ_ne_zero i) (Fin.succ_ne_zero l)
            (Fin.succ_lt_succ_iff.2 hil)) L.pos)
    obtain ⟨g₀, g₁, e⟩ := L.pathHom_beside_cross hK
    rw [← straight g₁ _ (hws 1), ← Category.assoc, e, Category.assoc, hcross, ← Category.assoc,
      straight g₀ ((L.order_beside_start hK).trans hone) (hws 0)]
  · rw [L.pathHom_beside_upper hK, Category.comp_id]
    exact straight _ _ _

/-- The second disc split in halves, the first one kept. -/
def bystanderPair : DiscConfiguration 3 2 where
  target := ![0, 1, 1]
  centre := ![0, -1 / 2, 1 / 2]
  scale := ![1, 1 / 2, 1 / 2]
  scale_ne_zero i := by fin_cases i <;> simp
  inside i := by fin_cases i <;> norm_num
  separated i j h ht := by
    fin_cases i <;> fin_cases j <;> simp at h ht ⊢ <;> norm_num

theorem isBesideRow_bystanderPair : bystanderPair.IsBesideRow 0 where
  im_centre i := by fin_cases i <;> simp [bystanderPair]
  im_scale i := by fin_cases i <;> simp [bystanderPair]
  re_scale_pos i := by fin_cases i <;> simp [bystanderPair]
  target_self := rfl
  centre_self := rfl
  target_of_ne i hi := by fin_cases i <;> first | exact absurd rfl hi | rfl
  re_centre_lt i l hi hl h := by
    fin_cases i <;> fin_cases l <;> simp at hi hl h
    simp [bystanderPair]
    norm_num

/-- Splitting the exchanged second disc and turning it to the back is the split of the second. -/
theorem bystanderPair_precomp (e : DiscEmbeddings P.orientation 2) :
    bystanderPair.precomp e = (DiscConfiguration.relabel (rotateThree 0)).precomp
      ((DiscConfiguration.pair 1).precomp
        ((DiscConfiguration.relabel (swapFirst 0)).precomp e)) := by
  have hr : ⇑(rotateThree 0) = ![2, 0, 1] := by decide
  have hs : ⇑(swapFirst 0) = ![1, 0] := by decide
  refine DiscEmbeddings.ext fun i z => congrArg e.1 ?_
  refine Prod.ext ?_ (Subtype.ext ?_) <;> fin_cases i <;>
    simp [DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.relabel, bystanderPair,
      hr, hs]
  · rfl
  · exact show (z : ℂ) = 0 + 1 * z by ring

/-- The loop of the pair with the waiting disc split in halves is the loop among three points. -/
theorem map_shadow_bystanderPair_discFrontLoop (a : Fin n) :
    (FundamentalGroupoid.map (P.shadow 3)).map
          ((FundamentalGroupoid.map bystanderPair.precomp).map (P.discFrontLoop a)) ≫
        P.canonicalHom _ (P.order_beside_standard_zero isBesideRow_bystanderPair) =
      P.canonicalHom _ (P.order_beside_standard_zero isBesideRow_bystanderPair) ≫
        pathHom (P.frontLoop a 2) :=
  P.map_shadow_precomp_discFrontLoop a isBesideRow_bystanderPair

/-- Forgetting the moving disc trivialises the loop of the pair. -/
theorem map_drop_discFrontLoop (a : Fin n) :
    (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map (P.discFrontLoop a) =
      𝟙 _ := by
  obtain ⟨L, hεle⟩ := P.nonempty_frontLift a (δ := 1 / 2) (by norm_num)
  refine (FundamentalGroupoid.map (P.shadow 1)).map_injective ?_
  rw [CategoryTheory.Functor.map_id, L.eq_discFrontLoop]
  refine (P.map_map_pieces (DiscConfiguration.drop 1).precomp L.shrink L.lower L.cross
    L.upper).trans ?_
  have hcen (x : DiscEmbeddings P.orientation 2) (i : Fin 1) :
      ((DiscConfiguration.drop 1).precomp x).centres i = x.centres 1 := by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact congrArg x.1 (Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun,
      DiscConfiguration.drop, planeDiscCentre])))
  have hone : ∀ {x y : DiscEmbeddings P.orientation 2} (E : Path x y),
      (∀ t, ∃ u : ℝ, 0 < u ∧ P.IsRound (E t) fun _ => (u : ℂ)) →
      (∀ t, 0 < (P.position ((E t).centres 1)).im) →
      pathHom ((E.map (DiscConfiguration.drop 1).precomp.continuous).map
          (P.shadow 1).continuous) ≫ P.canonicalHom _
              (Subsingleton.elim _ (1 : Equiv.Perm (Fin 1))) =
        P.canonicalHom _ (Subsingleton.elim _ (1 : Equiv.Perm (Fin 1))) := fun {x y} E hE him => by
    refine pathHom_map_shadow_absorbed _ (fun t => ?_) (fun i => ?_)
      (fun _ => Subsingleton.elim _ _) _ _
    · obtain ⟨u, hu, hr⟩ := hE t
      exact IsRound.hasPositiveFramings_precomp (b := fun _ => u) hr (fun _ => hu) _ fun j =>
        ⟨1, one_pos, by simp [DiscConfiguration.drop]⟩
    · simp only [Path.map_coe, Function.comp_apply, hcen]
      exact P.continuous_position_of_im_pos
        ((P.continuous_eval_embedding 1).comp (E.continuous.prodMk continuous_const)) him
  have hlift {c c' : P.PointFamily 2} {x y : DiscEmbeddings P.orientation 2} {E : Path x y}
      {γ : Path c c'} (h : IsRoundLift L.ε E γ) (hγ : ∀ t, P.IsFrontClear (γ t)) :=
    hone E (fun t => ⟨L.ε, L.pos, (h t).1⟩) fun t => by
      rw [(h t).2]
      exact one_pos.trans_le (hγ t).1
  have hS := hone L.shrink (fun t => by
    obtain ⟨⟨u, hu, h⟩, -⟩ := L.isHalfPlaneRound_shrink t
    exact ⟨u, hu.1, h.isRound⟩) fun t => by simp [(L.isHalfPlaneRound_shrink t).2]
  have key := comp_eq_comp_of_squares (Y := 𝟙 _) (X := 𝟙 _) hS
    (hlift L.isRoundLift_lower (P.isFrontClear_frontApproach a 0))
    ((hlift L.isRoundLift_cross (P.isFrontClear_crossingFamily a)).trans (Category.comp_id _).symm)
    ((hlift L.isRoundLift_upper (P.isFrontClear_frontApproach a 1)).trans
      (Category.comp_id _).symm)
  rw [Category.comp_id, Category.comp_id] at key
  exact (cancel_mono _).1 (key.trans (Category.id_comp _).symm)

end Canon.GluingPattern

end
