import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.CrossingLegs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.JumpPair
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MergeValue

/-!
# The value of a pair crossing a band

When the first of standard points climbs a little across the cocore of a band and a point near it
follows, from above it on the lower leg to above it on the upper one, the value of the two is that
of the crossing at the merged labels: the two jumps are the jump of the product.

## Main results

* `Canon.GluingPattern.step_step_climb`: the two jumps.
* `Canon.GluingPattern.exists_crossing_value`: the value.
-/

open CategoryTheory MonoidalCategory Set Topology Filter Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  {ν : Equiv.Perm (Fin (r + 1))} {p : Fin n}
  {hw : IsBystander 0 (HalfPlaneTuple.standard (r := r + 1) ν).1}

omit [BalancedBraided A] in
/-- The two jumps of the pair, the second point first, are the jump of the product. -/
theorem step_step_climb (hmul : IsMultiplicativeJump (J p)) {s : I} {ε : ℝ} (hs : 0 < (s : ℝ))
    (hε : 0 < ε) (hε₁ : ε < 1 / 4) {v₁ v₃ : P.CrossingPairs p hw}
    (e₁ : v₁.1 = (0, bandPoint ε 0)) (e₃ : v₃.1 = (s, bandPoint 0 ((s : ℝ) / 2 + ε)))
    (hU' : keyList (P.key (P.crossingPair p hw v₃)) =
      (keyList (P.key (P.crossingFamily p hw s))).flatMap (DiscTuple.mergeBlocks r)) :
    ∃ hk₁ : keyList (keysOf (P.landKey (P.crossingPair p hw v₁)) fun _ => none) =
        (keyList (P.key (P.crossingFamily p hw 0))).flatMap (DiscTuple.mergeBlocks r),
      step (J p) (keysOf (P.landKey (P.crossingPair p hw v₁)) fun _ => none)
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (Function.update (fun _ => none) 1 (some p)))
          1 ≪≫
        step (J p)
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (Function.update (fun _ => none) 1 (some p)))
          (keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p)) 0 =
      blockValueIso a (DiscTuple.mergeBlockIso A) hk₁ ≪≫
        Functor.isoWhiskerLeft _
          (step (J p) (P.key (P.crossingFamily p hw 0)) (P.key (P.crossingFamily p hw s)) 0) ≪≫
        (blockValueIso a (DiscTuple.mergeBlockIso A) hU').symm ≪≫
          braid a (P.key (P.crossingPair p hw v₃))
            (keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p)) := by
  have pos₁ := position_crossingPair_lower v₁ (congrArg Prod.fst e₁) (by rw [e₁, bandPoint_im])
  have pos₃ := position_crossingPair_upper v₃ (by rw [e₃]; exact hs)
    (by rw [e₃, bandPoint_im]; linarith)
  rw [e₁] at pos₁
  rw [e₃] at pos₃
  have k₁ := key_eq_lexKey pos₁
  have k₃ := key_eq_lexKey pos₃
  have near : ∀ {b b' a' : ℝ}, 0 ≤ a' → a' ≤ ε → IsNearMiddle ν (P.snd p : ℕ) (Fin.cons 0 id)
      (pairPositions ν (P.upperEnd p (bandPoint 0 b)) (P.upperEnd p (bandPoint a' b'))) :=
    fun h₀ h₁ => isNearMiddle_upper h₀ (by linarith)
  have can₂ := canLand_climbJumps (ε := ε) e₁
  have land₂ := landing_climbJumps (ε := ε) e₁
  have hk₁ : keyList (keysOf (P.landKey (P.crossingPair p hw v₁)) fun _ => none) =
      (keyList (P.key (P.crossingFamily p hw 0))).flatMap (DiscTuple.mergeBlocks r) := by
    show keyList (P.key (P.crossingPair p hw v₁)) = _
    rw [k₁, key_eq_lexKey position_crossingFamily_lower]
    refine keyList_split_of_nearMiddle
      (isNearMiddle_singlePositions (abs_re_lowerEnd_sub p (by simp)))
      (isNearMiddle_lower hε.le (by linarith)) ?_ ?_ (P.lexKey_lowerEnd_lt p hε.le (.inl hε))
    · exact (funext position_crossingFamily_lower : _ = _) ▸
        P.injective_position.comp (P.crossingFamily p hw 0).2.1
    · exact (funext pos₁ : _ = _) ▸ P.injective_position.comp (P.crossingPair p hw v₁).2.1
  refine ⟨hk₁, ?_⟩
  have keys : keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p) = fun j => lexKey
      (pairPositions ν (P.upperEnd p (bandPoint 0 0)) (P.upperEnd p (bandPoint ε 0)) j) :=
    funext fun j => congrArg lexKey (land₂ j)
  have hinj : ∀ o, (∀ j, P.CanLand (P.crossingPair p hw v₁) j (o j)) →
      Function.Injective (keysOf (P.landKey (P.crossingPair p hw v₁)) o) :=
    fun o ho => lexKey_injective.comp (P.injective_landing ho)
  refine step_step_merge (Φ := J p)
    (k' := keysOf (P.landKey (P.crossingPair p hw v₁)) fun _ => none)
    (m := keysOf (P.landKey (P.crossingPair p hw v₁)) (Function.update (fun _ => none) 1 (some p)))
    (t := keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p))
    (l' := P.key (P.crossingPair p hw v₃)) hmul (hinj _ fun _ => trivial)
    (hinj _ fun j => by
      rcases eq_or_ne j 1 with rfl | hj
      · simpa [climbJumps_apply.2.1] using can₂ 1
      · rw [Function.update_of_ne hj]; trivial)
    (P.injective_key _) (hinj _ can₂) hk₁ hU'
    (by
      show P.key (P.crossingPair p hw v₁) 0 < P.key (P.crossingPair p hw v₁) 1
      rw [k₁]
      exact P.lexKey_lowerEnd_lt p hε.le (.inl hε))
    (fun x y hx hy e => by
      simpa [keysOf, Function.update_of_ne hx, Function.update_of_ne hy] using e)
    (fun x y hx hy e => by
      simpa [keysOf, climbJumps, Function.update_of_ne hx, Function.update_of_ne hy] using e)
    (by
      show lexKey (P.landing _ 0 _) < lexKey (P.landing _ 1 _)
      rw [Function.update_of_ne (by simp), Function.update_self, ← climbJumps_apply.2.1, land₂]
      show lexKey (P.position _) < _
      rw [pos₁]
      refine lexKey_lt_lexKey.2 (.inl ?_)
      have : ((P.fst p : ℕ) : ℝ) + 1 ≤ (P.snd p : ℕ) := by exact_mod_cast P.lt p
      simp [pairPositions, lowerEnd, upperEnd]
      linarith)
    (fun x y hxy hyx => by
      rw [k₃] at hxy
      rw [keys] at hyx
      by_cases h0 : (Fin.cons 0 id : Fin (r + 2) → Fin (r + 1)) x = 0 ∧
          (Fin.cons 0 id : Fin (r + 2) → Fin (r + 1)) y = 0
      · revert h0 hxy hyx
        refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) x <;>
          refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) y <;> intro hxy hyx h0
        · exact absurd hxy (lt_irrefl _)
        · exact ⟨rfl, rfl⟩
        · exact absurd h0.2 (fun e => Fin.succ_ne_zero j e)
        · exact absurd hxy (lexKey_lt_lexKey.2 (.inr ⟨by simp [pairPositions, upperEnd],
            by simp [pairPositions, upperEnd, hε]⟩) : lexKey _ < lexKey _).not_gt
        · exact absurd hxy (lt_irrefl _)
        · exact absurd h0.2 (fun e => Fin.succ_ne_zero j e)
        all_goals exact absurd h0.1 (fun e => Fin.succ_ne_zero i e)
      · exact absurd ((near le_rfl hε.le).lt (near hε.le le_rfl) rfl rfl hxy
          (not_and_or.1 h0)) hyx.not_gt)

/-- The value along the pairs crossing the band a little way. -/
theorem exists_crossing_value_of_lt (hJ : P.JumpsExchange J) (hmul : IsMultiplicativeJump (J p))
    {s : I} {ε : ℝ} (hs : 0 < (s : ℝ)) (hε : 0 < ε)
    (hsε : (s : ℝ) / 2 + 2 * ε < P.crossingRadius p hw) :
    ∃ (h : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw 0) ε)
      (h' : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw s) ε)
      (hΛ : P.IsFramingLog (P.crossingFamily p hw 0) 0)
      (hΛ' : P.IsFramingLog (P.crossingFamily p hw s) 0)
      (w : Path (P.uprightCoords h hΛ) (P.uprightCoords h' hΛ'))
      (q : Path (P.crossingFamily p hw 0) (P.crossingFamily p hw s)),
      (∀ t, q t = P.crossingFamily p hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))) ∧
      (patternValue J hJ (r + 2)).map (pathHom ((w.map
          (P.pairFamily (P.crossingFamily p hw 0)).continuous).cast
          (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm)) ≫
          (mergeValue hJ _ h'.length).hom =
        (mergeValue hJ _ h.length).hom ≫ Functor.whiskerLeft (DiscTuple.merge A r)
          ((patternValue J hJ (r + 1)).map (pathHom q)) := by
  have hq := (P.isCrossingRadius p hw).le_quarter
  have hε4 : ε < 1 / 4 := by linarith
  have hs4 : (s : ℝ) / 2 < 1 / 4 := by linarith
  let ρ : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one ((t : ℝ) * s),
    continuous_projIcc.comp (by fun_prop)⟩
  have hρ : ∀ t : I, (ρ t : ℝ) = (t : ℝ) * s := fun t => by
    show ((projIcc 0 1 zero_le_one _ : I) : ℝ) = _
    rw [projIcc_of_mem _ (unitInterval.mul_mem t.2 s.2)]
  have hρ₀ : ρ 0 = 0 := Subtype.ext (by rw [hρ]; simp)
  have hρ₁ : ρ 1 = s := Subtype.ext (by rw [hρ]; simp)
  have mA : ∀ t : I, ((0 : I), bandPoint ((t : ℝ) * ε) (-((1 - (t : ℝ)) * ε))) ∈
      P.crossingPairSet p hw := fun t => by
    have := t.2.1
    have := t.2.2
    refine mem_crossingPairSet (by rw [Icc.coe_zero, zero_div]; exact abs_nonneg _) (by positivity)
      ?_ ?_
    · rw [abs_neg, abs_of_nonneg (by nlinarith)]; linarith
    · rcases t.2.1.eq_or_lt with e | e
      · right; rw [← e]; simp [hε.ne']
      · exact .inl (mul_pos e hε)
  have mB : ∀ t : I, (ρ t, bandPoint ε ((t : ℝ) * s / 2)) ∈ P.crossingPairSet p hw := fun t => by
    have h₀ : 0 ≤ (t : ℝ) * s := mul_nonneg t.2.1 hs.le
    have h₁ : (t : ℝ) * s ≤ s := mul_le_of_le_one_left hs.le t.2.2
    refine mem_crossingPairSet (by rw [hρ, abs_of_nonneg (by linarith)]) hε.le ?_ (.inl hε)
    rw [abs_of_nonneg (by linarith)]
    linarith
  have mC : ∀ t : I, (s, bandPoint ((t : ℝ) * ε) ((s : ℝ) / 2 + (1 - (t : ℝ)) * ε)) ∈
      P.crossingPairSet p hw := fun t => by
    have := t.2.1
    have := t.2.2
    have h₀ : 0 ≤ (1 - (t : ℝ)) * ε := mul_nonneg (by linarith) hε.le
    refine mem_crossingPairSet ?_ (by positivity) ?_ ?_ <;>
      rw [abs_of_nonneg (by linarith)]
    · linarith
    · nlinarith
    · rcases t.2.2.eq_or_lt with e | e
      · left; rw [e]; linarith
      · right; nlinarith
  have m₀ : ((0 : I), bandPoint 0 (-ε)) ∈ P.crossingPairSet p hw := by simpa using mA 0
  have m₁ : ((0 : I), bandPoint ε 0) ∈ P.crossingPairSet p hw := by simpa using mA 1
  have m₂ : (s, bandPoint ε ((s : ℝ) / 2)) ∈ P.crossingPairSet p hw := by simpa [hρ₁] using mB 1
  have m₃ : (s, bandPoint 0 ((s : ℝ) / 2 + ε)) ∈ P.crossingPairSet p hw := by simpa using mC 0
  have hc : ∀ {f g : I → ℝ}, Continuous f → Continuous g →
      Continuous fun t => bandPoint (f t) (g t) := fun hf hg => by
    unfold bandPoint
    fun_prop
  let v₀ : P.CrossingPairs p hw := ⟨_, m₀⟩
  let v₁ : P.CrossingPairs p hw := ⟨_, m₁⟩
  let v₂ : P.CrossingPairs p hw := ⟨_, m₂⟩
  let v₃ : P.CrossingPairs p hw := ⟨_, m₃⟩
  let γA : Path v₀ v₁ := ⟨⟨fun t => ⟨_, mA t⟩,
    (continuous_const.prodMk (hc (by fun_prop) (by fun_prop))).subtype_mk _⟩,
    Subtype.ext (by simp [v₀]), Subtype.ext (by simp [v₁])⟩
  let γB : Path v₁ v₂ := ⟨⟨fun t => ⟨_, mB t⟩,
    (ρ.continuous.prodMk (hc (by fun_prop) (by fun_prop))).subtype_mk _⟩,
    Subtype.ext (by simp [v₁, hρ₀]), Subtype.ext (by simp [v₂, hρ₁])⟩
  let γC : Path v₃ v₂ := ⟨⟨fun t => ⟨_, mC t⟩,
    (continuous_const.prodMk (hc (by fun_prop) (by fun_prop))).subtype_mk _⟩,
    Subtype.ext (by simp [v₃]), Subtype.ext (by simp [v₂])⟩
  let q : Path (P.crossingFamily p hw 0) (P.crossingFamily p hw s) :=
    ⟨⟨fun t => P.crossingFamily p hw (ρ t),
      P.continuous_crossingFamily p continuous_const (fun _ => hw) ρ.continuous⟩,
      congrArg (P.crossingFamily p hw) hρ₀, congrArg (P.crossingFamily p hw) hρ₁⟩
  -- the upright pairs at both ends
  have l₀ : P.liftPoint ((P.crossingFamily p hw 0).point 0) ε = P.bandMap (p, secondPoint v₀) :=
    P.injective_position <| by
      rw [P.position_liftPoint _ hε.le, position_crossingFamily_lower, position_bandMap]
      refine Eq.trans ?_
        (P.bandPosition_of_nonpos (show (bandPoint 0 (-ε)).im ≤ 0 by simp; linarith)).symm
      show P.lowerEnd p (bandPoint 0 0) + _ = P.lowerEnd p (bandPoint 0 (-ε))
      simp [bandPoint, lowerEnd]
      ring
  have l₃ : P.liftPoint ((P.crossingFamily p hw s).point 0) ε = P.bandMap (p, secondPoint v₃) :=
    P.injective_position <| by
      rw [P.position_liftPoint _ hε.le, position_crossingFamily_upper hs, position_bandMap]
      refine Eq.trans ?_ (P.bandPosition_of_pos
        (show 0 < (bandPoint 0 ((s : ℝ) / 2 + ε)).im by simp; linarith)).symm
      show P.upperEnd p (bandPoint 0 ((s : ℝ) / 2)) + _ =
        P.upperEnd p (bandPoint 0 ((s : ℝ) / 2 + ε))
      simp [bandPoint, upperEnd]
      ring
  have h := isUprightIn_crossingFamily (v := v₀) rfl l₀
    (isUprightLength_crossingFamily p hw 0 hε (by linarith))
  have h' := isUprightIn_crossingFamily (v := v₃) rfl l₃
    (isUprightLength_crossingFamily p hw s hε (by linarith))
  have hΛ := isFramingLog_zero (P := P) (p := p) (hw := hw) 0
  have hΛ' := isFramingLog_zero (P := P) (p := p) (hw := hw) s
  have e₀ := crossingPairCoords_eq_uprightCoords (v := v₀) rfl l₀ h hΛ
  have e₃ := crossingPairCoords_eq_uprightCoords (v := v₃) rfl l₃ h' hΛ'
  have f₀ : P.upright (P.crossingFamily p hw 0) ε h.length = P.crossingPair p hw v₀ :=
    ((congrArg (P.pairFamily _) e₀).trans (P.pairFamily_uprightCoords h hΛ)).symm
  have f₃ : P.upright (P.crossingFamily p hw s) ε h'.length = P.crossingPair p hw v₃ :=
    ((congrArg (P.pairFamily _) e₃).trans (P.pairFamily_uprightCoords h' hΛ')).symm
  refine ⟨h, h', hΛ, hΛ', (((γA.trans γB).trans γC.symm).map
    (P.crossingPairCoords p hw).continuous).cast e₀.symm e₃.symm, q, fun t => rfl, ?_⟩
  suffices H : ∀ (U U' : P.PointFamily (r + 2)) (g₀ : U = P.crossingPair p hw v₀)
      (g₃ : U' = P.crossingPair p hw v₃)
      (hU : keyList (P.key U) =
        (keyList (P.key (P.crossingFamily p hw 0))).flatMap (DiscTuple.mergeBlocks r))
      (hU' : keyList (P.key U') =
        (keyList (P.key (P.crossingFamily p hw s))).flatMap (DiscTuple.mergeBlocks r)),
      (patternValue J hJ (r + 2)).map
          (pathHom ((((γA.trans γB).trans γC.symm).map (P.crossingPair p hw).continuous).cast
            g₀ g₃)) ≫ (blockValueIso a (DiscTuple.mergeBlockIso A) hU').hom =
        (blockValueIso a (DiscTuple.mergeBlockIso A) hU).hom ≫
          Functor.whiskerLeft (DiscTuple.merge A r)
            ((patternValue J hJ (r + 1)).map (pathHom q)) by
    exact H _ _ f₀ f₃ (P.keyList_upright _ h.length) (P.keyList_upright _ h'.length)
  rintro _ _ rfl rfl hU hU'
  -- the legs
  have hε4 : ε < 1 / 4 := by linarith
  have mapA := map_slide hJ hε hε4 (v₀ := v₀) (v₁ := v₁) rfl rfl γA fun _ => rfl
  have mapB := map_climb hJ hs hs4 hε hε4 (v₁ := v₁) (v₂ := v₂) rfl rfl γB ρ ρ.continuous hρ
    fun _ => rfl
  have mapC := map_raise hJ hs hε hε4 (v₃ := v₃) (v₂ := v₂) rfl rfl γC fun _ => rfl
  have mapq := map_crossing hJ hs hs4 q ρ ρ.continuous hρ fun _ => rfl
  obtain ⟨hk₁, hjump⟩ := step_step_climb hmul hs hε hε4 (v₁ := v₁) (v₃ := v₃) rfl rfl hU'
  have k₀ := key_eq_lexKey (position_crossingPair_lower v₀ rfl
    (show (bandPoint 0 (-ε)).im ≤ 0 by rw [bandPoint_im]; linarith))
  have k₁ := key_eq_lexKey (position_crossingPair_lower v₁ rfl
    (show (bandPoint ε 0).im ≤ 0 by rw [bandPoint_im]))
  have k₂ := key_eq_lexKey (position_crossingPair_upper v₂ hs
    (show 0 < (bandPoint ε ((s : ℝ) / 2)).im by rw [bandPoint_im]; linarith))
  have hT : keyList (keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p)) =
      keyList (P.key (P.crossingPair p hw v₂)) := by
    refine keyList_eq_keyList (P.injective_key _) (lexKey_injective.comp
      (P.injective_landing (canLand_climbJumps (ε := ε) rfl))) fun i j hij => ?_
    rw [k₂] at hij
    rw [show keysOf (P.landKey (P.crossingPair p hw v₁)) (climbJumps p) = _ from
      funext fun j => congrArg lexKey (landing_climbJumps (ε := ε) rfl j)]
    exact pairPositions_lt_imp (isNearMiddle_upper hε.le (by linarith))
      (isNearMiddle_upper hε.le (by linarith))
      (fun e => absurd e (P.lexKey_upperEnd_lt p hε).not_gt)
      (fun _ => P.lexKey_upperEnd_lt p hε) i j hij
  have h01 : keyList (P.key (P.crossingPair p hw v₀)) =
      keyList (P.key (P.crossingPair p hw v₁)) := by
    refine keyList_eq_keyList (P.injective_key _) (P.injective_key _) fun i j hij => ?_
    rw [k₁] at hij
    rw [k₀]
    exact pairPositions_lt_imp (isNearMiddle_lower hε.le (by linarith))
      (isNearMiddle_lower le_rfl (by norm_num))
      (fun _ => P.lexKey_lowerEnd_lt p le_rfl (.inr (by linarith)))
      (fun e => absurd e (P.lexKey_lowerEnd_lt p hε.le (.inl hε)).not_gt) i j hij
  have hinv : (patternValue J hJ (r + 2)).map
        (pathHom (γC.symm.map (P.crossingPair p hw).continuous)) ≫
      (patternValue J hJ (r + 2)).map (pathHom (γC.map (P.crossingPair p hw).continuous)) =
        𝟙 _ := by
    rw [← Functor.map_comp, ← pathHom_trans, ← Path.map_trans]
    refine (congrArg _ (pathHom_eq ?_)).trans ((patternValue J hJ (r + 2)).map_id _)
    exact (Path.Homotopic.symm ⟨Path.Homotopy.reflSymmTrans _⟩).map
      (P.crossingPair p hw)
  rw [mapC] at hinv
  have split : (patternValue J hJ (r + 2)).map (pathHom
        ((((γA.trans γB).trans γC.symm).map (P.crossingPair p hw).continuous).cast rfl rfl)) =
      (patternValue J hJ (r + 2)).map (pathHom (γA.map (P.crossingPair p hw).continuous)) ≫
        (patternValue J hJ (r + 2)).map (pathHom (γB.map (P.crossingPair p hw).continuous)) ≫
          (patternValue J hJ (r + 2)).map
            (pathHom (γC.symm.map (P.crossingPair p hw).continuous)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← pathHom_trans, ← pathHom_trans]
    refine congrArg _ (pathHom_eq ?_)
    rw [Path.cast_rfl_rfl, Path.map_trans, Path.map_trans]
    exact ⟨Path.Homotopy.transAssoc _ _ _⟩
  rw [split, mapA, mapB]
  refine Eq.trans ?_ (congrArg (fun x => _ ≫ Functor.whiskerLeft _ x) mapq).symm
  have key : ∀ {X₀ X₁ T X₂ X₃ V V' : (Fin (r + 2) → A) ⥤ (actionMonad a A).Algebra}
      {α : X₀ ≅ X₁} {β : X₀ ≅ V} {β₁ : X₁ ≅ V} {s₁ : X₁ ≅ T} {W : V ≅ V'} {γ : X₃ ≅ V'}
      {br : X₃ ≅ T} {bt : T ≅ X₂} {bc : X₃ ≅ X₂} {mc : X₂ ⟶ X₃},
      α ≪≫ β₁ = β → s₁ = β₁ ≪≫ W ≪≫ γ.symm ≪≫ br → br ≪≫ bt = bc → mc ≫ bc.hom = 𝟙 _ →
        (α.hom ≫ (s₁ ≪≫ bt).hom ≫ mc) ≫ γ.hom = β.hom ≫ W.hom := by
    rintro _ _ _ _ _ _ _ α β β₁ s₁ W γ br bt bc mc rfl rfl rfl h
    have hm : mc = bt.inv ≫ br.inv := by
      rw [← cancel_mono (br ≪≫ bt).hom, h]
      simp
    subst hm
    simp
  refine (congrArg (fun x => x ≫ _) (congrArg (fun x => _ ≫ x ≫ _)
    (congrArg Iso.hom (Iso.trans_assoc _ _ _).symm))).trans
    (key ?_ hjump (braid_trans_of_keyList_eq hT) hinv)
  rw [braid_eq_eqToIso h01]
  show eqToIso _ ≪≫ (eqToIso _ ≪≫ _) = eqToIso _ ≪≫ _
  exact (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ _) (eqToIso_trans _ _))

/-- For short crossings and short pairs, the value along the pairs crossing the band is that of
the crossing at the merged labels. -/
theorem exists_crossing_value (hJ : P.JumpsExchange J) (hmul : ∀ p, IsMultiplicativeJump (J p))
    (p : Fin n) (ν : Equiv.Perm (Fin (r + 1)))
    (hw : IsBystander 0 (HalfPlaneTuple.standard (r := r + 1) ν).1) :
    ∀ᶠ s in 𝓝[>] (0 : I), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (h : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw 0) ε)
        (h' : P.IsUprightIn (P.crossingFamily p hw 0) (P.crossingFamily p hw s) ε)
        (hΛ : P.IsFramingLog (P.crossingFamily p hw 0) 0)
        (hΛ' : P.IsFramingLog (P.crossingFamily p hw s) 0)
        (w : Path (P.uprightCoords h hΛ) (P.uprightCoords h' hΛ'))
        (q : Path (P.crossingFamily p hw 0) (P.crossingFamily p hw s)),
        (∀ t, q t = P.crossingFamily p hw (projIcc 0 1 zero_le_one ((t : ℝ) * (s : ℝ)))) ∧
        (patternValue J hJ (r + 2)).map (pathHom ((w.map
            (P.pairFamily (P.crossingFamily p hw 0)).continuous).cast
            (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm)) ≫
            (mergeValue hJ _ h'.length).hom =
          (mergeValue hJ _ h.length).hom ≫ Functor.whiskerLeft (DiscTuple.merge A r)
            ((patternValue J hJ (r + 1)).map (pathHom q)) := by
  have hδ := (P.isCrossingRadius p hw).pos
  have h₁ : ∀ᶠ s : I in 𝓝 0, (s : ℝ) / 2 < P.crossingRadius p hw :=
    (Continuous.tendsto (by fun_prop : Continuous fun s : I => (s : ℝ) / 2) 0).eventually
      (eventually_lt_nhds (by simpa using hδ))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs₀
  have h₂ : ∀ᶠ ε in 𝓝 (0 : ℝ), (s : ℝ) / 2 + 2 * ε < P.crossingRadius p hw :=
    (Continuous.tendsto (by fun_prop : Continuous fun ε : ℝ => (s : ℝ) / 2 + 2 * ε) 0).eventually
      (eventually_lt_nhds (by simpa using hs))
  filter_upwards [h₂.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with ε hε hε₀
  exact exists_crossing_value_of_lt hJ (hmul p) hs₀ hε₀ hε

end Canon.GluingPattern

end
