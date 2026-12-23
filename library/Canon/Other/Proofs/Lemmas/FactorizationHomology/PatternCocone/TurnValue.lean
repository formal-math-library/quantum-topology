import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFramingPaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.HalfPlaneDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MergeValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PairTurn
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.PathValue
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightRoute

/-!
# A turn of the framing at an upright pair

A full turn of the framing of the first point of a standard family is, at a short upright pair
there, a turn of the chord once round with one turn of both framings. Its value is the twist of
the product of the two labels.

## Main results

* `Canon.GluingPattern.exists_framingTurn_value`
-/

open CategoryTheory MonoidalCategory Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {a : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J)

/-- About a point of a standard family the chart of the developing map is the position. -/
theorem exists_position_developChart_symm (c : P.PointFamily r) (i : Fin r)
    (hc : 0 < (P.position (c.point i)).im) :
    ∃ δ > 0, ∀ z ∈ ball (P.position (c.point i)) δ,
      P.position ((P.developChart (c.point i)).symm z) = z ∧
        P.unfold z ∈ (P.developChart (c.point i)).source := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  have hu : ContinuousAt P.unfold (P.position (c.point i)) :=
    P.continuousOn_unfold.continuousAt
      (mem_of_superset (ho.mem_nhds hc) fun z hz => P.mem_range_position_of_im_pos hz)
  have hs : (P.developChart (c.point i)).source ∈ 𝓝 (P.unfold (P.position (c.point i))) := by
    rw [unfold_position]
    exact (P.developChart _).open_source.mem_nhds (P.mem_developChart_source _)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (ho.mem_nhds hc) (hu.preimage_mem_nhds hs))
  refine ⟨δ, hδ, fun z hz => ⟨?_, (hball hz).2⟩⟩
  obtain ⟨hz₁, hz₂⟩ := hball hz
  have e := P.position_unfold_of_im_pos (z := z) hz₁
  have d : (P.developChart (c.point i)) (P.unfold z) = z := by
    rw [← P.coe_developChart, P.develop_eq_position (by rw [e]; exact hz₁), e]
  conv_lhs => rw [← d, (P.developChart _).left_inv hz₂]
  exact e

/-- For short upright pairs at the first point of a standard family a full turn of its framing
lifts to a motion with the twist of the product as value. -/
theorem exists_framingTurn_value (ν : Equiv.Perm (Fin (r + 1))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (h : P.IsUprightIn (P.framedStandard ν 0) (P.framedStandard ν 0) ε)
        (h' : P.IsUprightIn (P.framedStandard ν 0)
          (P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I))) ε)
        (hΛ : P.IsFramingLog (P.framedStandard ν 0) 0)
        (hΛ' : P.IsFramingLog (P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I)))
          (Pi.single 0 (2 * Real.pi * Complex.I)))
        (w : Path (P.uprightCoords h hΛ) (P.uprightCoords h' hΛ')),
        (patternValue J hJ (r + 2)).map (pathHom ((w.map
            (P.pairFamily (P.framedStandard ν 0)).continuous).cast
            (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm)) ≫
            (mergeValue hJ _ h'.length).hom =
          (mergeValue hJ _ h.length).hom ≫ Functor.whiskerLeft (DiscTuple.merge A r)
            ((patternValue J hJ (r + 1)).map (pathHom (P.framingTurn ν 0))) := by
  set c := P.framedStandard ν 0 with hc
  set y := P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I)) with hy
  have hpos : ∀ i, P.position (c.point i) = ((ν.symm i : ℕ) : ℂ) + Complex.I :=
    P.position_standardFamily ν
  have him : ∀ i, 0 < (P.position (c.point i)).im := fun i => by simp [hpos]
  obtain ⟨δ, hδ, hchart⟩ := exists_position_developChart_symm c 0 (him 0)
  have hR : 0 < P.room c := (P.isRoom_room c).pos
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (lt_min (show (0 : ℝ) < 1 / 4 by norm_num)
    (show 0 < P.room c / 4 by linarith)))] with ε hε
  obtain ⟨hε₀, hεδ, hεq, hεR⟩ : 0 < ε ∧ ε < δ ∧ ε < 1 / 4 ∧ ε < P.room c / 4 :=
    ⟨hε.1, hε.2.trans_le (min_le_left _ _),
      hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
      hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  set q := P.position (c.point 0) with hq
  have hlift : q + (ε : ℂ) * Complex.I ∈ ball q δ := by
    simpa [mem_ball, dist_eq_norm, abs_of_pos hε₀] using hεδ
  have hchord : P.develop (P.liftPoint (c.point 0) ε) - P.develop (c.point 0) =
      (ε : ℂ) * Complex.I := by
    rw [P.develop_eq_position (him 0), P.develop_eq_position, P.position_liftPoint _ hε₀.le]
    · ring
    · rw [P.position_liftPoint _ hε₀.le]
      simp [hpos]
      linarith
  have hlen : P.IsUprightLength c ε :=
    ⟨⟨hε₀, by linarith⟩, fun i _ hi => absurd hi (by simp [hpos])⟩
  have hlen' : P.IsUprightLength y ε := hlen
  have h : P.IsUprightIn c c ε :=
    ⟨hlen, fun i => P.mem_developChart_source _, fun i => by simp [hR], (hchart _ hlift).2, by
      rw [dist_eq_norm, hchord]
      simpa [abs_of_pos hε₀] using hεR⟩
  have h' : P.IsUprightIn c y ε :=
    ⟨hlen', h.mem_source, h.dist_lt, h.lift_mem_source, h.dist_lift_lt⟩
  have hΛ : P.IsFramingLog c 0 := fun i => rfl
  have hΛ' : P.IsFramingLog y (Pi.single 0 (2 * Real.pi * Complex.I)) := fun i => rfl
  -- the coordinates of the pair with the chord turned
  let co : ℝ → (Fin (r + 1) → ℂ) × ℂ × (Fin (r + 2) → ℂ) := fun s =>
    (fun i => P.develop (c.point i), log ((ε : ℂ) * Complex.I) + (s : ℂ) * Complex.I,
      Fin.cons ((s : ℂ) * Complex.I) (Pi.single 0 ((s : ℂ) * Complex.I)))
  have hlog : (log ((ε : ℂ) * Complex.I)).re = Real.log ε := by
    simp [log_re, abs_of_pos hε₀]
  have hmem : ∀ s, co s ∈ P.pairCoordSet c := fun s =>
    ⟨fun i => mem_ball_self (by linarith), by
      simpa [co, hlog] using Real.log_lt_log hε₀ hεR⟩
  let C : ℝ → P.PairCoords c := fun s => ⟨co s, hmem s⟩
  have hC : Continuous C := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_const.prodMk (Continuous.prodMk (by fun_prop) (continuous_pi fun j => ?_))
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      simp [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have ey : ∀ (z : P.PointFamily (r + 1)) (Λ : Fin (r + 1) → ℂ), z.point = c.point →
      z.framing 0 = 1 → ∀ (hz : P.IsUprightIn c z ε) (hzΛ : P.IsFramingLog z Λ) (s : ℝ),
      Λ = Pi.single 0 ((s : ℂ) * Complex.I) → P.uprightCoords hz hzΛ = C s := by
    intro z Λ hp hf hz hzΛ s hs
    subst hs
    refine Subtype.ext (Prod.ext (funext fun i => congrArg P.develop (congrFun hp i))
      (Prod.ext ?_ ?_))
    · simp only [uprightCoords, uprightChord, hf, log_one, sub_zero, Pi.single_eq_same,
        congrFun hp 0, hchord]
      rfl
    · simp [uprightCoords, C, co]
  have e₀ : P.uprightCoords h hΛ = C 0 :=
    ey c 0 rfl (by simp [hc, framedStandard, PointFamily.framing]) h hΛ 0 (by simp)
  have e₁ : P.uprightCoords h' hΛ' = C (2 * Real.pi) :=
    ey y _ rfl (by simp [hy, framedStandard, PointFamily.framing]) h' hΛ' _ (by simp)
  -- the families with the chord turned
  let F : ℝ → P.PointFamily (r + 2) := fun s => P.pairFamily c (C s)
  let tgt : Fin (r + 2) → Fin (r + 1) := (DiscConfiguration.pair r).target
  have F0 : ∀ s, P.position ((F s).point 0) = q := fun s => by
    show P.position ((P.developChart (c.point 0)).symm (P.develop (c.point 0))) = q
    rw [P.developChart_symm_develop c 0]
  have F1 : ∀ s, P.position ((F s).point 1) =
      q + (ε : ℂ) * Complex.I * exp ((s : ℂ) * Complex.I) := fun s => by
    show P.position ((P.developChart (c.point 0)).symm
      (P.develop (c.point 0) + exp (log ((ε : ℂ) * Complex.I) + (s : ℂ) * Complex.I))) = _
    have hne : (ε : ℂ) * Complex.I ≠ 0 := by simp [hε₀.ne']
    rw [P.develop_eq_position (him 0), ← hq, exp_add, exp_log hne]
    refine (hchart _ ?_).1
    simpa [mem_ball, dist_eq_norm, norm_exp, abs_of_pos hε₀] using hεδ
  have Fs : ∀ s (i : Fin r),
      P.position ((F s).point i.succ.succ) = P.position (c.point i.succ) := fun s i => by
    show P.position ((P.developChart (c.point i.succ)).symm (P.develop (c.point i.succ))) = _
    rw [P.developChart_symm_develop c i.succ]
  have Fim : ∀ s, P.InHalfPlane (F s) := fun s => by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact F0 s ▸ him 0
    · show 0 < (P.position ((F s).point 1)).im
      rw [F1, hq, hpos]
      have := Real.neg_one_le_cos s
      simp [exp_re, exp_im]
      nlinarith
    · exact Fs s i ▸ him _
  have Fre : ∀ s j, |(P.position ((F s).point j)).re - (ν.symm (tgt j) : ℕ)| < 1 / 2 :=
      fun s j => by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · rw [F0, hq, hpos]
      simp [tgt, DiscConfiguration.pair]
    · show |(P.position ((F s).point 1)).re - _| < _
      rw [F1, hq, hpos]
      have := Real.abs_sin_le_one s
      simp [tgt, DiscConfiguration.pair, exp_re, exp_im, abs_mul, abs_of_pos hε₀]
      nlinarith [abs_nonneg (Real.sin s)]
    · rw [Fs, hpos]
      simp [tgt, DiscConfiguration.pair]
  have Fst : ∀ s s' i j, tgt i ≠ tgt j → P.key (F s) i < P.key (F s) j →
      P.key (F s') i < P.key (F s') j := fun s s' i j hij hlt => by
    have hne : (ν.symm (tgt i) : ℕ) ≠ ν.symm (tgt j) := fun e =>
      hij (ν.symm.injective (Fin.ext e))
    have a₁ := abs_lt.1 (Fre s i)
    have a₂ := abs_lt.1 (Fre s j)
    have b₁ := abs_lt.1 (Fre s' i)
    have b₂ := abs_lt.1 (Fre s' j)
    rcases lt_or_gt_of_ne hne with hn | hn
    · have : ((ν.symm (tgt i) : ℕ) : ℝ) + 1 ≤ (ν.symm (tgt j) : ℕ) := by exact_mod_cast hn
      exact lexKey_lt_lexKey.2 (.inl (by linarith))
    · have : ((ν.symm (tgt j) : ℕ) : ℝ) + 1 ≤ (ν.symm (tgt i) : ℕ) := by exact_mod_cast hn
      rcases lexKey_lt_lexKey.1 hlt with hlt | ⟨hlt, -⟩ <;> linarith
  have pair : ∀ i j, i ≠ j → tgt i = tgt j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) <;>
      simp [tgt, DiscConfiguration.pair, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  have down : ∀ {s}, P.key (F s) 1 < P.key (F s) 0 ↔
      0 < Real.sin s ∨ Real.sin s = 0 ∧ Real.cos s < 0 := fun {s} => by
    simp only [key, lexKey_lt_lexKey, F0, F1, add_re, add_im]
    simp [exp_re, exp_im, mul_re, mul_im, hε₀, hε₀.ne', mul_neg_iff, hε₀.not_gt]
  have up : ∀ {s}, P.key (F s) 0 < P.key (F s) 1 ↔
      Real.sin s < 0 ∨ Real.sin s = 0 ∧ 0 < Real.cos s := fun {s} => by
    simp only [key, lexKey_lt_lexKey, F0, F1, add_re, add_im]
    simp [exp_re, exp_im, mul_re, mul_im, hε₀, hε₀.ne', mul_neg_iff, hε₀.not_gt]
  have first : ∀ u : I, 0 < u →
      0 < Real.sin (Real.pi * u) ∨ Real.sin (Real.pi * u) = 0 ∧ Real.cos (Real.pi * u) < 0 := by
    intro u hu
    have hu' : 0 < (u : ℝ) := hu
    rcases u.2.2.lt_or_eq with h₁ | h₁
    · exact .inl (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by nlinarith [Real.pi_pos]))
    · exact .inr (by simp [h₁])
  -- the two halves of the turn
  let T : ∀ s : ℝ, Path (C s) (C (s + Real.pi)) := fun s =>
    { toFun := fun u => C (s + Real.pi * (u : ℝ))
      continuous_toFun := hC.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  let w₁ : Path (P.uprightCoords h hΛ) (C Real.pi) := (T 0).cast e₀ (by rw [zero_add])
  let w₂ : Path (C Real.pi) (P.uprightCoords h' hΛ') := (T Real.pi).cast rfl
    (e₁.trans (by rw [two_mul]))
  refine ⟨h, h', hΛ, hΛ', w₁.trans w₂, ?_⟩
  let q₁ : Path (P.upright c ε h.length) (F Real.pi) := (w₁.map (P.pairFamily c).continuous).cast
    (P.pairFamily_uprightCoords h hΛ).symm rfl
  let q₂ : Path (F Real.pi) (P.upright y ε h'.length) := (w₂.map (P.pairFamily c).continuous).cast
    rfl (P.pairFamily_uprightCoords h' hΛ').symm
  have eq : ((w₁.trans w₂).map (P.pairFamily c).continuous).cast
      (P.pairFamily_uprightCoords h hΛ).symm (P.pairFamily_uprightCoords h' hΛ').symm =
        q₁.trans q₂ := by
    refine Path.ext (funext fun t => ?_)
    simp only [q₁, q₂, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  have hq₁ : ∀ u, q₁ u = F (0 + Real.pi * (u : ℝ)) := fun u => rfl
  have hq₂ : ∀ u, q₂ u = F (Real.pi + Real.pi * (u : ℝ)) := fun u => rfl
  -- the arguments of the framings
  let arg₁ : ℝ → Fin (r + 2) → I → ℝ := fun s j u =>
    (Fin.cons (s + Real.pi * (u : ℝ)) (Pi.single 0 (s + Real.pi * (u : ℝ))) : Fin (r + 2) → ℝ) j
  have harg : ∀ s j, Continuous (arg₁ s j) := fun s j => by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      simp [arg₁, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have hfr : ∀ s (u : I) j, ∃ v : ℝ, 0 < v ∧ (F (s + Real.pi * (u : ℝ))).framing j =
      v * exp ((arg₁ s j u : ℂ) * Complex.I) := fun s u j => by
    refine ⟨1, one_pos, ?_⟩
    show exp ((co (s + Real.pi * (u : ℝ))).2.2 j) = _
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
      simp [co, arg₁, Fin.cons_zero, Fin.cons_succ]
  have hk₀ : P.key (F 0) = P.key (P.upright c ε h.length) :=
    congrArg P.key (by rw [← q₁.source, hq₁]; simp)
  have m₁ : (patternValue J hJ (r + 2)).map (pathHom q₁) =
      (turnValue a (fun j => toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ 0 j 1) -
        toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ 0 j 0))
          (keyList (P.key (P.upright c ε h.length))) ≪≫
        braid a (P.key (P.upright c ε h.length)) (P.key (F Real.pi))).hom := by
    refine patternValue_map_of_arg hJ q₁ (fun u i b => P.notMem_cocore_of_inHalfPlane
      (by rw [hq₁]; exact Fim _) i b) _ (harg 0) (fun u j => by rw [hq₁]; exact hfr 0 u j) ?_
    intro i j hij
    simp only [← hk₀] at hij
    simp only [hq₁, zero_add]
    have hne : i ≠ j := fun e => (e ▸ hij).false
    by_cases ht : tgt i = tgt j
    · rcases pair i j hne ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · convert isOpen_Ioi (a := (0 : I)) using 1
        ext u
        refine ⟨fun hu => lt_of_le_of_ne u.2.1 fun e => ?_, fun hu => down.2 (first u hu)⟩
        norm_num [down, ← e] at hu
      · norm_num [down] at hij
    · convert isOpen_empty (X := I)
      exact eq_empty_iff_forall_notMem.2 fun u hu => lt_asymm hu (Fst _ _ _ _ ht hij)
  have m₂ : (patternValue J hJ (r + 2)).map (pathHom q₂) =
      (turnValue a (fun j => toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ Real.pi j 1) -
        toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ Real.pi j 0)) (keyList (P.key (F Real.pi))) ≪≫
        braid a (P.key (F Real.pi)) (P.key (P.upright y ε h'.length))).hom := by
    refine patternValue_map_of_arg hJ q₂ (fun u i b => P.notMem_cocore_of_inHalfPlane
      (by rw [hq₂]; exact Fim _) i b) _ (harg Real.pi)
      (fun u j => by rw [hq₂]; exact hfr Real.pi u j) ?_
    intro i j hij
    simp only [hq₂]
    have hne : i ≠ j := fun e => (e ▸ hij).false
    by_cases ht : tgt i = tgt j
    · rcases pair i j hne ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · norm_num [up] at hij
      · convert isOpen_Ioi (a := (0 : I)) using 1
        ext u
        simp only [mem_ofPred_eq, up, add_comm Real.pi, Real.sin_add_pi, Real.cos_add_pi,
          Left.neg_neg_iff, neg_eq_zero, Left.neg_pos_iff]
        refine ⟨fun hu => lt_of_le_of_ne u.2.1 fun e => ?_, first u⟩
        norm_num [← e] at hu
    · convert isOpen_empty (X := I)
      exact eq_empty_iff_forall_notMem.2 fun u hu => lt_asymm hu (Fst _ _ _ _ ht hij)
  -- the turns
  have d0 : toIocDiv Real.two_pi_pos (-Real.pi) (0 : ℝ) = 0 :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  have d1 : toIocDiv Real.two_pi_pos (-Real.pi) Real.pi = 0 :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  have d2 : toIocDiv Real.two_pi_pos (-Real.pi) (2 * Real.pi) = 1 :=
    toIocDiv_eq_of_sub_zsmul_mem_Ioc _ ⟨by simp [Real.pi_pos], by simp; linarith [Real.pi_pos]⟩
  set t : Fin (r + 2) → ℤ := fun j => toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ Real.pi j 1) -
    toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ Real.pi j 0) with htdef
  have t₀ : t 0 = 1 := by simp [htdef, arg₁, d1, d2, ← two_mul]
  have t₁ : t 1 = 1 := by
    show toIocDiv _ _ (arg₁ Real.pi (Fin.succ 0) 1) - toIocDiv _ _ (arg₁ Real.pi (Fin.succ 0) 0) = _
    simp [arg₁, d1, d2, ← two_mul]
  have ts : ∀ i : Fin r, t i.succ.succ = 0 := fun i => by simp [htdef, arg₁]
  have z₁ : (fun j => toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ 0 j 1) -
      toIocDiv Real.two_pi_pos (-Real.pi) (arg₁ 0 j 0)) = (0 : Fin (r + 2) → ℤ) :=
          funext fun j => by
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;> simp [arg₁, d0, d1]
  -- the value of the turn of the merged point
  have mr : (patternValue J hJ (r + 1)).map (pathHom (P.framingTurn ν 0)) =
      (turnValue a (Pi.single 0 1) (keyList (P.key c))).hom := by
    refine (patternValue_map_of_arg hJ (P.framingTurn ν 0)
      (fun u i b => P.notMem_cocore_of_inHalfPlane (P.inHalfPlane_standardFamily ν) i b)
      (fun i u => (Pi.single 0 (2 * Real.pi * (u : ℝ)) : Fin (r + 1) → ℝ) i)
      (fun i => Continuous.congr (f := fun u : I => (Pi.single 0 1 : Fin (r + 1) → ℝ) i *
        (2 * Real.pi * (u : ℝ))) (by fun_prop) fun u => by
          rcases eq_or_ne i 0 with rfl | hi <;> simp [*])
      (fun u i => ⟨1, one_pos, by
        show exp (linePath 0 _ u i) = _
        rcases eq_or_ne i 0 with rfl | hi
        · simp [linePath, AffineMap.lineMap_apply_module]
          ring_nf
        · simp [linePath, AffineMap.lineMap_apply_module, hi]⟩)
      fun i j hij => by
        convert isOpen_empty (X := I)
        exact eq_empty_iff_forall_notMem.2 fun u hu => lt_asymm hij hu).trans ?_
    show (turnValue a _ (keyList (P.key c)) ≪≫ braid a (P.key c) (P.key c)).hom = _
    rw [braid_self, Iso.trans_refl]
    refine congrArg (fun m => (turnValue a m (keyList (P.key c))).hom) (funext fun i => ?_)
    rcases eq_or_ne i 0 with rfl | hi <;> simp [*]
  have hkey : P.key (P.upright y ε h'.length) = P.key (P.upright c ε h.length) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => rfl))
  have main : ∀ {k'' : Fin (r + 2) → ℝ ×ₗ ℝ} (_ : k'' = P.key (P.upright c ε h.length))
      (hk'' : keyList k'' = (keyList (P.key c)).flatMap (DiscTuple.mergeBlocks r)),
      (braid a (P.key (P.upright c ε h.length)) (P.key (F Real.pi)) ≪≫
          (turnValue a t (keyList (P.key (F Real.pi))) ≪≫ braid a (P.key (F Real.pi)) k'')) ≪≫
          blockValueIso a (DiscTuple.mergeBlockIso A) hk'' =
        blockValueIso a (DiscTuple.mergeBlockIso A) (P.keyList_upright c h.length) ≪≫
          Functor.isoWhiskerLeft _ (turnValue a (Pi.single 0 1) (keyList (P.key c))) := by
    intro k'' e hk''
    subst e
    rw [turnValue_comm, ← braid_braid_turnValue_merge (m := P.key (F Real.pi))
      (P.injective_key _) (P.injective_key _)
      (P.keyList_upright c h.length) ?_ ?_ ?_ t₀ t₁ ts]
    · simp only [Iso.trans_assoc]
    · intro i j hij hji
      rw [← hk₀] at hij
      have hne : i ≠ j := fun e => (e ▸ hij).false
      by_cases ht : tgt i = tgt j
      · rcases pair i j hne ht with hp | ⟨rfl, rfl⟩
        · exact hp
        · norm_num [down] at hij
      · exact absurd (Fst _ _ _ _ ht hij) hji.not_gt
    · rw [← hk₀, up]
      simp
    · rw [down]
      simp
  rw [eq, pathHom_trans, Functor.map_comp, m₁, m₂, z₁, turnValue_zero, Iso.refl_trans, mr]
  exact congrArg Iso.hom (main hkey (P.keyList_upright y h'.length))

end Canon.GluingPattern

end
