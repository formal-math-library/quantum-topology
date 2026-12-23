import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFramingPaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternStraightHom
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RowConfigurations

/-!
# Rows of discs in the front disc and their motions

Discs in a row in the front disc stand in the half plane in the order of their centres, so a motion
of rows of one order is straight. The half turn of two neighbours and the full turn of one disc
are, between straight classes, those of the standard families.

## Main definitions

* `Canon.GluingPattern.rowDiscs`: smaller discs in the front disc.

## Main results

* `Canon.GluingPattern.pathHom_comp_straightHom`: two paths in the half plane with lifted framings
  and segments which keep the points apart agree between straight classes.
* `Canon.GluingPattern.map_shadow_of_rows`, `Canon.GluingPattern.map_shadow_halfTurn`,
  `Canon.GluingPattern.map_shadow_fullTurn`: the shadows of the motions.
-/

open CategoryTheory Set Topology Complex
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} {P : GluingPattern n} {r : ℕ}

/-- Paths in the half plane whose points are kept apart by the segments between them and whose
framings have lifts agree between the straight classes of their ends, where the segments between
the lifts at the ends stay in the slit plane. -/
theorem pathHom_comp_straightHom {c d c' d' : P.PointFamily r} (p : Path c d) (q : Path c' d')
    {Λ Λ' : I → Fin r → ℂ} (hΛ : Continuous Λ) (hΛ' : Continuous Λ')
    (he : ∀ t i, exp (Λ t i) = (p t).framing i) (he' : ∀ t i, exp (Λ' t i) = (q t).framing i)
    (hp : ∀ t, P.InHalfPlane (p t)) (hq : ∀ t, P.InHalfPlane (q t))
    (hinj : ∀ t s, Function.Injective fun i =>
      lineMapPoint (P.position ((p t).point i)) (P.position ((q t).point i)) s)
    (h₀ : P.order c = P.order c') (h₁ : P.order d = P.order d')
    (hs₀ : ∀ s i, exp (lineMapPoint (Λ 0 i) (Λ' 0 i) s) ∈ slitPlane)
    (hs₁ : ∀ s i, exp (lineMapPoint (Λ 1 i) (Λ' 1 i) s) ∈ slitPlane) :
    pathHom p ≫ P.straightHom d d' h₁ = P.straightHom c c' h₀ ≫ pathHom q := by
  have hpos {a b : P.PointFamily r} (γ : Path a b) (hγ : ∀ t, P.InHalfPlane (γ t)) (i : Fin r) :
      Continuous fun t => P.position ((γ t).point i) :=
    continuous_iff_continuousAt.2 fun t => ContinuousAt.comp
      (P.continuousAt_position (P.notMem_cocore_of_inHalfPlane (hγ t) i))
      ((PointFamily.continuous_point i).comp γ.continuous).continuousAt
  let z (x : I × I) (i : Fin r) : ℂ :=
    lineMapPoint (P.position ((p x.1).point i)) (P.position ((q x.1).point i)) x.2
  have hz (x : I × I) (i : Fin r) : 0 < (z x i).im :=
    im_lineMapPoint_pos (hp x.1 i) (hq x.1 i) x.2
  have hcont : Continuous fun x : I × I => (⟨fun i => (P.unfold (z x i),
      exp (lineMapPoint (Λ x.1 i) (Λ' x.1 i) x.2)), fun i j h => hinj x.1 x.2 (by
        have := congrArg P.position h
        rwa [P.position_unfold_of_im_pos (hz x i), P.position_unfold_of_im_pos (hz x j)] at this),
      fun _ => exp_ne_zero _⟩ : P.PointFamily r) := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ ?_) _
    · refine P.continuousOn_unfold.comp_continuous ?_ fun x =>
        P.mem_range_position_of_im_pos (hz x i)
      have := (hpos p hp i).comp (continuous_fst (Y := I))
      have := (hpos q hq i).comp (continuous_fst (Y := I))
      simp only [z, lineMapPoint, Function.comp_def] at *
      fun_prop
    · simp only [lineMapPoint]
      fun_prop
  let H : C(I × I, P.PointFamily r) := ⟨_, hcont⟩
  have e₀ (t : I) : p t = H (t, 0) := Subtype.ext (funext fun i => Prod.ext
    (by simp [H, z, lineMapPoint]) (by simpa [H, lineMapPoint] using (he t i).symm))
  have e₁ (t : I) : q t = H (t, 1) := Subtype.ext (funext fun i => Prod.ext
    (by simp [H, z, lineMapPoint]) (by simpa [H, lineMapPoint] using (he' t i).symm))
  have side (t : I) {a b : P.PointFamily r} (ha : a = p t) (hb : b = q t)
      (hab : P.order a = P.order b)
      (hs : ∀ s i, exp (lineMapPoint (Λ t i) (Λ' t i) s) ∈ slitPlane) :
      ∃ γ : Path a b, (∀ s, γ s = H (t, s)) ∧ pathHom γ = P.straightHom a b hab := by
    let γ : Path a b := ⟨⟨fun s => H (t, s), H.continuous.comp (Continuous.prodMk_right t)⟩,
      ((e₀ t).symm.trans ha.symm), ((e₁ t).symm.trans hb.symm)⟩
    refine ⟨γ, fun s => rfl, pathHom_eq_straightHom γ (fun i => ?_) hs fun s => ?_⟩
    · refine Continuous.congr (f := fun s => z (t, s) i) ?_ fun s =>
        (P.position_unfold_of_im_pos (hz (t, s) i)).symm
      simp only [z, lineMapPoint]
      fun_prop
    · refine P.order_eq_order fun i j hij => ?_
      have hij' : P.key b i < P.key b j := by
        obtain ⟨u, rfl⟩ := (P.order a).surjective i
        obtain ⟨v, rfl⟩ := (P.order a).surjective j
        have hb' := P.strictMono_key_order b
        rw [← hab] at hb'
        exact hb' ((P.strictMono_key_order a).lt_iff_lt.1 hij)
      subst ha hb
      show lexKey (P.position (P.unfold (z (t, s) i))) < lexKey (P.position (P.unfold (z (t, s) j)))
      rw [P.position_unfold_of_im_pos (hz (t, s) i), P.position_unfold_of_im_pos (hz (t, s) j)]
      exact lexKey_lineMapPoint_lt hij hij' s
  obtain ⟨l, hl, hl'⟩ := side 0 p.source.symm q.source.symm h₀ hs₀
  obtain ⟨m, hm, hm'⟩ := side 1 p.target.symm q.target.symm h₁ hs₁
  have h := pathHom_eq (trans_homotopic_trans_of_square H p q l m e₀ e₁ hl hm)
  rwa [pathHom_trans, pathHom_trans, hl', hm'] at h

variable (P) in
/-- Smaller discs in the front disc. -/
abbrev rowDiscs (c : DiscConfiguration r 1) : DiscEmbeddings P.orientation r :=
  c.precomp P.frontDisc

/-- Smaller discs in the front disc stand at their centres moved to it. -/
theorem position_shadow_rowDiscs (c : DiscConfiguration r 1) (i : Fin r) :
    P.position ((P.shadow r (P.rowDiscs c)).point i) = 1 / 2 + Complex.I + c.centre i := by
  rw [shadow_point, P.isHalfPlaneRound_frontDisc.position_centres_precomp,
    P.position_centres_frontDisc, ofReal_one, one_mul]

theorem inHalfPlane_shadow_rowDiscs (c : DiscConfiguration r 1) :
    P.InHalfPlane (P.shadow r (P.rowDiscs c)) := fun i => by
  have hc : ‖c.centre i‖ < 1 := by
    linarith [c.inside i, norm_pos_iff.2 (c.scale_ne_zero i)]
  rw [position_shadow_rowDiscs]
  simpa [P.position_centres_frontDisc] using
    P.isHalfPlaneRound_frontDisc.im_add_mul_pos (c.target i) hc

theorem order_shadow_rowDiscs {c : DiscConfiguration r 1} {ν : Equiv.Perm (Fin r)}
    (h : c.IsSortedBy ν) : P.order (P.shadow r (P.rowDiscs c)) = ν :=
  P.order_eq_iff.2 fun a b hab => by
    simp only [Function.comp_apply, key, position_shadow_rowDiscs]
    exact lexKey_lt_lexKey.2 (.inl (by simpa using h hab))

theorem exists_framing_shadow_rowDiscs (c : DiscConfiguration r 1) (i : Fin r) :
    ∃ t : ℝ, 0 < t ∧ (P.shadow r (P.rowDiscs c)).framing i = t * c.scale i :=
  (P.isHalfPlaneRound_frontDisc.isRound.precomp c).exists_shadow_framing i |>.imp
    fun _ => And.imp_right fun e => by simpa using e

theorem framing_shadow_rowDiscs_mem {c : DiscConfiguration r 1} (h : c.IsRow) (i : Fin r) :
    ∃ a : ℝ, 0 < a ∧ (P.shadow r (P.rowDiscs c)).framing i = a := by
  obtain ⟨t, ht, e⟩ := exists_framing_shadow_rowDiscs (P := P) c i
  exact ⟨t * (c.scale i).re, mul_pos ht (h.re_scale_pos i), by
    rw [e, h.scale_eq i, Complex.ofReal_re, ofReal_mul]⟩

theorem exp_lineMapPoint_mem_slitPlane {w w' : ℂ} {θ : ℝ} (h : w.im = θ) (h' : w'.im = θ)
    (hθ : 0 < Real.cos θ) (s : I) : exp (lineMapPoint w w' s) ∈ slitPlane := by
  have e : (lineMapPoint w w' s).im = θ := by
    simp only [lineMapPoint, add_im, im_ofReal_mul, h, h']
    ring
  exact Or.inl (by rw [exp_re, e]; exact mul_pos (Real.exp_pos _) hθ)

/-- A motion of rows is straight. -/
theorem map_shadow_of_rows {e e' : DiscEmbeddings P.orientation r} (p : Path e e')
    (c : I → DiscConfiguration r 1) (hp : ∀ t, p t = P.rowDiscs (c t))
    (hc : Continuous fun t => (c t).centre) (hrow : ∀ t, (c t).IsRow) :
    ∃ h, pathHom (p.map (P.shadow r).continuous) =
      P.straightHom (P.shadow r e) (P.shadow r e') h := by
  obtain ⟨ν, hν⟩ := (hrow 0).exists_isSortedBy
  have hord (t : I) : P.order (P.shadow r (p t)) = ν := by
    rw [hp]
    exact order_shadow_rowDiscs (DiscConfiguration.IsSortedBy.of_continuous hc hrow hν t)
  have h₀ : P.order (P.shadow r e) = ν := by simpa using hord 0
  have h₁ : P.order (P.shadow r e') = ν := by simpa using hord 1
  refine ⟨h₀.trans h₁.symm,
    pathHom_eq_straightHom _ (fun i => ?_) (fun t i => ?_) fun t => ?_⟩
  · refine Continuous.congr (f := fun t => 1 / 2 + Complex.I + (c t).centre i) ?_
      fun t => ((congrArg (fun z => P.position ((P.shadow r z).point i)) (hp t)).trans
        (position_shadow_rowDiscs (c t) i)).symm
    exact continuous_const.add ((continuous_apply i).comp hc)
  · obtain ⟨a, ha, e⟩ := framing_shadow_rowDiscs_mem (P := P) (hrow t) i
    show (P.shadow r (p t)).framing i ∈ slitPlane
    rw [hp, e]
    exact Or.inl (by simpa using ha)
  · show P.order (P.shadow r (p t)) = P.order (P.shadow r e)
    rw [hord, h₀]

/-- The lifts of the positive framings of the discs of a motion of rows. -/
theorem exists_framing_lift {s : ℕ} (m : DiscMotion s 1) (θ : I → Fin s → ℝ)
    (hθ : Continuous θ) (hm : ∀ t i, ∃ a : ℝ, 0 < a ∧
      (P.shadow s (P.rowDiscs (m.config t))).framing i = a * exp (θ t i * Complex.I)) :
    ∃ Λ : I → Fin s → ℂ, Continuous Λ ∧
      (∀ t i, exp (Λ t i) = (P.shadow s (P.rowDiscs (m.config t))).framing i) ∧
      ∀ t i, (Λ t i).im = θ t i := by
  refine ⟨fun t i => (Real.log ‖(P.shadow s (P.rowDiscs (m.config t))).framing i‖ : ℂ) +
    (θ t i : ℂ) * Complex.I, ?_, fun t i => ?_, fun t i => by simp⟩
  · refine continuous_pi fun i => Continuous.add ?_ ?_
    · refine continuous_ofReal.comp (((PointFamily.continuous_framing i).comp
        ((P.shadow s).continuous.comp (m.path P.frontDisc rfl rfl).continuous)).norm.log
          fun t => ?_)
      exact norm_ne_zero_iff.2 ((P.shadow s _).2.2 i)
    · fun_prop
  · obtain ⟨a, ha, e⟩ := hm t i
    rw [exp_add, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 ((P.shadow s _).2.2 i))]
    simp only [PointFamily.framing] at e ⊢
    rw [e, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ha.le]

/-- The half turn of two neighbours in a row is the half turn of the standard family. -/
theorem map_shadow_halfTurn {c : DiscConfiguration (r + 1) 1} (hc : c.IsRow)
    {ν : Equiv.Perm (Fin (r + 2))} (hν : (c.comp (DiscConfiguration.pair r)).IsSortedBy ν)
    {m m' : Fin (r + 2)} (hm : (m' : ℕ) = m + 1) (hm₀ : ν m = 0) (hm₁ : ν m' = 1)
    (h₀ : P.order (P.shadow _ ((DiscConfiguration.pair r).precomp (P.rowDiscs c))) =
      P.order (P.standardFamily ν))
    (h₁ : P.order (P.shadow _ ((DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.pair r).precomp (P.rowDiscs c)))) =
      P.order (P.standardFamily (ν * Equiv.swap m m'))) :
    pathHom (((DiscMotion.halfTurn r).path (P.rowDiscs c) (DiscMotion.halfTurn_zero _)
        (DiscMotion.halfTurn_one _)).map (P.shadow (r + 2)).continuous) ≫
        P.straightHom _ (P.standardFamily (ν * Equiv.swap m m')) h₁ =
      P.straightHom _ (P.standardFamily ν) h₀ ≫
        pathHom ((HalfPlaneTuple.halfTurn ν m m' hm).map P.ofTuple.continuous) := by
  let M : DiscMotion (r + 2) 1 :=
    { config := fun t => c.comp ((DiscMotion.halfTurn r).config t)
      target := fun j => c.target ((DiscMotion.halfTurn r).target j)
      target_eq := fun t => rfl
      continuous_centre := continuous_pi fun j => by
        have := (continuous_apply j).comp (DiscMotion.halfTurn r).continuous_centre
        simp only [DiscConfiguration.comp, Function.comp_def, (DiscMotion.halfTurn r).target_eq]
          at this ⊢
        fun_prop
      continuous_scale := continuous_pi fun j => by
        have := (continuous_apply j).comp (DiscMotion.halfTurn r).continuous_scale
        simp only [DiscConfiguration.comp, Function.comp_def, (DiscMotion.halfTurn r).target_eq]
          at this ⊢
        fun_prop }
  have hM (t : I) : P.rowDiscs (M.config t) =
      ((DiscMotion.halfTurn r).config t).precomp (P.rowDiscs c) :=
    DiscConfiguration.comp_precomp _ _ _
  obtain ⟨Λ, hΛ, hexp, him⟩ := exists_framing_lift (P := P) M 0 continuous_const fun t i => by
    obtain ⟨a, ha, e⟩ := exists_framing_shadow_rowDiscs (P := P) (M.config t) i
    refine ⟨a * ((c.scale ((DiscMotion.halfTurn r).target i)).re *
      (Fin.cons (1 / 2) (Fin.cons (1 / 2) 1) : Fin (r + 2) → ℝ) i), mul_pos ha
        (mul_pos (hc.re_scale_pos _) ?_), ?_⟩
    · exact Fin.cases (by norm_num) (Fin.cases (by norm_num) (by simp)) i
    · rw [e]
      simp only [M, DiscConfiguration.comp, (DiscMotion.halfTurn r).target_eq, Pi.zero_apply,
        ofReal_zero, zero_mul, exp_zero, mul_one, ofReal_mul]
      rw [← hc.scale_eq]
      refine congrArg (fun z => (a : ℂ) * (c.scale _ * z)) ?_
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i <;> simp [DiscMotion.halfTurn]
  have hx (t : I) : ((((DiscMotion.halfTurn r).path (P.rowDiscs c) (DiscMotion.halfTurn_zero _)
        (DiscMotion.halfTurn_one _)).map (P.shadow (r + 2)).continuous) t) =
      P.shadow (r + 2) (P.rowDiscs (M.config t)) :=
    (congrArg (P.shadow (r + 2)) (hM t)).symm
  refine pathHom_comp_straightHom _ _ hΛ (continuous_const (y := (0 : Fin (r + 2) → ℂ)))
    (fun t i => (hexp t i).trans (congrArg (fun z : P.PointFamily _ => z.framing i) (hx t)).symm)
    (fun t i => exp_zero) (fun t => by rw [hx]; exact inHalfPlane_shadow_rowDiscs _)
    (fun t => P.inHalfPlane_ofTuple _) (fun t s => ?_) h₀ h₁
    (fun s i => exp_lineMapPoint_mem_slitPlane (θ := 0) (him 0 i) rfl (by simp) s)
    fun s i => exp_lineMapPoint_mem_slitPlane (θ := 0) (him 1 i) rfl (by simp) s
  -- the segments keep the points apart
  have hE : |(exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I)).re| ≤ 1 :=
    (abs_re_le_norm _).trans_eq (norm_exp_ofReal_mul_I _)
  set E := exp ((Real.pi * (t : ℝ) : ℝ) * Complex.I) with hEdef
  let u (i : Fin (r + 2)) : ℂ := 1 / 2 + Complex.I + (M.config t).centre i
  let v (i : Fin (r + 2)) : ℂ := HalfPlaneTuple.halfTurnPoint ν m m' t i
  suffices Function.Injective fun i => lineMapPoint (u i) (v i) s by
    convert this using 3 with i
    · rw [hx, position_shadow_rowDiscs]
    · exact P.position_ofTuple _ i
  have hu₀ : u 0 = 1 / 2 + Complex.I + (c.centre 0 - c.scale 0 * (E / 2)) := by
    simp [u, M, DiscConfiguration.comp, DiscMotion.halfTurn, E]
    ring
  have hu₁ : u 1 = 1 / 2 + Complex.I + (c.centre 0 + c.scale 0 * (E / 2)) := by
    simp [u, M, DiscConfiguration.comp, DiscMotion.halfTurn, E]
  have hv₀ : v 0 = (m : ℕ) + 1 / 2 + Complex.I - E / 2 := by
    simp [v, HalfPlaneTuple.halfTurnPoint, HalfPlaneTuple.halfTurnOffset, E, ← hm₀]
  have hne : m' ≠ m := fun e => by simp [e] at hm
  have hv₁ : v 1 = (m : ℕ) + 1 / 2 + Complex.I + E / 2 := by
    simp [v, HalfPlaneTuple.halfTurnPoint, HalfPlaneTuple.halfTurnOffset, E, ← hm₁, hne]
  have hb : 0 < (c.scale 0).re := hc.re_scale_pos 0
  -- two of the points which are not the pair keep their order
  have key {a b : Fin (r + 2)} (hab : a < b) (hp : ¬(a = m ∧ b = m')) :
      (u (ν a)).re < (u (ν b)).re ∧ (v (ν a)).re < (v (ν b)).re := by
    have sorted : ((c.comp (DiscConfiguration.pair r)).centre (ν a)).re <
        ((c.comp (DiscConfiguration.pair r)).centre (ν b)).re := hν hab
    have pairOr (k : Fin (r + 2)) : k = m ∨ k = m' ∨ ∃ l : Fin r, ν k = l.succ.succ := by
      rcases Fin.eq_zero_or_eq_succ (ν k) with e | ⟨l, e⟩
      · exact .inl (ν.injective (e.trans hm₀.symm))
      · rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l, rfl⟩
        · exact .inr (.inl (ν.injective (e.trans hm₁.symm)))
        · exact .inr (.inr ⟨l, e⟩)
    have hsep (l : Fin r) := c.separated l.succ 0 (Fin.succ_ne_zero l) (Subsingleton.elim _ _)
    simp only [hc.norm_scale, ← Complex.abs_re_eq_norm.2 (show (c.centre _ - c.centre 0).im = 0 by
      simp [hc.im_centre]), sub_re] at hsep
    have hE' := abs_le.1 hE
    have hvo (k : Fin (r + 2)) (h₁ : k ≠ m) (h₂ : k ≠ m') : (v (ν k)).re = (k : ℕ) := by
      simp [v, HalfPlaneTuple.halfTurnPoint, h₁, h₂]
    have huo (l : Fin r) : (u l.succ.succ).re = 1 / 2 + (c.centre l.succ).re := by
      simp [u, M, DiscConfiguration.comp, DiscMotion.halfTurn]
    have hpo (l : Fin r) : ((c.comp (DiscConfiguration.pair r)).centre l.succ.succ).re =
        (c.centre l.succ).re := by
      simp [DiscConfiguration.comp, DiscConfiguration.pair]
    have hp0 : ((c.comp (DiscConfiguration.pair r)).centre 0).re =
        (c.centre 0).re - (c.scale 0).re / 2 := by
      simp [DiscConfiguration.comp, DiscConfiguration.pair, hc.im_scale]
      ring
    have hp1 : ((c.comp (DiscConfiguration.pair r)).centre 1).re =
        (c.centre 0).re + (c.scale 0).re / 2 := by
      simp [DiscConfiguration.comp, DiscConfiguration.pair, hc.im_scale]
      ring
    have hm' : ((m' : ℕ) : ℝ) = (m : ℕ) + 1 := by exact_mod_cast hm
    have hnat {x y : Fin (r + 2)} (h : x < y) : ((x : ℕ) : ℝ) + 1 ≤ (y : ℕ) := by exact_mod_cast h
    rcases pairOr a with rfl | rfl | ⟨la, ea⟩ <;> rcases pairOr b with rfl | rfl | ⟨lb, eb⟩
    · exact absurd hab (lt_irrefl _)
    · exact absurd ⟨rfl, rfl⟩ hp
    · have h₂ : m' < b := lt_of_le_of_ne (by rw [Fin.le_def, hm]; exact hab) fun e => by
        simp [← e, hm₁, Fin.ext_iff] at eb
      rw [hm₀, eb, hpo, hp0] at sorted
      rw [hm₀, hu₀, hv₀, eb, huo, ← eb, hvo b hab.ne' h₂.ne']
      have := hsep lb
      rw [le_abs] at this
      have := hnat h₂
      simp [hc.im_scale]
      constructor
      · rcases ‹_ ∨ _› with h | h <;> nlinarith [hc.re_scale_pos lb.succ,
          mul_le_mul_of_nonneg_left hE'.1 hb.le, mul_le_mul_of_nonneg_left hE'.2 hb.le]
      · linarith
    · exact absurd (Fin.lt_def.1 hab) (by omega)
    · exact absurd hab (lt_irrefl _)
    · have h₂ : m < b := lt_trans (by rw [Fin.lt_def, hm]; omega) hab
      rw [hm₁, eb, hpo, hp1] at sorted
      rw [hm₁, hu₁, hv₁, eb, huo, ← eb, hvo b h₂.ne' hab.ne']
      have := hsep lb
      rw [le_abs] at this
      have := hnat hab
      simp [hc.im_scale]
      constructor
      · rcases ‹_ ∨ _› with h | h <;> nlinarith [hc.re_scale_pos lb.succ,
          mul_le_mul_of_nonneg_left hE'.1 hb.le, mul_le_mul_of_nonneg_left hE'.2 hb.le]
      · linarith
    · rw [ea, hm₀, hpo, hp0] at sorted
      rw [hm₀, hu₀, hv₀, ea, huo, ← ea, hvo a hab.ne (fun e => by
        simp [e, Fin.lt_def, hm] at hab)]
      have := hsep la
      rw [le_abs] at this
      have := hnat hab
      simp [hc.im_scale]
      constructor
      · rcases ‹_ ∨ _› with h | h <;> nlinarith [hc.re_scale_pos la.succ,
          mul_le_mul_of_nonneg_left hE'.1 hb.le, mul_le_mul_of_nonneg_left hE'.2 hb.le]
      · linarith
    · have h₂ : a < m := lt_of_le_of_ne (by rw [Fin.le_def]; rw [Fin.lt_def, hm] at hab; omega)
        fun e => by simp [e, hm₀, Fin.ext_iff] at ea
      rw [ea, hm₁, hpo, hp1] at sorted
      rw [hm₁, hu₁, hv₁, ea, huo, ← ea, hvo a h₂.ne hab.ne]
      have := hsep la
      rw [le_abs] at this
      have := hnat h₂
      simp [hc.im_scale]
      constructor
      · rcases ‹_ ∨ _› with h | h <;> nlinarith [hc.re_scale_pos la.succ,
          mul_le_mul_of_nonneg_left hE'.1 hb.le, mul_le_mul_of_nonneg_left hE'.2 hb.le]
      · linarith
    · rw [ea, eb, hpo, hpo] at sorted
      have na : a ≠ m ∧ a ≠ m' := ⟨fun e => by simp [e, hm₀, Fin.ext_iff] at ea,
        fun e => by simp [e, hm₁, Fin.ext_iff] at ea⟩
      have nb : b ≠ m ∧ b ≠ m' := ⟨fun e => by simp [e, hm₀, Fin.ext_iff] at eb,
        fun e => by simp [e, hm₁, Fin.ext_iff] at eb⟩
      refine ⟨?_, by rw [hvo a na.1 na.2, hvo b nb.1 nb.2]; exact_mod_cast hab⟩
      rw [ea, eb, huo, huo]
      linarith
  intro i j hij
  by_contra hne'
  obtain ⟨a, rfl⟩ := ν.surjective i
  obtain ⟨b, rfl⟩ := ν.surjective j
  obtain ⟨s₀, s₁⟩ := s.2
  have strict {a b : Fin (r + 2)} (hab : a < b) (hp : ¬(a = m ∧ b = m'))
      (e : lineMapPoint (u (ν a)) (v (ν a)) s = lineMapPoint (u (ν b)) (v (ν b)) s) : False := by
    obtain ⟨h₁, h₂⟩ := key hab hp
    have e' := congrArg re e
    simp only [lineMapPoint, add_re, re_ofReal_mul] at e'
    rcases s₀.eq_or_lt with h | h
    · rw [← h] at e'
      linarith
    · nlinarith
  have pair (e : lineMapPoint (u 0) (v 0) s = lineMapPoint (u 1) (v 1) s) : False := by
    have e' : ((((1 - (s : ℝ)) * (c.scale 0).re + s : ℝ) : ℂ)) * E = 0 := by
      rw [hu₀, hu₁, hv₀, hv₁, hc.scale_eq 0] at e
      simp only [lineMapPoint] at e
      push_cast at e ⊢
      linear_combination -e
    refine (mul_eq_zero.1 e').elim (fun h => ?_) (exp_ne_zero _)
    rw [ofReal_eq_zero] at h
    rcases s₀.eq_or_lt with h' | h'
    · rw [← h'] at h
      linarith
    · nlinarith
  rcases lt_or_gt_of_ne (show a ≠ b from fun e => hne' (congrArg ν e)) with hab | hab
  · by_cases hp : a = m ∧ b = m'
    · exact pair (by simpa [hp.1, hp.2, hm₀, hm₁] using hij)
    · exact strict hab hp hij
  · by_cases hp : b = m ∧ a = m'
    · exact pair (by simpa [hp.1, hp.2, hm₀, hm₁] using hij.symm)
    · exact strict hab hp hij.symm

/-- The full turn of the first of a row of discs is one turn of its framing in the standard
family. -/
theorem map_shadow_fullTurn {c : DiscConfiguration (r + 1) 1} (hc : c.IsRow)
    {ν : Equiv.Perm (Fin (r + 1))} (hν : c.IsSortedBy ν)
    (h₀ : P.order (P.shadow _ (P.rowDiscs c)) = P.order (P.framedStandard ν 0))
    (h₁ : P.order (P.shadow _ (P.rowDiscs c)) =
      P.order (P.framedStandard ν (Pi.single 0 (2 * Real.pi * Complex.I)))) :
    pathHom (((DiscMotion.fullTurn r).path (P.rowDiscs c) (DiscMotion.fullTurn_zero _)
        (DiscMotion.fullTurn_one _)).map (P.shadow (r + 1)).continuous) ≫
        P.straightHom _ _ h₁ =
      P.straightHom _ _ h₀ ≫ pathHom (P.framingTurn ν 0) := by
  let M : DiscMotion (r + 1) 1 :=
    { config := fun t => c.comp ((DiscMotion.fullTurn r).config t)
      target := fun j => c.target ((DiscMotion.fullTurn r).target j)
      target_eq := fun t => rfl
      continuous_centre := continuous_pi fun j => by
        have := (continuous_apply j).comp (DiscMotion.fullTurn r).continuous_centre
        simp only [DiscConfiguration.comp, Function.comp_def, (DiscMotion.fullTurn r).target_eq]
          at this ⊢
        fun_prop
      continuous_scale := continuous_pi fun j => by
        have := (continuous_apply j).comp (DiscMotion.fullTurn r).continuous_scale
        simp only [DiscConfiguration.comp, Function.comp_def, (DiscMotion.fullTurn r).target_eq]
          at this ⊢
        fun_prop }
  let θ : I → Fin (r + 1) → ℝ := fun t => Fin.cons (2 * Real.pi * t) 0
  obtain ⟨Λ, hΛ, hexp, him⟩ := exists_framing_lift (P := P) M θ
    (continuous_pi (Fin.cases (by simp only [θ, Fin.cons_zero]; fun_prop)
      fun j => by simpa [θ] using continuous_const)) fun t i => by
    obtain ⟨a, ha, e⟩ := exists_framing_shadow_rowDiscs (P := P) (M.config t) i
    refine ⟨a * (c.scale i).re, mul_pos ha (hc.re_scale_pos _), ?_⟩
    rw [e]
    simp only [M, DiscConfiguration.comp, (DiscMotion.fullTurn r).target_eq, ofReal_mul]
    rw [← hc.scale_eq]
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [DiscMotion.fullTurn, θ, mul_assoc]
  have hx (t : I) : ((((DiscMotion.fullTurn r).path (P.rowDiscs c) (DiscMotion.fullTurn_zero _)
        (DiscMotion.fullTurn_one _)).map (P.shadow (r + 1)).continuous) t) =
      P.shadow (r + 1) (P.rowDiscs (M.config t)) :=
    (congrArg (P.shadow (r + 1)) (DiscConfiguration.comp_precomp _ _ _)).symm
  have hpos (t : I) (i : Fin (r + 1)) : P.position ((P.framingTurn ν 0 t).point i) =
      P.position ((P.standardFamily ν).point i) := rfl
  refine pathHom_comp_straightHom _ _ hΛ
    (Λ' := fun t => linePath 0 (Pi.single 0 (2 * Real.pi * Complex.I)) t)
    (linePath _ _).continuous
    (fun t i => (hexp t i).trans (congrArg (fun z : P.PointFamily _ => z.framing i) (hx t)).symm)
    (fun t i => rfl) (fun t => by rw [hx]; exact inHalfPlane_shadow_rowDiscs _)
    (fun t i => by rw [hpos]; exact P.inHalfPlane_standardFamily ν i) (fun t s => ?_) h₀ h₁
    (fun s i => exp_lineMapPoint_mem_slitPlane (θ := 0) ((him 0 i).trans ?_) ?_ (by simp) s)
    fun s i => exp_lineMapPoint_mem_slitPlane (θ := θ 1 i) (him 1 i) ?_ ?_ s
  · intro i j hij
    obtain ⟨a, rfl⟩ := ν.surjective i
    obtain ⟨b, rfl⟩ := ν.surjective j
    by_contra hne
    have key {a b : Fin (r + 1)} (hab : a < b) (e : lineMapPoint
        (1 / 2 + Complex.I + c.centre (ν a)) (P.position ((P.standardFamily ν).point (ν a))) s =
      lineMapPoint (1 / 2 + Complex.I + c.centre (ν b))
        (P.position ((P.standardFamily ν).point (ν b))) s) : False := by
      have h₁ : (c.centre (ν a)).re < (c.centre (ν b)).re := hν hab
      have h₂ : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
      obtain ⟨s₀, s₁⟩ := s.2
      have e' := congrArg re e
      simp [lineMapPoint, position_standardFamily] at e'
      rcases s₀.eq_or_lt with h | h
      · rw [← h] at e'
        linarith
      · nlinarith
    have hu (i : Fin (r + 1)) : (M.config t).centre i = c.centre i := by
      simp [M, DiscConfiguration.comp, DiscMotion.fullTurn]
    simp only [hx, hpos, position_shadow_rowDiscs, hu] at hij
    rcases lt_or_gt_of_ne (fun e => hne (congrArg ν e)) with h | h
    · exact key h hij
    · exact key h hij.symm
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [θ]
  · simp
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [θ]
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp [θ]

end Canon.GluingPattern

end
