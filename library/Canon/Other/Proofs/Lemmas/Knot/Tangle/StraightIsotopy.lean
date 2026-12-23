import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ProjectionReparam
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StraightMotion
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.GeneralPosition

/-!
# From an isotopy of tangles with codes to a straight motion

Codes of isotopic tangles are the codes of the two ends of one motion in general position that is
straight near the ends of the arcs.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Tangle.Motion

variable {n m : ℕ} {T : Tangle n m}

/-- After a change of the parameters of the arcs, the arcs of a motion run with constant velocity
near their ends. -/
theorem exists_straighten (H : T.Motion) :
    ∃ (η : ℝ) (v : Fin T.numArcs × Fin 2 → ℝ) (F : Fin T.numArcs → IntervalReparam)
      (H' : T.Motion), 0 < η ∧ (∀ e, v e ≠ 0) ∧
      (∀ i (b : Fin 2) (u t : ℝ), |t - ((b : ℕ) : ℝ)| < η →
        H'.curve (.inl i) (u, t) = tangleBoundaryPoint (T.endpoint (i, b)) +
          EuclideanSpace.single 2 (v (i, b) * (t - ((b : ℕ) : ℝ)))) ∧
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        H'.curve (.inl i) (u, (F i).toFun t) = H.curve (.inl i) (u, t)) ∧
      ∀ i, H'.curve (.inr i) = H.curve (.inr i) := by
  have h₀ := H.admits 0 ⟨le_rfl, zero_le_one⟩
  let z : Fin T.numArcs → ℝ → ℝ := fun i t => H.curve (.inl i) (0, t) 2
  have hzd : ∀ i, ContDiff ℝ ∞ (z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (H.contDiff_apply _ 0)
  obtain ⟨δ, hδ, hfix⟩ := H.fixed
  have hbI : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  -- near an end only the height varies
  have hvert : ∀ i (b : Fin 2), ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      H.curve (.inl i) (u, t) = tangleBoundaryPoint (T.endpoint (i, b)) +
        EuclideanSpace.single 2 (z i t - z i ((b : ℕ) : ℝ)) := by
    intro i b
    obtain ⟨ε, hε, hv⟩ := h₀.vertical i b
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (lt_min hε hδ))] with t ht htb u hu
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at htb
    have hor : t < δ ∨ 1 - δ < t := by
      have := abs_lt.1 htb.2
      fin_cases b <;> simp at this <;> [left; right] <;> linarith
    rw [hfix i u hu t ht hor, ← h₀.arc_endpoint i b]
    obtain ⟨e₀, e₁⟩ := hv t ht htb.1
    ext j
    fin_cases j <;> simp [z, e₀, e₁]
  let v : Fin T.numArcs × Fin 2 → ℝ := fun e => deriv (z e.1) ((e.2 : ℕ) : ℝ)
  have hv : ∀ e, v e ≠ 0 := by
    rintro ⟨i, b⟩ h2
    refine h₀.deriv_ne_zero (.inl i) _ (hbI b) ?_
    have hk : ∀ k : Fin 3, HasDerivAt (fun t => H.curve (.inl i) (0, t) k)
        (deriv (fun t => H.curve (.inl i) (0, t)) ((b : ℕ) : ℝ) k) ((b : ℕ) : ℝ) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt _
        ((H.contDiff_apply _ 0).differentiable (by simp) _).hasDerivAt
    have hz : ∀ k : Fin 3, k ≠ 2 →
        deriv (fun t => H.curve (.inl i) (0, t)) ((b : ℕ) : ℝ) k = 0 := fun k hk2 => by
      refine ((uniqueDiffOn_Icc zero_lt_one) _ (hbI b)).eq_deriv _ (hk k).hasDerivWithinAt ?_
      refine (hasDerivWithinAt_const _ _ (tangleBoundaryPoint (T.endpoint (i, b)) k)
        ).congr_of_eventuallyEq_of_mem ?_ (hbI b)
      filter_upwards [hvert i b] with t ht
      simp [ht 0 ⟨le_rfl, zero_le_one⟩, hk2]
    ext k
    fin_cases k
    · exact hz 0 (by decide)
    · exact hz 1 (by decide)
    · exact ((hk 2).deriv).symm.trans h2
  -- the new parameter of each arc
  have hgerm : ∀ i, ∃ F : IntervalReparam, ∀ b : Fin 2, ∀ᶠ t in 𝓝[Icc 0 1] ((b : ℕ) : ℝ),
      F.toFun t = ((b : ℕ) : ℝ) + (z i t - z i ((b : ℕ) : ℝ)) / v (i, b) := by
    intro i
    let f : Fin 2 → ℝ → ℝ := fun b t =>
      ((b : ℕ) : ℝ) + (z i t - z i ((b : ℕ) : ℝ)) / v (i, b)
    have hfs : ∀ b, ContDiff ℝ ∞ (f b) := fun b =>
      contDiff_const.add (((hzd i).sub contDiff_const).div_const _)
    have hfd : ∀ b : Fin 2, 0 < deriv (f b) ((b : ℕ) : ℝ) := fun b => by
      have hd := (((((hzd i).differentiable (by simp) ((b : ℕ) : ℝ)).hasDerivAt).sub_const
        (z i ((b : ℕ) : ℝ))).div_const (v (i, b))).const_add ((b : ℕ) : ℝ)
      rw [hd.deriv, show deriv (z i) ((b : ℕ) : ℝ) = v (i, b) from rfl, div_self (hv _)]
      exact one_pos
    obtain ⟨h, hh, ha, hb, hpos⟩ := exists_increasing_germs (f := f 0) (g := f 1) zero_lt_one
      isOpen_univ (mem_univ _) (hfs 0).contDiffOn isOpen_univ (mem_univ _) (hfs 1).contDiffOn
      (by simpa using hfd 0) (by simpa using hfd 1) (by simp [f])
    obtain ⟨F, hF, hFpos, hFs, hFeq⟩ := exists_extension_deriv_pos isOpen_univ zero_le_one
      (subset_univ _) hh.contDiffOn hpos
    refine ⟨⟨F, hF, hFpos, ?_, ?_, hFs⟩, fun b => ?_⟩
    · rw [hFeq (left_mem_Icc.2 zero_le_one), ha.eq_of_nhds]
      simp [f]
    · rw [hFeq (right_mem_Icc.2 zero_le_one), hb.eq_of_nhds]
      simp [f]
    · fin_cases b
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1) (show ∀ᶠ t in 𝓝 (((0 : Fin 2) : ℕ) : ℝ),
            h t = f 0 t by rw [Fin.val_zero, Nat.cast_zero]; exact ha)] with t ht he
        exact (hFeq ht).trans he
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1) (show ∀ᶠ t in 𝓝 (((1 : Fin 2) : ℕ) : ℝ),
            h t = f 1 t by rw [Fin.val_one, Nat.cast_one]; exact hb)] with t ht he
        exact (hFeq ht).trans he
  choose F hF using hgerm
  have hFb : ∀ i (b : Fin 2), (F i).symm.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := fun i b => by
    fin_cases b <;> simp [IntervalReparam.map_zero, IntervalReparam.map_one]
  let line : Fin T.numArcs → Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i b s =>
    tangleBoundaryPoint (T.endpoint (i, b)) +
      EuclideanSpace.single 2 (v (i, b) * (s - ((b : ℕ) : ℝ)))
  have hline : ∀ i b, ContDiff ℝ ∞ (line i b) := fun i b =>
    contDiff_const.add (contDiff_euclidean.2 fun j => by
      simp only [PiLp.single_apply]
      fin_cases j <;> simp <;>
        first
        | exact contDiff_const
        | exact contDiff_const.mul (contDiff_id.sub contDiff_const))
  obtain ⟨η, hη, hη4, hnear⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ∀ i (b : Fin 2),
      ∀ s ∈ Icc (0 : ℝ) 1, |s - ((b : ℕ) : ℝ)| < η → ∀ u ∈ Icc (0 : ℝ) 1,
        H.curve (.inl i) (u, (F i).symm.toFun s) = line i b s := by
    have hev : ∀ i (b : Fin 2), ∀ᶠ s in 𝓝[Icc 0 1] ((b : ℕ) : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
        H.curve (.inl i) (u, (F i).symm.toFun s) = line i b s := by
      intro i b
      have hmap : Tendsto (F i).symm.toFun (𝓝[Icc 0 1] ((b : ℕ) : ℝ))
          (𝓝[Icc 0 1] ((b : ℕ) : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((F i).symm.smooth.continuous.tendsto' _ _ (hFb i b)).mono_left nhdsWithin_le_nhds) ?_
        exact eventually_nhdsWithin_of_forall fun s hs => (F i).symm.mem_Icc hs
      filter_upwards [hmap.eventually ((hvert i b).and (hF i b))] with s hs u hu
      rw [hs.1 u hu]
      simp only [line]
      congr 2
      have := hs.2
      rw [show (F i).toFun ((F i).symm.toFun s) = s from (F i).toFun_symm s] at this
      rw [sub_eq_iff_eq_add'.2 this, mul_div_cancel₀ _ (hv _)]
    choose d hd hball using fun i b => Metric.mem_nhdsWithin_iff.1 (hev i b)
    obtain ⟨η, hη, hη4, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ ∀ i b, η < d i b :=
      ((eventually_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi 0).and
        (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).and (eventually_all.2 fun i =>
          eventually_all.2 fun b => eventually_lt_nhds (hd i b))).filter_mono
            nhdsWithin_le_nhds)).exists
    exact ⟨η, hη, hη4, fun i b s hs hsb => hball i b
      ⟨(Real.dist_eq s _).trans_lt (hsb.trans (hηd i b)), hs⟩⟩
  let ρ : Fin 2 → ℝ → ℝ := ![fun s => Real.smoothTransition ((η - s) / (η / 2)),
    fun s => Real.smoothTransition ((s - (1 - η)) / (η / 2))]
  have hρ : ∀ b, ContDiff ℝ ∞ (ρ b) := fun b => by
    fin_cases b
    exacts [Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)]
  have hρ₁ : ∀ (b : Fin 2) s, |s - ((b : ℕ) : ℝ)| < η / 2 → ρ b s = 1 := fun b s hs => by
    rw [abs_lt] at hs
    fin_cases b <;> simp at hs ⊢ <;>
      refine Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_) <;> linarith
  have hρ₀ : ∀ (b : Fin 2) s, s ∈ Icc (0 : ℝ) 1 → η ≤ |s - ((b : ℕ) : ℝ)| → ρ b s = 0 :=
    fun b s hsI hs => by
    fin_cases b <;> simp at hs ⊢ <;>
      refine Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
    · rw [abs_of_nonneg hsI.1] at hs
      linarith
    · rw [abs_of_nonpos (by linarith [hsI.2])] at hs
      linarith
  have hρ' : ∀ (b b' : Fin 2) s, b' ≠ b → |s - ((b : ℕ) : ℝ)| < η / 2 → ρ b' s = 0 :=
    fun b b' s hne hs => by
    rw [abs_lt] at hs
    fin_cases b <;> fin_cases b' <;> simp at hne hs ⊢ <;>
      refine Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)) <;> linarith
  let arc' : Fin T.numArcs → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    H.curve (.inl i) (p.1, (F i).symm.toFun p.2) +
      (ρ 0 p.2 • (line i 0 p.2 - H.curve (.inl i) (p.1, (F i).symm.toFun p.2)) +
        ρ 1 p.2 • (line i 1 p.2 - H.curve (.inl i) (p.1, (F i).symm.toFun p.2)))
  let C : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    Sum.elim arc' fun i => H.curve (.inr i)
  have harc : ∀ i, ContDiff ℝ ∞ (arc' i) := fun i => by
    have hc := (H.contDiff (.inl i)).comp
      (contDiff_fst.prodMk ((F i).symm.smooth.comp contDiff_snd))
    exact hc.add ((((hρ 0).comp contDiff_snd).smul (((hline i 0).comp contDiff_snd).sub hc)).add
      (((hρ 1).comp contDiff_snd).smul (((hline i 1).comp contDiff_snd).sub hc)))
  have hzone : ∀ i (b : Fin 2) u s, |s - ((b : ℕ) : ℝ)| < η / 2 → arc' i (u, s) = line i b s := by
    intro i b u s hs
    fin_cases b
    · simp [arc', hρ₁ 0 s hs, hρ' 0 1 s (by decide) hs]
    · simp [arc', hρ₁ 1 s hs, hρ' 1 0 s (by decide) hs]
  have hon : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      arc' i (u, s) = H.curve (.inl i) (u, (F i).symm.toFun s) := by
    intro i u hu s hs
    have : ∀ b, ρ b s • (line i b s - H.curve (.inl i) (u, (F i).symm.toFun s)) = 0 := fun b => by
      by_cases hsb : |s - ((b : ℕ) : ℝ)| < η
      · rw [hnear i b s hs hsb u hu, sub_self, smul_zero]
      · rw [hρ₀ b s hs (not_lt.1 hsb), zero_smul]
    simp [arc', this]
  let P : T.Component → ℝ → ℝ := Sum.elim (fun i => (F i).symm.toFun) fun _ t => t
  have hP : ∀ c, ∀ s ∈ Icc (0 : ℝ) 1, P c s ∈ Icc (0 : ℝ) 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, C c (u, s) = H.curve c (u, P c s) := by
    rintro (i | i) s hs
    exacts [⟨(F i).symm.mem_Icc hs, fun u hu => hon i u hu s hs⟩, ⟨hs, fun u _ => rfl⟩]
  let H' : T.Motion :=
    { curve := C
      contDiff := by rintro (i | i); exacts [harc i, H.contDiff _]
      admits := fun u hu =>
        { contDiff := by
            rintro (i | i)
            exacts [(harc i).comp (contDiff_const.prodMk contDiff_id), H.contDiff_apply _ u]
          periodic := (H.admits u hu).periodic
          deriv_ne_zero := by
            rintro (i | i) s hs
            · have hd := (((H.contDiff_apply (.inl i) u).differentiable (by simp) _).hasDerivAt
                ).scomp s (((F i).symm.differentiable) s).hasDerivAt
              have hd' := (hd.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr
                (fun x hx => hon i u hu x hx) (hon i u hu s hs)
              show deriv (fun t => arc' i (u, t)) s ≠ 0
              have hu' : ContDiff ℝ ∞ fun t => arc' i (u, t) :=
                (harc i).comp (contDiff_const.prodMk contDiff_id)
              rw [((uniqueDiffOn_Icc zero_lt_one) s hs).eq_deriv _
                (hu'.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt hd']
              exact smul_ne_zero ((F i).symm.deriv_pos s).ne'
                ((H.admits u hu).deriv_ne_zero _ _ ((F i).symm.mem_Icc hs))
            · exact (H.admits u hu).deriv_ne_zero _ s hs
          eq_imp := by
            intro c d s hs t ht he
            rw [(hP c s hs).2 u hu, (hP d t ht).2 u hu] at he
            obtain ⟨rfl, k, hk, e⟩ := (H.admits u hu).eq_imp c d _ (hP c s hs).1 _ (hP d t ht).1 he
            refine ⟨rfl, k, hk, ?_⟩
            rcases c with i | i
            · rw [show k = 0 from hk, Int.cast_zero, add_zero] at e ⊢
              exact (F i).symm.strictMono.injective e
            · exact e
          arc_mem_slab := fun i t ht => by
            show arc' i (u, t) 2 ∈ _
            rw [hon i u hu t (Ioo_subset_Icc_self ht)]
            refine (H.admits u hu).arc_mem_slab i _ ⟨?_, ?_⟩
            · exact (F i).symm.map_zero.symm.trans_lt ((F i).symm.strictMono ht.1)
            · exact ((F i).symm.strictMono ht.2).trans_eq (F i).symm.map_one
          circle_mem_slab := (H.admits u hu).circle_mem_slab
          arc_endpoint := fun i b => by
            show arc' i (u, _) = _
            rw [hzone i b u _ (by simpa using half_pos hη)]
            simp [line]
          vertical := fun i b => ⟨η / 2, half_pos hη, fun t _ htb => by
            show arc' i (u, t) 0 = arc' i (u, _) 0 ∧ arc' i (u, t) 1 = arc' i (u, _) 1
            rw [hzone i b u t htb, hzone i b u _ (by simpa using half_pos hη)]
            simp [line]⟩ }
      fixed := ⟨η / 2, half_pos hη, fun i u hu t ht hor => by
        show arc' i (u, t) = arc' i (0, t)
        obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| < η / 2 := by
          rcases hor with h | h
          · exact ⟨0, by simpa [abs_of_nonneg ht.1] using h⟩
          · exact ⟨1, by simpa [abs_of_nonpos (by linarith [ht.2] : t - 1 ≤ 0)] using by linarith⟩
        rw [hzone i b u t hb, hzone i b 0 t hb]⟩ }
  refine ⟨η / 2, v, F, H', half_pos hη, hv, fun i b u t ht => hzone i b u t ht,
    fun i u hu t ht => ?_, fun i => rfl⟩
  show arc' i (u, (F i).toFun t) = _
  rw [hon i u hu _ ((F i).mem_Icc ht)]
  congr 2
  exact (F i).strictMono.injective ((F i).toFun_symm _)

/-- Arcs with constant velocities near their ends give a straight motion once the end pieces are
short enough. -/
theorem exists_isStraight (G : T.Motion) {η : ℝ} (hη : 0 < η) {v : Fin T.numArcs × Fin 2 → ℝ}
    (hv : ∀ e, v e ≠ 0) (hG : ∀ i (b : Fin 2) (u t : ℝ), |t - ((b : ℕ) : ℝ)| < η →
      G.curve (.inl i) (u, t) = tangleBoundaryPoint (T.endpoint (i, b)) +
        EuclideanSpace.single 2 (v (i, b) * (t - ((b : ℕ) : ℝ)))) :
    ∃ η', G.IsStraight η' v := by
  have hsmall : ∀ {r : ℝ}, 0 < r → ∀ᶠ η₀ in 𝓝[>] (0 : ℝ), ∀ e, |v e| * η₀ < r := fun hr =>
    eventually_all.2 fun e => nhdsWithin_le_nhds
      ((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (by simpa using hr))
  obtain ⟨η₀, hη₀, hη₀η, hη₀8, hη₀v⟩ : ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ < η ∧ η₀ < 1 / 8 ∧
      ∀ e, |v e| * η₀ < 1 / 4 :=
    ((eventually_mem_nhdsWithin : ∀ᶠ η₀ in 𝓝[>] (0 : ℝ), η₀ ∈ Ioi 0).and
      (((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and
        (((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8)).filter_mono nhdsWithin_le_nhds).and
          (hsmall (by norm_num : (0 : ℝ) < 1 / 4))))).exists
  let K : T.Component → Set ℝ := Sum.elim (fun _ => Icc η₀ (1 - η₀)) fun _ => Icc 0 1
  have hmid : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K c,
      ε < G.curve c p 2 ∧ G.curve c p 2 < 1 - ε := by
    refine eventually_all.2 fun c => eventually_forall_of_prod_nhdsWithin
      (isCompact_Icc.prod (show IsCompact (K c) by cases c <;> exact isCompact_Icc)) fun p hp => ?_
    have hmem : G.curve c p 2 ∈ Ioo (0 : ℝ) 1 := by
      rcases c with i | i
      · exact (G.admits p.1 hp.1).arc_mem_slab i p.2
          ⟨hη₀.trans_le hp.2.1, hp.2.2.trans_lt (by linarith)⟩
      · exact (G.admits p.1 hp.1).circle_mem_slab i p.2
    have hz : Continuous fun q : ℝ × ℝ × ℝ => G.curve c q.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        ((G.contDiff c).continuous.comp continuous_snd)
    refine Eventually.filter_mono (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds) ?_
    rw [← nhds_prod_eq]
    exact (continuous_fst.continuousAt.eventually_lt hz.continuousAt hmem.1).and
      (hz.continuousAt.eventually_lt (continuous_const.sub continuous_fst).continuousAt
        (by simpa using hmem.2))
  obtain ⟨ε, hmid, hε, hε4⟩ : ∃ ε : ℝ, (∀ c, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K c,
      ε < G.curve c p 2 ∧ G.curve c p 2 < 1 - ε) ∧ 0 < ε ∧ ε < 1 / 4 :=
    (hmid.and ((eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0).and
      ((eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨η', hη', hη'η, hη'v⟩ : ∃ η' : ℝ, 0 < η' ∧ η' < η₀ ∧ ∀ e, |v e| * η' < ε :=
    ((eventually_mem_nhdsWithin : ∀ᶠ η' in 𝓝[>] (0 : ℝ), η' ∈ Ioi 0).and
      (((eventually_lt_nhds hη₀).filter_mono nhdsWithin_le_nhds).and (hsmall hε))).exists
  have hcurve : ∀ i (b : Fin 2) (u t : ℝ), |t - ((b : ℕ) : ℝ)| < η₀ →
      G.curve (.inl i) (u, t) = tangleBoundaryPoint (T.endpoint (i, b)) +
        EuclideanSpace.single 2 (v (i, b) * (t - ((b : ℕ) : ℝ))) :=
    fun i b u t h => hG i b u t (h.trans hη₀η)
  have hface : ∀ p : Fin n ⊕ Fin m,
      tangleBoundaryPoint p 2 = 0 ∨ tangleBoundaryPoint p 2 = 1 := by
    rintro (a | a) <;> simp [tangleBoundaryPoint]
  refine ⟨η', hη', by linarith, hv, fun i b u t h => hcurve i b u t (h.trans hη'η),
    fun u hu i b t ht htb c t' ht' he => ?_⟩
  have hl := hcurve i b u t (htb.trans hη'η)
  have hzt : |v (i, b) * (t - ((b : ℕ) : ℝ))| < ε := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htb.le (abs_nonneg _)) (hη'v _)
  obtain ⟨he₀, he₂⟩ := Prod.ext_iff.1 he
  simp only [plane, frontProjection_apply] at he₀ he₂
  rw [hl] at he₀ he₂
  simp at he₀ he₂
  have hnot : t' ∉ K c := fun hK => by
    have hm := hmid c (u, t') ⟨hu, hK⟩
    rw [he₂] at hm
    rw [abs_lt] at hzt
    rcases hface (T.endpoint (i, b)) with h | h <;> rw [h] at hm <;> linarith [hm.1, hm.2]
  rcases c with j | j
  swap
  · exact absurd (Ico_subset_Icc_self ht') hnot
  obtain ⟨b', hb'⟩ : ∃ b' : Fin 2, |t' - ((b' : ℕ) : ℝ)| < η₀ := by
    by_cases h : t' < η₀
    · exact ⟨0, by simpa [abs_of_nonneg ht'.1] using h⟩
    · have h' : ¬ t' ≤ 1 - η₀ := fun h' => hnot ⟨not_lt.1 h, h'⟩
      exact ⟨1, by simpa [abs_of_nonpos (by linarith [ht'.2] : t' - 1 ≤ 0)] using by linarith⟩
  have hl' := hcurve j b' u t' hb'
  rw [hl'] at he₀ he₂
  simp at he₀ he₂
  have hzt' : |v (j, b') * (t' - ((b' : ℕ) : ℝ))| < 1 / 4 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb'.le (abs_nonneg _)) (hη₀v _)
  rw [abs_lt] at hzt hzt'
  have hsame : tangleBoundaryPoint (T.endpoint (j, b')) 2 =
      tangleBoundaryPoint (T.endpoint (i, b)) 2 := by
    rcases hface (T.endpoint (j, b')) with h | h <;>
      rcases hface (T.endpoint (i, b)) with h' | h' <;> rw [h, h'] <;> rw [h, h'] at he₂ <;>
      linarith [hzt.1, hzt.2, hzt'.1, hzt'.2]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1
    (T.endpoint.injective (tangleBoundaryPoint_shadow_injective he₀ hsame))
  refine ⟨rfl, ?_⟩
  have := mul_left_cancel₀ (hv (j, b')) (by linarith : v (j, b') * (t' - ((b' : ℕ) : ℝ)) =
    v (j, b') * (t - ((b' : ℕ) : ℝ)))
  linarith

/-- Codes of isotopic tangles are the codes of the ends of a straight motion in general
position. -/
theorem exists_straight_motion {n m : ℕ} {D D' : VirtualTangleDiagram (n + m)} {S S' : Tangle n m}
    (hD : D.Represents S) (hD' : D'.Represents S') (h : S.IsIsotopic S') :
    ∃ (T₀ : Tangle n m) (G : T₀.Motion) (η : ℝ) (v : Fin T₀.numArcs × Fin 2 → ℝ),
      G.IsStraight η v ∧ G.IsInGeneralPosition ∧
      D.IsProjectionOf (G.member (u := 0) ⟨le_rfl, zero_le_one⟩) ∧
      D'.IsProjectionOf (G.member (u := 1) ⟨zero_le_one, le_rfl⟩) := by
  obtain ⟨A, hA, hDA⟩ := hD
  obtain ⟨B, hB, hDB⟩ := hD'
  have hAB : A.IsIsotopic B := hA.symm.trans (h.trans hB)
  obtain ⟨e₀, hend⟩ := hAB.exists_endpoint_eq
  have hun : A.IsIsotopicUnoriented B := ⟨fun _ => false, fun _ => false,
    (show (A.reverseComponents (fun _ => false) fun _ => false).IsIsotopic A from
      ⟨Equiv.refl _, Equiv.refl _, .refl, fun _ => .id, fun _ => .id, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ => rfl⟩).trans hAB⟩
  obtain ⟨e, f, ψ, k, l, hfix, ha, hc⟩ := hAB
  have himage : ψ.toFun 1 '' A.image = B.image := by
    have hk : ∀ i, ψ.toFun 1 '' (A.arc i '' Icc 0 1) = B.arc (e i) '' Icc 0 1 := fun i => by
      rw [image_image, image_congr (ha i), ← image_image (B.arc (e i))]
      congr 1
      exact Subset.antisymm (image_subset_iff.2 fun t ht => (k i).mem_Icc ht) fun t ht =>
        ⟨_, ((k i).symm).mem_Icc ht, (k i).toFun_symm t⟩
    have hl : ∀ i, ψ.toFun 1 '' range (A.circle i) = range (B.circle (f i)) := fun i => by
      rw [← range_comp, show ψ.toFun 1 ∘ A.circle i = B.circle (f i) ∘ (l i).toFun from
        funext (hc i), (l i).surjective.range_comp]
    rw [A.image_eq_iUnion_Icc, B.image_eq_iUnion_Icc, image_iUnion]
    refine Eq.trans (iUnion_congr fun c => ?_)
      ((e.sumCongr f).surjective.iUnion_comp fun c => B.curve c '' Icc 0 1)
    rcases c with i | i
    · exact hk i
    · show ψ.toFun 1 '' (A.circle i '' _) = B.circle (f i) '' _
      rw [← range_circle, ← range_circle]
      exact hl i
  obtain ⟨g, hg, -, hgpos, hgout, H, hH0, hH1, hcirc⟩ := exists_squeezed_motion ψ hfix himage
  have hg1 : ContDiff ℝ ∞ (g 1) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hgd := hg1.differentiable (by simp)
  have hg₀ := hgout 1 0 (by simp)
  have hg₁ := hgout 1 1 (by simp)
  have hpos := hgpos 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨η, v, F, H', hη, hv, hline, harc, hloop⟩ := H.exists_straighten
  have hD0 : D.IsProjectionOf (H'.member (u := 0) ⟨le_rfl, zero_le_one⟩) := by
    refine hDA.of_reparam hgd hpos hg₀ hg₁ (Equiv.refl _) (Equiv.refl _) F (fun _ => .id)
      (fun i t ht => ?_) fun i t => ?_
    · exact (harc i 0 ⟨le_rfl, zero_le_one⟩ t ht).trans (hH0 (.inl i) t)
    · exact (congrFun (hloop i) (0, t)).trans (hH0 (.inr i) t)
  -- the last member runs along the squeezed second tangle
  have hadm := B.admits_mapHeight hg1 hpos (hgout 1)
  obtain ⟨e', -, r, -, k', -, hk', -⟩ := exists_match (T := B.withCurves _ hadm)
    (T' := H.member (u := 1) ⟨zero_le_one, le_rfl⟩) .refl (fun _ _ _ => rfl) (by
      rw [hH1, image_withCurves, B.image_eq_iUnion_Icc]
      simp only [AmbientIsotopy.refl, image_iUnion, image_image])
  have hr : ∀ j, r j = false := fun j => by
    by_contra hne
    rw [Bool.not_eq_false] at hne
    have h0 := hk' j 0 (left_mem_Icc.2 zero_le_one)
    rw [if_pos hne, sub_zero, IntervalReparam.map_zero] at h0
    change mapHeight (g 1) (B.arc j 1) = (H.member _).arc (e' j) 0 at h0
    have hb₁ := B.arc_endpoint j 1
    have hb₀ := (H.member (u := 1) ⟨zero_le_one, le_rfl⟩).arc_endpoint (e' j) 0
    simp only [Fin.val_one, Nat.cast_one] at hb₁
    simp only [Fin.val_zero, Nat.cast_zero] at hb₀
    rw [hb₀, hb₁, mapHeight_eq_self _
      (by rcases B.endpoint (j, 1) with a | a <;> simp [tangleBoundaryPoint, hg₀, hg₁])] at h0
    have := tangleBoundaryPoint_shadow_injective
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h0)
      (congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h0)
    change B.endpoint (j, 1) = A.endpoint (e' j, 0) at this
    exact absurd (Prod.ext_iff.1 (B.endpoint.injective (this.trans (hend (e' j) 0).symm))).2
      (by simp)
  have hD1 : D'.IsProjectionOf (H'.member (u := 1) ⟨zero_le_one, le_rfl⟩) := by
    refine hDB.of_reparam hgd hpos hg₀ hg₁ e' f.symm (fun j => (k' j).trans (F (e' j)))
      (fun j => (l (f.symm j)).symm) (fun j t ht => ?_) fun j t => ?_
    · have h1 := hk' j t ht
      simp only [hr j, Bool.false_eq_true, if_false] at h1
      exact (harc (e' j) 1 ⟨zero_le_one, le_rfl⟩ _ ((k' j).mem_Icc ht)).trans h1.symm
    · refine (congrFun (hloop (f.symm j)) (1, _)).trans (hcirc _ j t _ ?_)
      rw [hc, Equiv.apply_symm_apply]
      exact congrArg (B.circle j) ((l (f.symm j)).toFun_symm t)
  obtain ⟨G, hG, e₁, e₂, δ, hδ, hsame⟩ := H'.exists_isInGeneralPosition hD0.1 hD1.1
  have hG' : ∀ i (b : Fin 2) (u t : ℝ), |t - ((b : ℕ) : ℝ)| < min η δ →
      G.curve (.inl i) (u, t) = tangleBoundaryPoint (A.endpoint (i, b)) +
        EuclideanSpace.single 2 (v (i, b) * (t - ((b : ℕ) : ℝ))) := fun i b u t ht => by
    obtain ⟨h₁, h₂⟩ := lt_min_iff.1 ht
    rw [abs_lt] at h₂
    rw [hsame i u t (by fin_cases b <;> simp at h₂ <;> [left; right] <;> linarith)]
    exact hline i b u t h₁
  obtain ⟨η', hη'⟩ := G.exists_isStraight (lt_min hη hδ) hv hG'
  exact ⟨A, G, η', v, hη', hG, e₁ ▸ hD0, e₂ ▸ hD1⟩

end Canon.Tangle.Motion
