/-
Motions of the open cube that keep the coupons upward at their end deform a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CouponContraction
import Canon.Lemmas.RibbonGraph.Surface.SquareMotion
import Canon.Lemmas.RibbonGraph.Surface.TurnOnto
import Canon.RibbonGraph.Deformation

/-!
# Deformations of a diagram along motions of the open cube

A motion of the open cube with compact support whose end keeps the coupons of a diagram upward
may turn them over on the way. The diagram can nevertheless be deformed into its image: the
coupons are contracted about their centres, the small coupons are turned about their centres so
that they stay upward while the motion runs, the turn is undone, and they are expanded again.

## Main statements

* `RibbonGraphB.Diagram.exists_isDeformableTo_of_upright_motion`: a motion that keeps the coupons
  upward at all times deforms a diagram into its image.
* `RibbonGraphB.Diagram.exists_isDeformableTo_of_motion`: so does a motion that keeps them upward
  at its end.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology Quaternion

universe v u

noncomputable section

namespace RibbonGraphB

/-- The differential of a member of a smooth family of maps of space, by that of the family. -/
theorem fderiv_slice_apply {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (t : ℝ) (x v : ℝ × ℝ × ℝ) :
    fderiv ℝ (G t) x v = fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (t, x) (0, v) := by
  have h : HasFDerivAt (G t) ((fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (t, x)).comp
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) x :=
    HasFDerivAt.comp (f := fun y : ℝ × ℝ × ℝ => (t, y)) x
      ((hG.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (t, x)))
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  rw [h.fderiv]
  rfl

/-- The differentials of a smooth family of maps of space depend smoothly on everything. -/
theorem contDiff_fderiv_slice_apply {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {a : P → ℝ} {f g : P → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => fderiv ℝ (G (a p)) (f p) (g p) := by
  simp only [fderiv_slice_apply hG]
  exact ((hG.fderiv_right (m := ∞) le_rfl).comp (ha.prodMk hf)).clm_apply
    (contDiff_const.prodMk hg)

/-- Along a motion a vector that is upward at both ends can be turned so that it stays upward,
by a family of turns that can be undone. -/
theorem exists_turn_along_motion {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (h0 : ∀ x, G 0 x = x)
    {c v : ℝ × ℝ × ℝ}
    (hdet : ∀ t, 0 < det3 (fderiv ℝ (G t) c (1, 0, 0)) (fderiv ℝ (G t) c (0, 1, 0))
      (fderiv ℝ (G t) c (0, 0, 1)))
    (hv : 0 < v.2.2) (hv1 : 0 < (fderiv ℝ (G 1) c v).2.2) :
    ∃ H : ℝ × ℝ → ℍ[ℝ], ContDiff ℝ ∞ H ∧ (∀ p, H p ≠ 0) ∧ (∀ u τ, τ ≤ 0 → H (u, τ) = 1) ∧
      (∀ u τ, 1 ≤ τ → H (u, τ) = 1) ∧ (∀ u τ, 1 ≤ u → H (u, τ) = 1) ∧
      (∀ u τ, u ≤ 0 → H (u, τ) = H (0, τ)) ∧
      ∀ τ, 0 < (fderiv ℝ (G (turnTime τ)) c (quatTurn (H (0, τ)) v)).2.2 := by
  set n : ℝ → ℝ × ℝ × ℝ := fun σ => ((fderiv ℝ (G σ) c (1, 0, 0)).2.2,
    (fderiv ℝ (G σ) c (0, 1, 0)).2.2, (fderiv ℝ (G σ) c (0, 0, 1)).2.2) with hn
  have hpn : ∀ σ w, pairing (n σ) w = (fderiv ℝ (G σ) c w).2.2 := fun σ w => by
    conv_rhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      w.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, Prod.snd_add, Prod.smul_snd, smul_eq_mul, pairing, hn]
    ring
  have hnc : Continuous n := by
    have h : ∀ w, Continuous fun σ => (fderiv ℝ (G σ) c w).2.2 := fun w =>
      continuous_snd.comp (continuous_snd.comp
        (contDiff_fderiv_slice_apply hG contDiff_id contDiff_const contDiff_const).continuous)
    exact (h _).prodMk ((h _).prodMk (h _))
  have hne : ∀ σ, n σ ≠ 0 := fun σ h => by
    have hz : ∀ w, (fderiv ℝ (G σ) c w).2.2 = 0 := fun w => by
      rw [← hpn, h]
      simp [pairing]
    have := hdet σ
    simp [det3, hz] at this
  obtain ⟨H, hH, hHne, h1, h2, h3, h4, h5⟩ := exists_turn_keeping (v := v)
    (fun e => by simp [e] at hv) hnc.continuousOn (fun σ _ => hne σ)
    (by rw [hpn, show G 0 = id from funext h0, fderiv_id]; exact hv) (by rwa [hpn])
  exact ⟨H, hH, hHne, h1, h2, h3, h4, fun τ => by rw [← hpn]; exact h5 τ⟩

/-- The turns about finitely many points of an open set of space in small balls around them, on
the schedule of `RibbonGraphB.moveTime`. -/
theorem exists_turn_family {ι : Type*} [Fintype ι] {c₀ : ι → ℝ × ℝ × ℝ}
    (hc₀ : Function.Injective c₀) {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N) (hcN : ∀ c, c₀ c ∈ N)
    {H : ι → ℝ × ℝ → ℍ[ℝ]} (hH : ∀ c, ContDiff ℝ ∞ (H c)) (hne : ∀ c p, H c p ≠ 0)
    (h0 : ∀ c u τ, τ ≤ 0 → H c (u, τ) = 1) (h2 : ∀ c u τ, 1 ≤ u → H c (u, τ) = 1) :
    ∃ (R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => R z.1 z.2) ∧ IsCompact K ∧ K ⊆ N ∧
      (∀ t, ∀ x ∉ K, R t x = x) ∧ (∀ t, (t ≤ 1 / 4 ∨ 3 / 4 ≤ t) → ∀ x, R t x = x) ∧
      (∀ t, Function.Injective (R t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (R t) x (1, 0, 0)) (fderiv ℝ (R t) x (0, 1, 0))
        (fderiv ℝ (R t) x (0, 0, 1))) ∧
      ∀ c, ∀ᶠ x in 𝓝 (c₀ c), ∀ t,
        R t x = c₀ c + quatTurn (H c (4 * t - 2, moveTime t)) (x - c₀ c) := by
  have hballs : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ c, Metric.closedBall (c₀ c) ρ ⊆ N ∧
      ∀ c', c' ≠ c → ρ + ρ < dist (c₀ c') (c₀ c) := by
    refine eventually_all.2 fun c => (eventually_closedBall_subset
      (hN.mem_nhds (hcN c))).and (eventually_all.2 fun c' => ?_)
    by_cases h : c' = c
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · filter_upwards [eventually_lt_nhds (half_pos (dist_pos.2 (hc₀.ne h)))] with ρ hρ _
      linarith
  obtain ⟨ρ, hρs, hρ⟩ := (hballs.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) |>.exists
  replace hρ : 0 < ρ := hρ
  set β : ℝ → ℝ := fun p => Real.smoothTransition ((ρ ^ 2 - p) / (ρ ^ 2 - ρ ^ 2 / 4)) with hβ
  have hβc : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  set g : ℝ → ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t c =>
    radialTurn (fun p => H c (4 * t - 2, moveTime t * β p)) (c₀ c) with hg
  set S : ι → Set (ℝ × ℝ × ℝ) := fun c => Metric.closedBall (c₀ c) ρ with hS
  have hdisj : Pairwise fun c c' => Disjoint (S c) (S c') := fun c c' hne' =>
    Metric.closedBall_disjoint_closedBall ((hρs c').2 c hne')
  have hfix : ∀ t c, ∀ x ∉ S c, g t c x = x := fun t c x hx => by
    refine radialTurn_eq_self (h0 _ _ _ (le_of_eq ?_))
    rw [hβ, mul_eq_zero]
    refine Or.inr (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) (by nlinarith)))
    by_contra h
    obtain ⟨a1, a2, a3⟩ := abs_lt_of_pairing_lt hρ (not_le.1 h)
    refine hx ?_
    simp only [hS, Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
      max_le_iff]
    exact ⟨a1.le, a2.le, a3.le⟩
  have hgs : ∀ c, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => g z.1 c z.2 := fun c => by
    have hF : ContDiff ℝ ∞ fun z : (ℝ × ℝ × ℝ × ℝ) × ℝ =>
        H c (4 * z.1.1 - 2, moveTime z.1.1 * β z.2) :=
      (hH c).comp (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub
        contDiff_const).prodMk ((contDiff_moveTime.comp (contDiff_fst.comp contDiff_fst)).mul
          (hβc.comp contDiff_snd)))
    exact contDiff_radialTurn hF (fun _ _ => hne c _) (c₀ c) contDiff_snd
  have hgd : ∀ t c x, 0 < det3 (fderiv ℝ (g t c) x (1, 0, 0)) (fderiv ℝ (g t c) x (0, 1, 0))
      (fderiv ℝ (g t c) x (0, 0, 1)) := fun t c x => by
    have hR : ContDiff ℝ ∞ fun z : ℝ × ℝ => H c (4 * t - 2, z.1 * (moveTime t * β z.2)) :=
      (hH c).comp (contDiff_const.prodMk
        (contDiff_fst.mul (contDiff_const.mul (hβc.comp contDiff_snd))))
    have := det3_fderiv_radialTurn_pos (c := c₀ c)
      (F := fun s p => H c (4 * t - 2, s * (moveTime t * β p))) hR (fun _ _ => hne c _)
      (fun p => h0 c _ _ (by simp)) x 1
    simp only [one_mul] at this
    exact this
  refine ⟨fun t => combineMaps (g t), ⋃ c, S c,
    contDiff_snd.add (ContDiff.sum fun c _ => (hgs c).sub contDiff_snd),
    isCompact_iUnion fun c => isCompact_closedBall _ _, iUnion_subset fun c => (hρs c).1,
    fun t x hx => ?_, fun t ht x => ?_,
    fun t => combineMaps_injective hdisj (hfix t) fun c => radialTurn_injective fun _ => hne c _,
    fun t x => det3_fderiv_combineMaps_pos (fun c => Metric.isClosed_closedBall) hdisj (hfix t)
      (hgd t) x, fun c => ?_⟩
  · exact combineMaps_eq_self (S := S) (hfix t) fun c hc => hx (mem_iUnion.2 ⟨c, hc⟩)
  · have e : ∀ c, g t c x = x := fun c => by
      refine radialTurn_eq_self ?_
      rcases ht with ht | ht
      · refine h0 _ _ _ (le_of_eq ?_)
        rw [moveTime, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · exact h2 _ _ _ (by linarith)
    simp only [combineMaps, e, sub_self, Finset.sum_const_zero, add_zero]
  · have hsmall : ∀ᶠ x in 𝓝 (c₀ c), pairing (x - c₀ c) (x - c₀ c) < ρ ^ 2 / 4 := by
      have hc : Continuous fun x => pairing (x - c₀ c) (x - c₀ c) := by
        unfold pairing
        fun_prop
      exact hc.continuousAt.eventually_lt continuousAt_const (by simp [pairing]; positivity)
    filter_upwards [hsmall, Metric.closedBall_mem_nhds (c₀ c) hρ] with x hx hxS t
    rw [combineMaps_eq hdisj (hfix t) hxS]
    show radialTurn _ _ _ = _
    rw [radialTurn]
    congr 2
    rw [hβ]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (x := (ρ ^ 2 - _) / _)
      (by rw [le_div_iff₀ (by nlinarith)]; linarith), mul_one]

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A motion of space with compact support in the open cube that keeps the coupons of a diagram
upward at all times deforms the diagram into its image. -/
theorem exists_isDeformableTo_of_upright_motion (D : Diagram A B)
    {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (hKc : IsCompact K) (hK : K ⊆ openCube)
    (h0 : ∀ x, H 0 x = x) (hid : ∀ t, ∀ x ∉ K, H t x = x) (hinj : ∀ t, Function.Injective (H t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (H t) x (1, 0, 0)) (fderiv ℝ (H t) x (0, 1, 0))
      (fderiv ℝ (H t) x (0, 0, 1)))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (H t) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B, D.IsDeformableTo E ∧ E.figure = D.figure.map (H 1) := by
  have hcube : ∀ t, ∀ q ∈ D.support, q ∈ openCube → H t q ∈ openCube := fun t q _ hq => by
    by_contra h
    exact h ((hinj t (hid t _ fun hh => h (hK hh))).symm ▸ hq)
  have hface : ∀ t top, ∀ a ∈ (if top then B else A).pts,
      ∀ᶠ q in 𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), H t q = q := fun t top a _ => by
    have hn : ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ) ∉ K := fun h => by
      have h' := (hK h).2
      cases top <;> simp [level] at h'
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hn] with q hq using hid t q hq
  have hstrand : ∀ t r, ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![fderiv ℝ (H t) (D.strand r s) (deriv (D.strand r) s),
        fderiv ℝ (H t) (D.strand r s) (D.framing r s)] := fun t r s hs => by
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    rw [← map_smul, ← map_smul, ← map_add] at h
    exact LinearIndependent.pair_iff.1 (D.framing_independent r s hs) a b
      (injective_of_det3_pos _ (hdet t _) (h.trans (map_zero _).symm))
  set S : ∀ t ∈ Icc (0 : ℝ) 1, Diagram A B := fun t ht => D.mapSpace (contDiff_slice hH t)
    (hinj t).injOn (hcube t) (hface t) (hstrand t) (fun c q _ => hdet t _) (hup t ht) with hS
  refine ⟨S 1 (right_mem_Icc.2 zero_le_one), Relation.EqvGen.rel _ _ (Or.inr
    ⟨fun r z => H z.1 (D.strand r z.2),
      fun r z => fderiv ℝ (H z.1) (D.strand r z.2) (D.framing r z.2),
      fun c z => H z.1 (D.plaque c z.2), fun r => ?_, fun r => ?_, fun c => ?_,
      fun t ht => ⟨S t ht, rfl⟩, ?_, rfl⟩), D.figure_mapSpace _ _ _ _ _ _ _⟩
  · exact (hH.comp (contDiff_fst.prodMk ((D.strand_contDiff r).comp contDiff_snd))).contDiffOn
  · exact (contDiff_fderiv_slice_apply hH contDiff_fst ((D.strand_contDiff r).comp contDiff_snd)
      ((D.framing_contDiff r).comp contDiff_snd)).contDiffOn
  · exact (hH.comp (contDiff_fst.prodMk ((D.plaque_contDiff c).comp contDiff_snd))).contDiffOn
  · simp only [data, show H 0 = id from funext h0, id_eq, fderiv_id, ContinuousLinearMap.id_apply]

/-- **Motions with upward end deform a diagram.** A motion of space with compact support in the
open cube that starts at the identity and keeps the coupons of a diagram upward at its end, not
necessarily on the way, leads to a diagram into which the diagram can be deformed. -/
theorem exists_isDeformableTo_of_motion (D : Diagram A B)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hKc : IsCompact K) (hK : K ⊆ openCube)
    (h0 : ∀ x, G 0 x = x) (hid : ∀ t, ∀ x ∉ K, G t x = x) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (G 1) (D.plaque c q) (fderiv ℝ (D.plaque c) q (0, 1))).2.2) :
    ∃ E : Diagram A B, D.IsDeformableTo E ∧ E.figure = D.figure.map (G 1) := by
  set mid : ℝ × ℝ := (1 / 2, 1 / 2) with hmid
  have hmids : mid ∈ unitSquare := by norm_num [hmid, unitSquare]
  choose H hH hne hH0 hH1 hH2 hH3 hHup using fun c => exists_turn_along_motion hG h0
    (hdet · (D.plaque c mid)) (D.plaque_upward c mid hmids) (hup c mid hmids)
  obtain ⟨R, KR, hRs, hKRc, hKR, hRid, hRend, hRinj, hRdet, hRnear⟩ := exists_turn_family
    (c₀ := fun c => D.plaque c mid)
    (fun c c' h => (D.plaque_injective c c' mid mid hmids hmids h).1) isOpen_openCube'
    (fun c => D.plaque_mem_openCube c mid hmids) hH hne hH0 hH2
  have hnear : ∀ᶠ p in 𝓝 mid, ∀ c,
      (∀ t, R t (D.plaque c p) = D.plaque c mid +
        quatTurn (H c (4 * t - 2, moveTime t)) (D.plaque c p - D.plaque c mid)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, 0 < (fderiv ℝ (G (turnTime τ))
        (D.plaque c mid + quatTurn (H c (0, τ)) (D.plaque c p - D.plaque c mid))
        (quatTurn (H c (0, τ)) (fderiv ℝ (D.plaque c) p (0, 1)))).2.2 := by
    refine eventually_all.2 fun c =>
      (((D.plaque_contDiff c).continuous.tendsto mid).eventually (hRnear c)).and ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
    have hp := (D.plaque_contDiff c).comp (contDiff_fst (E := ℝ × ℝ) (F := ℝ))
    have hτ : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => turnTime z.2 :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_snd))
    have hQ : ∀ {f : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f →
        ContDiff ℝ ∞ fun z => quatTurn (H c (0, z.2)) (f z) := fun {f} hf =>
      contDiff_iff_contDiffAt.2 fun z =>
        ContDiffAt.comp (f := fun z : (ℝ × ℝ) × ℝ => (H c (0, z.2), f z)) z
          (contDiffAt_quatTurn (p := (_, _)) (hne c _))
          ((((hH c).comp (contDiff_const.prodMk contDiff_snd)).prodMk hf).contDiffAt)
    have hd : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ => fderiv ℝ (D.plaque c) z.1 (0, 1) :=
      (((D.plaque_contDiff c).fderiv_right (m := ∞) le_rfl).comp contDiff_fst).clm_apply
        contDiff_const
    have hcont := (contDiff_fderiv_slice_apply hG hτ
      ((contDiff_const (c := D.plaque c mid)).add
        (hQ (hp.sub (contDiff_const (c := D.plaque c mid))))) (hQ hd)).snd.snd
    refine (continuous_const.continuousAt.eventually_lt hcont.continuous.continuousAt ?_)
    have hz : quatTurn (H c (0, τ)) 0 = 0 := by simpa using quatTurn_smul (H c (0, τ)) 0 0
    simpa only [Function.comp_apply, sub_self, hz, add_zero] using hHup c τ
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set m₀ : ℝ := min (1 / 2) ε with hm₀
  have hm0 : 0 < m₀ := lt_min (by norm_num) hε
  have hm2 : m₀ ≤ 1 / 2 := min_le_left _ _
  set w : ℝ → ℝ := fun t => (1 - m₀) * shrinkTime t with hwdef
  have hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (by linarith) (shrinkTime_mem t).1,
      lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) (shrinkTime_mem t).2) (by linarith)⟩
  obtain ⟨P, KP, hPs, hKPc, hKP, hPid, hP0, hPinj, hPdet, hPq⟩ := D.exists_centreContraction
    (contDiff_const.mul contDiff_shrinkTime) hw01
  set σ : ℝ → ℝ := fun t => turnTime (moveTime t) with hσdef
  have hσs : ContDiff ℝ ∞ σ := (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    Real.smoothTransition.contDiff)).comp contDiff_moveTime
  set J : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => G (σ t) (R t (P t x)) with hJdef
  have hJs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => J z.1 z.2 :=
    hG.comp ((hσs.comp contDiff_fst).prodMk (hRs.comp (contDiff_fst.prodMk hPs)))
  have hGd : ∀ t, Differentiable ℝ (G t) := fun t =>
    (contDiff_slice hG t).differentiable (by simp)
  have hRd : ∀ t, Differentiable ℝ (R t) := fun t =>
    (contDiff_slice hRs t).differentiable (by simp)
  have hPd : ∀ t, Differentiable ℝ (P t) := fun t =>
    (contDiff_slice hPs t).differentiable (by simp)
  have hσ0 : ∀ t ≤ 1 / 4, moveTime t = 0 ∧ σ t = 0 := fun t ht => by
    have h : moveTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact ⟨h, by simp only [hσdef, h, turnTime_zero]⟩
  have hJ0 : ∀ x, J 0 x = x := fun x => by
    simp only [hJdef, (hσ0 0 (by norm_num)).2, h0]
    rw [hP0 0 (by simp [shrinkTime]), hRend 0 (Or.inl (by norm_num))]
  have hJ1 : J 1 = G 1 := funext fun x => by
    have hτ : moveTime 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [hJdef, hσdef, hτ, turnTime_one]
    have hs : shrinkTime 1 = 0 := by
      rw [shrinkTime, Real.smoothTransition.one_of_one_le (x := 4 * 1 - 3) (by norm_num), sub_self,
        mul_zero]
    rw [hP0 1 (by rw [hs, mul_zero]), hRend 1 (Or.inr (by norm_num))]
  have hJdet : ∀ t x, 0 < det3 (fderiv ℝ (J t) x (1, 0, 0)) (fderiv ℝ (J t) x (0, 1, 0))
      (fderiv ℝ (J t) x (0, 0, 1)) := fun t x =>
    Pushdown.det3_fderiv_comp_pos (g := G (σ t)) (f := fun y => R t (P t y)) (hGd _)
      ((hRd t).comp (hPd t)) x
      (Pushdown.det3_fderiv_comp_pos (hRd t) (hPd t) x (hPdet _ _) (hRdet _ _)) (hdet _ _)
  refine hJ1 ▸ D.exists_isDeformableTo_of_upright_motion (H := J)
    (K := K ∪ KR ∪ KP) hJs ((hKc.union hKRc).union hKPc)
    (union_subset (union_subset hK hKR) hKP) hJ0
    (fun t x hx => by
      simp only [mem_union, not_or] at hx
      simp only [hJdef, hPid t x hx.2, hRid t x hx.1.2, hid _ x hx.1.1])
    (fun t => ((hinj _).comp (hRinj t)).comp (hPinj t)) hJdet fun t _ c q hq => ?_
  -- the moved coupon is the image of a small part of the coupon, turned about its centre
  set φ : ℝ × ℝ → ℝ × ℝ := fun p => mid + (1 - w t) • (p - mid) with hφ
  set g : ℍ[ℝ] := H c (4 * t - 2, moveTime t) with hgdef
  have hφmem : ∀ p ∈ unitSquare, φ p ∈ unitSquare := fun p ⟨⟨p1, p2⟩, p3, p4⟩ => by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hφ, hmid] <;> nlinarith [(hw01 t).1, (hw01 t).2]
  have hmove : ∀ p ∈ unitSquare, R t (D.plaque c (φ p)) =
      D.plaque c mid + quatTurn g (D.plaque c (φ p) - D.plaque c mid) := fun p hp => by
    by_cases hout : t ≤ 1 / 4 ∨ 3 / 4 ≤ t
    · have hg1 : g = 1 := by
        rcases hout with h | h
        · exact hH0 c _ _ (hσ0 t h).1.le
        · exact hH2 c _ _ (by linarith)
      rw [hRend t hout, hg1, quatTurn_one, add_sub_cancel]
    · simp only [not_or, not_le] at hout
      have hs : shrinkTime t = 1 := by
        rw [shrinkTime, Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]
      refine (hball ?_ c).1 t
      obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
      have hle : m₀ ≤ ε := min_le_right _ _
      simp only [hφ, hwdef, hs, mul_one, sub_sub_cancel, Prod.dist_eq, max_lt_iff, Real.dist_eq,
        abs_lt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, add_sub_cancel_left, hmid]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hpos : 0 < (fderiv ℝ (G (σ t))
      (D.plaque c mid + quatTurn g (D.plaque c (φ q) - D.plaque c mid))
      (quatTurn g (fderiv ℝ (D.plaque c) (φ q) (0, 1)))).2.2 := by
    rcases le_or_gt t (1 / 4) with h4 | h4
    · rw [(hσ0 t h4).2, show g = 1 from hH0 c _ _ (hσ0 t h4).1.le, quatTurn_one, quatTurn_one,
        show G 0 = id from funext h0, fderiv_id]
      exact D.plaque_upward c _ (hφmem q hq)
    rcases le_or_gt t (1 / 2) with h2 | h2
    · rw [show g = H c (0, moveTime t) from hH3 c _ _ (by linarith)]
      refine (hball ?_ c).2 _ (moveTime_mem t)
      have hs : shrinkTime t = 1 := by
        rw [shrinkTime, Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_one]
      obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hq
      have hle : m₀ ≤ ε := min_le_right _ _
      simp only [hφ, hwdef, hs, mul_one, sub_sub_cancel, Prod.dist_eq, max_lt_iff, Real.dist_eq,
        abs_lt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
        Prod.snd_sub, smul_eq_mul, add_sub_cancel_left, hmid]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
    · have hτ : moveTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [show g = 1 from hH1 c _ _ hτ.ge, quatTurn_one, quatTurn_one, add_sub_cancel,
        show σ t = 1 by simp only [hσdef, hτ, turnTime_one]]
      exact hup c _ (hφmem q hq)
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := quatTurn g, map_add' := quatTurn_add g, map_smul' := quatTurn_smul g } with hL
  have hφd : HasFDerivAt φ ((1 - w t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (((hasFDerivAt_id q).sub_const mid).const_smul (1 - w t)).const_add mid
  have hκd := (D.plaque_contDiff c).differentiable (n := ∞) (by simp)
  have hin : HasFDerivAt (fun p => D.plaque c mid + L (D.plaque c (φ p) - D.plaque c mid))
      (L.comp ((fderiv ℝ (D.plaque c) (φ q)).comp ((1 - w t) • ContinuousLinearMap.id ℝ _))) q :=
    (L.hasFDerivAt.comp q
      (((hκd (φ q)).hasFDerivAt.comp q hφd).sub_const (D.plaque c mid))).const_add _
  have hF := HasFDerivAt.comp (g := G (σ t)) q (hGd (σ t) _).hasFDerivAt hin
  have heq : ∀ p ∈ unitSquare, J t (D.plaque c p) =
      G (σ t) (D.plaque c mid + L (D.plaque c (φ p) - D.plaque c mid)) := fun p hp => by
    show G (σ t) (R t (P t (D.plaque c p))) = _
    rw [hPq t c p hp]
    exact congrArg (G (σ t)) (hmove p hp)
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hJt := (contDiff_slice hJs t).differentiable (n := ∞) (by simp)
  rw [← fderiv_comp_space (hJt _) (hκd q),
    show (fun p => J t (D.plaque c p)) = J t ∘ D.plaque c from rfl,
    hu.eq (hJt.comp hκd q).hasFDerivAt.hasFDerivWithinAt
      (hF.hasFDerivWithinAt.congr heq (heq q hq))]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, Prod.smul_snd, smul_eq_mul]
  exact mul_pos (sub_pos.2 (hw01 t).2) hpos

end Diagram

end RibbonGraphB

end
