/-
Maps of model curves that tend to the identity do so everywhere on the core.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Normalised.TestPoints
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Continuation
import Mathlib.Analysis.Complex.Circle

/-!
# Maps of model curves near the identity

Maps of model curves which respect a family of covers, and tend to the identity when read by maps
of the curve that are the inclusion of the core off the discs of radius `3/2`, tend to the identity
at every point of the core.  They then take every point of the core near a given one as a value at
a point of the core near it.

## Main results

* `CoverDiscs.IsCoverFamily.tendsToCore_of_tendsTo`.
* `CoverDiscs.eventually_exists_preimage`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A closed annulus is preconnected, a disc included. -/
theorem isPreconnected_closedBall_sdiff_ball (a b : ℝ) :
    IsPreconnected (closedBall (0 : ℂ) b \ ball 0 a) := by
  have himg : closedBall (0 : ℂ) b \ ball 0 a =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Icc (max a 0) b ×ˢ univ) := by
    ext z
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
    constructor
    · exact fun hz => ⟨(‖z‖, z.arg), ⟨⟨max_le hz.2 (norm_nonneg z), hz.1⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h₁, h₂⟩, -⟩, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ((le_max_right a 0).trans h₁)]
      exact ⟨h₂, (le_max_left a 0).trans h₁⟩
  exact himg ▸ ((isPreconnected_Icc.prod isPreconnected_univ).image _ (by fun_prop))

namespace CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {f : C.carrier → ℂ}
  {P : Finset C.carrier} {r : ℂ} {α : Type*} {l : Filter α}
  {w w' : α → Param F.crit C.nodes n} {hw : ∀ a, ‖w a‖ < 1 / 8} {hw' : ∀ a, ‖w' a‖ < 1 / 8}
  {e : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (w' a) (hw' a)}

/-- The branches and marks are not test points. -/
theorem notMem_branch_mark_of_mem_testSet {x : C.carrier} (hx : x ∈ F.testSet (3 / 2)) :
    x ∉ C.branchSet ∪ range C.mark := by
  rintro (h | ⟨i, rfl⟩)
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine center_notMem_core (F := F) (.inr (k, false)) ?_
      rw [center, F.coord_branch]
      exact F.testSet_subset_core (ρ := 3 / 2) (by norm_num) hx
    · refine center_notMem_core (F := F) (.inr (k, true)) ?_
      rw [center, F.coord_branch]
      exact F.testSet_subset_core (ρ := 3 / 2) (by norm_num) hx
  · exact hx (.inr i) ⟨0, by norm_num, F.coord_mark i⟩

/-- In a coordinate disc, outside radius `3/2` the points are test points. -/
theorem symm_mem_testSet {s : Cut F.crit C.nodes ⊕ Fin n} {z : ℂ} (h₁ : 3 / 2 < ‖z‖)
    (h₂ : ‖z‖ ≤ 2) : (F.coord s).symm z ∈ F.testSet (3 / 2) := by
  rintro s' ⟨z', hz', he⟩
  rw [mem_closedBall_zero_iff] at hz'
  obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hz'.trans (by norm_num)) h₂ he
  linarith

variable {F}

/-- Maps tending to the identity when read by maps that are the inclusion on the far core tend to
the identity there. -/
theorem tendsToCore_of_mem_testSet
    {h : ∀ (v : Param F.crit C.nodes n) (hv : ‖v‖ < 1 / 8), C.carrier → F.Carrier v hv}
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    (hw0 : Tendsto w l (𝓝 0)) (hw'0 : Tendsto w' l (𝓝 0))
    (hiso : ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ a in l,
      MapsTo (fun y => e a (h (w a) (hw a) y)) N (h (w' a) (hw' a) '' U))
    {x : C.carrier} (hx : x ∈ F.testSet (3 / 2)) : F.TendsToCore l hw hw' e x := by
  intro U hU
  obtain ⟨N, hN, hev⟩ := hiso x (F.notMem_branch_mark_of_mem_testSet hx) _
    (inter_mem hU ((F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hx))
  refine ⟨N ∩ F.testSet (3 / 2),
    inter_mem hN ((F.isOpen_testSet (ρ := 3 / 2) (by norm_num)).mem_nhds hx), ?_⟩
  filter_upwards [hev, hw0.eventually hh, hw'0.eventually hh] with a ha h₁ h₂ y hy
  obtain ⟨y', ⟨hy'U, hy'R⟩, he⟩ := ha hy.1
  have hy'c := F.testSet_subset_core (ρ := 3 / 2) (by norm_num) hy'R
  refine ⟨⟨y', hy'c⟩, hy'U, ?_⟩
  rw [← h₁ (hw a) y hy.2, ← h₂ (hw' a) ⟨y', hy'c⟩ hy'R]
  exact he.symm

/-- **Every value near a point of the core is taken near it.** -/
theorem eventually_exists_preimage (hopen : ∀ᶠ a in l, IsOpenMap (e a) ∧ Continuous (e a))
    {S : Set C.carrier} (hnear : ∀ x : F.core, (x : C.carrier) ∈ S → F.TendsToCore l hw hw' e x)
    (x : F.core) (hS : S ∈ 𝓝 (x : C.carrier)) {U : Set C.carrier} (hU : U ∈ 𝓝 (x : C.carrier)) :
    ∃ N ∈ 𝓝 (x : C.carrier), ∀ᶠ a in l, ∀ y : F.core, (y : C.carrier) ∈ N →
      ∃ y' : F.core, (y' : C.carrier) ∈ U ∧
        e a (F.ofCore _ (hw a) y') = F.ofCore _ (hw' a) y := by
  set c := chartAt ℂ (x : C.carrier)
  have hx := mem_chart_source ℂ (x : C.carrier)
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (c.open_target.mem_nhds (c.map_source hx))
    ((c.tendsto_symm hx).eventually_mem
      (inter_mem (inter_mem hU hS) (F.core.isOpen.mem_nhds x.2))))
  obtain ⟨hRt, hRU⟩ := subset_inter_iff.1 hRsub
  obtain ⟨B, hB⟩ : ∃ B, B = c.symm '' closedBall (c x) R := ⟨_, rfl⟩
  have hBsub : B ⊆ (U ∩ S) ∩ F.core := by rw [hB]; exact image_subset_iff.2 hRU
  have hBc : IsCompact B := hB ▸ (isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono hRt)
  have hsph : ∀ z ∈ sphere (c x) R, ∃ N ∈ 𝓝 (c.symm z), ∀ᶠ a in l, ∀ y : F.core,
      (y : C.carrier) ∈ N → ∃ y' : F.core, (y' : C.carrier) ∉ c.symm '' closedBall (c x) (R / 2) ∧
        e a (F.ofCore _ (hw a) y) = F.ofCore _ (hw' a) y' := fun z hz => by
    have hzB := hBsub (hB ▸ mem_image_of_mem _ (sphere_subset_closedBall hz))
    refine hnear ⟨c.symm z, hzB.2⟩ hzB.1.2 _
      ((((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono
        ((closedBall_subset_closedBall (by linarith)).trans hRt))).isClosed.isOpen_compl).mem_nhds
          ?_)
    rintro ⟨z', hz', he⟩
    rw [c.symm.injOn (hRt (closedBall_subset_closedBall (by linarith) hz'))
      (hRt (sphere_subset_closedBall hz)) he, mem_closedBall, mem_sphere.1 hz] at hz'
    linarith
  choose! N hN hev using hsph
  obtain ⟨T, hT, hcov⟩ := (isCompact_sphere (c x) R).elim_nhds_subcover
    (fun z => {v | c.symm v ∈ N z}) fun z hz =>
      (c.continuousAt_symm (hRt (sphere_subset_closedBall hz))).preimage_mem_nhds (hN z hz)
  obtain ⟨N₀, hN₀, hev₀⟩ := hnear x (mem_of_mem_nhds hS) _ (c.isOpen_image_symm_of_subset_target
    (t := ball (c x) (R / 3)) isOpen_ball ((ball_subset_ball (by linarith)).trans
      (ball_subset_closedBall.trans hRt)) |>.mem_nhds
      ⟨c x, mem_ball_self (by linarith), c.left_inv hx⟩)
  refine ⟨c.symm '' ball (c x) (R / 3), (c.isOpen_image_symm_of_subset_target isOpen_ball
    ((ball_subset_ball (by linarith)).trans (ball_subset_closedBall.trans hRt))).mem_nhds
      ⟨c x, mem_ball_self (by linarith), c.left_inv hx⟩, ?_⟩
  filter_upwards [T.finite_toSet.eventually_all.2 fun z hz => hev z (hT z hz), hev₀, hopen]
    with a ha ha₀ ⟨heo, hec⟩ y hy
  have := F.t2Space_carrier _ (hw' a)
  let E : C.carrier → F.Carrier (w' a) (hw' a) := fun v => e a (F.corePatch _ (hw a) v)
  let E' : C.carrier → F.Carrier (w' a) (hw' a) := F.corePatch _ (hw' a)
  have hEc : ContinuousOn E F.core := hec.comp_continuousOn
    ((F.corePatch _ (hw a)).continuousOn.mono (F.source_corePatch _ (hw a)).ge)
  obtain ⟨I, hI⟩ : ∃ I, I = E '' (c.symm '' ball (c x) R) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = E '' B := ⟨_, rfl⟩
  have hIo : IsOpen I := by
    rw [hI, ← image_image (e a) (F.corePatch _ (hw a))]
    refine heo _ ((F.corePatch _ (hw a)).isOpen_image_of_subset_source
      (c.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hRt)) ?_)
    rw [F.source_corePatch]
    exact (image_mono ball_subset_closedBall).trans (hB ▸ hBsub.trans inter_subset_right)
  have hJc : IsClosed J :=
    hJ ▸ (hBc.image_of_continuousOn (hEc.mono (hBsub.trans inter_subset_right))).isClosed
  -- the small disc, read in the second curve
  obtain ⟨M, hM⟩ : ∃ M, M = E' '' (c.symm '' ball (c x) (R / 3)) := ⟨_, rfl⟩
  have hsmall : c.symm '' ball (c x) (R / 3) ⊆ F.core := fun v hv =>
    (hBsub (hB ▸ image_mono ((ball_subset_ball (by linarith)).trans ball_subset_closedBall) hv)).2
  have hMc : IsPreconnected M := hM ▸ ((convex_ball _ _).isPreconnected.image _
    (c.continuousOn_symm.mono ((ball_subset_ball (by linarith)).trans
      (ball_subset_closedBall.trans hRt)))).image _
    ((F.corePatch _ (hw' a)).continuousOn.mono (hsmall.trans (F.source_corePatch _ (hw' a)).ge))
  have hMsub : M ⊆ I ∪ Jᶜ := by
    refine fun v hv => or_iff_not_imp_right.2 fun hvJ => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hM ▸ hv
    rw [mem_compl_iff, not_not, hJ, hB] at hvJ
    obtain ⟨_, ⟨z, hz, rfl⟩, hzE⟩ := hvJ
    rcases (mem_closedBall.1 hz).lt_or_eq with hlt | heq
    · exact hI ▸ ⟨_, ⟨z, hlt, rfl⟩, hzE⟩
    · obtain ⟨z', hz', hzz⟩ := mem_iUnion₂.1 (hcov (mem_sphere.2 heq))
      have hzc := (hBsub (hB ▸ mem_image_of_mem _ hz)).2
      obtain ⟨y', hy', he⟩ := ha z' hz' ⟨c.symm z, hzc⟩ hzz
      have h1 : E (c.symm z) = F.ofCore _ (hw' a) y' :=
        (congrArg (e a) (F.corePatch_apply _ (hw a) hzc)).trans he
      have h2 : E' (c.symm u) = F.ofCore _ (hw' a) ⟨c.symm u, hsmall ⟨u, hu, rfl⟩⟩ :=
        F.corePatch_apply _ (hw' a) _
      rw [h1, h2] at hzE
      refine absurd ⟨u, closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hu), ?_⟩
        hy'
      exact (congrArg Subtype.val ((F.model _ (hw' a)).inl_injective hzE)).symm
  have hmeet : (M ∩ I).Nonempty := by
    obtain ⟨y', hy', he⟩ := ha₀ x (mem_of_mem_nhds hN₀)
    refine ⟨F.ofCore _ (hw' a) y', hM ▸ ⟨_, hy', F.corePatch_apply _ (hw' a) y'.2⟩, hI ▸ ⟨_,
      ⟨c x, mem_ball_self hR, c.left_inv hx⟩, ?_⟩⟩
    exact (congrArg (e a) (F.corePatch_apply _ (hw a) x.2)).trans he
  have hMI : M ⊆ I := hMc.subset_left_of_subset_union hIo hJc.isOpen_compl
    (disjoint_compl_right.mono_left (hI ▸ hJ ▸ hB ▸ image_mono (image_mono ball_subset_closedBall)))
    hMsub hmeet
  have hyM : F.ofCore _ (hw' a) y ∈ M := hM ▸ ⟨_, hy, F.corePatch_apply _ (hw' a) y.2⟩
  obtain ⟨v, hv, hvy⟩ := hI ▸ hMI hyM
  have hvB : v ∈ B := hB ▸ image_mono ball_subset_closedBall hv
  exact ⟨⟨v, (hBsub hvB).2⟩, (hBsub hvB).1.1,
    (congrArg (e a) (F.corePatch_apply _ (hw a) (hBsub hvB).2)).symm.trans hvy⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)} {pole : P → V → C.carrier}
  {q : α → Param F.crit C.nodes n × V} {hq : ∀ a, ‖(q a).1‖ < 1 / 8}
  {d : ∀ a, F.Carrier (w a) (hw a) → F.Carrier (q a).1 (hq a)}

/-- **Maps respecting a family of covers that tend to the identity do so on the whole core.** -/
theorem IsCoverFamily.tendsToCore_of_tendsTo (hG : F.IsCoverFamily f P r pole G O)
    (hF : F.Normalises f P r)
    {h : ∀ (v : Param F.crit C.nodes n) (hv : ‖v‖ < 1 / 8), C.carrier → F.Carrier v hv}
    (hh : ∀ᶠ v in 𝓝 0, ∀ hv, ∀ x : F.core, (x : C.carrier) ∈ F.testSet (3 / 2) →
      h v hv x = F.ofCore v hv x)
    (hq0 : Tendsto q l (𝓝 0)) (hw0 : Tendsto w l (𝓝 0))
    (hec : ∀ᶠ a in l, Continuous (d a))
    (hcomm : ∀ᶠ a in l, ∀ y, G (q a) (hq a) (d a y) = F.coverFun f r (w a) (hw a) y)
    (hiso : ∀ x ∉ C.branchSet ∪ range C.mark, ∀ U ∈ 𝓝 x, ∃ N ∈ 𝓝 x, ∀ᶠ a in l,
      MapsTo (fun y => d a (h (w a) (hw a) y)) N (h (q a).1 (hq a) '' U))
    (x : F.core) : F.TendsToCore l hw hq d x := by
  have hfst : Tendsto (fun a => (q a).1) l (𝓝 0) := (continuous_fst.tendsto _).comp hq0
  have hfar := fun {z : C.carrier} (hz : z ∈ F.testSet (3 / 2)) =>
    tendsToCore_of_mem_testSet (w' := fun a => (q a).1) (hw' := hq) hh hw0 hfst hiso hz
  by_cases hx : (x : C.carrier) ∈ F.testSet (3 / 2)
  · exact hfar hx
  obtain ⟨s, z, hz, hzx⟩ : ∃ s, (x : C.carrier) ∈ (F.coord s).symm '' closedBall 0 (3 / 2) := by
    by_contra hn
    exact hx fun s hs => hn ⟨s, hs⟩
  rw [mem_closedBall_zero_iff] at hz
  have hin : s.isLeft → 1 < ‖z‖ :=
    (F.symm_mem_core_iff (hz.trans (by norm_num))).1 (hzx.symm ▸ x.2)
  -- an annulus, at a mark a disc
  obtain ⟨b, hb1, hbz, hb74⟩ : ∃ b : ℝ, (s.isLeft → 1 < b) ∧ b < ‖z‖ ∧ b ≤ 7 / 4 := by
    cases hs : s.isLeft
    · exact ⟨-1, fun h => absurd h (by simp), by linarith [norm_nonneg z], by norm_num⟩
    · exact ⟨(1 + ‖z‖) / 2, fun _ => by linarith [hin hs], by linarith [hin hs],
        by linarith [hz]⟩
  set A : Set ℂ := closedBall 0 (15 / 8) \ ball 0 b
  have hA2 : A ⊆ closedBall 0 2 :=
    sdiff_subset.trans (closedBall_subset_closedBall (by norm_num))
  obtain ⟨K, hKdef⟩ : ∃ K, K = (F.coord s).symm '' A := ⟨_, rfl⟩
  have hKc : IsCompact K := hKdef ▸
    ((isCompact_closedBall 0 (15 / 8)).diff isOpen_ball).image_of_continuousOn
      ((F.coord s).continuousOn_symm.mono (hA2.trans (F.closedBall_subset s)))
  have hKconn : IsPreconnected K := hKdef ▸ (isPreconnected_closedBall_sdiff_ball b _).image _
    ((F.coord s).continuousOn_symm.mono (hA2.trans (F.closedBall_subset s)))
  have hKcore : K ⊆ F.core := by
    rw [hKdef]
    rintro _ ⟨u, ⟨hu, hu'⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    rw [mem_ball_zero_iff, not_lt] at hu'
    exact (F.symm_mem_core_iff (hu.trans (by norm_num))).2 fun hs => (hb1 hs).trans_le hu'
  have hKP : Disjoint K (P : Set C.carrier) := by
    rw [hKdef, Set.disjoint_left]
    exact fun v hv hvP => hF.pole_notMem v hvP s (image_mono hA2 hv)
  obtain ⟨S, hS, hSsub, hSK, hsep⟩ := hF.exists_compact_separating hKc hKcore hKP
  obtain ⟨z₀, hz₀def⟩ : ∃ z₀, z₀ = (F.coord s).symm (7 / 4 : ℂ) := ⟨_, rfl⟩
  have h74 : ‖(7 / 4 : ℂ)‖ = 7 / 4 := by norm_num
  have hz₀ : z₀ ∈ K := hKdef ▸ hz₀def ▸ ⟨_, ⟨mem_closedBall_zero_iff.2 (by linarith),
    fun hn => by linarith [mem_ball_zero_iff.1 hn]⟩, rfl⟩
  obtain ⟨N, hN, hev⟩ := hfar (z := z₀)
    (hz₀def ▸ F.symm_mem_testSet (by linarith) (by linarith))
    {y | (z₀, y) ∈ S} ((Continuous.prodMk_right z₀).continuousAt.preimage_mem_nhds (hSK z₀ hz₀))
  refine tendsToCore_of_continue (K := K) (fun W hW => hG.eventually_continue hKc hKconn hKcore hS
    hSsub hsep hq0 hec hcomm hz₀ (hev.mono fun a ha => ha ⟨z₀, hKcore hz₀⟩ (mem_of_mem_nhds hN))
    hW hSK) ?_
  refine mem_of_superset ((F.isOpen_image_symm s (isOpen_ball.sdiff isClosed_closedBall)
    (S := ball 0 (15 / 8) \ closedBall 0 b) (sdiff_subset.trans (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))))).mem_nhds
        ⟨z, ⟨mem_ball_zero_iff.2 (by linarith),
          fun hn => by linarith [mem_closedBall_zero_iff.1 hn]⟩, hzx⟩) ?_
  rw [hKdef]
  exact image_mono fun u hu =>
    ⟨ball_subset_closedBall hu.1, fun hn => hu.2 (ball_subset_closedBall hn)⟩

end CoverDiscs

end StableMappingClass.Moduli
