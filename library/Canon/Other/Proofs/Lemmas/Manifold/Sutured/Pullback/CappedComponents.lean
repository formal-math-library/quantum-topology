import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Handles
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.LoopComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Bands
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.CappedSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents

/-!
# The components of a capped sheet

A component of a capped sheet meets the edge or holds a cap disc, which the core loop crosses
upwards. So there are no spheres, the components without edge do not separate, and the children
along the sheet keep the classes outside.

## Main results

* `Canon.Sutured.IsFilling.mem_edge_or_mem_band`
* `Canon.Sutured.IsCappedSheet.exists_edge_or_loop`
* `Canon.Sutured.IsCappedSheet.loop_crosses`
* `Canon.Sutured.IsCappedSheet.sphereFree`, `Canon.Sutured.IsCappedSheet.isConnected_compl`
* `Canon.Sutured.IsCappedSheet.hasClassOutside_child`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N M : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {φ : N → ℂ} {Q Q' : Piece M} {ψ : M → ℂ}

/-- A point of the edge of the piece goes to the edge of the filling or into a band of a handle
where the profile is positive. -/
theorem IsFilling.mem_edge_or_mem_band (hQ : IsFilling ι γ P Q) {e : N → ℂ × ℝ → M}
    {τ : N → ℝ → ℝ} (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hcover : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox)
    {y : N} (hy : y ∈ P.edge) :
    ι y ∈ Q.edge ∨
      ∃ x ∈ P.filled, ∃ p ∈ handleBox, ‖p.1‖ = 1 ∧ e x p = ι y ∧ 0 < τ x p.2 := by
  obtain ⟨U, hU, hPU, hιo, -, -⟩ := hQ.exists_nhds
  by_cases hbox : ∃ x ∈ P.filled, ι y ∈ e x '' handleBox
  · obtain ⟨x, hx, p, hp, hpe⟩ := hbox
    have hn := (hch x hx).norm_eq_one_of_mem_edge hU hPU hιo hp hy hpe
    rcases ((hch x hx).isHandleProfile.nonneg p.2 hp.2).lt_or_eq with h | h
    · exact .inr ⟨x, hx, p, hp, hn, hpe, h⟩
    · refine .inl (hpe ▸ ((hch x hx).mem_edge_iff hp).2 ?_)
      rw [handleHeight, hn, ← h]
      norm_num
  refine .inl (le_antisymm (not_lt.1 fun hpos => ?_) (hQ.subset (mem_image_of_mem ι hy.ge)))
  choose! a ha b hb hab using fun x hx => (hch x hx).isHandleProfile.exists_ends
  choose r hr hrC using fun C : P.filledCircles => C.2
  have := P.finite_filledCircles.to_subtype
  -- the closed handles
  set K : Set M := ⋃ C, e (r C) '' (closedBall 0 1 ×ˢ Icc (a (r C)) (b (r C)))
  have hKbox : ∀ C, closedBall (0 : ℂ) 1 ×ˢ Icc (a (r C)) (b (r C)) ⊆ handleBox := fun C =>
    prod_mono (closedBall_subset_ball one_lt_two)
      (Icc_subset_Ioo (ha _ (hr C)).1 (hb _ (hr C)).2)
  have hK : IsClosed K := isClosed_iUnion_of_finite fun C =>
    (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      ((hch _ (hr C)).continuousOn.mono (hKbox C))).isClosed
  have hyK : ι y ∉ K := fun h => by
    obtain ⟨C, p, hp, hpy⟩ := mem_iUnion.1 h
    exact hbox ⟨r C, hr C, p, hKbox C hp, hpy⟩
  have hyU : y ∈ U := hPU (show 0 ≤ P.height y from (show P.height y = 0 from hy).ge)
  have hev : P.side ∈ 𝓝 y := by
    filter_upwards [hU.mem_nhds hyU, ((continuousOn_iff_continuous_domRestrict.2
      hιo.continuous).continuousAt (hU.mem_nhds hyU))
        ((hK.isOpen_compl.inter Q.isCompactSide.isOpen_pos).mem_nhds ⟨hyK, hpos⟩)]
      with z hzU ⟨hzK, hzQ⟩
    by_contra hz
    have hzP : ι z ∉ ι '' P.side := fun ⟨z', hz', he⟩ => hz <| by
      have heq : z' = z :=
        congrArg Subtype.val (hιo.injective (a₁ := ⟨z', hPU hz'⟩) (a₂ := ⟨z, hzU⟩) he)
      rwa [← heq]
    have hzQ' : ι z ∈ Q.side := show 0 ≤ Q.height (ι z) from hzQ.le
    obtain ⟨x, hx, p, hp, hpz⟩ := hcover _ ⟨hzQ', hzP⟩
    have h1 : ‖p.1‖ < 1 := not_le.1 fun h => hzP (hpz ▸ ((hch x hx).mem_side p hp).2 h)
    have h2 : 0 ≤ ‖p.1‖ ^ 2 - 1 + τ x p.2 := ((hch x hx).mem_filling p hp).1 (hpz ▸ hzQ')
    set C : P.filledCircles := ⟨_, mem_image_of_mem _ hx⟩
    obtain ⟨hce, hct⟩ := hconst x hx (r C) ((hrC C).le (mem_connectedComponentIn (hr C)))
    have h0 : τ (r C) p.2 ≠ 0 := by
      rw [hct]
      nlinarith [norm_nonneg p.1]
    refine hzK (mem_iUnion.2 ⟨C, p, ⟨mem_closedBall_zero_iff.2 h1.le, ?_⟩, by rw [hce, hpz]⟩)
    exact ⟨not_lt.1 fun h => h0 ((hab _ (hr C) p.2 hp.2).2 (.inl h.le)),
      not_lt.1 fun h => h0 ((hab _ (hr C) p.2 hp.2).2 (.inr h.le))⟩
  have := mem_interior_iff_mem_nhds.2 hev
  rw [show interior P.side = _ from P.isCompactSide.interior_eq] at this
  exact (this : 0 < P.height y).ne' hy

namespace IsCappedSheet

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- The disc at a level of the sheet in a handle holds a point of the loop. -/
private theorem exists_axis {x : N} {e : ℂ × ℝ → M} {τ θ : ℝ → ℝ}
    (he : IsHandleChart ι γ P Q x e τ) (hθ : IsHandleAngle θ)
    (hψ : ∀ p ∈ handleBox, ‖p.1‖ ≤ 1 → ψ (e p) = Circle.exp (θ p.2)) {p : ℂ × ℝ}
    (hp : p ∈ handleBox) (hp1 : ‖p.1‖ ≤ 1) (hs : e p ∈ Q.sheet ψ) :
    ∃ t, γ t ∈ connectedComponentIn (Q.sheet ψ) (e p) := by
  have h1 : Circle.exp (θ p.2) = 1 := Subtype.ext (by
    rw [← hψ p hp hp1, hs.2, Circle.coe_one])
  obtain ⟨hlt, -⟩ := hθ.level p.2 hp.2 h1
  have hIcc : p.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 hlt.le
  have hbox : ∀ z ∈ closedBall (0 : ℂ) 1, (z, p.2) ∈ handleBox := fun z hz =>
    ⟨closedBall_subset_ball one_lt_two hz, hp.2⟩
  have hsub : (fun z => e (z, p.2)) '' closedBall 0 1 ⊆ Q.sheet ψ := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨((he.height_pos_iff (hbox z hz)).2 (he.pos _ ⟨hz, hIcc⟩)).le, ?_⟩
    show ψ (e (z, p.2)) = 1
    rw [hψ _ (hbox z hz) (mem_closedBall_zero_iff.1 hz), h1, Circle.coe_one]
  obtain ⟨s, hs'⟩ := he.axis p.2 (abs_lt.1 hlt)
  refine ⟨s, ?_⟩
  rw [hs']
  exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (he.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hbox)).subset_connectedComponentIn
      ⟨p.1, mem_closedBall_zero_iff.2 hp1, rfl⟩ hsub ⟨0, mem_closedBall_self zero_le_one, rfl⟩

/-- A component of a capped sheet meets the edge or the loop. -/
theorem exists_edge_or_loop (h : IsCappedSheet ι γ P φ Q ψ) (hm : P.MeetsEdge φ) {y : M}
    (hy : y ∈ Q.sheet ψ) :
    (connectedComponentIn (Q.sheet ψ) y ∩ Q.edge).Nonempty ∨
      ∃ t, γ t ∈ connectedComponentIn (Q.sheet ψ) y := by
  obtain ⟨e, τ, θ, hd, hconst, -, hcover, -⟩ := h.exists_charts
  by_cases hyP : y ∈ ι '' P.side
  · obtain ⟨a, ha, rfl⟩ := hyP
    have haS : a ∈ P.sheet φ := ⟨ha, h.apply_image a ha ▸ hy.2⟩
    obtain ⟨b, hb, hbE⟩ := hm a haS
    obtain ⟨U, -, hPU, hιo, -, -⟩ := h.isFilling.exists_nhds
    have hbC : ι b ∈ connectedComponentIn (Q.sheet ψ) (ι a) := by
      refine (isPreconnected_connectedComponentIn.image ι
        ((continuousOn_iff_continuous_domRestrict.2 hιo.continuous).mono fun z hz =>
          hPU (connectedComponentIn_subset (P.sheet φ) a hz).1)).subset_connectedComponentIn
        (mem_image_of_mem ι (mem_connectedComponentIn haS)) ?_ (mem_image_of_mem ι hb)
      rintro _ ⟨z, hz, rfl⟩
      have hz' := connectedComponentIn_subset (P.sheet φ) a hz
      exact ⟨h.isFilling.subset (mem_image_of_mem ι hz'.1),
        (h.apply_image z hz'.1).trans hz'.2⟩
    rcases h.isFilling.mem_edge_or_mem_band (fun x hx => (hd x hx).1)
      (fun x hx z hz => ⟨(hconst x hx z hz).1, (hconst x hx z hz).2.1⟩) hcover hbE with hE | hbox
    · exact .inl ⟨_, hbC, hE⟩
    · obtain ⟨x, hx, p, hp, hn, hpe, -⟩ := hbox
      obtain ⟨he, hθ, hψ⟩ := hd x hx
      rw [connectedComponentIn_eq hbC, ← hpe]
      exact .inr (exists_axis he hθ hψ hp hn.le
        (hpe ▸ connectedComponentIn_subset _ _ hbC))
  · obtain ⟨x, hx, p, hp, rfl⟩ := hcover y ⟨hy.1, hyP⟩
    obtain ⟨he, hθ, hψ⟩ := hd x hx
    exact .inr (exists_axis he hθ hψ hp
      (not_lt.1 fun hlt => hyP ((he.mem_side p hp).2 hlt.le)) hy)

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] [T2Space M] in
/-- The loop crosses a capped sheet only upwards, and without resting in it. -/
theorem loop_crosses (h : IsCappedSheet ι γ P φ Q ψ) {t : ℝ} (ht : γ t ∈ Q.sheet ψ) :
    (∃ V ∈ 𝓝 t, MonotoneOn (fun s => (ψ (γ s)).im) V) ∧
      ∃ᶠ s in 𝓝 t, γ s ∉ Q.sheet ψ := by
  obtain ⟨e, τ, θ, hd, -, -, hcover, -⟩ := h.exists_charts
  obtain ⟨x, hx, p, hp, hpt⟩ := hcover (γ t) ⟨ht.1, h.isFilling.core_notMem t⟩
  obtain ⟨he, hθ, hψ⟩ := hd x hx
  have hp1 : ‖p.1‖ < 1 := not_le.1 fun hge =>
    h.isFilling.core_notMem t (hpt ▸ (he.mem_side p hp).2 hge)
  have h1 : Circle.exp (θ x p.2) = 1 := Subtype.ext (by
    rw [← hψ p hp hp1.le, hpt, ht.2, Circle.coe_one])
  obtain ⟨hlt, hder⟩ := hθ.level p.2 hp.2 h1
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
  -- levels about the crossing at which the imaginary part climbs
  have hθc : ∀ᶠ s in 𝓝 p.2, s ∈ Ioo (-2 : ℝ) 2 ∧ 0 < deriv (θ x) s ∧
      |θ x s - n * (2 * Real.pi)| < Real.pi / 2 := by
    have hI := isOpen_Ioo.mem_nhds (show p.2 ∈ Ioo (-2 : ℝ) 2 from hp.2)
    refine Eventually.and hI
      ((((hθ.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      hI).eventually_const_lt hder).and ?_)
    exact (((hθ.contDiffOn.continuousOn.continuousAt hI).sub continuousAt_const).abs).eventually
      (gt_mem_nhds (by simpa [hn] using Real.pi_div_two_pos))
  obtain ⟨η, hη, hgood⟩ := Metric.eventually_nhds_iff.1 hθc
  set J := ball p.2 η
  have hsin : StrictMonoOn (fun s => Real.sin (θ x s)) J := by
    have hmono : StrictMonoOn (θ x) J := strictMonoOn_of_deriv_pos (convex_ball _ _)
      (hθ.contDiffOn.continuousOn.mono fun s hs => (hgood hs).1)
      fun s hs => (hgood (show s ∈ J from interior_subset hs)).2.1
    intro s hs u hu hsu
    have hs' := abs_le.1 (hgood hs).2.2.le
    have hu' := abs_le.1 (hgood hu).2.2.le
    show Real.sin (θ x s) < Real.sin (θ x u)
    rw [← Real.sin_sub_int_mul_two_pi (θ x s) n, ← Real.sin_sub_int_mul_two_pi (θ x u) n]
    exact Real.strictMonoOn_sin hs' hu' (by linarith [hmono hs hu hsu])
  obtain ⟨V, hV, f, hf, hVf⟩ := he.core t
    ⟨p, ⟨hp.1, abs_lt.1 hlt⟩, hpt⟩
  have hsub : ∀ {u : ℝ}, u ∈ Ioo (-1 : ℝ) 1 → ((0 : ℂ), u) ∈ handleBox := fun hu =>
    ⟨mem_ball_self two_pos, Ioo_subset_Ioo (by norm_num) one_le_two hu⟩
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ V ∧ f s ∈ J := by
    have hO : IsOpen (e x '' (handleBox ∩ {q | q.2 ∈ J})) :=
      he.isOpen_image ((isOpen_ball.prod isOpen_Ioo).inter (isOpen_ball.preimage continuous_snd))
        inter_subset_left
    filter_upwards [hV, h.isFilling.continuous_core.continuousAt.preimage_mem_nhds
      (hO.mem_nhds ⟨p, ⟨hp, mem_ball_self hη⟩, hpt⟩)] with s hs ⟨q, hq, hqs⟩
    obtain ⟨hfs, hγs⟩ := hVf s hs
    have := he.injOn (hsub hfs) hq.1 (hγs.symm.trans hqs.symm)
    exact ⟨hs, show ((0 : ℂ), f s).2 ∈ J by rw [this]; exact hq.2⟩
  have hval : ∀ s ∈ V, (ψ (γ s)).im = Real.sin (θ x (f s)) := fun s hs => by
    obtain ⟨hfs, hγs⟩ := hVf s hs
    rw [hγs, hψ _ (hsub hfs) (by simp), Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  obtain ⟨W, hW, hWsub⟩ : ∃ W ∈ 𝓝 t, ∀ s ∈ W, s ∈ V ∧ f s ∈ J := ⟨_, hnear, fun _ hs => hs⟩
  refine ⟨⟨W, hW, fun a ha b hb hab => ?_⟩, ?_⟩
  · show (ψ (γ a)).im ≤ (ψ (γ b)).im
    rw [hval a (hWsub a ha).1, hval b (hWsub b hb).1]
    exact hsin.monotoneOn (hWsub a ha).2 (hWsub b hb).2
      (hf.monotoneOn (hWsub a ha).1 (hWsub b hb).1 hab)
  · have hev : ∀ᶠ s in 𝓝[≠] t, γ s ∉ Q.sheet ψ := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with s hs hst hS
      have h2 : Real.sin (θ x (f s)) = Real.sin (θ x (f t)) := by
        rw [← hval s (hWsub s hs).1, ← hval t (hWsub t (mem_of_mem_nhds hW)).1, hS.2, ht.2]
      exact hst (hf.injOn (hWsub s hs).1 (hWsub t (mem_of_mem_nhds hW)).1
        (hsin.injOn (hWsub s hs).2 (hWsub t (mem_of_mem_nhds hW)).2 h2))
    exact hev.frequently.filter_mono nhdsWithin_le_nhds

variable [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Near a component without edge the imaginary part cuts out that component alone. -/
private theorem exists_nhds_component (h : IsCappedSheet ι γ P φ Q ψ) {y : M}
    (hd : Disjoint (connectedComponentIn (Q.sheet ψ) y) Q.edge) :
    IsCompact (connectedComponentIn (Q.sheet ψ) y) ∧ ∃ W, IsOpen W ∧
      connectedComponentIn (Q.sheet ψ) y ⊆ W ∧
      ∀ z ∈ W, (ψ z).im = 0 ↔ z ∈ connectedComponentIn (Q.sheet ψ) y := by
  set S := Q.sheet ψ
  set C := connectedComponentIn S y
  have hC : C = {z | z ∈ S ∧ connectedComponentIn S z = C} := Set.ext fun z =>
    ⟨fun hz => ⟨connectedComponentIn_subset S y hz, (connectedComponentIn_eq hz).symm⟩,
      fun hz => hz.2 ▸ mem_connectedComponentIn hz.1⟩
  have hrest : IsClosed {z | z ∈ S ∧ connectedComponentIn S z ≠ C} :=
    (h.isSheet.isCompact_setOf_component (· ≠ C)).isClosed
  refine ⟨hC ▸ h.isSheet.isCompact_setOf_component (· = C),
    {z | 0 < Q.height z} ∩ {z | 0 < (ψ z).re} ∩ {z | z ∈ S ∧ connectedComponentIn S z ≠ C}ᶜ,
    ((Q.isCompactSide.isOpen_pos).inter (isOpen_lt continuous_const
      (Complex.continuous_re.comp h.isSheet.contMDiff.continuous))).inter hrest.isOpen_compl,
    fun z hz => ?_, fun z hz => ?_⟩
  · have hzS := connectedComponentIn_subset S y hz
    exact ⟨⟨lt_of_le_of_ne hzS.1 fun h0 => disjoint_left.1 hd hz h0.symm,
      show 0 < (ψ z).re by simp [hzS.2]⟩, fun hr => hr.2 (connectedComponentIn_eq hz).symm⟩
  · refine ⟨fun h0 => ?_, fun hzC => by simp [(connectedComponentIn_subset S y hzC).2]⟩
    have h1 : 0 ≤ Q.height z := hz.1.1.out.le
    have hzS : z ∈ S := ⟨h1, h.isSheet.eq_one_of_im_eq_zero h1 h0 hz.1.2.out.le⟩
    rw [hC]
    exact ⟨hzS, by_contra fun hne => hz.2 ⟨hzS, hne⟩⟩

/-- A capped sheet has no sphere. -/
theorem sphereFree (hM : Chartwise.SpheresBoundBalls (univ : Set M))
    (h : IsCappedSheet ι γ P φ Q ψ) (hm : P.MeetsEdge φ) : SphereFree (Q.sheet ψ) := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  intro y hy
  by_cases hd : Disjoint (connectedComponentIn (Q.sheet ψ) y) Q.edge
  · obtain ⟨t, ht⟩ := (h.exists_edge_or_loop hm hy).resolve_left fun ⟨z, hz⟩ =>
      disjoint_left.1 hd hz.1 hz.2
    obtain ⟨hc, W, hW, hCW, hzero⟩ := exists_nhds_component h hd
    refine Chartwise.isEmpty_homeomorph_sphere_of_loop hM hc hW hCW
      h.isSheet.contMDiff_im.contMDiffOn (fun z hz => ?_) hzero h.isFilling.continuous_core
      h.isFilling.periodic_core
      (fun s hs => (h.loop_crosses (connectedComponentIn_subset _ _ hs)).1) ⟨t, ht, ?_⟩
    · exact h.isSheet.regular z (connectedComponentIn_subset _ _ hz).1
        (connectedComponentIn_subset _ _ hz).2
    · exact (h.loop_crosses (connectedComponentIn_subset _ _ ht)).2.mono fun s hs hsC =>
        hs (connectedComponentIn_subset _ _ hsC)
  · obtain ⟨z, hz, hzE⟩ := not_disjoint_iff.1 hd
    exact ⟨fun E => h.isSheet.height_ne_zero_of_sphere hz E hzE⟩

/-- A component of a capped sheet without edge does not separate. -/
theorem isConnected_compl [ConnectedSpace M] (h : IsCappedSheet ι γ P φ Q ψ)
    (hm : P.MeetsEdge φ) {y : M} (hy : y ∈ Q.sheet ψ)
    (hd : Disjoint (connectedComponentIn (Q.sheet ψ) y) Q.edge) :
    IsConnected (connectedComponentIn (Q.sheet ψ) y)ᶜ := by
  obtain ⟨t, ht⟩ := (h.exists_edge_or_loop hm hy).resolve_left fun ⟨z, hz⟩ =>
    disjoint_left.1 hd hz.1 hz.2
  obtain ⟨hc, W, hW, hCW, hzero⟩ := exists_nhds_component h hd
  obtain ⟨s, hs⟩ := (h.loop_crosses (connectedComponentIn_subset _ _ ht)).2.exists
  exact Chartwise.isConnected_compl_of_loop isPreconnected_connectedComponentIn hc.isClosed hW hCW
    h.isSheet.contMDiff_im.contMDiffOn
    (fun z hz => h.isSheet.regular z (connectedComponentIn_subset _ _ hz).1
      (connectedComponentIn_subset _ _ hz).2)
    hzero h.isFilling.continuous_core h.isFilling.periodic_core
    (fun r hr => (h.loop_crosses (connectedComponentIn_subset _ _ hr)).1) ht
    fun hsC => hs (connectedComponentIn_subset _ _ hsC)

omit [SigmaCompactSpace M] in
/-- A child along a capped sheet keeps the classes outside. -/
theorem hasClassOutside_child [ConnectedSpace M] (h : IsCappedSheet ι γ P φ Q ψ)
    (hm : P.MeetsEdge φ) (hI : Q.HasClassOutside) (hc : Q.IsChild ψ Q') :
    Q'.HasClassOutside := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  refine hI.child h.isSheet hc fun y hy => ?_
  by_cases hd : Disjoint (connectedComponentIn (Q.sheet ψ) y) Q.edge
  · obtain ⟨t, ht⟩ := (h.exists_edge_or_loop hm hy).resolve_left fun ⟨z, hz⟩ =>
      disjoint_left.1 hd hz.1 hz.2
    exact .inr (h.isSheet.carriesClass_component hy hd h.isFilling.continuous_core
      h.isFilling.periodic_core (fun s hs => (h.loop_crosses hs).1) ⟨t, ht,
        (h.loop_crosses (connectedComponentIn_subset _ _ ht)).2⟩)
  · exact .inl (not_disjoint_iff.1 hd)

end IsCappedSheet

end Canon.Sutured

end
