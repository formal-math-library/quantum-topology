/-
A local universal family and a point moved by the automorphisms give one with a mark more.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.PointedFamily.Rigidity
import Canon.Lemmas.StableMappingClass.Recon.Framed.AddPoint
import Canon.Lemmas.StableMappingClass.Recon.Framed.Limit

/-!
# Local families with one more mark

At a point of the central fibre of a local universal family which no automorphism but the identity
fixes, the nearby points of the nearby fibres form a local universal family with one mark more:
automorphisms carrying one of them to another tend to one fixing the point, so to the identity,
so they are identities, and by invariance of domain an injective lift into a chart is open.  In
these coordinates forgetting the mark is the projection to the first coordinates.

## Main results

* `StableMappingClass.Recon.exists_isLocalFamily_extraMark`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ}

/-- The affine map of the unit ball onto a smaller one is open. -/
theorem isOpen_image_ballShift {c : Fin d → ℂ} {r : ℝ} (hr : 0 < r) (hsub : ball c r ⊆ ball 0 1)
    {U : Set (BallBase d)} (hU : IsOpen U) :
    IsOpen ((fun b => (ballShift hr hsub b : Fin d → ℂ)) '' U) := by
  have h : (fun b => (ballShift hr hsub b : Fin d → ℂ)) '' U =
      (fun w => c + (r : ℂ) • w) '' (Subtype.val '' U) := by
    simp [image_image, ballShift]
  rw [h]
  exact ((Homeomorph.smulOfNeZero (r : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')).trans
    (Homeomorph.addLeft c)).isOpenMap _ (isOpen_ball.isOpenMap_subtype_val _ hU)

namespace BallFamilyData

variable (B : BallFamilyData g n d)

/-- **Local injectivity.**  When the classes of a family are distinct and no automorphism but the
identity fixes a point of its centre, nearby points of nearby fibres give distinct pointed
classes. -/
theorem exists_injOn_pointFamily (hg : 2 < 2 * g + n)
    (hφ : Injective fun b => StableNodalCurve.Moduli.mk (B.curve b))
    {x : (B.curve (ballCentre d)).carrier}
    (hfix : ∀ e : RiemannSurface.Biholomorph (B.curve (ballCentre d)).carrier
      (B.curve (ballCentre d)).carrier, IsNodalIso (B.curve (ballCentre d))
        (B.curve (ballCentre d)) e → e.toEquiv x = x → ∀ y, e.toEquiv y = y)
    {r : ℝ} (hr : 0 < r) (hsub : ball ((ballCentre d : BallBase d) : Fin d → ℂ) r ⊆ ball 0 1)
    {Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))}
    (hmem : B.incl (ballCentre d) x ∈ Ψ.source) (hΨ : Ψ (B.incl (ballCentre d) x) = (0, 0))
    (htarget : ball (0 : ℂ) 1 ×ˢ ball (0 : Fin d → ℂ) r ⊆ Ψ.target)
    {P : BallFamilyData g (n + 1) (d + 1)}
    (hP : ∀ c : BallBase (d + 1), ∃ (y : (B.curve (ballShift hr hsub (baseFst c))).carrier)
      (hy : y ∉ range (B.curve (ballShift hr hsub (baseFst c))).mark),
      P.curve c = extraMark _ (B.nodes_eq _) y hy ∧
      B.incl _ y = Ψ.symm ((baseSnd c : Fin 1 → ℂ) 0, (r : ℂ) • (baseFst c : Fin d → ℂ))) :
    ∀ᶠ q : BallBase (d + 1) × BallBase (d + 1) in 𝓝 (ballCentre (d + 1), ballCentre (d + 1)),
      StableNodalCurve.Moduli.mk (P.curve q.1) = StableNodalCurve.Moduli.mk (P.curve q.2) →
        q.1 = q.2 := by
  classical
  by_contra hne
  simp only [not_eventually, Classical.not_imp] at hne
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently hne
  -- the parameters, and isomorphisms of the fibres carrying one point to the other
  set u : BallBase (d + 1) → ℂ × (Fin d → ℂ) := fun c =>
    ((baseSnd c : Fin 1 → ℂ) 0, (r : ℂ) • (baseFst c : Fin d → ℂ))
  have hu : ∀ c, u c ∈ Ψ.target := fun c => htarget ⟨mem_ball_zero_iff.2
    ((norm_le_pi_norm _ 0).trans_lt (mem_ball_zero_iff.1 (baseSnd c).2)), mem_ball_zero_iff.2 (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 (baseFst c).2))⟩
  set bs : ℕ → BallBase d := fun k => ballShift hr hsub (baseFst (q k).1)
  have hsame : ∀ k, baseFst (q k).1 = baseFst (q k).2 ∧ ∃ (y y' : (B.curve (bs k)).carrier)
      (e : RiemannSurface.Biholomorph (B.curve (bs k)).carrier (B.curve (bs k)).carrier),
      IsNodalIso (B.curve (bs k)) (B.curve (bs k)) e ∧ e.toEquiv y = y' ∧
      B.incl (bs k) y = Ψ.symm (u (q k).1) ∧ B.incl (bs k) y' = Ψ.symm (u (q k).2) := by
    intro k
    obtain ⟨y, hy, hc, hyi⟩ := hP (q k).1
    obtain ⟨y', hy', hc', hyi'⟩ := hP (q k).2
    have h := mk_eq_mk_iff.1 (hbad k).1
    rw [hc, hc'] at h
    obtain ⟨e, he⟩ := h
    have heB : IsNodalIso (B.curve (ballShift hr hsub (baseFst (q k).1)))
        (B.curve (ballShift hr hsub (baseFst (q k).2))) e := ⟨he.1, fun i => by
      simpa [Fin.snoc_castSucc] using he.2 i.castSucc⟩
    have hee : e.toEquiv y = y' := by
      simpa [Fin.snoc_last] using (he.2 (Fin.last n)).symm
    have hbb := hφ (mk_eq_mk_iff.2 ⟨e, heB⟩)
    refine ⟨ballShift_injective hr hsub hbb, ?_⟩
    revert e y' hy'
    rw [← hbb]
    intro y' hy' hc' hyi' e he heB hee
    exact ⟨y, y', e, heB, hee, hyi, hyi'⟩
  choose y y' e he hee hyi hyi' using fun k => (hsame k).2
  have hcent : ballShift hr hsub (baseFst (ballCentre (d + 1))) = ballCentre d := by
    refine Subtype.ext (funext fun i => ?_)
    simp [ballShift, baseFst]
  have hb : Tendsto bs atTop (𝓝 (ballCentre d)) := by
    rw [← hcent]
    exact (((continuous_ballShift hr hsub).comp continuous_baseFst).tendsto _).comp
      ((continuous_fst.tendsto _).comp hq)
  have hu0 : u (ballCentre (d + 1)) = (0, 0) := by
    simp only [u, baseSnd, baseFst]
    exact Prod.ext rfl (smul_zero _)
  have hlim : ∀ (f : BallBase (d + 1) × BallBase (d + 1) → BallBase (d + 1)), Continuous f →
      f (ballCentre (d + 1), ballCentre (d + 1)) = ballCentre (d + 1) →
      Tendsto (fun k => Ψ.symm (u (f (q k)))) atTop (𝓝 (B.incl (ballCentre d) x)) := by
    intro f hf hf0
    have hucont : Continuous u :=
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_baseSnd)).prodMk
        ((continuous_subtype_val.comp continuous_baseFst).const_smul (r : ℂ))
    have h0 : B.incl (ballCentre d) x = Ψ.symm (u (ballCentre (d + 1))) := by
      rw [hu0, ← hΨ, Ψ.left_inv hmem]
    rw [h0]
    refine (Ψ.continuousAt_symm (hu _)).tendsto.comp ?_
    exact ((hucont.comp hf).tendsto' _ _ (congrArg u hf0)).comp hq
  obtain ⟨φ, hφm, γ, hγ, hl⟩ := B.exists_subseq_tendsToMap B hb hb e he
  -- the limit fixes the point
  have hγx : γ.toEquiv x = x := by
    refine (B.isFibre_incl _).2.1 (tendsto_nhds_unique
      (f := fun k => B.incl (bs (φ k)) (y' (φ k))) (l := atTop) ?_ ?_)
    · intro V hV
      obtain ⟨N, hN, hev⟩ := hl x V hV
      have hin : ∀ᶠ k in atTop, B.incl (bs (φ k)) (y (φ k)) ∈ N := by
        simp only [hyi]
        exact ((hlim Prod.fst continuous_fst rfl).comp hφm.tendsto_atTop).eventually_mem hN
      rw [mem_map]
      filter_upwards [hev, hin] with k hk hkN
      have := hk _ hkN
      simp only [comp_apply, hee] at this
      exact this
    · simp only [hyi']
      exact (hlim Prod.snd continuous_snd rfl).comp hφm.tendsto_atTop
  have hid : ⇑γ.toEquiv = id := funext (hfix γ hγ hγx)
  rw [hid] at hl
  obtain ⟨k, hk⟩ := (B.eventually_eq_id hg (hb.comp hφm.tendsto_atTop) (fun k => e (φ k))
    (fun k => he (φ k)) hl).exists
  -- so the parameters are equal
  refine (hbad (φ k)).2 ?_
  have h1 : y' (φ k) = y (φ k) := (hee (φ k)).symm.trans (hk _)
  have h2 : u (q (φ k)).1 = u (q (φ k)).2 :=
    Ψ.symm.injOn (hu _) (hu _) ((hyi (φ k)).symm.trans (by rw [← h1]; exact hyi' (φ k)))
  have h3 := (hsame (φ k)).1
  refine Subtype.ext (funext fun i => ?_)
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Subtype.val h3) j
  · rw [Subsingleton.elim j 0]
    exact congrArg Prod.fst h2

end BallFamilyData

/-- **A local family with one more mark**, with the fibred coordinates in which its parameters
are those of the marked point. -/
theorem exists_isLocalFamily_extraMark (hg : 2 < 2 * g + n) (hd : 3 * g + n - 3 = d)
    (B : BallFamilyData g n d)
    (hφ : Topology.IsOpenEmbedding fun b => StableNodalCurve.Moduli.mk (B.curve b))
    {x : (B.curve (ballCentre d)).carrier} (hx : x ∉ range (B.curve (ballCentre d)).mark)
    (hfix : ∀ e : RiemannSurface.Biholomorph (B.curve (ballCentre d)).carrier
      (B.curve (ballCentre d)).carrier, IsNodalIso (B.curve (ballCentre d))
        (B.curve (ballCentre d)) e → e.toEquiv x = x → ∀ y, e.toEquiv y = y) :
    ∃ (r : ℝ) (hr : 0 < r) (hsub : ball (0 : Fin d → ℂ) r ⊆ ball 0 1)
      (P : BallFamilyData g (n + 1) (d + 1))
      (Ψ : OpenPartialHomeomorph B.total (ℂ × (Fin d → ℂ))) (ρ : ℝ),
      StableNodalCurve.IsLocalFamily (d + 1)
        (fun c => StableNodalCurve.Moduli.mk (P.curve c)) P.curve ∧
      Isomorphic (P.curve (ballCentre (d + 1))) (extraMark _ (B.nodes_eq _) x hx) ∧
      0 < ρ ∧ B.incl (ballCentre d) x ∈ Ψ.source ∧ Ψ (B.incl (ballCentre d) x) = (0, 0) ∧
      (∀ z ∈ Ψ.source, (Ψ z).2 = B.proj z) ∧
      MDifferentiableOn 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, ℂ × (Fin d → ℂ)) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin (d + 1) → ℂ) Ψ.symm Ψ.target ∧
      (∀ c : BallBase (d + 1), ((ρ : ℂ) * (baseSnd c : Fin 1 → ℂ) 0,
        (r : ℂ) • (baseFst c : Fin d → ℂ)) ∈ Ψ.target) ∧
      ∀ c, ∃ (y : (B.curve (ballShift hr hsub (baseFst c))).carrier)
        (hy : y ∉ range (B.curve (ballShift hr hsub (baseFst c))).mark),
        P.curve c = extraMark _ (B.nodes_eq _) y hy ∧ B.incl _ y =
          Ψ.symm ((ρ : ℂ) * (baseSnd c : Fin 1 → ℂ) 0, (r : ℂ) • (baseFst c : Fin d → ℂ)) := by
  classical
  obtain ⟨r, hr, hsub, Ψ, P, -, hmem, hΨ, hsnd, hd', hd'', htarget, hP⟩ :=
    B.exists_pointFamily (ballCentre d) hx
  have hev := B.exists_injOn_pointFamily hg hφ.injective hfix hr hsub hmem hΨ htarget hP
  -- the centre
  have hP0 : Isomorphic (P.curve (ballCentre (d + 1))) (extraMark _ (B.nodes_eq _) x hx) := by
    obtain ⟨y, hy, hc, hyi⟩ := hP (ballCentre (d + 1))
    rw [hc]
    have hc0 : ballShift hr hsub (baseFst (ballCentre (d + 1))) = ballCentre d := by
      refine Subtype.ext (funext fun i => ?_)
      simp [ballShift, baseFst]
    have hz : ((baseSnd (ballCentre (d + 1)) : Fin 1 → ℂ) 0,
        (r : ℂ) • (baseFst (ballCentre (d + 1)) : Fin d → ℂ)) = ((0 : ℂ), (0 : Fin d → ℂ)) :=
      Prod.ext rfl (smul_zero _)
    rw [hz, ← hΨ, Ψ.left_inv hmem] at hyi
    clear hc
    revert y hy
    rw [hc0]
    intro y hy hyi
    obtain rfl := (B.isFibre_incl _).2.1 hyi
    exact ⟨_, isNodalIso_refl _⟩
  have hnodes := P.nodes_eq
  -- the chart at it has no group
  obtain ⟨c, hc0, hcard, -, hlift, -⟩ := exists_orbifoldChart (g := g) (n := n + 1)
    (by omega) (P.curve (ballCentre (d + 1)))
  have hdim : 3 * g + (n + 1) - 3 = d + 1 := by omega
  revert c
  rw [hdim]
  intro c hc0 hcard hlift
  have haut : ∀ σ : automorphisms (P.curve (ballCentre (d + 1))), σ = 1 := by
    obtain ⟨f, hf⟩ := hP0
    rintro ⟨_, e, he, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, a = biholTrans (biholSymm f) (biholTrans e f) := ⟨_, rfl⟩
    have hiso : IsNodalIso (extraMark _ (B.nodes_eq (ballCentre d)) x hx)
        (extraMark _ (B.nodes_eq (ballCentre d)) x hx) a := ha ▸ hf.symm.trans (he.trans hf)
    have hid := hfix a ⟨hiso.1, fun i => by simpa [Fin.snoc_castSucc] using hiso.2 i.castSucc⟩
      (by simpa [Fin.snoc_last] using (hiso.2 (Fin.last n)).symm)
    refine Subtype.ext (Equiv.ext fun z => f.toEquiv.injective ?_)
    have := hid (f.toEquiv z)
    simpa [ha, biholTrans, biholSymm] using this
  have hG : Subsingleton c.G := by
    have h1 : c.stabilizerCard 0 = 1 := by
      rw [← hcard 0 c.zero_mem _ hc0.symm, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun a b => (haut a).trans (haut b).symm⟩, ⟨1⟩⟩
    rw [OrbifoldChart.stabilizerCard,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun γ => map_zero (c.act γ))] at h1
    exact (Nat.card_eq_one_iff_unique.1 h1).1
  have hcinj : InjOn c.toFun c.source := fun v hv w hw h => by
    obtain ⟨γ, hγ⟩ := (c.eq_iff v hv w hw).1 h
    rwa [Subsingleton.elim γ 1, map_one] at hγ
  obtain ⟨ρ₀, hρ₀, ψ, hψd, hψm, -, hψ⟩ := hlift P.curve P.isBallFamily 0 c.zero_mem
    (by rw [hc0])
  -- a radius on which the classes are distinct
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨ρ₁, hρ₁, hρW⟩ := Metric.mem_nhds_iff.1 (inter_mem hW₁ hW₂)
  set ρ := min (min ρ₀ ρ₁) 1
  have hρ : 0 < ρ := lt_min (lt_min hρ₀ hρ₁) one_pos
  have hρsub : ball (0 : Fin (d + 1) → ℂ) ρ ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
  have hρ0 : ball (0 : Fin (d + 1) → ℂ) ρ ⊆ ball 0 ρ₀ :=
    ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hinj : InjOn ψ (ball 0 ρ) := fun v hv w hw h => by
    have hmem : ∀ v (hv : v ∈ ball (0 : Fin (d + 1) → ℂ) ρ),
        (⟨v, hρsub hv⟩ : BallBase (d + 1)) ∈ W₁ ∩ W₂ := fun v hv => hρW (mem_ball.2
      ((mem_ball.1 hv).trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    refine congrArg Subtype.val (hW (mk_mem_prod (hmem v hv).1 (hmem w hw).2) ?_)
    show StableNodalCurve.Moduli.mk (P.curve ⟨v, hρsub hv⟩) =
      StableNodalCurve.Moduli.mk (P.curve ⟨w, hρsub hw⟩)
    rw [← hψ v _ (hρ0 hv), ← hψ w _ (hρ0 hw), h]
  have hclass : ∀ b : BallBase (d + 1), StableNodalCurve.Moduli.mk ((P.restrict hρ hρsub).curve b)
      = c.toFun (ψ (ballShift hρ hρsub b)) := fun b =>
    (hψ _ _ (hρ0 (ballShift_mem hρ hρsub b))).symm
  refine ⟨r * ρ, mul_pos hr hρ, ?_, P.restrict hρ hρsub, Ψ, ρ,
    ⟨?_, fun _ => rfl, (P.restrict hρ hρsub).isBallFamily⟩, ?_, hρ, hmem, hΨ,
    fun z hz => (hsnd z hz).trans (sub_zero _), hd', hd'',
    fun b => htarget ⟨mem_ball_zero_iff.2 ?_, mem_ball_zero_iff.2 ?_⟩, fun b => ?_⟩
  · exact (ball_subset_ball (mul_le_of_le_one_right hr.le (min_le_right _ _))).trans hsub
  · simp only [hclass]
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine c.continuousOn.comp_continuous ?_ fun b => hψm (hρ0 (ballShift_mem hρ hρsub b))
      exact hψd.continuousOn.comp_continuous
        (continuous_subtype_val.comp (continuous_ballShift hρ hρsub))
        fun b => hρ0 (ballShift_mem hρ hρsub b)
    · intro b b' h
      exact ballShift_injective hρ hρsub (Subtype.ext (hinj (ballShift_mem hρ hρsub b)
        (ballShift_mem hρ hρsub b') (hcinj (hψm (hρ0 (ballShift_mem hρ hρsub b)))
          (hψm (hρ0 (ballShift_mem hρ hρsub b'))) h)))
    · intro U hU
      have himg : (fun b : BallBase (d + 1) => c.toFun (ψ (ballShift hρ hρsub b))) '' U =
          c.toFun '' (ψ '' ((fun b => (ballShift hρ hρsub b : Fin (d + 1) → ℂ)) '' U)) := by
        simp only [image_image]
      have hsubU : (fun b => (ballShift hρ hρsub b : Fin (d + 1) → ℂ)) '' U ⊆ ball 0 ρ :=
        image_subset_iff.2 fun b _ => ballShift_mem hρ hρsub b
      rw [himg]
      exact c.isOpen_image _ (image_subset_iff.2 fun v hv => hψm (hρ0 (hsubU hv)))
        (Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_image_ballShift hρ hρsub hU)
          ((hψd.mono hρ0).continuousOn.mono hsubU) (hinj.mono hsubU))
  · have h0 : ballShift hρ hρsub (ballCentre (d + 1)) = ballCentre (d + 1) :=
      Subtype.ext (by simp [ballShift])
    show Isomorphic (P.curve (ballShift hρ hρsub (ballCentre (d + 1)))) _
    rw [h0]
    exact hP0
  · show ‖(ρ : ℂ) * (baseSnd b : Fin 1 → ℂ) 0‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
      ((norm_le_pi_norm _ 0).trans_lt (mem_ball_zero_iff.1 (baseSnd b).2))
  · show ‖((r * ρ : ℝ) : ℂ) • (baseFst b : Fin d → ℂ)‖ < r
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_pos hr hρ).le, mul_assoc]
    exact mul_lt_of_lt_one_right hr (lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
      (mem_ball_zero_iff.1 (baseFst b).2))
  · obtain ⟨y, hy, hc, hyi⟩ := hP (ballShift hρ hρsub b)
    have hidx : ballShift hr hsub (baseFst (ballShift hρ hρsub b)) =
        ballShift (mul_pos hr hρ) ((ball_subset_ball
          (mul_le_of_le_one_right hr.le (min_le_right _ _))).trans hsub) (baseFst b) := by
      refine Subtype.ext (funext fun i => ?_)
      simp [ballShift, baseFst]
      ring
    have hu : (((ρ : ℂ) * (baseSnd b : Fin 1 → ℂ) 0), ((r * ρ : ℝ) : ℂ) • (baseFst b : Fin d → ℂ)) =
        ((baseSnd (ballShift hρ hρsub b) : Fin 1 → ℂ) 0,
          (r : ℂ) • (baseFst (ballShift hρ hρsub b) : Fin d → ℂ)) := by
      refine Prod.ext ?_ (funext fun i => ?_) <;> simp [ballShift, baseFst, baseSnd, mul_assoc]
    show ∃ y hy, P.curve (ballShift hρ hρsub b) = _ ∧ _
    rw [← hidx, hu]
    exact ⟨y, hy, hc, hyi⟩

end StableMappingClass.Recon
