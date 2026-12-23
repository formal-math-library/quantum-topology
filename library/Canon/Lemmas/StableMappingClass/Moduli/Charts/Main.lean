/-
The orbifold chart at a stable curve from the data of a slice.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.SliceData
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Slice
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Atlas
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Osgood

/-!
# The orbifold chart at a stable curve

The transversal slice of the change of parameters carries an action of the automorphisms: each
class of isomorphisms moves the points of the slice continuously, because classes pass to limits,
and holomorphically off the hyperplanes, hence everywhere.  The resulting chart has the
automorphism groups as stabilisers, has ball families in every open set and lifts them all, and
has the curves with nodes on hyperplanes.

## Main results

* `IsSliceData.exists_sliceChart`, `IsSliceData.exists_orbifoldChart`.
-/

open Set Filter Topology Function Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {g n d m r : ℕ} {κ : Type} [Finite κ] {C : StableNodalCurve g n}
  {D : (Fin m → ℂ) → StableNodalCurve g n} {h : ∀ w, C.carrier → (D w).carrier}
  {E : Set C.carrier} {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}
  {l : κ → (Fin m → ℂ) →L[ℂ] ℂ} {U : Set (Fin m → ℂ)}

/-- The classes of the identities are trivial. -/
theorem cls_biholRefl {G : Type*} [Group G]
    {cls : ∀ a b, RiemannSurface.Biholomorph (D a).carrier (D b).carrier → G}
    {a : Fin m → ℂ}
    (hmul : ∀ e e', IsNodalIso (D a) (D a) e → IsNodalIso (D a) (D a) e' →
      cls a a (biholTrans e e') = cls a a e' * cls a a e) :
    cls a a (biholRefl (D a).carrier) = 1 := by
  have h := hmul _ _ (isNodalIso_refl (D a)) (isNodalIso_refl (D a))
  rwa [show biholTrans (biholRefl (D a).carrier) (biholRefl (D a).carrier) = biholRefl _ from
    biholomorph_toEquiv_injective rfl, left_eq_mul] at h

omit [Finite κ] in
/-- Near the origin the slice meets each class of isomorphisms of class one once. -/
theorem IsSliceData.eventually_rigid (H : IsSliceData d C D h E Λ l U) {G : Type*} [Group G]
    {cls : ∀ a b, RiemannSurface.Biholomorph (D a).carrier (D b).carrier → G}
    (hone : ∀ (p p' : ℕ → Fin m → ℂ) (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier
        (D (p' k)).carrier), Tendsto p atTop (𝓝 0) → Tendsto p' atTop (𝓝 0) →
      (∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) → (∀ k, cls _ _ (e k) = 1) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) id)
    {ι : (Fin d → ℂ) →L[ℂ] (Fin m → ℂ)} {N : Set ((Fin d → ℂ) × (Fin r → ℂ))} (hN : IsOpen N)
    (h0N : 0 ∈ N)
    (hinj : ∀ p ∈ N, ∀ p' ∈ N, Λ (ι p.1, p.2) = Λ (ι p'.1, p'.2) → p = p') :
    ∀ᶠ q : (Fin d → ℂ) × (Fin d → ℂ) in 𝓝 (0, 0), ∀ e, IsNodalIso (D (ι q.1)) (D (ι q.2)) e →
      cls _ _ e = 1 → q.1 = q.2 ∧ ∀ x, HEq (e.toEquiv x) x := by
  by_contra hne
  simp only [not_eventually] at hne
  obtain ⟨q, hq, hbad⟩ := exists_seq_forall_of_frequently hne
  simp only [not_forall] at hbad
  choose e he hc hbad using hbad
  have h₁ : Tendsto (fun k => ι (q k).1) atTop (𝓝 0) :=
    ((ι.continuous.comp continuous_fst).tendsto' ((0 : Fin d → ℂ), (0 : Fin d → ℂ)) 0
      (map_zero ι)).comp hq
  have h₂ : Tendsto (fun k => ι (q k).2) atTop (𝓝 0) :=
    ((ι.continuous.comp continuous_snd).tendsto' ((0 : Fin d → ℂ), (0 : Fin d → ℂ)) 0
      (map_zero ι)).comp hq
  obtain ⟨φ, hφ, hl⟩ := hone _ _ e h₁ h₂ he hc
  obtain ⟨v, hv, hev⟩ := H.rigid _ _ (fun k => e (φ k)) (h₁.comp hφ.tendsto_atTop)
    (h₂.comp hφ.tendsto_atTop) (fun k => he _) hl
  have hid : ∀ᶠ k in atTop, Λ (ι (q (φ k)).2, 0) = ι (q (φ k)).2 :=
    (h₂.comp hφ.tendsto_atTop).eventually H.apply_zero
  have hN₁ : ∀ᶠ k in atTop, ((q (φ k)).1, v k) ∈ N :=
    (((continuous_fst.tendsto' _ _ rfl).comp (hq.comp hφ.tendsto_atTop)).prodMk_nhds hv).eventually
      (hN.mem_nhds h0N)
  have hN₂ : ∀ᶠ k in atTop, ((q (φ k)).2, (0 : Fin r → ℂ)) ∈ N :=
    (((continuous_snd.tendsto' _ _ rfl).comp (hq.comp hφ.tendsto_atTop)).prodMk_nhds
      tendsto_const_nhds).eventually (hN.mem_nhds h0N)
  obtain ⟨k, ⟨hΛ, hfix⟩, hid, hk₁, hk₂⟩ := (hev.and (hid.and (hN₁.and hN₂))).exists
  have heq := hinj _ hk₁ _ hk₂ (hΛ.trans hid.symm)
  have h12 : (q (φ k)).1 = (q (φ k)).2 := congrArg Prod.fst heq
  exact hbad (φ k) ⟨h12, hfix (congrArg Prod.snd heq) (congrArg ι h12)⟩

/-- **The chart at a stable curve**, with its map into the parameters of the family, whose
differential at the centre sees every functional that kills the changes of parameters, and a lift of
the parameters near the origin into the chart, which keeps the hyperplanes to first order. -/
theorem IsSliceData.exists_sliceChart [T2Space (StableNodalCurve.Moduli g n)]
    (H : IsSliceData d C D h E Λ l U) :
    ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      (c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
        (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
          Nat.card (automorphisms C') = c.stabilizerCard v) ∧
        HasFamilies c ∧ LiftsFamilies c ∧ HasNodalHyperplanes c) ∧
      ∃ σ : (Fin d → ℂ) → Fin m → ℂ, σ 0 = 0 ∧ DifferentiableOn ℂ σ c.source ∧
        MapsTo σ c.source U ∧ (∀ v ∈ c.source, c.toFun v = StableNodalCurve.Moduli.mk (D (σ v))) ∧
        (∀ a : (Fin m → ℂ) →ₗ[ℂ] ℂ, a ≠ 0 → (∀ v, a (fderiv ℂ Λ 0 (0, v)) = 0) →
          ∃ v, a (fderiv ℂ σ 0 v) ≠ 0) ∧
        ∃ (O : Set (Fin m → ℂ)) (lift : (Fin m → ℂ) → Fin d → ℂ), IsOpen O ∧ 0 ∈ O ∧ lift 0 = 0 ∧
          DifferentiableOn ℂ lift O ∧ MapsTo lift O c.source ∧
          (∀ w ∈ O, c.toFun (lift w) = StableNodalCurve.Moduli.mk (D w)) ∧
          ∀ i u, l i (fderiv ℂ σ 0 (fderiv ℂ lift 0 u)) = l i u := by
  classical
  obtain ⟨cls, Tst, W, hWo, h0W, hWU, hTst, hmul, htest, hone⟩ := H.exists_classes
  have := H.finite_automorphisms
  obtain ⟨WΛ, hWΛ, h0WΛ, hΛ⟩ := H.differentiable
  obtain ⟨ι, Ω, N, π, β, hιinj, hΩ, h0Ω, hN, h0N, hπd, hβd, hπ0, hβ0, hΩ', hinj, hπι, hhyp⟩ :=
    exists_transversal_slice hWΛ h0WΛ hΛ H.apply_zero H.injective_deriv H.finrank
  have hι0 : ι 0 = 0 := map_zero ι
  -- isomorphisms of class one on the slice
  obtain ⟨R₁, hR₁, R₂, hR₂, hrigid⟩ :=
    mem_nhds_prod_iff.1 (H.eventually_rigid hone hN h0N hinj)
  -- the retraction has class one near the origin
  have hπc : ContinuousAt π 0 := hπd.continuousOn.continuousAt (hΩ.mem_nhds h0Ω)
  have hretract : ∀ᶠ w in 𝓝 0, ∃ e, IsNodalIso (D w) (D (ι (π w))) e ∧ cls _ _ e = 1 := by
    have hq : Tendsto (fun w => (ι (π w), β w)) (𝓝 0) (𝓝 0) := by
      have h₁ : Tendsto (fun w => ι (π w)) (𝓝 0) (𝓝 0) := by
        have := (ι.continuous.continuousAt (x := π 0)).comp (f := π) hπc
        simpa [ContinuousAt, comp_def, hπ0] using this
      have h₂ : Tendsto β (𝓝 0) (𝓝 0) := by
        have := hβd.continuousOn.continuousAt (hΩ.mem_nhds h0Ω)
        rwa [ContinuousAt, hβ0] at this
      exact h₁.prodMk_nhds h₂
    have htests : ∀ t ∈ (Tst 1).image (fun t => (t.1, interior t.2.2)),
        t.1 ∈ E ∧ t.2 ∈ 𝓝 t.1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨h₁, h₂, -, h₃, -⟩ := hTst 1 s hs
      exact ⟨h₁, mem_of_superset h₂ h₃⟩
    filter_upwards [hq.eventually (H.retract _ htests), hΩ.eventually_mem h0Ω,
      hWo.eventually_mem h0W, (continuous_fst.tendsto' _ _ rfl).comp hq |>.eventually
        (hWo.eventually_mem h0W)] with w hw hwΩ hwW hwW'
    obtain ⟨-, -, hΛw⟩ := hΩ' w hwΩ
    have hw₂ : ∃ e, IsNodalIso (D (Λ (ι (π w), β w))) (D (ι (π w))) e ∧
        ∀ t ∈ (Tst 1).image (fun t => (t.1, interior t.2.2)), Carries h e t.1 t.2 := hw
    rw [hΛw] at hw₂
    obtain ⟨e, he, ht⟩ := hw₂
    refine ⟨e, he, (htest w hwW _ hwW' e he).2 1 fun t ht' => ?_⟩
    exact image_mono interior_subset (ht (t.1, interior t.2.2) (Finset.mem_image_of_mem _ ht'))
  obtain ⟨P, hP, hPo, h0P⟩ := _root_.mem_nhds_iff.1 hretract
  -- a small closed ball of the slice
  have hgood : ∀ᶠ s in 𝓝 (0 : Fin d → ℂ), ι s ∈ W ∧ ι s ∈ Ω ∧ (s, (0 : Fin r → ℂ)) ∈ N ∧
      s ∈ R₁ ∧ s ∈ R₂ ∧ ι s ∈ P := by
    refine ((ι.continuous.tendsto' 0 0 hι0).eventually (hWo.eventually_mem h0W)).and
      (((ι.continuous.tendsto' 0 0 hι0).eventually (hΩ.eventually_mem h0Ω)).and
      ((((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).eventually
        (hN.eventually_mem h0N)).and ((eventually_mem_set.2 hR₁).and ((eventually_mem_set.2 hR₂).and
          ((ι.continuous.tendsto' 0 0 hι0).eventually (hPo.eventually_mem h0P))))))
  obtain ⟨ε, hε, hball⟩ := nhds_basis_closedBall.eventually_iff.1 hgood
  have hslice : ∀ s ∈ closedBall (0 : Fin d → ℂ) ε, π (ι s) = s := fun s hs =>
    (hπι s (hball hs).2.1 (hball hs).2.2.1).1
  have huniq : ∀ s ∈ closedBall (0 : Fin d → ℂ) ε, ∀ s' ∈ closedBall (0 : Fin d → ℂ) ε,
      ∀ w ∈ W, ∀ e e', IsNodalIso (D w) (D (ι s)) e → IsNodalIso (D w) (D (ι s')) e' →
        cls _ _ e = cls _ _ e' → s = s' := by
    intro s hs s' hs' w hw e e' he he' hcl
    refine
      (hrigid (mk_mem_prod (hball hs).2.2.2.1 (hball hs').2.2.2.2.1) _ (he.symm.trans he') ?_).1
    have hinv := hmul w hw _ (hball hs).1 w hw _ _ he he.symm
    rw [show biholTrans e (biholSymm e) = biholRefl _ from
      biholomorph_toEquiv_injective e.toEquiv.self_trans_symm,
      cls_biholRefl (hmul w hw w hw w hw)] at hinv
    rw [hmul _ (hball hs).1 w hw _ (hball hs').1 _ _ he.symm he', ← hcl,
      eq_inv_of_mul_eq_one_left hinv.symm, mul_inv_cancel]
  -- near the origin every class is realised into a small ball of the slice
  have hnext : ∀ (γ : automorphisms C), ∀ δ > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : Fin d → ℂ),
      ∃ s' ∈ closedBall (0 : Fin d → ℂ) δ, ∃ e, IsNodalIso (D (ι s)) (D (ι s')) e ∧
        cls _ _ e = γ := by
    intro γ δ hδ
    have hV : W ∩ P ∩ π ⁻¹' (closedBall 0 δ ∩ ι ⁻¹' W) ∈ 𝓝 (0 : Fin m → ℂ) := by
      refine inter_mem (inter_mem (hWo.mem_nhds h0W) (hPo.mem_nhds h0P))
        (hπc.preimage_mem_nhds ?_)
      rw [hπ0]
      exact inter_mem (closedBall_mem_nhds 0 hδ)
        ((hWo.preimage ι.continuous).mem_nhds (by rwa [mem_preimage, hι0]))
    have htests : ∀ t ∈ (Tst γ).image (fun t => (t.1, interior t.2.2)),
        t.1 ∈ E ∧ t.2 ∈ 𝓝 ((γ : Equiv.Perm C.carrier) t.1) := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨h₁, h₂, -, h₃, -⟩ := hTst γ s hs
      exact ⟨h₁, mem_of_superset h₂ h₃⟩
    filter_upwards [(ι.continuous.tendsto' 0 0 hι0).eventually
      (H.exists_iso _ γ.2 _ htests _ hV), (ι.continuous.tendsto' 0 0 hι0).eventually
      (hWo.eventually_mem h0W)] with s ⟨w', ⟨⟨hw'W, hw'P⟩, hw'δ, hw'ι⟩, e, he, ht⟩ hsW
    obtain ⟨e', he', hc'⟩ := hP hw'P
    refine ⟨π w', hw'δ, _, he.trans he', ?_⟩
    rw [hmul _ hsW _ hw'W _ hw'ι _ _ he he', hc', one_mul]
    exact (htest _ hsW _ hw'W e he).2 γ fun t ht' =>
      image_mono interior_subset (ht (t.1, interior t.2.2) (Finset.mem_image_of_mem _ ht'))
  have hex : ∀ (γ : automorphisms C) (s : Fin d → ℂ), ∃ a : Fin d → ℂ,
      (∃ s' ∈ closedBall (0 : Fin d → ℂ) ε, ∃ e, IsNodalIso (D (ι s)) (D (ι s')) e ∧
        cls _ _ e = γ) →
      a ∈ closedBall (0 : Fin d → ℂ) ε ∧
        ∃ e, IsNodalIso (D (ι s)) (D (ι a)) e ∧ cls _ _ e = γ := fun γ s => by
    by_cases hs : ∃ s' ∈ closedBall (0 : Fin d → ℂ) ε, ∃ e, IsNodalIso (D (ι s)) (D (ι s')) e ∧
        cls _ _ e = γ
    · exact hs.imp fun a ha _ => ha
    · exact ⟨0, fun h' => absurd h' hs⟩
  choose α hα using hex
  -- the action is defined on a smaller ball, and keeps it in the open ball
  obtain ⟨ε', hε', hsmall⟩ : ∃ ε' > (0 : ℝ), ε' ≤ ε ∧ ∀ s ∈ ball (0 : Fin d → ℂ) ε', ∀ γ,
      α γ s ∈ ball (0 : Fin d → ℂ) ε ∧
        ∃ e, IsNodalIso (D (ι s)) (D (ι (α γ s))) e ∧ cls _ _ e = γ := by
    obtain ⟨δ, hδ, hδ'⟩ := nhds_basis_ball.eventually_iff.1
      (eventually_all.2 fun γ => hnext γ (ε / 2) (half_pos hε))
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun s hs γ => ?_⟩
    obtain ⟨s', hs', e, he, hc⟩ := hδ' (ball_subset_ball (min_le_left _ _) hs) γ
    have hs'ε : s' ∈ closedBall (0 : Fin d → ℂ) ε := closedBall_subset_closedBall (by linarith) hs'
    obtain ⟨hmem, e', he', hc'⟩ := hα γ s ⟨s', hs'ε, e, he, hc⟩
    have hsε : s ∈ closedBall (0 : Fin d → ℂ) ε :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hs)
    have heq := huniq _ hmem _ hs'ε _ (hball hsε).1 e' e he' he (hc'.trans hc.symm)
    refine ⟨?_, e', he', hc'⟩
    rw [heq]
    exact closedBall_subset_ball (by linarith) hs'
  obtain ⟨hεle, hα'⟩ := hsmall
  have hsub : ball (0 : Fin d → ℂ) ε' ⊆ closedBall 0 ε :=
    (ball_subset_ball hεle).trans ball_subset_closedBall
  have hclosedball : ∀ γ, MapsTo (α γ) (ball 0 ε') (closedBall 0 ε) := fun γ s hs =>
    ball_subset_closedBall (hα' s hs γ).1
  -- continuity
  have hcont : ∀ γ, ContinuousOn (α γ) (ball 0 ε') := by
    intro γ a ha
    refine (tendsto_iff_seq_tendsto.2 fun p hp => ?_ : Tendsto (α γ) (𝓝 a) (𝓝 (α γ a))).mono_left
      nhdsWithin_le_nhds
    refine tendsto_of_subseq_tendsto fun φ hφ => ?_
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((hp.comp hφ).eventually (isOpen_ball.mem_nhds ha))
    obtain ⟨b, hb, ψ, hψ, hlim⟩ := (isCompact_closedBall (0 : Fin d → ℂ) ε).tendsto_subseq
      (x := fun k => α γ (p (φ (k + k₀)))) fun k => hclosedball γ (hk₀ _ (Nat.le_add_left _ _))
    refine ⟨fun k => ψ k + k₀, ?_⟩
    have hpa : Tendsto (fun k => p (φ (ψ k + k₀))) atTop (𝓝 a) :=
      (hp.comp hφ).comp ((tendsto_add_atTop_nat k₀).comp hψ.tendsto_atTop)
    choose e he hc using fun k => (hα' _ (hk₀ (ψ k + k₀) (Nat.le_add_left _ _)) γ).2
    obtain ⟨η, hη, hread⟩ := H.closed (ι a) (ι b) _ _ e (hWU (hball (hsub ha)).1)
      (hWU (hball hb).1) ((ι.continuous.tendsto a).comp hpa)
      ((ι.continuous.tendsto b).comp hlim) he
    have hηc : cls _ _ η = γ := by
      refine (htest _ (hball (hsub ha)).1 _ (hball hb).1 η hη).2 γ fun t ht => ?_
      obtain ⟨h₁, -, hKc, hKK', hK'E⟩ := hTst γ t ht
      refine image_mono (hKK'.trans interior_subset) (hread t.1 h₁ t.2.1 hKc
        ((hKK'.trans interior_subset).trans hK'E) fun k => ?_)
      have := (htest _ (hball (hsub (hk₀ (ψ k + k₀) (Nat.le_add_left _ _)))).1 _
        (hball (hclosedball γ (hk₀ (ψ k + k₀) (Nat.le_add_left _ _)))).1 (e k) (he k)).1 t
        (by rw [hc]; exact ht)
      exact this
    obtain ⟨e', he', hc'⟩ := (hα' a ha γ).2
    rw [← huniq b hb _ (hclosedball γ ha) _ (hball (hsub ha)).1 η e' hη he' (hηc.trans hc'.symm)]
    exact hlim
  -- the hyperplanes do not contain the slice
  have hl : ∀ i, (l i).comp ι ≠ 0 := fun i h0 => by
    obtain ⟨s, hs⟩ := hhyp (l i).toLinearMap
      (fun h' => H.nonzero i (ContinuousLinearMap.coe_injective h')) (H.deriv_eq_zero i)
    exact hs (DFunLike.congr_fun h0 s)
  -- holomorphy
  have hdiff : ∀ γ, DifferentiableOn ℂ (α γ) (ball 0 ε') := by
    intro γ
    refine differentiableOn_of_continuousOn_diff_hyperplanes (fun i => (l i).comp ι) (fun _ => 0)
      hl isOpen_ball (hcont γ) fun a ⟨ha, haZ⟩ => ?_
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, ContinuousLinearMap.comp_apply] at haZ
    obtain ⟨e, he, hc⟩ := (hα' a ha γ).2
    have haW := (hball (hsub ha)).1
    have hbW := (hball (hclosedball γ ha)).1
    obtain ⟨ψ, ⟨Wψ, hWψ, hψd⟩, hψa, hψ⟩ :=
      H.extend _ (hWU haW) haZ _ (hWU hbW) e he
    have hψat : DifferentiableAt ℂ ψ (ι a) := hψd.differentiableAt hWψ
    have hbΩ := (hball (hclosedball γ ha)).2.1
    have hπb : π (ι (α γ a)) = α γ a := hslice _ (hclosedball γ ha)
    have hπψ : DifferentiableAt ℂ (fun s => π (ψ (ι s))) a := by
      have h₁ : DifferentiableAt ℂ π (ψ (ι a)) := by
        rw [hψa]
        exact hπd.differentiableAt (hΩ.mem_nhds hbΩ)
      exact h₁.comp a (hψat.comp a ι.differentiableAt)
    refine hπψ.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ s in 𝓝 a, ψ (ι s) ∈ W ∧ ψ (ι s) ∈ P ∧
        π (ψ (ι s)) ∈ ball (0 : Fin d → ℂ) ε := by
      have hc₁ : Tendsto (fun s => ψ (ι s)) (𝓝 a) (𝓝 (ι (α γ a))) := by
        rw [← hψa]
        exact hψat.continuousAt.tendsto.comp (ι.continuous.tendsto a)
      have hc₂ : Tendsto (fun s => π (ψ (ι s))) (𝓝 a) (𝓝 (α γ a)) := by
        have := hπψ.continuousAt.tendsto
        rwa [hψa, hπb] at this
      refine (hc₁.eventually (hWo.eventually_mem hbW)).and ((hc₁.eventually ?_).and
        (hc₂.eventually (isOpen_ball.eventually_mem (hα' a ha γ).1)))
      exact hPo.eventually_mem (hball (hclosedball γ ha)).2.2.2.2.2
    have htests : ∀ t ∈ (Tst γ).image (fun t => (t.1, interior t.2.2)),
        t.1 ∈ E ∧ IsOpen t.2 ∧ t.2 ⊆ E ∧ Carries h e t.1 t.2 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨h₁, -, -, h₃, h₄⟩ := hTst γ s hs
      refine ⟨h₁, isOpen_interior, interior_subset.trans h₄, image_mono h₃ ?_⟩
      exact (htest _ haW _ hbW e he).1 s (by rw [hc]; exact hs)
    filter_upwards [(ι.continuous.tendsto a).eventually (hψ _ htests), hev,
      isOpen_ball.eventually_mem ha] with s ⟨e', he', ht⟩ ⟨hsψW, hsψP, hsψε⟩ hs
    obtain ⟨e'', he'', hc''⟩ := hP hsψP
    have hsW := (hball (hsub hs)).1
    have hc' : cls _ _ e' = γ := (htest _ hsW _ hsψW e' he').2 γ fun t ht' =>
      image_mono interior_subset (ht (t.1, interior t.2.2) (Finset.mem_image_of_mem _ ht'))
    obtain ⟨e₀, he₀, hc₀⟩ := (hα' s hs γ).2
    have hπW := (hball (ball_subset_closedBall hsψε)).1
    refine huniq _ (hclosedball γ hs) _ (ball_subset_closedBall hsψε) _ hsW e₀ _ he₀
      (he'.trans he'') ?_
    rw [hc₀, hmul _ hsW _ hsψW _ hπW _ _ he' he'', hc'', hc', one_mul]
  -- the origin is fixed
  have h0ball : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ε' := mem_ball_self hε'
  have hα0 : ∀ γ, α γ 0 = 0 := by
    intro γ
    refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_)
    obtain ⟨s', hs', e, he, hc⟩ := (hnext γ (min δ ε) (lt_min hδ hε)).self_of_nhds
    obtain ⟨e', he', hc'⟩ := (hα' 0 h0ball γ).2
    rw [huniq _ (hclosedball γ h0ball) _ (closedBall_subset_closedBall (min_le_right _ _) hs') _
      (hball (mem_closedBall_self hε.le)).1 e' e he' he (hc'.trans hc.symm)]
    exact (mem_closedBall_zero_iff.1 hs').trans (min_le_left _ _)
  -- the set on which everything happens
  obtain ⟨L, hL⟩ : ∃ L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ), ∀ s, L (ι s) = s := by
    obtain ⟨L, hL⟩ := ι.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hιinj)
    exact ⟨L.toContinuousLinearMap, fun s => DFunLike.congr_fun hL s⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Set (Fin m → ℂ),
      U' = (W ∩ Ω) ∩ (P ∩ L ⁻¹' ball 0 ε') := ⟨_, rfl⟩
  have hU'o : IsOpen U' :=
    hU' ▸ (hWo.inter hΩ).inter (hPo.inter (isOpen_ball.preimage L.continuous))
  have h0U' : (0 : Fin m → ℂ) ∈ U' := by
    rw [hU']
    exact ⟨⟨h0W, h0Ω⟩, h0P, by rw [mem_preimage, map_zero]; exact h0ball⟩
  have hmemU : ∀ w ∈ U', w ∈ W ∧ w ∈ Ω ∧ w ∈ P ∧ L w ∈ ball (0 : Fin d → ℂ) ε' := fun w hw => by
    rw [hU'] at hw
    exact ⟨hw.1.1, hw.1.2, hw.2.1, hw.2.2⟩
  have hmemB : ∀ s, ι s ∈ U' → s ∈ ball (0 : Fin d → ℂ) ε' := fun s hs => by
    simpa [hL] using (hmemU _ hs).2.2.2
  have hmemS : ∀ s, ι s ∈ U' → s ∈ closedBall (0 : Fin d → ℂ) ε := fun s hs => hsub (hmemB s hs)
  have hT0 : ∀ γ, ι (α γ 0) = 0 := fun γ => by rw [hα0, hι0]
  obtain ⟨c, σ, O, lift, hc0, hcard, ⟨hσ0, hσd, hσU, hσ⟩, ⟨e, hce, hσe⟩,
      hO, h0O, hOU, hlift0, hliftd, hliftm, hlift, hσlift, hσO⟩ :=
    exists_orbifoldChart_of_slice (D := D) hU'o h0U'
      (H.continuousOn.mono fun w hw => hWU (hmemU w hw).1) H.nhds (fun {w w'} => cls w w')
      (fun w hw w' hw' w'' hw'' =>
        hmul w (hmemU w hw).1 w' (hmemU w' hw').1 w'' (hmemU w'' hw'').1) ι
      (fun s s' hs hs' e he hc => by
        have hs₁ : s ∈ closedBall (0 : Fin d → ℂ) ε ∧ s' ∈ closedBall (0 : Fin d → ℂ) ε :=
          ⟨hmemS s hs, hmemS s' hs'⟩
        exact (hrigid (mk_mem_prod (hball hs₁.1).2.2.2.1 (hball hs₁.2).2.2.2.2.1) e he hc).1)
      (fun s hs e he hc => Equiv.ext fun x => eq_of_heq
        ((hrigid (mk_mem_prod (hball (hmemS s hs)).2.2.2.1 (hball (hmemS s hs)).2.2.2.2.1) e he
          hc).2 x))
      (hπd.mono fun w hw => (hmemU w hw).2.1) hπ0 (fun w hw _ => hP (hmemU w hw).2.2.1)
      (fun s hs => hslice s (hmemS s hs)) (T := fun γ s => ι (α γ s))
      (fun γ => ι.differentiable.comp_differentiableOn
        ((hdiff γ).mono fun s hs => hmemB s hs)) hT0
      (fun γ s hs _ => (hα' s (hmemB s hs) γ).2)
  have hσU' : MapsTo σ c.source U := fun v hv => hWU (hmemU _ (hσU hv)).1
  refine ⟨c, ⟨?_, hcard, ?_, ?_, ?_⟩, σ, hσ0, hσd, hσU', hσ, fun a ha haΛ => ?_,
    O, lift, hO, h0O, hlift0, hliftd, hliftm, hlift, fun i u => ?_⟩
  · obtain ⟨e₀, he₀, -⟩ := H.base
    rw [hc0]
    exact (mk_eq_mk_iff.2 ⟨e₀, he₀⟩).symm
  · -- ball families
    intro V hV hVo hVne
    have hlσ : ∀ i, DifferentiableOn ℂ (fun v => l i (σ v)) c.source := fun i =>
      (l i).differentiable.comp_differentiableOn hσd
    obtain ⟨v₁, hv₁, hv₁'⟩ : ∃ v₁ ∈ V, ∀ i, l i (σ v₁) ≠ 0 := by
      -- the image of an open set of the chart in the slice is open
      have hopen : IsOpen (e.symm '' V) :=
        e.symm.isOpen_image_of_subset_source hVo (hV.trans hce)
      have hdense : Dense (⋂ i, {s : Fin d → ℂ | (l i).comp ι s ≠ 0}) := by
        refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun ((l i).comp ι).continuous
          continuous_const) fun i => ?_
        have hne : LinearMap.ker ((l i).comp ι).toLinearMap ≠ ⊤ := fun htop => hl i
          (ContinuousLinearMap.ext fun s => (htop ▸ Submodule.mem_top :
            s ∈ LinearMap.ker ((l i).comp ι).toLinearMap))
        refine interior_eq_empty_iff_dense_compl.1 (eq_empty_iff_forall_notMem.2 fun v hv => hne ?_)
        exact (LinearMap.ker ((l i).comp ι).toLinearMap).eq_top_of_nonempty_interior' ⟨v, hv⟩
      obtain ⟨s, ⟨v, hv, rfl⟩, hs⟩ := hdense.inter_open_nonempty _ hopen (hVne.image _)
      exact ⟨v, hv, fun i => by simpa [hσe] using mem_iInter.1 hs i⟩
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff_ball.1 ((hVo.eventually_mem hv₁).and
      (eventually_all.2 fun i => ((hlσ i).continuousOn.continuousAt
        (c.isOpen_source.mem_nhds (hV hv₁))).eventually_ne (hv₁' i)))
    have hnorm : ∀ b ∈ ball (0 : Fin d → ℂ) 1, v₁ + (r₀ : ℂ) • b ∈ ball v₁ r₀ := fun b hb => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le]
      exact mul_lt_of_lt_one_right hr₀ (mem_ball_zero_iff.1 hb)
    refine ⟨v₁, r₀, hr₀, fun v hv => (hr₀' v hv).1, fun b => D (σ (v₁ + (r₀ : ℂ) • b.1)),
      H.ballFamily (fun b => σ (v₁ + (r₀ : ℂ) • b)) ?_ fun b hb =>
        ⟨hWU (hmemU _ (hσU (hV (hr₀' _ (hnorm b hb)).1))).1, (hr₀' _ (hnorm b hb)).2⟩,
      fun b => (hσ _ (hV (hr₀' _ (hnorm b.1 b.2)).1)).symm⟩
    exact hσd.comp ((differentiable_id.fun_const_smul _).const_add v₁).differentiableOn
      fun b hb => hV (hr₀' _ (hnorm b hb)).1
  · -- lifts
    intro B hB v hv hvB
    obtain ⟨ρ, hρ, ψ, hψd, hψ0, hψ⟩ := H.lift B hB (σ v)
      (hWU (hmemU _ (hσU hv)).1) (mk_eq_mk_iff.1 ((hσ v hv).symm.trans hvB))
    obtain ⟨hσvO, hlσv⟩ := hσO v hv
    have hψc : ContinuousAt ψ 0 :=
      hψd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    obtain ⟨ρ', hρ', hball'⟩ := Metric.eventually_nhds_iff_ball.1
      ((hψc.eventually (hO.eventually_mem (by rwa [hψ0]))).and
        (isOpen_ball.eventually_mem (mem_ball_self hρ)))
    refine ⟨ρ', hρ', lift ∘ ψ, hliftd.comp (hψd.mono fun b hb => (hball' b hb).2)
      fun b hb => (hball' b hb).1, fun b hb => hliftm (hball' b hb).1,
      by rw [comp_apply, hψ0, hlσv], fun b hb hb' => ?_⟩
    rw [comp_apply, hlift _ (hball' b hb').1, hψ b hb (hball' b hb').2]
  · -- curves with nodes
    have : Fintype κ := Fintype.ofFinite κ
    refine ⟨e.symm, Finset.univ.image fun i => (l i).comp ι, hce, fun l' hl' => ?_,
      fun v hv hne C' hC' => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl'
      exact hl i
    have hU : σ v ∈ U ∧ ∀ i, l i (σ v) ≠ 0 := ⟨hWU (hmemU _ (hσU hv)).1, fun i => by
      rw [hσe]
      exact hne _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
    obtain ⟨hnodes, -⟩ := H.ballFamily (fun _ => σ v) (differentiableOn_const _) fun _ _ => hU
    obtain ⟨e₁, he₁⟩ := mk_eq_mk_iff.1 (hC'.trans (hσ v hv))
    obtain ⟨p, -⟩ := he₁.exists_equiv
    exact (Fin.equiv_iff_eq.1 ⟨p⟩).trans (hnodes ⟨0, mem_ball_self one_pos⟩)
  · -- the slice is parametrised to first order
    obtain ⟨s, hs⟩ := hhyp a ha haΛ
    have hσ' : σ = fun v => ι (e.symm v) := hσe
    have hg : DifferentiableAt ℂ e.symm 0 := by
      have hLσ : (L ∘ σ : (Fin d → ℂ) → Fin d → ℂ) = e.symm := funext fun v => by
        simp [hσ', hL]
      exact hLσ ▸ L.differentiableAt.comp 0
        (hσd.differentiableAt (c.isOpen_source.mem_nhds c.zero_mem))
    have hσder : fderiv ℂ σ 0 = ι.comp (fderiv ℂ e.symm 0) := by
      rw [hσ']
      exact (ι.hasFDerivAt.comp 0 hg.hasFDerivAt).fderiv
    have hid : (fderiv ℂ lift 0).comp (fderiv ℂ σ 0) = ContinuousLinearMap.id ℂ (Fin d → ℂ) := by
      have h₁ : HasFDerivAt lift (fderiv ℂ lift 0) (σ 0) := by
        rw [hσ0]
        exact (hliftd.differentiableAt (hO.mem_nhds h0O)).hasFDerivAt
      exact (h₁.comp 0 (hσd.differentiableAt
        (c.isOpen_source.mem_nhds c.zero_mem)).hasFDerivAt).unique
        ((hasFDerivAt_id 0).congr_of_eventuallyEq (eventually_of_mem
          (c.isOpen_source.mem_nhds c.zero_mem) fun v hv => (hσO v hv).2))
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective (f := (fderiv ℂ e.symm 0).toLinearMap)
      (fun x y hxy => by
        have hx : ∀ z, fderiv ℂ lift 0 (ι (fderiv ℂ e.symm 0 z)) = z := fun z => by
          simpa [hσder] using DFunLike.congr_fun hid z
        exact (hx x).symm.trans ((congrArg (fun z => fderiv ℂ lift 0 (ι z)) hxy).trans (hx y))) s
    exact ⟨v, by simpa [hσder, ← hv] using hs⟩
  · -- the lift keeps the hyperplanes to first order
    have hπ' : HasFDerivAt π (fderiv ℂ π 0) 0 :=
      (hπd.differentiableAt (hΩ.mem_nhds h0Ω)).hasFDerivAt
    have hσ'' : HasFDerivAt σ (fderiv ℂ σ 0) (lift 0) := by
      rw [hlift0]
      exact (hσd.differentiableAt (c.isOpen_source.mem_nhds c.zero_mem)).hasFDerivAt
    have hcomp := DFunLike.congr_fun (((hσ''.comp 0
      (hliftd.differentiableAt (hO.mem_nhds h0O)).hasFDerivAt)).unique
        ((ι.hasFDerivAt.comp 0 hπ').congr_of_eventuallyEq
          (eventually_of_mem (hO.mem_nhds h0O) hσlift))) u
    rw [show fderiv ℂ σ 0 (fderiv ℂ lift 0 u) = ι (fderiv ℂ π 0 u) from hcomp]
    have hΛ0 : HasFDerivAt Λ (fderiv ℂ Λ 0) 0 :=
      (hΛ.differentiableAt (hWΛ.mem_nhds h0WΛ)).hasFDerivAt
    have hfix : ∀ z : Fin m → ℂ, fderiv ℂ Λ 0 (z, 0) = z := fun z => by
      have h₁ := (show HasFDerivAt Λ (fderiv ℂ Λ 0)
        (ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ) 0) by rwa [map_zero]).comp
          (0 : Fin m → ℂ) (ContinuousLinearMap.inl ℂ (Fin m → ℂ) (Fin r → ℂ)).hasFDerivAt
      exact DFunLike.congr_fun
        (h₁.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq H.apply_zero)) z
    have hq : HasFDerivAt (fun w => (ι (π w), β w))
        ((ι.comp (fderiv ℂ π 0)).prod (fderiv ℂ β 0)) 0 :=
      (ι.hasFDerivAt.comp 0 hπ').prodMk (hβd.differentiableAt (hΩ.mem_nhds h0Ω)).hasFDerivAt
    have hid := DFunLike.congr_fun (((show HasFDerivAt Λ (fderiv ℂ Λ 0) (ι (π 0), β 0) by
      rw [hπ0, hβ0, map_zero]; exact hΛ0).comp 0 hq).unique
        ((hasFDerivAt_id 0).congr_of_eventuallyEq
          (eventually_of_mem (hΩ.mem_nhds h0Ω) fun w hw => (hΩ' w hw).2.2))) u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply] at hid
    conv_rhs => rw [← hid]
    rw [show ((ι (fderiv ℂ π 0 u), fderiv ℂ β 0 u) : (Fin m → ℂ) × (Fin r → ℂ)) =
      (ι (fderiv ℂ π 0 u), 0) + (0, fderiv ℂ β 0 u) by simp, map_add, map_add, hfix,
      H.deriv_eq_zero, add_zero]

/-- **The chart at a stable curve.** -/
theorem IsSliceData.exists_orbifoldChart [T2Space (StableNodalCurve.Moduli g n)]
    (H : IsSliceData d C D h E Λ l U) :
    ∃ c : OrbifoldChart d (StableNodalCurve.Moduli g n),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ HasNodalHyperplanes c :=
  let ⟨c, hc, _⟩ := H.exists_sliceChart
  ⟨c, hc⟩

end StableMappingClass.Moduli
