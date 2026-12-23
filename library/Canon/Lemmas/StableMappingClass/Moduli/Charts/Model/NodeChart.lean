/-
Charts in which the curves with a given node lie on a hyperplane.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.Final
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Straightening
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Topology

/-!
# Charts with node parameters

At a stable curve there is a chart with one linear form for every node, independent and permuted
by the group up to factors, in which the curve at a point is the model curve in which exactly the
nodes whose forms vanish there are kept.  So the curves keeping a given set of nodes form the
common zero set of their forms.

## Main results

* `IsSliceData.exists_chart_hyperplanes`.
* `CoverDiscs.Normalises.exists_nodeChart`, `exists_nodeChart`.
-/

open Set Metric Filter Topology Function

noncomputable section

namespace StableMappingClass.Moduli

/-- Independent forms on the parameters stay independent on a chart along a map into them whose
differential sees every functional killing the changes of parameters. -/
theorem surjective_comp_fderiv {d m r : ℕ} {κ : Type} {σ : (Fin d → ℂ) → Fin m → ℂ}
    {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}
    (hσ : ∀ a : (Fin m → ℂ) →ₗ[ℂ] ℂ, a ≠ 0 → (∀ v, a (fderiv ℂ Λ 0 (0, v)) = 0) →
      ∃ v, a (fderiv ℂ σ 0 v) ≠ 0)
    {l : κ → (Fin m → ℂ) →L[ℂ] ℂ} (hl : Surjective fun u i => l i u)
    (hder : ∀ i v, l i (fderiv ℂ Λ 0 (0, v)) = 0) :
    Surjective ((ContinuousLinearMap.pi l).comp (fderiv ℂ σ 0)) := by
  set T := ((ContinuousLinearMap.pi l).comp (fderiv ℂ σ 0)).toLinearMap
  by_contra hns
  obtain ⟨φ, hφ, hφT⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (p := LinearMap.range T) (lt_top_iff_ne_top.2 fun h => hns (LinearMap.range_eq_top.1 h))
    inferInstance
  have hker : ∀ v, φ (T v) = 0 := fun v => (Submodule.eq_bot_iff _).1 hφT _
    (Submodule.mem_map_of_mem (LinearMap.mem_range_self T v))
  obtain ⟨v, hv⟩ := hσ (φ.comp (ContinuousLinearMap.pi l).toLinearMap)
    (fun h => hφ (LinearMap.ext fun c => by
      obtain ⟨u, rfl⟩ := hl c
      exact DFunLike.congr_fun h u))
    fun v => by
      show φ (fun i => l i (fderiv ℂ Λ 0 (0, v))) = 0
      rw [show (fun i => l i (fderiv ℂ Λ 0 (0, v))) = 0 from funext fun i => hder i v, map_zero]
  exact hv (hker v)

variable {g n d m r : ℕ} {κ : Type} [Finite κ] {C : StableNodalCurve g n}
  {D : (Fin m → ℂ) → StableNodalCurve g n} {h : ∀ w, C.carrier → (D w).carrier}
  {E : Set C.carrier} {Λ : (Fin m → ℂ) × (Fin r → ℂ) → Fin m → ℂ}
  {l : κ → (Fin m → ℂ) →L[ℂ] ℂ} {U : Set (Fin m → ℂ)}

/-- **The chart of slice data in which the hyperplanes are linear.**  When the hyperplanes are
independent and are where the curves have nodes, there is a chart with the properties of that of
the slice data, independent forms permuted by the group up to factors, and a map into the
parameters along which the forms vanish where the hyperplanes do. -/
theorem IsSliceData.exists_chart_hyperplanes [T2Space (StableNodalCurve.Moduli g n)]
    (H : IsSliceData d C D h E Λ l U) (hsurj : Surjective fun u i => l i u)
    (hnode : ∀ a ∈ U, (∃ i, l i a = 0) → (D a).nodes ≠ 0) :
    ∃ (c : OrbifoldChart d (StableNodalCurve.Moduli g n)) (ℓ : κ → (Fin d → ℂ) →L[ℂ] ℂ)
      (σ : (Fin d → ℂ) → Fin m → ℂ),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧
      Surjective (fun v i => ℓ i v) ∧
      (∀ (γ : c.G) i, ∃ j, ∀ v, ℓ i v = 0 → ℓ j (c.act γ v) = 0) ∧
      σ 0 = 0 ∧ DifferentiableOn ℂ σ c.source ∧ MapsTo σ c.source U ∧
      (∀ i u, l i (fderiv ℂ σ 0 u) = ℓ i u) ∧
      (∀ v ∈ c.source, c.toFun v = StableNodalCurve.Moduli.mk (D (σ v)) ∧
        ∀ i, ℓ i v = 0 ↔ l i (σ v) = 0) ∧
      ∃ (O : Set (Fin m → ℂ)) (lift : (Fin m → ℂ) → Fin d → ℂ), IsOpen O ∧ 0 ∈ O ∧ lift 0 = 0 ∧
        DifferentiableOn ℂ lift O ∧ MapsTo lift O c.source ∧
        (∀ w ∈ O, c.toFun (lift w) = StableNodalCurve.Moduli.mk (D w)) ∧
        ∀ i u, ℓ i (fderiv ℂ lift 0 u) = l i u := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨c, ⟨hc0, hcard, -, hlifts, -⟩, σ, hσ0, hσd, hσU, hσ, hσder, O, lift, hO, h0O, hlift0,
    hliftd, hliftm, hlift, hlifto⟩ := H.exists_sliceChart
  set T : (Fin d → ℂ) →L[ℂ] κ → ℂ := (ContinuousLinearMap.pi l).comp (fderiv ℂ σ 0)
  have hT : Surjective T := surjective_comp_fderiv hσder hsurj H.deriv_eq_zero
  choose R hR using fun i => hT (Pi.single i 1)
  have hF : HasFDerivAt (fun v i => l i (σ v)) T 0 :=
    ((ContinuousLinearMap.pi l).hasFDerivAt (x := σ 0)).comp 0
      (hσd.differentiableAt (c.isOpen_source.mem_nhds c.zero_mem)).hasFDerivAt
  have hsmooth : ∀ v ∈ c.source, (∀ i, l i (σ v) ≠ 0) → (D (σ v)).nodes = 0 := fun v hv hne =>
    (H.ballFamily (fun _ => σ v) (differentiableOn_const _) fun _ _ => ⟨hσU hv, hne⟩).1
      ⟨0, mem_ball_self one_pos⟩
  obtain ⟨c', Φ, hc'0, h0Φ, hΦ0, hΦt, hΦd, hΦsd, hΦ', hΦs', hspec, hperm⟩ :=
    c.exists_straightened
    (F := fun v i => l i (σ v))
    (differentiableOn_pi.2 fun i => (l i).differentiable.comp_differentiableOn hσd)
    (funext fun i => by simp [hσ0]) hF (R := R) (fun i j => by rw [hR]; simp [Pi.single_apply])
    (fun γ v hv hex => by
      by_contra hno
      refine hnode _ (hσU hv) hex ?_
      have hγ := c.act_mem γ v hv
      have heq := (c.eq_iff v hv _ hγ).2 ⟨γ, rfl⟩
      rw [hσ v hv, hσ _ hγ] at heq
      obtain ⟨e, he⟩ := mk_eq_mk_iff.1 heq
      obtain ⟨p, -⟩ := he.exists_equiv
      exact (Fin.equiv_iff_eq.1 ⟨p⟩).trans (hsmooth _ hγ (not_exists.1 hno)))
  have hσ' : DifferentiableOn ℂ (σ ∘ Φ.symm) c'.source :=
    hσd.comp hΦsd fun v hv => (hspec v hv).1
  have hσc' : ∀ v ∈ c'.source, c'.toFun v = StableNodalCurve.Moduli.mk (D (σ (Φ.symm v))) :=
    fun v hv => (hspec v hv).2.1.trans (hσ _ (hspec v hv).1)
  refine ⟨c', fun i => (ContinuousLinearMap.proj i).comp T, σ ∘ Φ.symm, hc'0.trans hc0,
    fun v hv C' hC' => ?_, ?_, ?_, fun a => (hT a).imp fun v hv => hv, hperm,
    ?_, hσ', fun v hv => hσU (hspec v hv).1, fun i u => ?_,
    fun v hv => ⟨hσc' v hv, fun i => (hspec v hv).2.2.2 i⟩,
    O ∩ lift ⁻¹' (Φ.source ∩ Φ ⁻¹' c'.source), Φ ∘ lift,
    hliftd.continuousOn.isOpen_inter_preimage hO (Φ.isOpen_inter_preimage c'.isOpen_source),
    ⟨h0O, by rw [mem_preimage, hlift0]; exact ⟨h0Φ, by rw [mem_preimage, hΦ0]; exact c'.zero_mem⟩⟩,
    by simp [hlift0, hΦ0], hΦd.comp (hliftd.mono inter_subset_left) fun w hw => hw.2.1,
    fun w hw => hw.2.2, fun w hw => ?_, fun i u => ?_⟩
  · obtain ⟨hv', hfun, hst, -⟩ := hspec v hv
    exact (hcard _ hv' C' (hC'.trans hfun)).trans hst.symm
  · -- ball families
    intro V hV hVo hVne
    obtain ⟨v₁, hv₁, hv₁'⟩ : ∃ v₁ ∈ V, ∀ i, T v₁ i ≠ 0 := by
      have hdense : Dense (⋂ i, {s : Fin d → ℂ | T s i ≠ 0}) := by
        refine dense_iInter_of_isOpen (fun i => isOpen_ne_fun
          ((continuous_apply i).comp T.continuous) continuous_const) fun i => ?_
        refine interior_eq_empty_iff_dense_compl.1 (eq_empty_iff_forall_notMem.2 fun v hv => ?_)
        have h := (LinearMap.ker ((ContinuousLinearMap.proj i).comp T).toLinearMap
          ).eq_top_of_nonempty_interior' ⟨v, hv⟩
        have := h.symm ▸ (Submodule.mem_top : R i ∈ ⊤)
        simp [hR] at this
      obtain ⟨s, hs, hs'⟩ := hdense.inter_open_nonempty V hVo hVne
      exact ⟨s, hs, mem_iInter.1 hs'⟩
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff_ball.1 ((hVo.eventually_mem hv₁).and
      (eventually_all.2 fun i =>
        (((continuous_apply i).comp T.continuous).continuousAt.eventually_ne (hv₁' i))))
    have hnorm : ∀ b ∈ ball (0 : Fin d → ℂ) 1, v₁ + (r₀ : ℂ) • b ∈ ball v₁ r₀ := fun b hb => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le]
      exact mul_lt_of_lt_one_right hr₀ (mem_ball_zero_iff.1 hb)
    have hin : ∀ b ∈ ball (0 : Fin d → ℂ) 1, v₁ + (r₀ : ℂ) • b ∈ c'.source := fun b hb =>
      hV (hr₀' _ (hnorm b hb)).1
    refine ⟨v₁, r₀, hr₀, fun v hv => (hr₀' v hv).1,
      fun b => D (σ (Φ.symm (v₁ + (r₀ : ℂ) • b.1))),
      H.ballFamily (fun b => σ (Φ.symm (v₁ + (r₀ : ℂ) • b))) ?_ fun b hb =>
        ⟨hσU (hspec _ (hin b hb)).1, fun i hi =>
          (hr₀' _ (hnorm b hb)).2 i (((hspec _ (hin b hb)).2.2.2 i).2 hi)⟩,
      fun b => (hσc' _ (hin b.1 b.2)).symm⟩
    exact hσ'.comp ((differentiable_id.fun_const_smul _).const_add v₁).differentiableOn hin
  · -- lifts
    intro B hB v hv hvB
    obtain ⟨hv', hfun, -, -⟩ := hspec v hv
    obtain ⟨ρ, hρ, ψ, hψd, hψm, hψ0, hψ⟩ := hlifts B hB _ hv' (hfun.symm.trans hvB)
    have hψc : ContinuousAt ψ 0 :=
      hψd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hρ))
    have hvΦ : Φ.symm v ∈ Φ.source := Φ.map_target (hΦt hv)
    obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.1
      ((isOpen_ball.eventually_mem (mem_ball_self hρ)).and (hψc.eventually
        ((Φ.isOpen_inter_preimage c'.isOpen_source).eventually_mem
          (by rw [hψ0]; exact ⟨hvΦ, by rwa [mem_preimage, Φ.right_inv (hΦt hv)]⟩))))
    refine ⟨ρ', hρ', Φ ∘ ψ,
      hΦd.comp (hψd.mono fun b hb => (hball b hb).1) fun b hb => (hball b hb).2.1,
      fun b hb => (hball b hb).2.2, by simp [hψ0, Φ.right_inv (hΦt hv)], fun b hb hb' => ?_⟩
    rw [comp_apply, (hspec _ (hball b hb').2.2).2.1, Φ.left_inv (hball b hb').2.1]
    exact hψ b hb (hball b hb').1
  · have h : Φ.symm 0 = 0 := by
      have := Φ.left_inv h0Φ
      rwa [hΦ0] at this
    simp [h, hσ0]
  · have h : Φ.symm 0 = 0 := by
      have := Φ.left_inv h0Φ
      rwa [hΦ0] at this
    have hd : HasFDerivAt (σ ∘ Φ.symm) (fderiv ℂ σ 0) 0 := by
      have hσ₁ : HasFDerivAt σ (fderiv ℂ σ 0) (Φ.symm 0) := by
        rw [h]
        exact (hσd.differentiableAt (c.isOpen_source.mem_nhds c.zero_mem)).hasFDerivAt
      simpa using hσ₁.comp 0 hΦs'
    rw [hd.fderiv]
    rfl
  · rw [comp_apply, (hspec _ hw.2.2).2.1, Φ.left_inv hw.2.1, hlift w hw.1]
  · have hd : HasFDerivAt (Φ ∘ lift) (fderiv ℂ lift 0) 0 := by
      have hΦ₁ : HasFDerivAt Φ (ContinuousLinearMap.id ℂ (Fin d → ℂ)) (lift 0) := by
        rwa [hlift0]
      simpa using hΦ₁.comp 0 (hliftd.differentiableAt (hO.mem_nhds h0O)).hasFDerivAt
    rw [hd.fderiv]
    exact hlifto i u

/-- **The chart of a normalised cover.**  A cover with many poles whose test points separate the
automorphisms gives a chart with independent forms, one for each node, in which the curve at a
point is the model curve keeping the nodes whose forms vanish, and a lift of the parameters near
the origin into it; the forms are, to first order, the smoothing parameters. -/
theorem CoverDiscs.Normalises.exists_nodeChart {g n : ℕ} {C : StableNodalCurve g n}
    {F : CoverDiscs C} {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
    (hF : F.Normalises f P r) (hf0 : ∀ p ∈ P, f p = 0) (hg : 2 < 2 * g + n)
    (hmany : ∀ x, 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 +
      2 * C.nodes ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard)
    (hsep : ∀ γ ∈ automorphisms C, ∀ δ ∈ automorphisms C, γ ≠ δ →
      ∃ x ∈ F.testSet (3 / 2), γ x ∈ F.testSet (3 / 2) ∧ γ x ≠ δ x) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n))
      (ℓ : Fin C.nodes → (Fin (3 * g + n - 3) → ℂ) →L[ℂ] ℂ),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ Surjective (fun v k => ℓ k v) ∧
      (∀ (γ : c.G) k, ∃ j, ∀ v, ℓ k v = 0 → ℓ j (c.act γ v) = 0) ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        C'.nodes = Nat.card {k // ℓ k v = 0}) ∧
      ∃ (w : (Fin (3 * g + n - 3) → ℂ) → Param F.crit C.nodes n)
        (O : Set (Param F.crit C.nodes n)) (lift : Param F.crit C.nodes n →
          Fin (3 * g + n - 3) → ℂ),
        w 0 = 0 ∧ DifferentiableOn ℂ w c.source ∧
        (∀ v ∈ c.source, ∃ hw : ‖w v‖ < 1 / 8,
          c.toFun v = StableNodalCurve.Moduli.mk (F.curve (w v) ⟨f, P, r, hF⟩ hw) ∧
            ∀ k, ℓ k v = 0 ↔ ((w v).2.1 k).2 = 0) ∧
        (∀ k u, ((fderiv ℂ w 0 u).2.1 k).2 = ℓ k u) ∧
        IsOpen O ∧ 0 ∈ O ∧ lift 0 = 0 ∧ DifferentiableOn ℂ lift O ∧ MapsTo lift O c.source ∧
        (∀ x ∈ O, ∃ hx : ‖x‖ < 1 / 8,
          c.toFun (lift x) = StableNodalCurve.Moduli.mk (F.curve x ⟨f, P, r, hF⟩ hx)) ∧
        ∀ k u, ℓ k (fderiv ℂ lift 0 u) = (u.2.1 k).2 := by
  classical
  have := t2Space g n
  have hN : ∃ f P r, F.Normalises f P r := ⟨f, P, r, hF⟩
  obtain ⟨k, h, Λ, U, H, -, hU⟩ := (hF.exists_isSliceData hf0 hg hmany).2 hsep
  have hnodes : ∀ a ∈ U, (F.curveFamily hN a).nodes = Nat.card {k // F.smoothing k a = 0} :=
    fun a ha => by
      change Fintype.card (F.keptNode (F.familyParam a)) = _
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun k => by
        rw [F.familyParam_eq (hU a ha), F.smoothing_apply])
  have hcurve : ∀ a, ∀ ha : ‖F.paramEquiv a‖ < 1 / 8,
      StableNodalCurve.Moduli.mk (F.curveFamily hN a) =
        StableNodalCurve.Moduli.mk (F.curve (F.paramEquiv a) hN ha) := fun a ha => by
    congr 1
    unfold CoverDiscs.curveFamily
    congr 1
    exact F.familyParam_eq ha
  have hsurj : Surjective fun u i => F.smoothing i u := fun a =>
    ⟨F.paramEquiv.symm (0, fun k => (0, a k), 0), funext fun i => by simp⟩
  obtain ⟨c, ℓ, σ, hc0, hcard, hfam, hlifts, hℓ, hperm, hσ0, hσd, hσU, hσder, hσ, O, lift, hO,
    h0O, hlift0, hliftd, hliftm, hlift, hliftder⟩ :=
    H.exists_chart_hyperplanes hsurj fun a ha ⟨i, hi⟩ h0 => by
      rw [hnodes a ha] at h0
      exact (Finite.card_eq_zero_iff.1 h0).elim ⟨i, hi⟩
  refine ⟨c, ℓ, hc0, hcard, hfam, hlifts, hℓ, hperm, fun v hv C' hC' => ?_,
    F.paramEquiv ∘ σ, F.paramEquiv.symm ⁻¹' (O ∩ U), lift ∘ F.paramEquiv.symm, by simp [hσ0],
    F.paramEquiv.differentiable.comp_differentiableOn hσd,
    fun v hv => ⟨hU _ (hσU hv), (hσ v hv).1.trans (hcurve _ _),
      fun j => by rw [(hσ v hv).2 j, F.smoothing_apply]; rfl⟩,
    fun j u => ?_, (hO.inter H.isOpen).preimage F.paramEquiv.symm.continuous,
    by simpa using And.intro h0O H.zero_mem, by simp [hlift0],
    hliftd.comp F.paramEquiv.symm.differentiable.differentiableOn fun x hx => hx.1,
    fun x hx => hliftm hx.1, fun x hx => ?_, fun j u => ?_⟩
  · rw [nodes_eq_of_mk_eq_mk (hC'.trans (hσ v hv).1), hnodes _ (hσU hv)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => ((hσ v hv).2 j).symm)
  · rw [F.paramEquiv.comp_fderiv, ← hσder j u, F.smoothing_apply]
    rfl
  · have hx' := hU _ hx.2
    refine ⟨by simpa using hx', (hlift _ hx.1).trans ((hcurve _ hx').trans ?_)⟩
    congr 2
    exact F.paramEquiv.apply_symm_apply x
  · rw [F.paramEquiv.symm.comp_right_fderiv, map_zero]
    simp [hliftder]

/-- **Charts with node parameters.**  At every stable curve there is a chart with independent
linear forms, one for each node, permuted by the group up to factors, in which the curve at a
point is the model curve keeping the nodes whose forms vanish there. -/
theorem exists_nodeChart (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (StableNodalCurve.Moduli g n))
      (ℓ : Fin C.nodes → (Fin (3 * g + n - 3) → ℂ) →L[ℂ] ℂ),
      c.toFun 0 = StableNodalCurve.Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ Surjective (fun v k => ℓ k v) ∧
      (∀ (γ : c.G) k, ∃ j, ∀ v, ℓ k v = 0 → ℓ j (c.act γ v) = 0) ∧
      (∀ v ∈ c.source, ∀ C', StableNodalCurve.Moduli.mk C' = c.toFun v →
        C'.nodes = Nat.card {k // ℓ k v = 0}) ∧
      ∃ (F : CoverDiscs C) (hN : ∃ f P r, F.Normalises f P r)
        (w : (Fin (3 * g + n - 3) → ℂ) → Param F.crit C.nodes n),
        w 0 = 0 ∧ DifferentiableOn ℂ w c.source ∧ ∀ v ∈ c.source, ∃ hw : ‖w v‖ < 1 / 8,
          c.toFun v = StableNodalCurve.Moduli.mk (F.curve (w v) hN hw) ∧
          ∀ k, ℓ k v = 0 ↔ ((w v).2.1 k).2 = 0 := by
  obtain ⟨F, f, P, r, hF, hf0, hmany⟩ := exists_coverDiscs C
    (2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms C.carrier) + 1 + 2 * C.nodes)
  have := (hF.exists_isSliceData hf0 hg hmany).1
  obtain ⟨F', r', hF', hsep⟩ := hF.exists_separate
  obtain ⟨c, ℓ, hc0, hcard, hfam, hlifts, hℓ, hperm, hnodes, w, -, -, hw0, hwd, hw, -⟩ :=
    hF'.exists_nodeChart hf0 hg hmany hsep
  exact ⟨c, ℓ, hc0, hcard, hfam, hlifts, hℓ, hperm, hnodes, F', ⟨f, P, r', hF'⟩, w, hw0, hwd, hw⟩

end StableMappingClass.Moduli
