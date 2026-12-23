import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Band
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Position.Copies.Basic

/-!
# Regular levels of the parallel copies

For small times the height on the copies of a sphere in position has no critical point near the
knot. So a regular level of a copy stays regular for nearby times, and about a critical value of
the first copy a band has regular ends for small times and is regular, at some small time, beside
that value: there the copies leave the sphere, so the critical value moves strictly.

## Main results

* `Canon.PropertyR.SurgerySphere.ParallelCopies.exists_isCompact_critical`
* `Canon.PropertyR.SurgerySphere.ParallelCopies.exists_eventually_isRegular`
* `Canon.PropertyR.SurgerySphere.ParallelCopies.deriv_family_ne_zero`
* `Canon.PropertyR.SurgerySphere.ParallelCopies.exists_band`
-/

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.PropertyR.SurgerySphere.ParallelCopies

open ThinPosition

local instance : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

variable {K : Knot} {S : SurgerySphere K} (C : S.ParallelCopies)

/-- For small times all critical points of the height on the copies lie in a compact set of the
domain. -/
theorem exists_isCompact_critical (hS : S.IsInPosition) :
    ∃ η > 0, ∃ L : Set S.domain, IsCompact L ∧
      ∀ t, |t| ≤ η → ∀ x, IsCriticalPoint (𝓡 2) (C.family t) x → x ∈ L := by
  obtain ⟨δ, hδ, -, hend⟩ := hS.standardEnd
  set G : ℂ × ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    fderiv ℝ (fun q : ℝ × ℝ => tubeHeight S.tube (q.1, q.2 • p.1)) p.2
  have hG : Continuous G :=
    (ContDiff.fderiv (n := 0) (m := 1)
      (f := fun (p : ℂ × ℝ × ℝ) (q : ℝ × ℝ) => tubeHeight S.tube (q.1, q.2 • p.1))
      (((contDiff_tubeHeight S.seifert.1.isLocalDiffeomorph.contMDiff).of_le (by simp)).comp
        (by fun_prop : ContDiff ℝ 1 fun a : (ℂ × ℝ × ℝ) × ℝ × ℝ => (a.2.1, a.2.2 • a.1.1)))
      contDiff_snd le_rfl).continuous
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      ∀ p ∈ (S.marks : Set Circle) ×ˢ Icc (-Real.pi) Real.pi ×ˢ Icc (-δ) δ,
        G ((C.turn t p.1 : Circle), p.2) ≠ 0 := by
    refine ((S.marks.finite_toSet.isCompact).prod (isCompact_Icc.prod isCompact_Icc))
      |>.eventually_forall_of_forall_eventually fun p hp => ?_
    have hc : Continuous fun a : ℝ × Circle × ℝ × ℝ => G ((C.turn a.1 a.2.1 : Circle), a.2.2) :=
      hG.comp ((continuous_subtype_val.comp (C.contMDiff_turn.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)
    refine (isOpen_ne.preimage hc).mem_nhds ?_
    show G ((C.turn 0 p.1 : Circle), p.2) ≠ 0
    rw [C.turn_zero]
    exact hend p.1 hp.1 p.2.1 p.2.2 (abs_le.2 hp.2.2)
  obtain ⟨η, hη, hηG⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η / 2, half_pos hη, _, S.isCompact_offTube hδ, fun t ht x hx hzw => ?_⟩
  obtain ⟨⟨z, w⟩, hw, he⟩ := hzw
  have hw0 : w ≠ 0 := fun h => x.2 ⟨z, by rw [← he, h]⟩
  set y : (C.copy t).domain := ⟨x.1, (C.domain_copy t).ge x.2⟩
  have hy : (C.copy t).collar (y.1, 0) = (C.copy t).newTube (C.turn t z, w) := by
    show C.flow t (S.collar (x.1, 0)) = S.newTube (C.turn t z, w)
    rw [← he, C.flow_newTube]
  refine (C.copy t).not_isCriticalPoint_of_strip (δ := δ) ?_ hw0
    (mem_ball_zero_iff.1 hw.2).le hy ?_
  · intro u hu s hs r hr
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hu
    exact hηG (y := t) (by rw [Real.dist_eq, sub_zero]; linarith) (v, s, r)
      ⟨hv, hs, abs_le.1 hr⟩
  -- the height on the copy is the member of the family
  set ι : (C.copy t).domain → S.domain := TopologicalSpace.Opens.inclusion (C.domain_copy t).le
  have heq : (C.copy t).paramHeight = C.family t ∘ ι := funext fun q => by
    show ((C.copy t).param q).1 3 = _
    rw [C.param_copy t q]
    rfl
  have hι : MDifferentiableAt (𝓡 2) (𝓡 2) ι y :=
    (contMDiff_inclusion (n := ∞) _).mdifferentiableAt (by simp)
  have hx' : IsCriticalPoint (𝓡 2) (C.family t) (ι y) := hx
  rw [heq]
  refine ⟨hx'.1.comp y hι, ?_⟩
  rw [mfderiv_comp y hx'.1 hι, hx'.2]
  exact ContinuousLinearMap.zero_comp _

/-- For small times a regular level stays regular for nearby times. -/
theorem exists_eventually_isRegular (hS : S.IsInPosition) :
    ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) η, ∀ r, C.IsRegular t r → ∀ᶠ t' in 𝓝 t, C.IsRegular t' r := by
  obtain ⟨η, hη, L, hL, hcrit⟩ := C.exists_isCompact_critical hS
  refine ⟨η / 2, half_pos hη, fun t ht r hr => ?_⟩
  have hF : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (uncurry fun s => C.family (t + s)) :=
    C.contMDiff_family.comp ((contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd)
  have h := eventually_ne_criticalValue hF hL
    (fun y _ => BoundarylessManifold.isInteriorPoint (x := y)) (r := r) fun y _ => by
    rw [add_zero]
    exact hr.1 y
  have h' := ((continuous_sub_right t).tendsto' t 0 (sub_self t)).eventually h
  filter_upwards [h', Metric.ball_mem_nhds t (half_pos hη)] with t' ht' hb
  refine ⟨fun y hy => ?_, hr.2⟩
  rw [mem_ball, Real.dist_eq, abs_lt] at hb
  have hy' : IsCriticalPoint (𝓡 2) (C.family (t + (t' - t))) y := by rwa [add_sub_cancel]
  simpa using ht' y (hcrit t' (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) y hy) hy'

/-- At a critical point of the height on the sphere the height on the copies moves. -/
theorem deriv_family_ne_zero (hS : S.IsInPosition) {x : S.domain}
    (hx : IsCriticalPoint (𝓡 2) S.paramHeight x) : deriv (fun t => C.family t x) 0 ≠ 0 := by
  set p := S.param x
  have hp := S.param_notMem x
  set g : SphereThree → ℝ := fun q => (invFun S.collar (S.map q)).2
  have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g p := by
    have h : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (invFun S.collar) (S.map p) :=
      (PropertyR.contMDiffOn_invFun_range S.collar_isLocalDiffeomorph
        S.collar_isOpenEmbedding.injective).contMDiffAt
          (S.collar_isOpenEmbedding.isOpen_range.mem_nhds ⟨_, (S.map_param x).symm⟩)
    exact ((h.comp p (S.isLocalDiffeomorphAt_map hp).contMDiffAt).snd).mdifferentiableAt (by simp)
  set γ : ℝ → SphereThree := fun t => C.push t p
  have hγ0 : γ 0 = p := C.push_zero p
  have hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 3) γ 0 :=
    ((C.contMDiffAt_push (q := ((0 : ℝ), p)) hp).comp 0
      (f := fun t : ℝ => (t, p)) (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt
        (by simp)
  set v : TangentSpace (𝓡 3) (γ 0) := mfderiv 𝓘(ℝ) (𝓡 3) γ 0 (1 : ℝ)
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q : SphereThree => q.1 3) p :=
    contMDiff_sphereHeight.mdifferentiableAt (by simp)
  have e₁ : deriv (fun t => g (γ t)) 0 = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (γ 0) v :=
    (hasDerivAt_mfderiv_curve (hγ0.symm ▸ hg) hγ).deriv
  have e₂ : deriv (fun t => C.family t x) 0 =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q : SphereThree => q.1 3) (γ 0) v :=
    (hasDerivAt_mfderiv_curve (f := fun q : SphereThree => q.1 3) (hγ0.symm ▸ hh) hγ).deriv
  have hpos : deriv (fun t => g (γ t)) 0 ≠ 0 := by
    rw [show (fun t => g (γ t)) = fun t => (invFun S.collar (C.flow t (S.collar (x.1, 0)))).2 from
      funext fun t => by
        show (invFun S.collar (S.map (C.push t (S.param x)))).2 = _
        rw [C.map_push hp, S.map_param]]
    exact (C.speed_pos x.1).ne'
  have hflat : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g p).comp (mfderiv (𝓡 2) (𝓡 3) S.param x) = 0 := by
    rw [← mfderiv_comp x hg (S.contMDiff_param.mdifferentiableAt (by simp)),
      show g ∘ S.param = fun _ => (0 : ℝ) from funext fun y => by
        simp only [g, comp_apply, S.map_param]
        exact congrArg Prod.snd (leftInverse_invFun S.collar_isOpenEmbedding.injective
          (y.1, (0 : ℝ)))]
    exact mfderiv_const
  rw [e₂]
  have key : ∀ q, q = p → ∀ v : TangentSpace (𝓡 3) q, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g q v ≠ 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q : SphereThree => q.1 3) q v ≠ 0 := by
    rintro q rfl v hv
    exact mfderiv_apply_ne_zero_of_isCriticalPoint (e := S.param) (y := x)
      (by simp) (S.contMDiff_param.mdifferentiableAt (by simp)) (S.injective_mfderiv_param x) hh
      (mfderiv_sphereHeight_ne_zero (hS.pole _ (S.range_param ▸ mem_range_self x))) hx hflat hv
  exact key _ hγ0 v (e₁ ▸ hpos)

/-- About a critical value of the first copy a band has regular ends for small times and, at some
small time, is regular from one end to beyond that value. -/
theorem exists_band (hK : HasGenericHeight K) (hS : S.IsInPosition) {x : S.domain}
    (hx : IsCriticalPoint (𝓡 2) S.paramHeight x) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ ε η : ℝ, 0 < ε ∧ η ∈ Ioc 0 η₀ ∧
      (∀ s ∈ Icc (S.paramHeight x - ε) (S.paramHeight x + ε), s ≠ S.paramHeight x →
        C.IsRegular 0 s) ∧
      (∀ t ∈ Icc 0 η,
        C.IsRegular t (S.paramHeight x - ε) ∧ C.IsRegular t (S.paramHeight x + ε)) ∧
      ∃ r ∈ Ioo (S.paramHeight x - ε) (S.paramHeight x + ε),
        (r < S.paramHeight x ∧ ∀ s ∈ Icc r (S.paramHeight x + ε), C.IsRegular η s) ∨
        (S.paramHeight x < r ∧ ∀ s ∈ Icc (S.paramHeight x - ε) r, C.IsRegular η s) := by
  set c := S.paramHeight x
  obtain ⟨η₁, hη₁, L, hL, hcrit⟩ := C.exists_isCompact_critical hS
  set V : Set ℝ := (S.paramHeight '' {y | IsCriticalPoint (𝓡 2) S.paramHeight y}) \ {c} ∪
    ThinPosition.height K '' critical K
  have hV : V.Finite := ((hS.finite_critical.image _).subset sdiff_subset).union
    (hK.finite_critical.image _)
  have hcV : c ∉ V := by
    rintro (⟨-, h⟩ | h)
    · exact h rfl
    · exact hS.value_notMem x hx h
  obtain ⟨ε, hε, hball⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (hV.isClosed.isOpen_compl.mem_nhds hcV)
  have hnot : ∀ s, |s - c| ≤ ε → s ∉ V := fun s hs =>
    hball (by rwa [mem_closedBall, Real.dist_eq])
  have hknot : ∀ s, |s - c| ≤ ε → s ∉ ThinPosition.height K '' critical K := fun s hs h =>
    hnot s hs (Or.inr h)
  have hone : ∀ y, IsCriticalPoint (𝓡 2) S.paramHeight y → |S.paramHeight y - c| ≤ ε → y = x :=
    fun y hy hb => hS.injOn_critical hy hx (by_contra fun hne =>
      hnot _ hb (Or.inl ⟨mem_image_of_mem _ hy, hne⟩))
  obtain ⟨η, hη, hends, r, hr, hband⟩ :=
    exists_regular_band_of_deriv_ne_zero C.contMDiff_family hL
      (fun y _ => BoundarylessManifold.isInteriorPoint (x := y)) hε (p := x)
      (c := c) (by rw [C.family_zero]; exact hS.morse.2 x hx) (by rw [C.family_zero])
      (fun y _ hy hb => hone y (C.family_zero ▸ hy) (by rwa [C.family_zero] at hb))
      (C.deriv_family_ne_zero hS hx) (lt_min hη₀ hη₁)
  have hsmall : ∀ t ∈ Icc 0 η, ∀ y, IsCriticalPoint (𝓡 2) (C.family t) y → y ∈ L := fun t ht =>
    hcrit t (abs_le.2 ⟨by linarith [ht.1], ht.2.trans (hη.2.trans (min_le_right _ _))⟩)
  have habs : ∀ {s : ℝ}, c - ε ≤ s → s ≤ c + ε → |s - c| ≤ ε := fun h₁ h₂ =>
    abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨ε, η, hε, ⟨hη.1, hη.2.trans (min_le_left _ _)⟩, fun s hs hne => ?_, fun t ht => ?_,
    r, hr, ?_⟩
  · refine ⟨fun y hy e => hne ?_, hknot s (habs hs.1 hs.2)⟩
    rw [C.family_zero] at hy e
    rw [← e, hone y hy (e ▸ habs hs.1 hs.2)]
  · exact ⟨⟨fun y hy => (hends t ht y (hsmall t ht y hy) hy).1,
        hknot _ (habs le_rfl (by linarith))⟩,
      ⟨fun y hy => (hends t ht y (hsmall t ht y hy) hy).2,
        hknot _ (habs (by linarith) le_rfl)⟩⟩
  · have hηL := hsmall η (right_mem_Icc.2 hη.1.le)
    refine hband.imp (fun h => ⟨h.1, fun s hs => ⟨fun y hy e => ?_, ?_⟩⟩)
      fun h => ⟨h.1, fun s hs => ⟨fun y hy e => ?_, ?_⟩⟩
    · exact h.2 y (hηL y hy) hy (e ▸ hs)
    · exact hknot s (habs (hr.1.le.trans hs.1) hs.2)
    · exact h.2 y (hηL y hy) hy (e ▸ hs)
    · exact hknot s (habs hs.1 (hs.2.trans hr.2.le))

end Canon.PropertyR.SurgerySphere.ParallelCopies

end
