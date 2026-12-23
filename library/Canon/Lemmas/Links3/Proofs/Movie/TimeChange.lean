import Canon.Other.Proofs.Lemmas.Knot.Cobordism.CriticalTransport
import Canon.Other.Proofs.Lemmas.LinkHomology.Movie

/-!
# Movies along a change of time

A stretch of one cobordism may run like a stretch of another at a speed that varies, and that may
even vanish at the two ends.  A movie of the first is then a movie of the second, with the same
drawings and steps.

## Main definitions

* `Published3.Links.AgreesAlong`: a change of time carries one stretch of a cobordism to another;
* `Published3.Links.Movie.alongTime`: the movie moved along it.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Published3.Links

open Canon Canon.LinkCobordism Canon.LinkHomology

variable {L₀ L₁ M₀ M₁ L L' : Link} {T : LinkCobordism L₀ L₁} {T' : LinkCobordism M₀ M₁} {a b : ℝ}
  {ψ : ℝ ≃o ℝ}

/-- The increasing change of time `ψ` carries the stretch of `T` from `a` to `b` to one of `T'`,
slices as oriented links included.  The old time is a smooth function of the new one, and between
the ends its speed is not nought. -/
structure AgreesAlong (T : LinkCobordism L₀ L₁) (T' : LinkCobordism M₀ M₁) (a b : ℝ)
    (ψ : ℝ ≃o ℝ) : Prop where
  /-- The old time depends smoothly on the new one. -/
  contDiff_symm : ContDiff ℝ ∞ ψ.symm
  /-- Between the ends it has a positive speed. -/
  deriv_pos : ∀ t ∈ Ioo a b, 0 < deriv ψ.symm (ψ t)
  /-- The points are the same. -/
  mem_iff : ∀ x, ∀ t ∈ Icc a b, (x, ψ t) ∈ T'.carrier ↔ (x, t) ∈ T.carrier
  /-- So are the oriented slices. -/
  isSliceAt : ∀ t ∈ Icc a b, ∀ L, T.IsSliceAt t L → T'.IsSliceAt (ψ t) L

/-- A map of the time that carries points of one set to points of another, near a time, carries
its tangent vectors along. -/
theorem mem_tangentSpan_of_time {A B : Set SpaceTime} {θ : ℝ → ℝ} {c : ℝ} {p v : SpaceTime}
    (hθ : HasDerivAt θ c p.2) (h : ∀ᶠ t in 𝓝 p.2, ∀ x, (x, t) ∈ A → (x, θ t) ∈ B)
    (hv : v ∈ tangentSpan A p) : (v.1, c * v.2) ∈ tangentSpan B (p.1, θ p.2) := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 h
  have hO : IsOpen {q : SpaceTime | q.2 ∈ U} := hUo.preimage continuous_snd
  rw [tangentSpan_congr_open (B := A ∩ {q : SpaceTime | q.2 ∈ U}) hO hpU (by
    rw [inter_assoc, inter_self])] at hv
  have hd : HasFDerivAt (fun q : SpaceTime => ((q.1, θ q.2) : SpaceTime))
      ((ContinuousLinearMap.fst ℝ _ ℝ).prod (c • ContinuousLinearMap.snd ℝ _ ℝ)) p :=
    hasFDerivAt_fst.prodMk (hθ.comp_hasFDerivAt p hasFDerivAt_snd)
  have := tangentSpan_le_comap (T := B) hd.hasFDerivWithinAt
    (fun q hq => hU q.2 hq.2 q.1 hq.1) hv
  simpa [tangentSpan] using this

/-- The Hessian of a function at a point where it is stationary stays injective under a change of
the values with a speed that is not nought. -/
theorem injective_hessian_comp {g : ℝ × ℝ → ℝ} {θ : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hθ : ContDiffAt ℝ ∞ θ (g 0)) (h0 : fderiv ℝ g 0 = 0) (hc : deriv θ (g 0) ≠ 0)
    (H : Function.Injective (fderiv ℝ (fderiv ℝ g) 0)) :
    Function.Injective (fderiv ℝ (fderiv ℝ fun y => θ (g y)) 0) := by
  have hev : (fderiv ℝ fun y => θ (g y)) =ᶠ[𝓝 0] fun y => deriv θ (g y) • fderiv ℝ g y := by
    have h1 : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), ContDiffAt ℝ 1 g y :=
      (hg.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
    have h2 : ∀ᶠ t in 𝓝 (g 0), ContDiffAt ℝ 1 θ t :=
      (hθ.of_le (WithTop.coe_le_coe.2 le_top)).eventually (by simp)
    filter_upwards [h1, hg.continuousAt.eventually h2] with y hy hy'
    exact ((hy'.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt y
      (hy.differentiableAt (by simp)).hasFDerivAt).fderiv
  have hd : DifferentiableAt ℝ (fun y => deriv θ (g y)) 0 :=
    ((hθ.derivWithin (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)).comp 0
      (hg.differentiableAt (by simp))
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt (by simp)
  have hsmul : HasFDerivAt (fun y => deriv θ (g y) • fderiv ℝ g y) _ 0 :=
    hd.hasFDerivAt.smul hd2.hasFDerivAt
  rw [hev.fderiv_eq, hsmul.fderiv]
  intro u v huv
  refine H (smul_right_injective _ hc ?_)
  simpa [h0] using huv

namespace AgreesAlong

variable (h : AgreesAlong T T' a b ψ)

include h

/-- A change of time serves each shorter stretch. -/
theorem mono {a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : AgreesAlong T T' a' b' ψ :=
  ⟨h.contDiff_symm, fun t ht => h.deriv_pos t (Ioo_subset_Ioo ha hb ht),
    fun x t ht => h.mem_iff x t (Icc_subset_Icc ha hb ht),
    fun t ht => h.isSliceAt t (Icc_subset_Icc ha hb ht)⟩

omit h in
/-- The old time of a time between the new ends. -/
theorem symm_mem {τ : ℝ} (hτ : τ ∈ Icc (ψ a) (ψ b)) : ψ.symm τ ∈ Icc a b :=
  ⟨(ψ.le_symm_apply).2 hτ.1, (ψ.symm_apply_le).2 hτ.2⟩

/-- The slices are those at the old times. -/
theorem slice_eq {τ : ℝ} (hτ : τ ∈ Icc (ψ a) (ψ b)) : T'.slice τ = T.slice (ψ.symm τ) := by
  ext x
  rw [slice, slice, mem_ofPred_eq, mem_ofPred_eq, ← h.mem_iff x _ (symm_mem hτ),
    ψ.apply_symm_apply]

/-- Between the ends the new time is a smooth function of the old one. -/
theorem contDiffAt {t : ℝ} (ht : t ∈ Ioo a b) : ContDiffAt ℝ ∞ ψ t := by
  set e := ψ.symm.toHomeomorph.toOpenPartialHomeomorph
  have hd := ((h.contDiff_symm.differentiable (by simp) (ψ t))).hasDerivAt
  exact e.contDiffAt_symm_deriv (h.deriv_pos t ht).ne' (mem_univ t) hd
    h.contDiff_symm.contDiffAt

/-- Between the ends the speed of the new time is not nought. -/
theorem hasDerivAt {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt ψ (deriv ψ.symm (ψ t))⁻¹ t :=
  HasDerivAt.of_local_left_inverse ψ.continuous.continuousAt
    ((h.contDiff_symm.differentiable (by simp) (ψ t))).hasDerivAt (h.deriv_pos t ht).ne'
    (Eventually.of_forall ψ.symm_apply_apply)

/-- Between the ends the critical points are the same. -/
theorem isCriticalPoint_iff {p : SpaceTime} (hp : p.2 ∈ Ioo a b) :
    T'.IsCriticalPoint (p.1, ψ p.2) ↔ T.IsCriticalPoint p := by
  have hc := h.deriv_pos _ hp
  refine and_congr (h.mem_iff p.1 p.2 (Ioo_subset_Icc_self hp)) ⟨fun H v hv => ?_, fun H v hv => ?_⟩
  · have := H _ (mem_tangentSpan_of_time (h.hasDerivAt hp) (by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with t ht x hx
      exact (h.mem_iff x t (Ioo_subset_Icc_self ht)).2 hx) hv)
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hc.ne')
  · have hn : ∀ᶠ t in 𝓝 (ψ p.2), ∀ x, (x, t) ∈ T'.carrier → (x, ψ.symm t) ∈ T.carrier := by
      filter_upwards [Ioo_mem_nhds (ψ.lt_iff_lt.2 hp.1) (ψ.lt_iff_lt.2 hp.2)] with t ht x hx
      rw [← h.mem_iff x _ (symm_mem (Ioo_subset_Icc_self ht)), ψ.apply_symm_apply]
      exact hx
    have := H _ (by
      simpa using mem_tangentSpan_of_time (p := (p.1, ψ p.2)) (A := T'.carrier)
        (h.contDiff_symm.differentiable (by simp) (ψ p.2)).hasDerivAt hn hv)
    exact (mul_eq_zero.1 this).resolve_left hc.ne'

/-- A critical point that is no extremum of the time stays none. -/
theorem not_isLocalExtrOn {p : SpaceTime} (hp : p.2 ∈ Ioo a b)
    (H : ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T.carrier p) :
    ¬ IsLocalExtrOn (fun q : SpaceTime => q.2) T'.carrier (p.1, ψ p.2) := by
  intro h'
  refine H ?_
  have ht : Tendsto (fun q : SpaceTime => ((q.1, ψ q.2) : SpaceTime)) (𝓝[T.carrier] p)
      (𝓝[T'.carrier] (p.1, ψ p.2)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.prodMk
      (ψ.continuous.comp continuous_snd)).tendsto p).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hp)] with q hq hq'
    exact (h.mem_iff _ _ (Ioo_subset_Icc_self hq')).2 hq
  rcases h' with h' | h'
  · exact .inl ((ht.eventually h').mono fun q hq => ψ.le_iff_le.1 hq)
  · exact .inr ((ht.eventually h').mono fun q hq => ψ.le_iff_le.1 hq)

/-- A single critical point stays one, and the only one between the ends. -/
theorem hasOneCriticalPointOver (hab : a ≤ b) (ha : T.IsSliceAt a L) (hb : T.IsSliceAt b L')
    {centre : ℝ × ℝ} {radius : ℝ} (H : T.HasOneCriticalPointOver a b centre radius) :
    T'.HasOneCriticalPointOver (ψ a) (ψ b) centre radius := by
  obtain ⟨p, ⟨hc, -, f, hf, hfp, hinj, hfT, hhess⟩, hd, hpt, huniq⟩ := H
  have ha' := h.isSliceAt a (left_mem_Icc.2 hab) _ ha
  have hb' := h.isSliceAt b (right_mem_Icc.2 hab) _ hb
  have hp : p.2 ∈ Ioo a b :=
    ⟨hpt.1.lt_of_ne fun e => (e ▸ ha).not_isCriticalPoint hc,
      hpt.2.lt_of_ne fun e => (e ▸ hb).not_isCriticalPoint hc⟩
  have hc' := (h.isCriticalPoint_iff hp).2 hc
  have hslab := T'.mem_slab _ hc'.1
  have hint : ψ p.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨hslab.1.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (L := M₀)
      (show T'.IsSliceAt (ψ p.2) M₀ from (show (0 : ℝ) = ψ p.2 from e) ▸ T'.slice_zero) hc',
    hslab.2.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (L := M₁)
      (show T'.IsSliceAt (ψ p.2) M₁ from (show ψ p.2 = 1 from e).symm ▸ T'.slice_one) hc'⟩
  have hψ : ContDiffAt ℝ ∞ ψ (f 0).2 := by rw [hfp]; exact h.contDiffAt hp
  have hψ' : HasDerivAt ψ (deriv ψ.symm (ψ p.2))⁻¹ (f 0).2 := by rw [hfp]; exact h.hasDerivAt hp
  have hne := inv_ne_zero (h.deriv_pos _ hp).ne'
  have hev : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), f y ∈ T.carrier ∧ (f y).2 ∈ Ioo a b :=
    hfT.and (hf.continuousAt.snd.eventually (isOpen_Ioo.mem_nhds
      (show (f 0).2 ∈ Ioo a b by rw [hfp]; exact hp)))
  set g : ℝ × ℝ → SpaceTime := fun y => ((f y).1, ψ (f y).2)
  have hf' := (hf.differentiableAt (by simp)).hasFDerivAt
  -- the time is stationary on the surface
  have hstat : fderiv ℝ (fun y => (f y).2) 0 = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hline : HasDerivAt (fun r : ℝ => f (r • u)) (fderiv ℝ f 0 u) 0 := by
      have h1 : HasDerivAt (fun r : ℝ => r • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      exact hf'.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have ht : Tendsto (fun r : ℝ => r • u) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' 0 0 (by simp)
    have hmem := mem_tangentSpan_of_eventually hline (ht.eventually hfT)
    rw [zero_smul, hfp] at hmem
    rw [hf'.snd.fderiv]
    exact hc.2 _ hmem
  refine ⟨(p.1, ψ p.2), ⟨hc', hint, g, hf.fst.prodMk (hψ.comp 0 hf.snd), by simp [g, hfp], ?_, ?_,
    ?_⟩, hd, ⟨ψ.monotone hpt.1, ψ.monotone hpt.2⟩, fun q hq hqd hqt => ?_⟩
  · have hdg : ∀ u, fderiv ℝ g 0 u =
        ((fderiv ℝ f 0 u).1, (deriv ψ.symm (ψ p.2))⁻¹ * (fderiv ℝ f 0 u).2) := fun u => by
      have hg : HasFDerivAt g _ 0 := hf'.fst.prodMk (hψ'.comp_hasFDerivAt 0 hf'.snd)
      rw [hg.fderiv]
      simp
    intro u v huv
    rw [hdg, hdg, Prod.mk.injEq] at huv
    exact hinj (Prod.ext huv.1 (mul_left_cancel₀ hne huv.2))
  · exact hev.mono fun y hy => (h.mem_iff _ _ (Ioo_subset_Icc_self hy.2)).2 hy.1
  · exact injective_hessian_comp (θ := ψ) hf.snd hψ hstat (by rw [hψ'.deriv]; exact hne) hhess
  · obtain ⟨t, ht⟩ := ψ.surjective q.2
    have ht' : t ∈ Icc a b := by
      rw [← ht] at hqt
      exact ⟨ψ.le_iff_le.1 hqt.1, ψ.le_iff_le.1 hqt.2⟩
    have htI : t ∈ Ioo a b :=
      ⟨ht'.1.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (by rw [← ht, ← e]; exact ha') hq,
        ht'.2.lt_of_ne fun e => IsSliceAt.not_isCriticalPoint (by rw [← ht, e]; exact hb') hq⟩
    have hq' : T.IsCriticalPoint (q.1, t) :=
      (h.isCriticalPoint_iff (p := (q.1, t)) htI).1 (by rw [ht]; exact hq)
    rw [← huniq _ hq' hqd ht']
    exact Prod.ext rfl ht.symm

/-- A sweep moved to the other stretch. -/
def sweep (γ : T.Sweep a b L L') : T'.Sweep (ψ a) (ψ b) L L' where
  le := ψ.monotone γ.le
  link τ := γ.link (ψ.symm τ)
  component τ := γ.component (ψ.symm τ)
  final := γ.final
  start_eq i s := by
    have key : ∀ u, u = a → (γ.link u).curve (γ.component u i) s = L.curve i s := by
      rintro u rfl
      exact γ.start_eq i s
    exact key _ (ψ.symm_apply_apply a)
  final_eq i := by
    obtain ⟨r, hr⟩ := γ.final_eq i
    have key : ∀ u, u = b → ∀ s,
        L'.curve (γ.final i) (r.toFun s) = (γ.link u).curve (γ.component u i) s := by
      rintro u rfl
      exact hr
    exact ⟨r, key _ (ψ.symm_apply_apply b)⟩
  continuousOn i :=
    (γ.continuousOn i).comp (f := fun p : ℝ × ℝ => (ψ.symm p.1, p.2))
      ((ψ.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp => ⟨symm_mem hp.1, trivial⟩
  continuousOn_deriv i :=
    (γ.continuousOn_deriv i).comp (f := fun p : ℝ × ℝ => (ψ.symm p.1, p.2))
      ((ψ.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ hp => ⟨symm_mem hp.1, trivial⟩
  isSliceAt τ hτ := by
    simpa using h.isSliceAt _ (symm_mem hτ) _ (γ.isSliceAt _ (symm_mem hτ))

/-- An isotopy over a region stays one. -/
theorem isLocalIsotopyPiece {U : Set (ℝ × ℝ)} (hp : T.IsLocalIsotopyPiece a b L L' U) :
    T'.IsLocalIsotopyPiece (ψ a) (ψ b) L L' U := by
  obtain ⟨hout, γ, hγ⟩ := hp
  exact ⟨hout, h.sweep γ, fun τ hτ => hγ _ (symm_mem hτ)⟩

variable {D D' : LinkDiagram} {V : D.Drawing L}

/-- An isotopy of the plane stays one. -/
theorem isPlanarIsotopyPiece {V' : D'.Drawing L'} {M : D.Relabelling D'}
    (hp : T.IsPlanarIsotopyPiece a b V V' M) : T'.IsPlanarIsotopyPiece (ψ a) (ψ b) V V' M := by
  obtain ⟨γ, W, hW, hF⟩ := hp
  refine ⟨h.sweep γ, fun τ => W (ψ.symm τ), fun c => ⟨?_, ?_, ?_⟩, fun k => ⟨?_, (hF k).2⟩⟩
  · exact (hW c).1.comp ψ.symm.continuous.continuousOn fun _ hτ => symm_mem hτ
  · have key : ∀ u, u = a → (W u).crossingPoint c = V.crossingPoint c := by
      rintro u rfl
      exact (hW c).2.1
    exact key _ (ψ.symm_apply_apply a)
  · have key : ∀ u, u = b → (W u).crossingPoint c = V'.crossingPoint (M.crossing c) := by
      rintro u rfl
      exact (hW c).2.2
    exact key _ (ψ.symm_apply_apply b)
  · exact fun τ hτ => (hF k).1 _ (symm_mem hτ)

/-- A handle stays one. -/
theorem isHandlePiece {centre : ℝ × ℝ} {radius : ℝ} {La Lb : Link} (hab : a ≤ b)
    (hsa : T.IsSliceAt a La) (hsb : T.IsSliceAt b Lb)
    (hp : T.IsHandlePiece a b L centre radius) :
    T'.IsHandlePiece (ψ a) (ψ b) L centre radius := by
  obtain ⟨hr, hout, ⟨g, hg, hgp⟩, ⟨e⟩, hone⟩ := hp
  have hmem : ∀ x, ∀ τ ∈ Icc (ψ a) (ψ b), ((x, τ) ∈ T'.carrier ↔ (x, ψ.symm τ) ∈ T.carrier) :=
    fun x τ hτ => by rw [← h.mem_iff x _ (symm_mem hτ), ψ.apply_symm_apply]
  refine ⟨hr, fun τ hτ => by rw [h.slice_eq hτ]; exact hout _ (symm_mem hτ),
    ⟨fun p => g (p.1, ψ.symm p.2), hg.comp (contDiff_fst.prodMk
      (h.contDiff_symm.comp contDiff_snd)), fun q hq => ?_⟩, ⟨?_⟩,
    h.hasOneCriticalPointOver hab hsa hsb hone⟩
  · exact hgp (q.1, ψ.symm q.2) ⟨(hmem _ _ hq.2.2).1 hq.1, hq.2.1, symm_mem hq.2.2⟩
  refine Homeomorph.trans ?_ e
  exact
    { toFun := fun q => ⟨(q.1.1, ψ.symm q.1.2), (hmem _ _ q.2.2.2).1 q.2.1, q.2.2.1,
        symm_mem q.2.2.2⟩
      invFun := fun q => ⟨(q.1.1, ψ q.1.2), (h.mem_iff q.1.1 _ q.2.2.2).2 q.2.1, q.2.2.1,
        ψ.monotone q.2.2.2.1, ψ.monotone q.2.2.2.2⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (ψ.apply_symm_apply q.1.2))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (ψ.symm_apply_apply q.1.2))
      continuous_toFun := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
        (ψ.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (ψ.continuous.comp (continuous_snd.comp continuous_subtype_val))) _ }

/-- A birth or a death stays one. -/
theorem isCirclePiece {V' : D.addCircle.Drawing L'} (hab : a ≤ b)
    (hp : T.IsCirclePiece a b V V') : T'.IsCirclePiece (ψ a) (ψ b) V V' := by
  obtain ⟨hs, centre, radius, hh, hrest⟩ := hp
  have ha := h.isSliceAt a (left_mem_Icc.2 hab)
  have hb := h.isSliceAt b (right_mem_Icc.2 hab)
  refine ⟨hs.imp (fun p => ⟨ha _ p.1, hb _ p.2⟩) fun p => ⟨ha _ p.1, hb _ p.2⟩, centre, radius,
    ?_, hrest⟩
  rcases hs with hs | hs
  exacts [h.isHandlePiece hab hs.1 hs.2 hh, h.isHandlePiece hab hs.1 hs.2 hh]

/-- A saddle stays one. -/
theorem isSaddlePiece {band : D.SaddleBand} {V' : (D.saddle band).Drawing L'} (hab : a ≤ b)
    (hp : T.IsSaddlePiece a b band V V') : T'.IsSaddlePiece (ψ a) (ψ b) band V V' := by
  obtain ⟨⟨hsa, hsb⟩, centre, radius, hh, hno, hag, hold, hnew, hext⟩ := hp
  have ha := h.isSliceAt a (left_mem_Icc.2 hab) _ hsa
  have hb := h.isSliceAt b (right_mem_Icc.2 hab) _ hsb
  refine ⟨⟨ha, hb⟩, centre, radius, h.isHandlePiece hab hsa hsb hh, hno, hag, hold, hnew,
    fun p hp hd ht => ?_⟩
  obtain ⟨t, htp⟩ := ψ.surjective p.2
  have ht' : t ∈ Ioo a b := by
    rw [← htp] at ht
    refine ⟨(ψ.le_iff_le.1 ht.1).lt_of_ne fun e => ?_, (ψ.le_iff_le.1 ht.2).lt_of_ne fun e => ?_⟩
    · exact IsSliceAt.not_isCriticalPoint (by rw [← htp, ← e]; exact ha) hp
    · exact IsSliceAt.not_isCriticalPoint (by rw [← htp, e]; exact hb) hp
  rw [show p = (p.1, ψ t) from Prod.ext rfl htp.symm] at hp ⊢
  exact h.not_isLocalExtrOn (p := (p.1, t)) ht' (hext (p.1, t)
    ((h.isCriticalPoint_iff (p := (p.1, t)) ht').1 hp) hd (Ioo_subset_Icc_self ht'))

/-- A step swept out over one stretch is swept out over the other. -/
theorem isSweptOut {step : MovieStep D D'} {V' : D'.Drawing L'} (hab : a ≤ b)
    (hs : step.IsSweptOut T a b V V') : step.IsSweptOut T' (ψ a) (ψ b) V V' := by
  cases step with
  | relabel M => exact h.isPlanarIsotopyPiece hs
  | move m =>
    obtain ⟨c, r, hp, hd⟩ := hs
    exact ⟨c, r, h.isLocalIsotopyPiece hp, hd⟩
  | unmove m =>
    obtain ⟨c, r, hp, hd⟩ := hs
    exact ⟨c, r, h.isLocalIsotopyPiece hp, hd⟩
  | birth =>
    exact ⟨⟨h.isSliceAt a (left_mem_Icc.2 hab) _ hs.1.1,
      h.isSliceAt b (right_mem_Icc.2 hab) _ hs.1.2⟩, h.isCirclePiece hab hs.2⟩
  | death =>
    exact ⟨⟨h.isSliceAt a (left_mem_Icc.2 hab) _ hs.1.1,
      h.isSliceAt b (right_mem_Icc.2 hab) _ hs.1.2⟩, h.isCirclePiece hab hs.2⟩
  | saddle _ band => exact h.isSaddlePiece hab hs

end AgreesAlong

/-- The movie moved along a change of time, with the same drawings and steps. -/
def Movie.alongTime (T' : LinkCobordism M₀ M₁) (ψ : ℝ ≃o ℝ) {D : LinkDiagram} {V : D.Drawing L} :
    ∀ {D' : LinkDiagram} {L' : Link} {b : ℝ} {V' : D'.Drawing L'},
      Movie T a V b V' → AgreesAlong T T' a b ψ → Movie T' (ψ a) V (ψ b) V'
  | _, _, _, _, .nil _, _ => .nil _
  | _, _, _, _, .cons init step lt hs hw, h =>
    .cons (alongTime T' ψ init (h.mono le_rfl lt.le)) step (ψ.lt_iff_lt.2 lt)
      (h.isSliceAt _ ⟨init.le.trans lt.le, le_rfl⟩ _ hs)
      ((h.mono init.le le_rfl).isSweptOut lt.le hw)

end Published3.Links
