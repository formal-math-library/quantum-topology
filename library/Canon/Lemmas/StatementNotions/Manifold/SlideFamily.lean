/-
Smooth families of slides along embedded arcs.
-/
import Canon.Lemmas.StatementNotions.Manifold.ArcCoordinates
import Canon.Lemmas.StatementNotions.Manifold.InverseFamily

/-!
# Sliding along embedded arcs, with a parameter

For a smooth family of changes of parameter of disjoint embedded arcs in a closed manifold there
is a smooth family of diffeotopies which slide the arcs along themselves: at the parameter `t`
the slide of `Manifold.SlideAlongArc.slide` by the change of parameter at `t`.  The family is the
flow of one field on the product of the manifold with the parameters and the time, built from the
coordinates along the arcs.

## Main results

* `StatementNotions.exists_slide_family`: the family.
-/

open Set Filter Real
open Manifold.SlideAlongArc
open scoped Manifold ContDiff Topology

noncomputable section

namespace StatementNotions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In a family of maps with bijective derivatives at a point, all preserve the orientation there
if the one at `0` does. -/
private theorem preservesAt_family (o : Manifold.Orientation I M) {f : ℝ → M → M} {x : M}
    (h₁ : ∀ s, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun q : ℝ × M => f q.1 q.2) (s, x))
    (h₂ : ∀ s, Function.Bijective (mfderiv I I (f s) x))
    (h₃ : o.PreservesAt o (f 0) x) (s : ℝ) : o.PreservesAt o (f s) x := by
  let y : ℝ → M := fun s => f s x
  let L : ℝ → E →L[ℝ] E := fun s => mfderiv I I (f s) x
  let A : ℝ → E ≃ₗ[ℝ] E := fun s => LinearEquiv.ofBijective (L s : E →ₗ[ℝ] E) (h₂ s)
  let O : M → _root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun z => o.toFun z
  let m : (E ≃ₗ[ℝ] E) → (_root_.Orientation ℝ E (Fin (Module.finrank ℝ E)) ≃
      _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))) :=
    fun e => _root_.Orientation.map (Fin (Module.finrank ℝ E)) e
  have htr : ∀ (e e' : E ≃ₗ[ℝ] E) (z : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))),
      m (e.trans e') z = m e' (m e z) := by
    intro e e' z
    obtain ⟨v⟩ := z
    rfl
  have hid : ∀ (z : M) (v : E), tangentCoordChange I z z z v = v := fun z v =>
    tangentCoordChange_self (mem_extChartAt_source z)
  have hfin : finCongr (rfl : Module.finrank ℝ E = Module.finrank ℝ E) = Equiv.refl _ :=
    Equiv.ext fun _ => rfl
  have hre : ∀ (p : M) (z : _root_.Orientation ℝ (TangentSpace I p) (Fin (Module.finrank ℝ E))),
      _root_.Orientation.reindex ℝ (TangentSpace I p)
        (finCongr (rfl : Module.finrank ℝ E = Module.finrank ℝ E)) z = z := by
    intro p z
    rw [hfin, _root_.Orientation.reindex_refl, Equiv.refl_apply]
  have h0 : m (A 0) (O x) = O (y 0) := by
    obtain ⟨A₀, hA₀, hO₀⟩ := h₃
    have hA : A 0 = A₀ := LinearEquiv.ext fun v => (hA₀ v).symm
    rw [hA]
    have hO₁ := (hre (f 0 x) _).symm.trans hO₀
    exact hO₁
  have hloc : IsLocallyConstant fun s => (m (A s) (O x) = O (y s)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    have hc := (ContMDiffAt.mfderiv (m := 0) (n := 1) (fun s => f s) (fun _ : ℝ => x) (h₁ s₀)
      contMDiffAt_const (zero_add _).le).continuousAt
    have hp : Continuous (fun s : ℝ => (s, x)) := by fun_prop
    have hy : Tendsto y (𝓝 s₀) (𝓝 (y s₀)) := by
      have h := (h₁ s₀).continuousAt.tendsto.comp (hp.tendsto s₀)
      exact h
    have hsrc : ∀ᶠ s in 𝓝 s₀, y s ∈ (chartAt H (y s₀)).source :=
      hy.eventually ((chartAt H (y s₀)).open_source.mem_nhds (mem_chart_source H (y s₀)))
    let G : ℝ → E →L[ℝ] E := fun s => (tangentCoordChange I (y s) (y s₀) (y s)).comp (L s)
    have hG : ContinuousAt G s₀ := by
      refine ContinuousAt.congr hc ?_
      filter_upwards [hsrc] with s hs
      refine Eq.trans (inTangentCoordinates_eq (fun _ => x) y L (mem_chart_source H x) hs) ?_
      exact ContinuousLinearMap.ext fun v =>
        congrArg (fun w : E => tangentCoordChange I (y s) (y s₀) (y s) (L s w)) (hid x v)
    have hD : Continuous fun B : E →L[ℝ] E => B.det := ContinuousLinearMap.continuous_det
    have hdet := (hD.tendsto (G s₀)).comp hG.tendsto
    have h1 : 0 < LinearMap.det ((A s₀).symm : E →ₗ[ℝ] E) * (G s₀).det := by
      have h : (G s₀ : E →ₗ[ℝ] E) = (A s₀ : E →ₗ[ℝ] E) :=
        LinearMap.ext fun v => hid (y s₀) (L s₀ v)
      show 0 < LinearMap.det ((A s₀).symm : E →ₗ[ℝ] E) * LinearMap.det (G s₀ : E →ₗ[ℝ] E)
      rw [h, LinearEquiv.det_symm_mul_det]
      exact one_pos
    have hpos := (hdet.const_mul (LinearMap.det ((A s₀).symm : E →ₗ[ℝ] E))).eventually
      (lt_mem_nhds h1)
    filter_upwards [hy.eventually (o.locally_const (y s₀)), hpos] with s hB hs
    obtain ⟨B, hB, hBO⟩ := hB
    let B' : E ≃ₗ[ℝ] E := B
    have hB' : m B' (O (y s)) = O (y s₀) := hBO
    let C : E ≃ₗ[ℝ] E := ((A s).trans B').trans (A s₀).symm
    have hC : m C (O x) = O x := by
      refine (_root_.Orientation.map_eq_iff_det_pos (O x) C (Fintype.card_fin _)).2 ?_
      have h : (C : E →ₗ[ℝ] E) = ((A s₀).symm : E →ₗ[ℝ] E) ∘ₗ (G s : E →ₗ[ℝ] E) :=
        LinearMap.ext fun v => congrArg (⇑(A s₀).symm) (hB (L s v))
      rw [h, LinearMap.det_comp]
      exact hs
    have hCA : C.trans (A s₀) = (A s).trans B' :=
      LinearEquiv.ext fun v => (A s₀).apply_symm_apply (B' (A s v))
    have key : m B' (m (A s) (O x)) = m (A s₀) (O x) := by
      rw [← htr, ← hCA, htr, hC]
    exact propext ⟨fun h => (key.symm.trans (congrArg (⇑(m B')) h)).trans hB',
      fun h => (m B').injective (key.trans (Eq.trans h hB'.symm))⟩
  have h := hloc.apply_eq_of_preconnectedSpace 0 s
  exact ⟨A s, fun _ => rfl, (hre (f s x) _).trans (Eq.mp h h0)⟩

/-- **Slides along arcs, in families.**  A smooth family of changes of parameter of disjoint
embedded arcs is followed by a smooth family of diffeotopies sliding the arcs; its parameter runs
through `smoothTransition t`, so that only those in `[0, 1]` occur. -/
theorem exists_slide_family [CompactSpace M] {ι : Type*} [Fintype ι] {γ : ι → ℝ → M}
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (γ i) (Icc (-1) 1))
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) t ≠ 0)
    (hinj : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s)
    {ψ : ι → ℝ × ℝ → ℝ} (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hψ' : ∀ i t, IsReparam fun v => ψ i (t, v)) :
    ∃ D : ℝ → ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I ∞ (fun q : (ℝ × ℝ) × M => D q.1.1 q.1.2 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I ∞ (fun q : (ℝ × ℝ) × M => (D q.1.1 q.1.2).symm q.2) ∧
      (∀ t x, D t 0 x = x) ∧ (∀ (o : Manifold.Orientation I M) t s, o.Preserves o (D t s)) ∧
      ∀ i t s, ∀ v ∈ Icc (-1 : ℝ) 1, D t s (γ i v) =
        γ i (slide (fun v => ψ i (smoothTransition t, v)) (smoothTransition s) v) := by
  choose r hr hrγ using fun i => exists_arc_parameter (hγ i) (hd i)
    fun a ha b hb h => (hinj i i a ha b hb h).2
  choose V hV hVγ hVne using exists_arc_velocityField hγ hd hinj
  -- the forward slides, their inverses and their velocities
  let f : ι → (ℝ × ℝ) × ℝ → ℝ := fun i q =>
    slide (fun v => ψ i (q.1.1, v)) q.1.2 q.2
  have hψq : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => ψ i (q.1.1, q.2) := fun i =>
    (hψ i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hτ : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => smoothTransition q.1.2 :=
    smoothTransition.contDiff.comp (contDiff_snd.comp contDiff_fst)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i =>
    contDiff_snd.add (hτ.mul ((hψq i).sub contDiff_snd))
  choose w hw hwf using fun i => exists_contDiff_inverse_family (hf i)
    (fun p v hv => by
      rw [show (fun v => f i (p, v)) = slide (fun v => ψ i (p.1, v)) p.2 from rfl,
        (hasDerivAt_slide (hψ' i p.1).contDiff p.2 v).deriv]
      exact slide_deriv_pos ((hψ' i p.1).deriv_pos v hv) p.2)
    (fun p => by
      show slide (fun v => ψ i (p.1, v)) p.2 (-1) = -1
      simp [slide, (hψ' i p.1).left])
    fun p => by
      show slide (fun v => ψ i (p.1, v)) p.2 1 = 1
      simp [slide, (hψ' i p.1).right]
  let b : ι → (ℝ × ℝ) × ℝ → ℝ := fun i q =>
    deriv smoothTransition q.1.2 * (ψ i (q.1.1, w i q) - w i q)
  have hb : ∀ i, ContDiff ℝ ∞ (b i) := fun i =>
    ((contDiff_infty_iff_deriv.1 smoothTransition.contDiff).2.comp
        (contDiff_snd.comp contDiff_fst)).mul
      (((hψ i).comp ((contDiff_fst.comp contDiff_fst).prodMk (hw i))).sub (hw i))
  -- the field
  let J := I.prod 𝓘(ℝ, ℝ × ℝ)
  let N := M × (ℝ × ℝ)
  let V' : ι → M → E := fun i x => V i x
  let X : (q : N) → TangentSpace J q := fun q =>
    (∑ i, b i (q.2, r i q.1) • (((V i q.1 : E), ((0 : ℝ), (0 : ℝ))) : TangentSpace J q)) +
      (((0 : E), ((0 : ℝ), (1 : ℝ))) : TangentSpace J q)
  have hconst : ∀ c : ℝ × ℝ, ContMDiff J 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun q : N => (⟨q.2, c⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) := fun c =>
    ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ => c)).2 contDiff_const).comp
      contMDiff_snd
  have hX : ContMDiff J J.tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle J N)) := by
    refine ContMDiff.add_section (ContMDiff.sum_section fun i _ => ?_) ?_
    · refine ((hb i).contMDiff.comp (contMDiff_snd.prodMk_space ((hr i).comp contMDiff_fst))
        ).smul_section ?_
      exact contMDiff_equivTangentBundleProd_symm.comp
        (((hV i).comp contMDiff_fst).prodMk (hconst (0, 0)))
    · exact contMDiff_equivTangentBundleProd_symm.comp
        (((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst).prodMk
          (hconst (0, 1)))
  have hX2 : ∀ q : N, (X q : E × (ℝ × ℝ)).2 = (0, 1) := fun q => by
    show ((∑ i, b i (q.2, r i q.1) • (V' i q.1, ((0 : ℝ), (0 : ℝ)))) +
      ((0 : E), ((0 : ℝ), (1 : ℝ)))).2 = _
    simp [Prod.snd_sum]
  let v : (q : N) → TangentSpace J q := fun q => (cutoff q.2.1 * cutoff q.2.2) • X q
  have hcut : ContDiff ℝ ∞ cutoff :=
    (smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hv : ContMDiff J J.tangent ∞ (fun q => (⟨q, v q⟩ : TangentBundle J N)) :=
    (((hcut.comp contDiff_fst).mul (hcut.comp contDiff_snd)).contMDiff.comp
      contMDiff_snd).smul_section hX
  have hzero : ∀ x : ℝ, x ∉ Icc (-2 : ℝ) 3 → cutoff x = 0 := fun x hx => by
    rcases not_and_or.1 hx with h | h <;> rw [not_le] at h
    · rw [cutoff, smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [cutoff, smoothTransition.zero_of_nonpos (x := 3 - x) (by linarith), mul_zero]
  obtain ⟨Θ, hΘ, h0, hint, hadd, -, -, horbit⟩ := Manifold.exists_contMDiff_flow hv
    (K := (univ : Set M) ×ˢ (Icc (-2 : ℝ) 3 ×ˢ Icc (-2 : ℝ) 3))
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc))
    (fun q _ => BoundarylessManifold.isInteriorPoint) fun q hq => by
      rcases not_and_or.1 (fun h => hq ⟨trivial, h⟩) with h | h <;> simp [v, hzero _ h]
  -- the parameter stays, and the time runs at speed one
  have hparam : ∀ (q : N) (u : ℝ), (Θ u q).2.1 = q.2.1 := fun q u => by
    have hy : ∀ s, HasDerivAt (fun s => (Θ s q).2.1) 0 s := fun s => by
      have h := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (Θ s q).2).comp (Θ s q)
        (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ × ℝ)) (Θ s q))) |>.comp s (hint q s)
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (Θ s q).2.1) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ)) :=
        h.congr_mfderiv (ContinuousLinearMap.ext_ring (by
          show (1 : ℝ) * ((cutoff (Θ s q).2.1 * cutoff (Θ s q).2.2) *
            (X (Θ s q) : E × (ℝ × ℝ)).2.1) = (1 : ℝ) * (0 : ℝ)
          rw [hX2, mul_zero]))
      have h'' : HasFDerivAt (fun s => (Θ s q).2.1) ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : ℝ)) s :=
        hasMFDerivAt_iff_hasFDerivAt.1 h'
      exact h''.hasDerivAt.congr_deriv (by simp)
    rw [is_const_of_deriv_eq_zero (fun s => (hy s).differentiableAt) (fun s => (hy s).deriv) u 0,
      h0]
  have htime : ∀ (q : N) (u : ℝ), q.2.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (0 : ℝ) 1 →
      q.2.2 + u ∈ Icc (0 : ℝ) 1 → (Θ u q).2 = (q.2.1, q.2.2 + u) := by
    intro q u hT hq hqu
    refine Prod.ext (hparam q u) ?_
    have hy : ∀ s, HasDerivAt (fun s => (Θ s q).2.2) (cutoff (Θ s q).2.2) s := fun s => by
      have h := ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (Θ s q).2).comp (Θ s q)
        (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ, ℝ × ℝ)) (Θ s q))) |>.comp s (hint q s)
      have h' : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (Θ s q).2.2) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ s q).2.2)) :=
        h.congr_mfderiv (ContinuousLinearMap.ext_ring (by
          show (1 : ℝ) * ((cutoff (Θ s q).2.1 * cutoff (Θ s q).2.2) *
            (X (Θ s q) : E × (ℝ × ℝ)).2.2) = (1 : ℝ) * cutoff (Θ s q).2.2
          rw [hparam q s, cutoff_eq_one ⟨by linarith [hT.1], by linarith [hT.2]⟩, hX2, one_mul,
            mul_one]))
      have h'' : HasFDerivAt (fun s => (Θ s q).2.2)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (cutoff (Θ s q).2.2)) s := hasMFDerivAt_iff_hasFDerivAt.1 h'
      exact h''.hasDerivAt.congr_deriv (by simp)
    have h := eq_add_of_hasDerivAt_cutoff hy (t := u)
    simp only [h0] at h
    exact h hq hqu
  have hT : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  let p₀ : ℝ → ℝ × ℝ := fun t => (smoothTransition t, 0)
  let p₁ : ℝ → ℝ → ℝ × ℝ := fun t s => (smoothTransition t, smoothTransition s)
  have hsm : ∀ g : (ℝ × ℝ) × M → ℝ × N,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞ g →
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I ∞ fun q => (Θ (g q).1 (g q).2).1 :=
    fun g hg => contMDiff_fst.comp (hΘ.comp hg)
  have hp : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      fun q : (ℝ × ℝ) × M => smoothTransition q.1.2 :=
    (smoothTransition.contDiff.comp contDiff_snd).contMDiff.comp contMDiff_fst
  have hfwd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I ∞
      fun q : (ℝ × ℝ) × M => (Θ (smoothTransition q.1.2) (q.2, p₀ q.1.1)).1 :=
    hsm (fun q => (smoothTransition q.1.2, (q.2, p₀ q.1.1))) (hp.prodMk (contMDiff_snd.prodMk
      (((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_const).contMDiff.comp
        contMDiff_fst)))
  have hbwd : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) I ∞
      fun q : (ℝ × ℝ) × M => (Θ (-smoothTransition q.1.2) (q.2, p₁ q.1.1 q.1.2)).1 :=
    hsm (fun q => (-smoothTransition q.1.2, (q.2, p₁ q.1.1 q.1.2)))
      (((smoothTransition.contDiff.comp contDiff_snd).neg.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk (((smoothTransition.contDiff.comp contDiff_fst).prodMk
          (smoothTransition.contDiff.comp contDiff_snd)).contMDiff.comp contMDiff_fst)))
  have hleft : ∀ t s x, (Θ (-smoothTransition s)
      ((Θ (smoothTransition s) (x, p₀ t)).1, p₁ t s)).1 = x := by
    intro t s x
    have h := htime (x, p₀ t) (smoothTransition s) (hT t) ⟨le_rfl, zero_le_one⟩
      (by simpa [p₀] using hT s)
    have heq : ((Θ (smoothTransition s) (x, p₀ t)).1, p₁ t s) =
        Θ (smoothTransition s) (x, p₀ t) := Prod.ext rfl (by simp [h, p₀, p₁])
    rw [heq, ← hadd, neg_add_cancel, h0]
  have hright : ∀ t s x, (Θ (smoothTransition s)
      ((Θ (-smoothTransition s) (x, p₁ t s)).1, p₀ t)).1 = x := by
    intro t s x
    have h := htime (x, p₁ t s) (-smoothTransition s) (hT t) (hT s) (by simp [p₁])
    have heq : ((Θ (-smoothTransition s) (x, p₁ t s)).1, p₀ t) =
        Θ (-smoothTransition s) (x, p₁ t s) := Prod.ext rfl (by simp [h, p₀, p₁])
    rw [heq, ← hadd, add_neg_cancel, h0]
  let D : ℝ → ℝ → M ≃ₘ⟮I, I⟯ M := fun t s =>
    { toFun := fun x => (Θ (smoothTransition s) (x, p₀ t)).1
      invFun := fun x => (Θ (-smoothTransition s) (x, p₁ t s)).1
      left_inv := hleft t s
      right_inv := hright t s
      contMDiff_toFun := hfwd.comp (contMDiff_const (c := (t, s)).prodMk contMDiff_id)
      contMDiff_invFun := hbwd.comp (contMDiff_const (c := (t, s)).prodMk contMDiff_id) }
  have hD₀ : ∀ t x, D t 0 x = x := fun t x => by
    show (Θ (smoothTransition 0) (x, p₀ t)).1 = x
    rw [smoothTransition.zero_of_nonpos le_rfl, h0]
  refine ⟨D, hfwd, hbwd, hD₀, fun o t s x => ?_, fun i t τ u hu => ?_⟩
  · have h₁ : ∀ s, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I 1 (fun q : ℝ × M => D t q.1 q.2) (s, x) :=
      fun s => ((hfwd.comp (((contMDiff_const (c := t)).prodMk_space contMDiff_fst).prodMk
        contMDiff_snd)).of_le (by simp)).contMDiffAt
    have h₂ : ∀ s, Function.Bijective (mfderiv I I (D t s) x) := fun s =>
      (((D t s).isLocalDiffeomorph x).mfderivToContinuousLinearEquiv
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)).bijective
    have h₃ : o.Preserves o (D t 0) := by
      rw [show D t 0 = Diffeomorph.refl I M ∞ from Diffeomorph.ext (hD₀ t)]
      exact Manifold.Orientation.preserves_diffeomorph_refl o
    exact preservesAt_family o (f := fun s => D t s) h₁ h₂ (h₃ x) s
  · set T := smoothTransition t with hTdef
    set φ : ℝ → ℝ := fun v => ψ i (T, v) with hφ
    have hmem : ∀ s, slide φ s u ∈ Icc (-1 : ℝ) 1 := fun s => (hψ' i T).slide_mem s hu
    have hcurve : IsMIntegralCurveOn (fun s => ((γ i (slide φ s u), (T, s)) : N)) v
        (Ioo (-1 : ℝ) 2) := by
      intro s hs
      have hslide : HasDerivAt (fun s => slide φ s u)
          (deriv smoothTransition s * (φ u - u)) s :=
        ((((smoothTransition.contDiff (n := ⊤))).differentiable (by simp) s).hasDerivAt.mul_const
          (φ u - u)).const_add u
      have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => γ i (slide φ s u)) s
          ((mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) (slide φ s u)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv smoothTransition s * (φ u - u)))) := by
        rw [← hasMFDerivWithinAt_univ]
        exact HasMFDerivWithinAt.comp (u := Icc (-1 : ℝ) 1) (s := univ) s
          (((hγ i) _ (hmem s)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
          (hasMFDerivAt_iff_hasFDerivAt.2 hslide.hasFDerivAt).hasMFDerivWithinAt
          fun σ _ => hmem σ
      have h₂ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((T, s) : ℝ × ℝ)) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight (((0 : ℝ), (1 : ℝ)) : ℝ × ℝ)) :=
        hasMFDerivAt_iff_hasFDerivAt.2
          ((hasDerivAt_const s T).prodMk (hasDerivAt_id s)).hasFDerivAt
      refine HasMFDerivAt.hasMFDerivWithinAt ((h₁.prodMk h₂).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_))
      have hw' : w i ((T, s), slide φ s u) = u := hwf i (T, s) u hu
      have hXv : (X (γ i (slide φ s u), (T, s)) : E × (ℝ × ℝ)) =
          ((deriv smoothTransition s * (φ u - u)) • (mfderivWithin 𝓘(ℝ, ℝ) I (γ i)
            (Icc (-1) 1) (slide φ s u) (1 : ℝ) : E), ((0 : ℝ), (1 : ℝ))) := by
        show (∑ j, b j ((T, s), r j (γ i (slide φ s u))) •
          (V' j (γ i (slide φ s u)), ((0 : ℝ), (0 : ℝ)))) +
            ((0 : E), ((0 : ℝ), (1 : ℝ))) = _
        rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [show V' j (γ i (slide φ s u)) = 0 from hVne j i hj.symm _ (hmem s)]
          simp) (by simp), hrγ i _ (hmem s), show V' i (γ i (slide φ s u)) =
            (mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) (slide φ s u) (1 : ℝ) : E) from
            hVγ i _ (hmem s)]
        simp only [b, hw']
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · exact add_zero _
        · show deriv smoothTransition s * (ψ i (T, u) - u) * 0 + 0 = 0
          simp
        · show deriv smoothTransition s * (ψ i (T, u) - u) * 0 + 1 = 1
          simp
      have hc : cutoff T * cutoff s = 1 := by
        rw [cutoff_eq_one ⟨by linarith [(hT t).1], by linarith [(hT t).2]⟩,
          cutoff_eq_one ⟨hs.1.le, hs.2.le⟩, one_mul]
      set c := deriv smoothTransition s * (φ u - u)
      set L : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) I (γ i) (Icc (-1) 1) (slide φ s u)
      show (L ((1 : ℝ) • c), (1 : ℝ) • (((0 : ℝ), (1 : ℝ)))) =
        (1 : ℝ) • ((cutoff T * cutoff s) • (X (γ i (slide φ s u), (T, s)) : E × (ℝ × ℝ)))
      rw [hXv, hc]
      simp only [one_smul]
      refine Prod.ext ?_ (one_smul ℝ _).symm
      show L c = (1 : ℝ) • c • L 1
      rw [one_smul]
      rw [← map_smul, smul_eq_mul, mul_one]
    have h := horbit _ (-1) 2 ⟨by norm_num, by norm_num⟩ hcurve (smoothTransition τ)
      ⟨by linarith [(hT τ).1], by linarith [(hT τ).2]⟩
    simp only [slide_zero] at h
    show (Θ (smoothTransition τ) (γ i u, p₀ t)).1 = _
    rw [← h]

end StatementNotions
