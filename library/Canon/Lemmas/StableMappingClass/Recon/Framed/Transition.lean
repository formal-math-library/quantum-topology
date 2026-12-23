/-
The transition between a framed family and a chart of the space of framed curves is holomorphic.
-/
import Canon.Lemmas.StableMappingClass.Recon.Framed.CauchyExtension
import Canon.Lemmas.StableMappingClass.Recon.Framed.GoodPoints
import Canon.Lemmas.StableMappingClass.Recon.Framed.Transition.PointLift

/-!
# Holomorphic transition of framed charts

Near a parameter of a framed family whose framed curve is in a chart of another one, the family
maps to the chart by a holomorphic map of parameters, covered by a map of total spaces carrying
each curve to the isomorphic one, holomorphic too: at points fixed by no automorphism by lifting
both families, with the point as one more mark, into a slice, and at the others by Cauchy's
formula on circles that avoid them.

## Main results

* `StableMappingClass.Recon.exists_transition`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d : ℕ} {B B' : BallFamilyData g n d} {v : Framing B} {v' : Framing B'}
  {t₀ : Fin n → ℂˣ} {W' : Set (BallBase d × (Fin n → ℂˣ))} {U : Set (BallBase d)}
  {σ : BallBase d → BallBase d × (Fin n → ℂˣ)} {L : B.total → B'.total}

/-- A change of parameters over `U` into `W'`, covered by `L` through the isomorphisms of the
framed curves. -/
def IsTransition (v : Framing B) (v' : Framing B') (t₀ : Fin n → ℂˣ)
    (W' : Set (BallBase d × (Fin n → ℂˣ))) (U : Set (BallBase d))
    (σ : BallBase d → BallBase d × (Fin n → ℂˣ)) (L : B.total → B'.total) : Prop :=
  IsOpen U ∧ ∀ b ∈ U, σ b ∈ W' ∧ ContinuousAt σ b ∧
    (∀ z, ContinuousAt L (B.incl b z)) ∧
    ∃ e : RiemannSurface.Biholomorph (B.curve b).carrier (B'.curve (σ b).1).carrier,
      IsFramedIso ((v.scale t₀).framedCurve b) ((v'.scale (σ b).2).framedCurve (σ b).1) e ∧
        ∀ z, B'.incl (σ b).1 (e.toEquiv z) = L (B.incl b z)

/-- **The transition is continuous**, the target being charted. -/
theorem exists_isTransition (hn : 0 < n) (hg : 2 < 2 * g + n) (v : Framing B) (v' : Framing B')
    {W' : Set (BallBase d × (Fin n → ℂˣ))}
    (hemb : IsOpenEmbedding (W'.domRestrict fun q => q.2 • v'.classMap q.1))
    {q q' : BallBase d × (Fin n → ℂˣ)} (hq' : q' ∈ W')
    (h : q.2 • v.classMap q.1 = q'.2 • v'.classMap q'.1) :
    ∃ U σ L, q.1 ∈ U ∧ IsTransition v v' q.2 W' U σ L := by
  classical
  set f := W'.domRestrict fun p => p.2 • v'.classMap p.1
  have : Nonempty W' := ⟨⟨q', hq'⟩⟩
  have hF : Continuous fun b => q.2 • v.classMap b :=
    (FramedModuli.continuous_classMap (v.scale q.2)).congr fun b => v.classMap_scale q.2 b
  set U : Set (BallBase d) := (fun b => q.2 • v.classMap b) ⁻¹' range f
  have hU : IsOpen U := hemb.isOpen_range.preimage hF
  set P := hemb.toOpenPartialHomeomorph f
  set σ : BallBase d → BallBase d × (Fin n → ℂˣ) := fun b => (P.symm (q.2 • v.classMap b)).1
  have hPt : P.target = range f := hemb.toOpenPartialHomeomorph_target f
  have hσc : ∀ b ∈ U, ContinuousAt σ b := fun b hb =>
    continuous_subtype_val.continuousAt.comp ((P.continuousAt_symm (hPt ▸ hb)).comp
      hF.continuousAt)
  have hσ : ∀ b ∈ U, (σ b).2 • v'.classMap (σ b).1 = q.2 • v.classMap b := fun b hb =>
    (P.right_inv (hPt ▸ hb) : f (P.symm (q.2 • v.classMap b)) = _)
  have hiso : ∀ b ∈ U, ∃ e : RiemannSurface.Biholomorph (B.curve b).carrier
      (B'.curve (σ b).1).carrier,
      IsFramedIso ((v.scale q.2).framedCurve b) ((v'.scale (σ b).2).framedCurve (σ b).1) e :=
    fun b hb => FramedModuli.mk_eq_mk_iff.1 (hσ b hb).symm
  choose e he using hiso
  obtain ⟨y₀⟩ : Nonempty B'.total := ⟨B'.incl q'.1 ((B'.curve q'.1).mark ⟨0, hn⟩)⟩
  set L : B.total → B'.total := fun y =>
    if hy : ∃ (b : BallBase d) (_ : b ∈ U) (z : (B.curve b).carrier), B.incl b z = y then
      B'.incl (σ hy.choose).1
        ((e _ hy.choose_spec.choose).toEquiv hy.choose_spec.choose_spec.choose)
    else y₀
  have hL : ∀ b (hb : b ∈ U) z, L (B.incl b z) = B'.incl (σ b).1 ((e b hb).toEquiv z) := by
    intro b hb z
    have hy : ∃ (b' : BallBase d) (_ : b' ∈ U) (z' : (B.curve b').carrier),
        B.incl b' z' = B.incl b z := ⟨b, hb, z, rfl⟩
    have key : ∀ b' (hb' : b' ∈ U) z', B.incl b' z' = B.incl b z →
        B'.incl (σ b').1 ((e b' hb').toEquiv z') = B'.incl (σ b).1 ((e b hb).toEquiv z) := by
      intro b' hb' z' heq
      obtain rfl : b' = b := Subtype.ext (by rw [← B.proj_incl b' z', heq, B.proj_incl])
      obtain rfl : z' = z := (B.isFibre_incl b').2.1 heq
      rfl
    simp only [L, dif_pos hy]
    exact key _ _ _ hy.choose_spec.choose_spec.choose_spec
  refine ⟨U, σ, L, show q.2 • v.classMap q.1 ∈ range f from ⟨⟨q', hq'⟩, h.symm⟩, hU,
    fun b hb => ⟨(P.symm _).2, hσc b hb, fun z => ?_, e b hb, he b hb,
      fun z => (hL b hb z).symm⟩⟩
  have : (𝓝 (B.incl b z)).IsCountablyGenerated := by
    rw [← (chartAt (Fin (d + 1) → ℂ) (B.incl b z)).symm_map_nhds_eq (mem_chart_source _ _)]
    infer_instance
  refine tendsto_iff_seq_tendsto.2 fun y hy => ?_
  let bk : ℕ → BallBase d := fun k => ⟨B.proj (y k), B.range_proj (mem_range_self _)⟩
  choose zk hzk using fun k =>
    (B.isFibre_incl (bk k)).2.2.2.1.superset (rfl : B.proj (y k) = (bk k : Fin d → ℂ))
  have hbk : Tendsto bk atTop (𝓝 b) :=
    B.tendsto_param (x := zk) (x₀ := z) (by simpa only [hzk] using hy)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hbk.eventually_mem (hU.mem_nhds hb))
  refine (tendsto_add_atTop_iff_nat K).1 fun V hV => ?_
  rw [hL b hb z] at hV
  obtain ⟨N, hN, hev⟩ := tendsToMap_of_isFramedIso v v' hn hg
    (b := fun k => bk (k + K)) (b' := fun k => (σ (bk (k + K))).1)
    (t := fun _ => q.2) (t' := fun k => (σ (bk (k + K))).2)
    (hbk.comp (tendsto_add_atTop_nat K))
    ((continuous_fst.continuousAt.comp (hσc b hb)).tendsto.comp
      (hbk.comp (tendsto_add_atTop_nat K)))
    tendsto_const_nhds
    ((continuous_snd.continuousAt.comp (hσc b hb)).tendsto.comp
      (hbk.comp (tendsto_add_atTop_nat K)))
    (fun k => e _ (hK (k + K) (Nat.le_add_left K k))) (fun k => he _ _) (he b hb) z V hV
  rw [mem_map]
  filter_upwards [hev, (hy.comp (tendsto_add_atTop_nat K)).eventually_mem hN] with k hk hkN
  change L (y (k + K)) ∈ V
  rw [← hzk (k + K), hL _ (hK (k + K) (Nat.le_add_left K k))]
  exact hk _ (by rw [hzk]; exact hkN)

/-- **At a point in general position the transition is holomorphic.** -/
theorem IsTransition.eventually_mdifferentiableAt (h : IsTransition v v' t₀ W' U σ L)
    (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g (n + 1) (d + 1)) (hW : IsOpen W')
    (hinj : InjOn (fun p => p.2 • v'.classMap p.1) W') {b : BallBase d} (hb : b ∈ U)
    {x : (B.curve b).carrier} (hx : x ∉ range (B.curve b).mark)
    (hfix : ∀ e, IsNodalIso (B.curve b) (B.curve b) e → e.toEquiv x = x → ∀ y, e.toEquiv y = y) :
    ∀ᶠ y in 𝓝 (B.incl b x),
      MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L y := by
  obtain ⟨hUo, hU⟩ := h
  obtain ⟨hσW, -, hLc, e, he, heL⟩ := hU b hb
  have hnod : IsNodalIso (B.curve b) (B'.curve (σ b).1) e := he.1
  obtain ⟨x', hx'e⟩ : ∃ x', e.toEquiv x = x' := ⟨_, rfl⟩
  have hx' : x' ∉ range (B'.curve (σ b).1).mark := fun ⟨j, hj⟩ =>
    hx ⟨j, e.toEquiv.injective ((hnod.2 j).symm.trans (hj.trans hx'e.symm))⟩
  have hfix' : ∀ f, IsNodalIso (B'.curve (σ b).1) (B'.curve (σ b).1) f → f.toEquiv x' = x' →
      ∀ y, f.toEquiv y = y := fun f hf hfx y => by
    have hc : e.toEquiv.symm (f.toEquiv (e.toEquiv (e.toEquiv.symm y))) = e.toEquiv.symm y :=
      hfix (biholTrans (biholTrans e f) (biholSymm e)) ((hnod.trans hf).trans hnod.symm)
        (by
          change e.toEquiv.symm (f.toEquiv (e.toEquiv x)) = x
          rw [hx'e, hfx, ← hx'e, Equiv.symm_apply_apply]) _
    rw [Equiv.apply_symm_apply] at hc
    exact e.toEquiv.symm.injective hc
  -- the slice at the curve with the point
  obtain ⟨S, hSC⟩ := hS (extraMark (B.curve b) (B.nodes_eq b) x hx) (B.nodes_eq b)
  obtain ⟨V, hV, hVinj⟩ := hSC.exists_injOn_mk (fun f hf y => by
    obtain ⟨c, hc⟩ := hSC.centre
    have hf' : IsNodalIso (extraMark (B.curve b) (B.nodes_eq b) x hx)
        (extraMark (B.curve b) (B.nodes_eq b) x hx)
        (biholTrans (biholTrans (biholSymm c) f) c) := (hc.symm.trans hf).trans hc
    have hcast : IsNodalIso (B.curve b) (B.curve b) (biholTrans (biholTrans (biholSymm c) f) c) :=
      isNodalIso_of_equiv (Equiv.refl _) (fun k => (Fin.cast (B.nodes_eq b) k).elim0)
        fun j => by simpa [extraMark] using hf'.2 j.castSucc
    have hid : c.toEquiv (f.toEquiv (c.toEquiv.symm (c.toEquiv y))) = c.toEquiv y :=
      hfix _ hcast (by simpa [extraMark, eq_comm] using hf'.2 (Fin.last n)) _
    rw [Equiv.symm_apply_apply] at hid
    exact c.toEquiv.injective hid)
  obtain ⟨Θ, ψ, hmem, hΘd, -, hψd, hψ0, hlift⟩ := B.exists_pointLift hSC b hx rfl
  obtain ⟨Θ', ψ', hmem', hΘ'd, hΘ'd', hψ'd, hψ'0, hlift'⟩ := B'.exists_pointLift hSC (σ b).1 hx'
    (mk_extraMark_eq (B.nodes_eq b) (B'.nodes_eq _) (hx := hx) (hy := hx') hnod hx'e).symm
  obtain ⟨O, hOt, hO, hO0, hOinj⟩ :=
    v'.exists_injOn_pointLift hn hg hW hinj hσW hfix' hmem' hlift'
  obtain ⟨i, hid, hio, hi⟩ := exists_differentiableOn_inverse hO (hψ'd.mono hOt) hOinj
  have hL0 : L (B.incl b x) = B'.incl (σ b).1 x' := by rw [← heL x, hx'e]
  set V₀ : Set (Fin (d + 1) → ℂ) := Subtype.val '' V
  have hV₀ : V₀ ∈ 𝓝 (0 : Fin (d + 1) → ℂ) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hV
  have hc1 : ContinuousAt (fun y => ψ (Θ y)) (B.incl b x) :=
    (hψd.continuousOn.continuousAt (Θ.open_target.mem_nhds (Θ.map_source hmem))).comp
      (Θ.continuousAt hmem)
  have hc2 : ContinuousAt (fun y => Θ' (L y)) (B.incl b x) :=
    (Θ'.continuousAt (hL0 ▸ hmem')).comp (hLc x)
  have hc3 : ContinuousAt (fun y => ψ' (Θ' (L y))) (B.incl b x) :=
    (hψ'd.continuousOn.continuousAt (Θ'.open_target.mem_nhds
      (by rw [hL0]; exact Θ'.map_source hmem'))).comp hc2
  have hUp : IsOpen (B.proj ⁻¹' (Subtype.val '' U)) :=
    (isOpen_ball.isOpenMap_subtype_val U hUo).preimage B.continuous_proj
  have hnear : ∀ᶠ y in 𝓝 (B.incl b x), y ∈ Θ.source ∧ L y ∈ Θ'.source ∧ Θ' (L y) ∈ O ∧
      ψ (Θ y) ∈ V₀ ∧ ψ' (Θ' (L y)) ∈ V₀ ∧ B.proj y ∈ Subtype.val '' U :=
    (Θ.open_source.eventually_mem hmem).and (((hLc x).eventually_mem
      (Θ'.open_source.mem_nhds (hL0 ▸ hmem'))).and ((hc2.eventually_mem
        (hO.mem_nhds (by rw [hL0]; exact hO0))).and ((hc1.eventually_mem
          (by rw [hψ0]; exact hV₀)).and ((hc3.eventually_mem
            (by rw [hL0, hψ'0]; exact hV₀)).and
              (hUp.eventually_mem (show B.proj (B.incl b x) ∈ Subtype.val '' U from
                ⟨b, hb, (B.proj_incl b x).symm⟩))))))
  -- the two lifts agree
  have heq : ∀ᶠ y in 𝓝 (B.incl b x), y ∈ Θ.source ∧ ψ (Θ y) ∈ ψ' '' O ∧
      L y = Θ'.symm (i (ψ (Θ y))) := by
    filter_upwards [hnear] with y hy
    obtain ⟨hyΘ, hyΘ', hyO, hyV, hyV', hyU⟩ := hy
    obtain ⟨b₁, x₁, hx₁, hc₁, hi₁, hm₁⟩ := hlift y hyΘ
    obtain ⟨b₂, x₂, hx₂, hc₂, hi₂, hm₂⟩ := hlift' (L y) hyΘ'
    obtain ⟨b₁', hb₁, hbeq⟩ := hyU
    obtain rfl : b₁' = b₁ := Subtype.ext (by rw [hbeq, ← hi₁, B.proj_incl])
    obtain ⟨-, -, -, e₁, he₁, he₁L⟩ := hU _ hb₁
    have h12 : B'.incl (σ b₁').1 (e₁.toEquiv x₁) = B'.incl b₂ x₂ := by rw [he₁L, hi₁, hi₂]
    obtain rfl : (σ b₁').1 = b₂ := Subtype.ext (by
      rw [← B'.proj_incl _ (e₁.toEquiv x₁), h12, B'.proj_incl])
    obtain rfl : e₁.toEquiv x₁ = x₂ := (B'.isFibre_incl _).2.1 h12
    obtain ⟨c₁, hc₁V, hc₁e⟩ := hyV
    obtain ⟨c₂, hc₂V, hc₂e⟩ := hyV'
    have hψeq : ψ (Θ y) = ψ' (Θ' (L y)) := by
      rw [← hc₁e, ← hc₂e]
      refine congrArg Subtype.val (hVinj hc₁V hc₂V ?_)
      refine ((congrArg (fun c => StableNodalCurve.Moduli.mk (S.curve c))
        (Subtype.ext hc₁e : c₁ = ⟨_, hc₁⟩)).trans hm₁).trans ?_
      refine Eq.trans ?_ (hm₂.symm.trans (congrArg (fun c => StableNodalCurve.Moduli.mk (S.curve c))
        (Subtype.ext hc₂e.symm : ⟨_, hc₂⟩ = c₂)))
      exact mk_extraMark_eq _ _ he₁.1 rfl
    exact ⟨hyΘ, hψeq ▸ mem_image_of_mem ψ' hyO, by rw [hψeq, hi _ hyO, Θ'.left_inv hyΘ']⟩
  filter_upwards [eventually_eventually_nhds.2 heq] with y hy
  obtain ⟨hyΘ, hyO, -⟩ := hy.self_of_nhds
  obtain ⟨p, hp, hpe⟩ := hyO
  have hd : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (fun y => ψ (Θ y)) y :=
    ((hψd.differentiableAt (Θ.open_target.mem_nhds (Θ.map_source hyΘ))).mdifferentiableAt).comp y
      (hΘd.mdifferentiableAt (Θ.open_source.mem_nhds hyΘ))
  have hi' : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (fun y => i (ψ (Θ y))) y :=
    ((hid.differentiableAt (hio.mem_nhds (hpe ▸ mem_image_of_mem ψ' hp))).mdifferentiableAt).comp y
      hd
  refine MDifferentiableAt.congr_of_eventuallyEq
    ((hΘ'd'.mdifferentiableAt (Θ'.open_target.mem_nhds ?_)).comp y hi')
    (hy.mono fun y' hy' => hy'.2.2)
  show i (ψ (Θ y)) ∈ Θ'.target
  rw [← hpe, hi p hp]
  exact hOt hp

/-- **The transition is holomorphic at every point**, by Cauchy's formula. -/
theorem IsTransition.mdifferentiableAt (h : IsTransition v v' t₀ W' U σ L)
    (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g (n + 1) (d + 1)) (hW : IsOpen W')
    (hinj : InjOn (fun p => p.2 • v'.classMap p.1) W') {b : BallBase d} (hb : b ∈ U)
    (x : (B.curve b).carrier) :
    MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L (B.incl b x) := by
  have hgen := fun (b' : BallBase d) (hb' : b' ∈ U) (z : (B.curve b').carrier) =>
    h.eventually_mdifferentiableAt hn hg hS hW hinj (x := z) hb'
  obtain ⟨hUo, hU⟩ := h
  obtain ⟨-, -, hLc, e, he, heL⟩ := hU b hb
  obtain ⟨F, hF, hmarks, hFfix⟩ := exists_finite_forall_fixed hg (B.nodes_eq b)
  obtain ⟨Φ, ψ, hd, hd', hmem, hΦ0, hψ⟩ := B.exists_fibreCharts b x
  obtain ⟨Φ', ψ', hd₂, hd₂', hmem', -, -⟩ := B'.exists_fibreCharts (σ b).1 (e.toEquiv x)
  rw [heL] at hmem'
  have h0t : ((0 : ℂ), (0 : Fin d → ℂ)) ∈ Φ.target := hΦ0 ▸ Φ.map_source hmem
  have hsymm0 : Φ.symm (0, 0) = B.incl b x := by rw [← hΦ0, Φ.left_inv hmem]
  set U₁ : Set (Fin d → ℂ) := (fun w => w + (b : Fin d → ℂ)) ⁻¹' (Subtype.val '' U)
  have hU₁ : IsOpen U₁ := (isOpen_ball.isOpenMap_subtype_val U hUo).preimage (by fun_prop)
  have hU₁0 : (0 : Fin d → ℂ) ∈ U₁ := ⟨b, hb, (zero_add _).symm⟩
  -- a point of the coordinates over `U₁` is a point of a fibre
  have hfib : ∀ p : ℂ × (Fin d → ℂ), p ∈ Φ.target → p.2 ∈ U₁ →
      ∃ b' ∈ U, p.2 = (b' : Fin d → ℂ) - b ∧ p.1 ∈ (ψ b').target ∧
        Φ.symm p = B.incl b' ((ψ b').symm p.1) := by
    rintro ⟨z, w⟩ hp ⟨b', hb', hbw⟩
    obtain rfl : w = (b' : Fin d → ℂ) - b := eq_sub_of_add_eq hbw.symm
    have hz : z ∈ (ψ b').target := (hψ b').2.2.2.2.1.superset hp
    exact ⟨b', hb', rfl, hz, ((hψ b').2.2.2.2.2 z hz).symm⟩
  set T : Set (ℂ × (Fin d → ℂ)) := {p | p ∈ Φ.target ∧ p.2 ∈ U₁ ∧ L (Φ.symm p) ∈ Φ'.source}
  have hLΦ : ∀ p ∈ Φ.target, p.2 ∈ U₁ → ContinuousAt (fun p => L (Φ.symm p)) p := fun p hp hp₁ => by
    obtain ⟨b', hb', -, -, hs⟩ := hfib p hp hp₁
    refine ContinuousAt.comp (g := L) ?_ (Φ.continuousAt_symm hp)
    rw [hs]
    exact (hU b' hb').2.2.1 _
  have hT : T ∈ 𝓝 ((0 : ℂ), (0 : Fin d → ℂ)) := inter_mem (Φ.open_target.mem_nhds h0t)
    (inter_mem ((hU₁.preimage continuous_snd).mem_nhds hU₁0)
      ((hLΦ _ h0t hU₁0).preimage_mem_nhds (Φ'.open_source.mem_nhds (by rwa [hsymm0]))))
  set G : ℂ × (Fin d → ℂ) → ℂ × (Fin d → ℂ) := fun p => Φ' (L (Φ.symm p))
  have hGc : ∀ p ∈ T, ContinuousAt G p := fun p hp =>
    ContinuousAt.comp (f := fun p => L (Φ.symm p)) (Φ'.continuousAt hp.2.2) (hLΦ p hp.1 hp.2.1)
  -- a circle avoiding the exceptional points
  set Z : Set ℂ := ψ b '' ((ψ b).source ∩ F) \ {0}
  have hZ : Z.Finite := ((hF.inter_of_right _).image _).sdiff
  obtain ⟨S, hS', S', hS'', hSS⟩ := mem_nhds_prod_iff.1 hT
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1
    (inter_mem hS' (hZ.isClosed.isOpen_compl.mem_nhds fun h0 => h0.2 rfl))
  set R := ε / 2
  have hR : 0 < R := half_pos hε
  have hRε : closedBall (0 : ℂ) R ⊆ ball 0 ε := closedBall_subset_ball (half_lt_self hε)
  -- near the circle it is holomorphic
  set O : Set (ℂ × (Fin d → ℂ)) := interior {p | DifferentiableAt ℂ G p}
  have hOc : ∀ z ∈ sphere (0 : ℂ) R, (z, (0 : Fin d → ℂ)) ∈ O := fun z hz => by
    obtain ⟨hzS, hzZ⟩ := hεS (hRε (sphere_subset_closedBall hz))
    obtain ⟨hzt, -, hzL⟩ : (z, (0 : Fin d → ℂ)) ∈ T :=
      hSS (mk_mem_prod hzS (mem_of_mem_nhds hS''))
    have hzt' : z ∈ (ψ b).target := by
      rw [(hψ b).2.2.2.2.1, mem_preimage, sub_self]
      exact hzt
    have hs : Φ.symm (z, 0) = B.incl b ((ψ b).symm z) := by
      rw [(hψ b).2.2.2.2.2 z hzt', sub_self]
    have hxF : (ψ b).symm z ∉ F := fun hin => hzZ ⟨⟨_, ⟨(ψ b).map_target hzt', hin⟩,
      (ψ b).right_inv hzt'⟩, fun h0 => by
        rw [mem_sphere_zero_iff_norm, mem_singleton_iff.1 h0, norm_zero] at hz
        exact hR.ne hz⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(Φ.continuousAt_symm hzt).eventually (hs ▸ hgen b hb _ (fun hm => hxF
      (hmarks hm)) fun f hf => hFfix f hf _ hxF), Φ.open_target.eventually_mem hzt,
      ((hLΦ _ hzt hU₁0).eventually_mem (Φ'.open_source.mem_nhds hzL))] with p hp hpt hpL
    exact mdifferentiableAt_iff_differentiableAt.1 ((hd₂.mdifferentiableAt
      (Φ'.open_source.mem_nhds hpL)).comp p (hp.comp p
        (hd'.mdifferentiableAt (Φ.open_target.mem_nhds hpt))))
  have htube : ∀ᶠ w in 𝓝 (0 : Fin d → ℂ), ∀ z ∈ sphere (0 : ℂ) R, (z, w) ∈ O :=
    (isCompact_sphere (0 : ℂ) R).eventually_forall_of_forall_eventually
      fun z hz => (continuous_swap.tendsto ((0 : Fin d → ℂ), z)).eventually
        (isOpen_interior.eventually_mem (hOc z hz))
  obtain ⟨U₂, hU₂sub, hU₂, hU₂0⟩ := _root_.mem_nhds_iff.1 (inter_mem htube hS'')
  have hsubT : closedBall (0 : ℂ) R ×ˢ U₂ ⊆ T := fun p hp =>
    hSS (mk_mem_prod (hεS (hRε hp.1)).1 (hU₂sub hp.2).2)
  have hG : DifferentiableOn ℂ G (ball 0 R ×ˢ U₂) := by
    refine differentiableOn_ball_prod_of_sphere hR hU₂ isOpen_interior
      (fun p hp => (hU₂sub hp.2).1 p.1 hp.1)
      (fun p hp => (interior_subset (s := {p | DifferentiableAt ℂ G p}) hp :
        DifferentiableAt ℂ G p).differentiableWithinAt)
      (fun p hp => (hGc p (hsubT hp)).continuousWithinAt) fun w hw z hz => ?_
    -- along a fibre it is an isomorphism of curves
    obtain ⟨hzt, hwU, hzL⟩ : (z, w) ∈ T := hsubT (mk_mem_prod (ball_subset_closedBall hz) hw)
    obtain ⟨b', hb', hbw, hzt', hs⟩ := hfib (z, w) hzt hwU
    simp only at hbw hzt' hs
    obtain ⟨-, -, -, e', -, he'L⟩ := hU b' hb'
    refine DifferentiableAt.differentiableWithinAt (mdifferentiableAt_iff_differentiableAt.1 ?_)
    have hsym : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ b').symm z :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (hψ b').1).mdifferentiableOn (n := ω) (by simp)
        ).mdifferentiableAt ((ψ b').open_target.mem_nhds hzt')
    have hmem₂ : B'.incl (σ b').1 (e'.toEquiv ((ψ b').symm z)) ∈ Φ'.source := by
      rw [he'L, ← hs]
      exact hzL
    refine MDifferentiableAt.congr_of_eventuallyEq (f := fun u =>
      Φ' (B'.incl (σ b').1 (e'.toEquiv ((ψ b').symm u)))) ((hd₂.mdifferentiableAt
        (Φ'.open_source.mem_nhds hmem₂)).comp z (((B'.isFibre_incl _).1 _).comp z
          ((e'.mdifferentiable_toFun _).comp z hsym))) ?_
    filter_upwards [(ψ b').open_target.eventually_mem hzt'] with u hu
    show G (u, w) = _
    simp only [G, he'L, (hψ b').2.2.2.2.2 u hu, ← hbw]
  have hGd : MDifferentiableAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, ℂ × (Fin d → ℂ)) G (Φ (B.incl b x)) :=
    ((hG.differentiableAt (by
      rw [hΦ0]
      exact (isOpen_ball.prod hU₂).mem_nhds ⟨mem_ball_self hR, hU₂0⟩))).mdifferentiableAt
  have hGx : G (Φ (B.incl b x)) = Φ' (L (B.incl b x)) := by simp only [G, Φ.left_inv hmem]
  refine MDifferentiableAt.congr_of_eventuallyEq
    ((hd₂'.mdifferentiableAt (Φ'.open_target.mem_nhds
      (show G (Φ (B.incl b x)) ∈ Φ'.target by rw [hGx]; exact Φ'.map_source hmem'))).comp
      (B.incl b x) (hGd.comp (B.incl b x)
        (hd.mdifferentiableAt (Φ.open_source.mem_nhds hmem)))) ?_
  filter_upwards [Φ.open_source.eventually_mem hmem,
    (hLc x).eventually_mem (Φ'.open_source.mem_nhds hmem')] with y hy hy'
  simp only [comp_apply, G, Φ.left_inv hy, Φ'.left_inv hy']

/-- **Holomorphic transition**: near a parameter whose framed curve is in a chart of another
framed family, the parameters of the chart are holomorphic, and so is the map of the total spaces
given by the isomorphisms of the framed curves. -/
theorem exists_transition (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hS : HasRigidSlices g (n + 1) (d + 1)) (v : Framing B) (v' : Framing B')
    {W' : Set (BallBase d × (Fin n → ℂˣ))} (hW : IsOpen W')
    (hemb : IsOpenEmbedding (W'.domRestrict fun q => q.2 • v'.classMap q.1))
    {q q' : BallBase d × (Fin n → ℂˣ)} (hq' : q' ∈ W')
    (h : q.2 • v.classMap q.1 = q'.2 • v'.classMap q'.1) :
    ∃ U ∈ 𝓝 (q.1 : Fin d → ℂ), ∃ (φ : (Fin d → ℂ) → Fin d → ℂ) (L : B.total → B'.total)
      (t : (Fin d → ℂ) → Fin n → ℂˣ), DifferentiableOn ℂ φ U ∧ ContinuousOn t U ∧
      (∀ y, B.proj y ∈ U → MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L y) ∧
      ∀ b : BallBase d, (b : Fin d → ℂ) ∈ U → ∃ hb : φ b ∈ ball (0 : Fin d → ℂ) 1,
        (⟨φ b, hb⟩, t b) ∈ W' ∧
        ∃ e, IsFramedIso ((v.scale q.2).framedCurve b)
            ((v'.scale (t b)).framedCurve ⟨φ b, hb⟩) e ∧
          ∀ z, B'.incl ⟨φ b, hb⟩ (e.toEquiv z) = L (B.incl b z) := by
  classical
  obtain ⟨U, σ, L, hqU, hT⟩ := exists_isTransition hn hg v v' hemb hq' h
  have hUv : IsOpen (Subtype.val '' U) := isOpen_ball.isOpenMap_subtype_val U hT.1
  have hLd : ∀ b ∈ U, ∀ x, MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L
      (B.incl b x) := fun b hb x =>
    hT.mdifferentiableAt hn hg hS hW (injOn_iff_injective.2 hemb.injective) hb x
  set φ : (Fin d → ℂ) → Fin d → ℂ :=
    fun w => if hw : w ∈ ball 0 1 then (σ ⟨w, hw⟩).1 else 0
  set t : (Fin d → ℂ) → Fin n → ℂˣ :=
    fun w => if hw : w ∈ ball 0 1 then (σ ⟨w, hw⟩).2 else 1
  have hφ : ∀ b : BallBase d, φ b = (σ b).1 := fun b => dif_pos b.2
  have ht : ∀ b : BallBase d, t b = (σ b).2 := fun b => dif_pos b.2
  refine ⟨Subtype.val '' U, hUv.mem_nhds ⟨q.1, hqU, rfl⟩, φ, L, t, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨b, hb, rfl⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    -- read on the section through a mark
    set j : Fin n := ⟨0, hn⟩
    have hs : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
        (fun w => B'.proj (L (B.sect j w))) (b : Fin d → ℂ) := by
      have hL : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) L
          (B.sect j b) := (B.isFibre_incl b).2.2.2.2 j ▸ hLd b hb _
      exact ((B'.mdifferentiable_proj _).comp _ hL).comp _
        ((B.isSection_sect j).1.mdifferentiableAt (isOpen_ball.mem_nhds b.2))
    refine (mdifferentiableAt_iff_differentiableAt.1 hs).congr_of_eventuallyEq ?_
    filter_upwards [hUv.mem_nhds ⟨b, hb, rfl⟩] with w ⟨b', hb', hw⟩
    obtain ⟨-, -, -, e, -, heL⟩ := hT.2 b' hb'
    rw [← hw, hφ, ← (B.isFibre_incl b').2.2.2.2 j, ← heL, B'.proj_incl]
  · rintro _ ⟨b, hb, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    refine (isOpen_ball.isOpenEmbedding_subtypeVal.continuousAt_iff (g := t) (x := b)).1 ?_
    rw [show t ∘ Subtype.val = fun b => (σ b).2 from funext ht]
    exact continuous_snd.continuousAt.comp (hT.2 b hb).2.1
  · rintro y ⟨b, hb, hy⟩
    obtain ⟨x, rfl⟩ := (B.isFibre_incl b).2.2.2.1.superset hy.symm
    exact hLd b hb x
  · intro b hb
    obtain ⟨b', hb', hbb⟩ := hb
    obtain rfl : b' = b := Subtype.ext hbb
    obtain ⟨hW', -, -, e, he, heL⟩ := hT.2 b' hb'
    have key : ∀ (p : BallBase d × (Fin n → ℂˣ)), σ b' = p → p ∈ W' ∧
        ∃ e, IsFramedIso ((v.scale q.2).framedCurve b') ((v'.scale p.2).framedCurve p.1) e ∧
          ∀ z, B'.incl p.1 (e.toEquiv z) = L (B.incl b' z) := by
      rintro _ rfl
      exact ⟨hW', e, he, heL⟩
    exact ⟨(hφ b').symm ▸ (σ b').1.2,
      key (⟨φ b', (hφ b').symm ▸ (σ b').1.2⟩, t b')
        (Prod.ext (Subtype.ext (hφ b').symm) (ht b').symm)⟩

end StableMappingClass.Recon
