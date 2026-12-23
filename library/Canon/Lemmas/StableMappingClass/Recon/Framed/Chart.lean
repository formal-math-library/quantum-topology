/-
Charts of the space of framed curves from framed rigid slices.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.StableMappingClass.Recon.Framed.Action
import Canon.Lemmas.StableMappingClass.Recon.Framed.Forget
import Canon.Lemmas.StableMappingClass.Recon.Framed.IsoLimit
import Canon.Lemmas.StableMappingClass.Recon.Framed.Slices

/-!
# Charts of the space of framed curves

A framed rigid slice at a curve with a mark, with scalars at the marks, maps injectively near the
centre, since isomorphisms of converging framed curves tend to the identity.  Every framed family
through a point of it stays in it nearby.  So, by invariance of domain, a framed family of the
dimension of the slices that is injective on an open set maps it onto an open set: the space of
framed curves has charts and is Hausdorff.

## Main definitions

* `StableMappingClass.Recon.framedParams`: the coordinates of a parameter and scalars.

## Main results

* `StableMappingClass.Recon.exists_framedChart`.
* `StableMappingClass.Recon.FramedModuli.t2Space`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {g n d d' d'' : ℕ}

section Limits

variable {α : Type*} {l : Filter α} {B : BallFamilyData g n d} {B' : BallFamilyData g n d'}
  {B'' : BallFamilyData g n d''}
  {b : α → BallBase d} {b' : α → BallBase d'} {b'' : α → BallBase d''} {b₀ : BallBase d}
  {b₀' : BallBase d'} {b₀'' : BallBase d''}

/-- Composites of maps which tend to maps tend to their composite. -/
theorem TendsToMap.comp {e : ∀ k, (B.curve (b k)).carrier → (B'.curve (b' k)).carrier}
    {e' : ∀ k, (B'.curve (b' k)).carrier → (B''.curve (b'' k)).carrier}
    {f : (B.curve b₀).carrier → (B'.curve b₀').carrier}
    {f' : (B'.curve b₀').carrier → (B''.curve b₀'').carrier} (h : TendsToMap B B' l e f)
    (h' : TendsToMap B' B'' l e' f') : TendsToMap B B'' l (fun k => e' k ∘ e k) (f' ∘ f) :=
  fun x V hV => by
  obtain ⟨N', hN', hev'⟩ := h' (f x) V hV
  obtain ⟨N, hN, hev⟩ := h x N' hN'
  exact ⟨N, hN, (hev.and hev').mono fun k hk y hy => hk.2 _ (hk.1 y hy)⟩

/-- Convergence of maps passes to subsequences. -/
theorem TendsToMap.comp_tendsto {e : ∀ k, (B.curve (b k)).carrier → (B'.curve (b' k)).carrier}
    {f : (B.curve b₀).carrier → (B'.curve b₀').carrier} (h : TendsToMap B B' l e f) {β : Type*}
    {l' : Filter β} {φ : β → α} (hφ : Tendsto φ l' l) :
    TendsToMap B B' l' (b := b ∘ φ) (b' := b' ∘ φ) (fun k => e (φ k)) f := fun x V hV => by
  obtain ⟨N, hN, hev⟩ := h x V hV
  exact ⟨N, hN, hφ.eventually hev⟩

end Limits

/-- The complex coordinates of a parameter and scalars. -/
def framedParams (p : BallBase d × (Fin n → ℂˣ)) : (Fin d → ℂ) × (Fin n → ℂ) :=
  (p.1, fun j => (p.2 j : ℂ))

/-- Parameters and scalars make an open subset of a vector space. -/
theorem isOpenEmbedding_params (d n : ℕ) : IsOpenEmbedding (framedParams (d := d) (n := n)) :=
  isOpen_ball.isOpenEmbedding_subtypeVal.prodMap
    (IsOpenEmbedding.piMap fun _ => Units.isOpenEmbedding_val)

/-- Parameters and scalars form a first countable space. -/
theorem firstCountableTopology_params (d n : ℕ) :
    FirstCountableTopology (BallBase d × (Fin n → ℂˣ)) :=
  (isOpenEmbedding_params d n).toIsInducing.firstCountableTopology

/-- Parameters and scalars form a locally compact space. -/
theorem locallyCompactSpace_params (d n : ℕ) :
    LocallyCompactSpace (BallBase d × (Fin n → ℂˣ)) :=
  (isOpenEmbedding_params d n).locallyCompactSpace

/-- Invariance of domain for parameters and scalars. -/
theorem isOpen_image_of_injOn_params {Φ : BallBase d × (Fin n → ℂˣ) → BallBase d × (Fin n → ℂˣ)}
    {U : Set (BallBase d × (Fin n → ℂˣ))} (hU : IsOpen U) (hc : ContinuousOn Φ U)
    (hinj : InjOn Φ U) : IsOpen (Φ '' U) := by
  set ι := framedParams (d := d) (n := n)
  have hι : IsOpenEmbedding ι := isOpenEmbedding_params d n
  have : Nonempty (BallBase d × (Fin n → ℂˣ)) := ⟨(ballCentre d, 1)⟩
  set e := hι.toOpenPartialHomeomorph ι with he
  have hleft : ∀ p, e.symm (ι p) = p := fun p =>
    hι.toOpenPartialHomeomorph_left_inv
  have hc' : ContinuousOn (ι ∘ Φ ∘ e.symm) (ι '' U) :=
    hι.continuous.comp_continuousOn (hc.comp
      (e.continuousOn_symm.mono (by rintro _ ⟨p, -, rfl⟩; simp [he]))
      fun _ ⟨p, hp, hpe⟩ => by rwa [← hpe, hleft])
  have hinj' : InjOn (ι ∘ Φ ∘ e.symm) (ι '' U) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ h
    simp only [comp_apply, hleft] at h
    exact congrArg ι (hinj hp hp' (hι.injective h))
  have h := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hι.isOpenMap U hU) hc' hinj'
  rw [hι.isOpen_iff_image_isOpen, show ι '' (Φ '' U) = (ι ∘ Φ ∘ e.symm) '' (ι '' U) by
    simp only [image_image, comp_apply, hleft]]
  exact h

variable {B : BallFamilyData g n d} {C : StableNodalCurve g n}

/-- **Framed rigid slices map injectively near the centre.** -/
theorem exists_nhds_injOn_smul_classMap (hn : 0 < n) (hg : 2 < 2 * g + n)
    (hB : IsRigidSlice B C) (v : Framing B) (t : Fin n → ℂˣ) :
    ∃ N ∈ 𝓝 (ballCentre d, t), InjOn (fun q => q.2 • v.classMap q.1) N := by
  have := firstCountableTopology_params d n
  by_contra hne
  obtain ⟨N, hN⟩ := (𝓝 (ballCentre d, t)).exists_antitone_basis
  have hpick : ∀ m, ∃ p ∈ N m, ∃ p' ∈ N m, p.2 • v.classMap p.1 = p'.2 • v.classMap p'.1 ∧ p ≠ p' :=
    fun m => by_contra fun hm => hne ⟨N m, hN.mem m, fun p hp p' hp' h =>
      by_contra fun hpp => hm ⟨p, hp, p', hp', h, hpp⟩⟩
  choose p hp p' hp' heq hpne using hpick
  have hpt := hN.tendsto hp
  have hpt' := hN.tendsto hp'
  have hb : Tendsto (fun k => (p k).1) atTop (𝓝 (ballCentre d)) :=
    (continuous_fst.tendsto _).comp hpt
  have hb' : Tendsto (fun k => (p' k).1) atTop (𝓝 (ballCentre d)) :=
    (continuous_fst.tendsto _).comp hpt'
  choose e he using fun k => FramedModuli.mk_eq_mk_iff.1 (heq k)
  obtain ⟨φ, hφ, γ, hγ, hl⟩ := exists_subseq_tendsToMap_isFramedIso v v hb hb'
    ((continuous_snd.tendsto _).comp hpt) ((continuous_snd.tendsto _).comp hpt') e he
  rw [show ⇑γ.toEquiv = id from funext (hγ.unique hn hg (isFramedIso_refl _))] at hl
  obtain ⟨k, hk⟩ := (hB.rigid _ _ _ (hb.comp hφ.tendsto_atTop) (hb'.comp hφ.tendsto_atTop)
    (fun k => (he (φ k)).1) hl).exists
  have key : ∀ (b b' : BallBase d) (s s' : Fin n → ℂˣ)
      (f : RiemannSurface.Biholomorph (B.curve b).carrier (B.curve b').carrier),
      b = b' → (∀ x, HEq (f.toEquiv x) x) →
        IsFramedIso ((v.scale s).framedCurve b) ((v.scale s').framedCurve b') f → s = s' := by
    rintro b _ s s' f rfl hid hf
    refine funext fun j => Units.ext (mul_right_cancel₀ (v.vector_ne b j) ?_)
    have h : curveDeriv f.toEquiv ((B.curve b).mark j) ((s j : ℂ) * v.vector b j) =
        (s' j : ℂ) * v.vector b j := hf.2 j
    rw [show ⇑f.toEquiv = id from funext fun x => eq_of_heq (hid x), curveDeriv_id] at h
    exact h
  exact hpne (φ k) (Prod.ext hk.1 (key _ _ _ _ _ hk.1 hk.2 (he (φ k))))

/-- **A framed family through a point of a framed rigid slice stays in it nearby.** -/
theorem eventually_smul_classMap_mem_image (hB : IsRigidSlice B C) (v : Framing B)
    {B₁ : BallFamilyData g n d'} (v₁ : Framing B₁) {q : BallBase d' × (Fin n → ℂˣ)}
    {t : Fin n → ℂˣ} (h : q.2 • v₁.classMap q.1 = t • v.classMap (ballCentre d))
    {N : Set (BallBase d × (Fin n → ℂˣ))} (hN : N ∈ 𝓝 (ballCentre d, t)) :
    ∀ᶠ p in 𝓝 q, p.2 • v₁.classMap p.1 ∈ (fun a => a.2 • v.classMap a.1) '' N := by
  have := firstCountableTopology_params d' n
  by_contra hne
  obtain ⟨p, hp, hout⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  obtain ⟨γ₀, hγ₀⟩ := FramedModuli.mk_eq_mk_iff.1 h
  -- parameters of the slice with the same curves
  have hC : StableNodalCurve.Moduli.mk (B₁.curve q.1) = StableNodalCurve.Moduli.mk C :=
    (mk_eq_mk_iff.2 ⟨γ₀, hγ₀.1⟩).trans (mk_eq_mk_iff.2 hB.centre)
  have hcl : Tendsto (fun k => StableNodalCurve.Moduli.mk (B₁.curve (p k).1)) atTop
      (𝓝 (StableNodalCurve.Moduli.mk C)) := hC ▸
    (B₁.continuous_mk_curve.tendsto q.1).comp ((continuous_fst.tendsto q).comp hp)
  obtain ⟨V, hV⟩ := (𝓝 (ballCentre d)).exists_antitone_basis
  obtain ⟨φ, hφ, hφV⟩ := extraction_forall_of_eventually fun m => hcl (hB.nhds _ (hV.mem m))
  choose b' hbV hbmk using hφV
  have hb' : Tendsto b' atTop (𝓝 (ballCentre d)) := hV.tendsto hbV
  choose e he using fun m => mk_eq_mk_iff.1 (hbmk m).symm
  have hb : Tendsto (fun m => (p (φ m)).1) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp (hp.comp hφ.tendsto_atTop)
  -- the isomorphisms of a subsequence, corrected to tend to that of the framed curves
  obtain ⟨φ₂, hφ₂, γ, hγ, hl⟩ := B₁.exists_subseq_tendsToMap B hb hb' e he
  obtain ⟨φ₃, b'', e', hφ₃, hb'', he', hl'⟩ := hB.extend (biholTrans (biholSymm γ) γ₀)
    (hγ.symm.trans hγ₀.1) (b' ∘ φ₂) (hb'.comp hφ₂.tendsto_atTop)
  set ψ : ℕ → ℕ := fun k => φ (φ₂ (φ₃ k))
  have hψ : StrictMono ψ := hφ.comp (hφ₂.comp hφ₃)
  let f : ∀ k, RiemannSurface.Biholomorph (B₁.curve (p (ψ k)).1).carrier
      (B.curve (b'' k)).carrier := fun k => biholTrans (e (φ₂ (φ₃ k))) (e' k)
  have hf : ∀ k, IsNodalIso (B₁.curve (p (ψ k)).1) (B.curve (b'' k)) (f k) := fun k =>
    (he _).trans (he' k)
  have hfl : TendsToMap B₁ B atTop (b := fun k => (p (ψ k)).1) (b' := b'')
      (fun k => ⇑(f k).toEquiv) ⇑γ₀.toEquiv := by
    have hc : ⇑(biholTrans (biholSymm γ) γ₀).toEquiv ∘ ⇑γ.toEquiv = ⇑γ₀.toEquiv :=
      funext fun x => congrArg γ₀.toEquiv (γ.toEquiv.symm_apply_apply x)
    rw [← hc]
    exact (hl.comp_tendsto hφ₃.tendsto_atTop).comp hl'
  -- the scalars
  have hne : ∀ k j, curveDeriv (f k).toEquiv ((B₁.curve (p (ψ k)).1).mark j)
      (((p (ψ k)).2 j : ℂ) * v₁.vector (p (ψ k)).1 j) ≠ 0 := fun k j =>
    curveDeriv_biholomorph_ne_zero (f k) _ (mul_ne_zero (Units.ne_zero _) (v₁.vector_ne _ _))
  let s : ℕ → Fin n → ℂˣ := fun k j => Units.mk0 _ (div_ne_zero (hne k j) (v.vector_ne (b'' k) j))
  have hcls : ∀ k, (p (ψ k)).2 • v₁.classMap (p (ψ k)).1 = s k • v.classMap (b'' k) := fun k =>
    FramedModuli.mk_eq_mk_iff.2 ⟨f k, hf k, fun j =>
      (div_mul_cancel₀ _ (v.vector_ne (b'' k) j)).symm⟩
  have hs : Tendsto s atTop (𝓝 t) := by
    refine tendsto_pi_nhds.2 fun j => Units.isEmbedding_val₀.tendsto_nhds_iff.2 ?_
    have hq := hp.comp hψ.tendsto_atTop
    have h2 := hfl.tendsto_curveDeriv (fun k => (f k).mdifferentiable_toFun)
      γ₀.mdifferentiable_toFun ((continuous_fst.tendsto q).comp hq) hb''
      (v₁.tendsto_smul_vector j ((continuous_fst.tendsto q).comp hq)
        ((continuous_snd.tendsto q).comp hq))
    have hmul : ∀ (b : BallBase d) (a : ℂ),
        (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j) (a * v.vector b j) :
          Fin (d + 1) → ℂ) =
        a • (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)
          (v.vector b j) : Fin (d + 1) → ℂ) := fun b a =>
      (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl b) ((B.curve b).mark j)).map_smul a
        (v.vector b j)
    have h3 : Tendsto (fun k => tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (b'' k))
        ⟨(B.curve (b'' k)).mark j, (s k j : ℂ) * v.vector (b'' k) j⟩) atTop
        (𝓝 (tangentMap 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (B.incl (ballCentre d))
          ⟨(B.curve (ballCentre d)).mark j, (t j : ℂ) * v.vector (ballCentre d) j⟩)) := by
      have hlim : (⟨γ₀.toEquiv ((B₁.curve q.1).mark j), curveDeriv γ₀.toEquiv _
          ((q.2 j : ℂ) * v₁.vector q.1 j)⟩ : TangentBundle 𝓘(ℂ) (B.curve (ballCentre d)).carrier) =
          ⟨(B.curve (ballCentre d)).mark j, (t j : ℂ) * v.vector (ballCentre d) j⟩ :=
        Bundle.TotalSpace.ext (hγ₀.1.2 j).symm (heq_of_eq (hγ₀.2 j))
      rw [← hlim]
      refine h2.congr fun k => congrArg _ ?_
      exact Bundle.TotalSpace.ext ((hf k).2 j).symm
        (heq_of_eq (div_mul_cancel₀ _ (v.vector_ne (b'' k) j)).symm)
    simp only [tangentMap, hmul] at h3
    refine tendsto_of_smul_tangent (fun hz => v.vector_ne (ballCentre d) j ?_)
      ((v.continuous_vector j).tendsto _ |>.comp hb'') h3
    exact (B.isFibre_incl (ballCentre d)).2.2.1 _ (hz.trans (map_zero _).symm)
  obtain ⟨k, hk⟩ := ((hb''.prodMk_nhds hs).eventually hN).exists
  exact hout (ψ k) ⟨_, hk, (hcls k).symm⟩

/-- **Framed families of the dimension of the slices that are injective on an open set map it
onto an open set.** -/
theorem isOpen_image_smul_classMap (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g n d)
    (v : Framing B) {W : Set (BallBase d × (Fin n → ℂˣ))} (hW : IsOpen W)
    (hinj : InjOn (fun q => q.2 • v.classMap q.1) W) :
    IsOpen ((fun q => q.2 • v.classMap q.1) '' W) := by
  have := firstCountableTopology_params d n
  have := locallyCompactSpace_params d n
  rw [FramedModuli.isOpen_iff]
  intro d₁ B₁ v₁
  refine isOpen_iff_mem_nhds.2 fun b₁ ⟨q, hqW, hq⟩ => ?_
  obtain ⟨B', v', C', -, hB', hv'⟩ := exists_framedSlice hS (q.2 • v.classMap q.1)
  have hcentre : q.2 • v.classMap q.1 = (1 : Fin n → ℂˣ) • v'.classMap (ballCentre d) := by
    rw [one_smul, hv']
  obtain ⟨N, hN, hNinj⟩ := exists_nhds_injOn_smul_classMap hn hg hB' v' 1
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds hN
  obtain ⟨U, hU, hUo, hqU⟩ := _root_.eventually_nhds_iff.1
    ((hW.eventually_mem hqW).and (eventually_smul_classMap_mem_image hB' v' v hcentre hK))
  choose! Φ hΦK hΦ using fun p hp => (hU p hp).2
  have hΦinj : InjOn Φ U := fun p hp p' hp' h =>
    hinj (hU p hp).1 (hU p' hp').1 (by
      change p.2 • v.classMap p.1 = p'.2 • v.classMap p'.1
      rw [← hΦ p hp, h, hΦ p' hp'])
  have hΦc : ContinuousOn Φ U := fun p hp => by
    refine ContinuousAt.continuousWithinAt (tendsto_iff_seq_tendsto.2 fun u hu => ?_)
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hev := (hu.comp hns).eventually (hUo.mem_nhds hp)
    obtain ⟨a, haK, ψ, hψ, hlim⟩ :=
      hKc.tendsto_subseq' (x := Φ ∘ u ∘ ns) (hev.mono fun k hk => hΦK _ hk).frequently
    refine ⟨ψ, ?_⟩
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hψ.tendsto_atTop.eventually hev)
    have hsh := tendsto_add_atTop_nat K₀
    have hu' := ((hu.comp hns).comp hψ.tendsto_atTop).comp hsh
    have h := smul_classMap_eq_of_tendsto v' v
      ((continuous_fst.tendsto a).comp (hlim.comp hsh)) ((continuous_fst.tendsto p).comp hu')
      ((continuous_snd.tendsto a).comp (hlim.comp hsh)) ((continuous_snd.tendsto p).comp hu')
      fun k => hΦ _ (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    rw [← hNinj (hKN haK) (hKN (hΦK p hp)) (h.trans (hΦ p hp).symm)]
    exact hlim
  have hΦq : Φ q = (ballCentre d, 1) :=
    hNinj (hKN (hΦK q hqU)) (mem_of_mem_nhds hN) ((hΦ q hqU).trans hcentre)
  have hopen := (isOpen_image_of_injOn_params hUo hΦc hΦinj).mem_nhds
    ⟨q, hqU, hΦq⟩
  have h₁ : (1 : Fin n → ℂˣ) • v₁.classMap b₁ = (1 : Fin n → ℂˣ) • v'.classMap (ballCentre d) := by
    rw [one_smul, ← hq, ← hcentre]
  have hb := ((continuous_id.prodMk continuous_const).tendsto b₁).eventually
    (eventually_smul_classMap_mem_image hB' v' v₁ (q := (b₁, 1)) h₁ hopen)
  filter_upwards [hb] with b hb
  obtain ⟨_, ⟨p, hp, rfl⟩, hpb⟩ := hb
  refine ⟨p, (hU p hp).1, ?_⟩
  change p.2 • v.classMap p.1 = v₁.classMap b
  rw [← hΦ p hp]
  simpa only [id, one_smul] using hpb

/-- **Charts of the space of framed curves**: a framed rigid slice and the scalars at the marks,
near the centre, form an open embedding. -/
theorem exists_framedChart (hn : 0 < n) (hg : 2 < 2 * g + n) (hS : HasRigidSlices g n d)
    (x : FramedModuli g n) :
    ∃ (B : BallFamilyData g n d) (v : Framing B) (C : StableNodalCurve g n),
      v.IsHolomorphic ∧ IsRigidSlice B C ∧ v.classMap (ballCentre d) = x ∧
        ∃ W : Set (BallBase d × (Fin n → ℂˣ)), IsOpen W ∧ (ballCentre d, 1) ∈ W ∧
          IsOpenEmbedding (W.domRestrict fun q => q.2 • v.classMap q.1) := by
  obtain ⟨B, v, C, hv, hB, hx⟩ := exists_framedSlice hS x
  obtain ⟨N, hN, hinj⟩ := exists_nhds_injOn_smul_classMap hn hg hB v 1
  refine ⟨B, v, C, hv, hB, hx, interior N, isOpen_interior, mem_interior_iff_mem_nhds.2 hN, ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (v.continuous_smul_classMap.comp continuous_subtype_val)
    (injOn_iff_injective.1 (hinj.mono interior_subset)) fun O hO => ?_
  rw [show (interior N).domRestrict (fun q => q.2 • v.classMap q.1) '' O =
    (fun q => q.2 • v.classMap q.1) '' (Subtype.val '' O) by rw [image_image]; rfl]
  exact isOpen_image_smul_classMap hn hg hS v (isOpen_interior.isOpenMap_subtype_val O hO)
    (hinj.mono ((Subtype.coe_image_subset _ O).trans interior_subset))

/-- **The space of framed curves is Hausdorff.** -/
theorem FramedModuli.t2Space (hn : 0 < n) (hg : 2 < 2 * g + n) : T2Space (FramedModuli g n) := by
  refine ⟨fun x y hxy => ?_⟩
  have hS := hasRigidSlices hg
  have := firstCountableTopology_params (3 * g + n - 3) n
  obtain ⟨B, v, -, -, -, hx, W, hW, hWc, hemb⟩ := exists_framedChart hn hg hS x
  obtain ⟨B', v', -, -, -, hy, W', hW', hWc', hemb'⟩ := exists_framedChart hn hg hS y
  obtain ⟨N, hN⟩ := (𝓝 (ballCentre (3 * g + n - 3), (1 : Fin n → ℂˣ))).exists_antitone_basis
  have hopen : ∀ {B : BallFamilyData g n (3 * g + n - 3)} (v : Framing B) {W}, IsOpen W →
      IsOpenEmbedding (W.domRestrict fun q => q.2 • v.classMap q.1) → ∀ m,
      IsOpen ((fun q => q.2 • v.classMap q.1) '' (interior (N m) ∩ W)) := fun v W hW hemb m =>
    isOpen_image_smul_classMap hn hg hS v (isOpen_interior.inter hW)
      ((injOn_iff_injective.2 hemb.injective).mono inter_subset_right)
  have hmem : ∀ {B : BallFamilyData g n (3 * g + n - 3)} (v : Framing B) {W} {z},
      (ballCentre _, (1 : Fin n → ℂˣ)) ∈ W → v.classMap (ballCentre _) = z → ∀ m,
      z ∈ (fun q => q.2 • v.classMap q.1) '' (interior (N m) ∩ W) := fun v W z hW hz m =>
    ⟨_, ⟨mem_interior_iff_mem_nhds.2 (hN.mem m), hW⟩, by simp only [one_smul, hz]⟩
  by_contra hne
  have hpick : ∀ m, ∃ p ∈ N m, ∃ p' ∈ N m, p.2 • v.classMap p.1 = p'.2 • v'.classMap p'.1 :=
    fun m => by_contra fun hm => hne ⟨_, _, hopen v hW hemb m, hopen v' hW' hemb' m,
      hmem v hWc hx m, hmem v' hWc' hy m, Set.disjoint_left.2 fun z ⟨p, hp, hpz⟩ ⟨p', hp', hpz'⟩ =>
        hm ⟨p, interior_subset hp.1, p', interior_subset hp'.1, hpz.trans hpz'.symm⟩⟩
  choose p hp p' hp' heq using hpick
  have h := smul_classMap_eq_of_tendsto v v' ((continuous_fst.tendsto _).comp (hN.tendsto hp))
    ((continuous_fst.tendsto _).comp (hN.tendsto hp'))
    ((continuous_snd.tendsto _).comp (hN.tendsto hp))
    ((continuous_snd.tendsto _).comp (hN.tendsto hp')) heq
  exact hxy (by simpa only [one_smul, hx, hy] using h)

end StableMappingClass.Recon
