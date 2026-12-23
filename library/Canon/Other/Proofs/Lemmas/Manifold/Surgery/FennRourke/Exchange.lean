import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.FrameTransport
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.ExchangeArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FennRourke.TubeIsotopy
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove

/-!
# Exchanges of arcs in a tube

In coordinates about one component of a framed link another component runs along the nearer of
the two arcs of `Canon.nearArc`; the exchange puts the further one in its place, which is the
band sum with a parallel copy of the first component. An exchange is carried along by isotopies,
so whether exchanges in given coordinates keep the Fenn–Rourke class depends only on the framed
knot on the axis.

## Main definitions

* `Canon.scaledTube`: coordinates scaled in the plane.
* `Canon.SpatialFramedLink.IsTubeExchange`: exchanges.
* `Canon.HasTrivialExchanges`: exchanges in thinner coordinates keep the Fenn–Rourke class.

## Main results

* `Canon.isFamilyInvariant_hasTrivialExchanges`
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Coordinates scaled by `r` in the plane. -/
def scaledTube (G : ℝ → ℂ → E) (r : ℝ) (x : ℝ) (w : ℂ) : E := G x (r • w)

/-- The direction of the imaginary unit at a point of the coordinates. -/
def tubeNormal (G : ℝ → ℂ → E) (p : ℝ × ℂ) : E := fderiv ℝ (uncurry G) p (0, Complex.I)

/-- The differential of scaled coordinates. -/
lemma fderiv_scaledTube {G : ℝ → ℂ → E} (hG : ContDiff ℝ ∞ (uncurry G)) (r : ℝ) (p v : ℝ × ℂ) :
    fderiv ℝ (uncurry (scaledTube G r)) p v =
      fderiv ℝ (uncurry G) (p.1, r • p.2) (v.1, r • v.2) := by
  have h : HasFDerivAt (fun q : ℝ × ℂ => (q.1, r • q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (r • ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_smul r)
  exact DFunLike.congr_fun ((hG.differentiable (by simp) _).hasFDerivAt.comp p h).fderiv v

/-- Coordinates scaled by a positive factor are a frame map. -/
lemma IsFrameMap.scaledTube {G : ℝ → ℂ → E} (hG : IsFrameMap G) {r : ℝ} (hr : 0 < r) :
    IsFrameMap (scaledTube G r) := by
  refine ⟨hG.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.const_smul r)),
    fun x w => hG.periodic x _, fun x x' h => hG.injective_axis x x' ?_, fun x => ?_⟩
  · simpa [Canon.scaledTube] using h
  · simp only [fderiv_scaledTube hG.contDiff, smul_zero]
    rw [show ((0 : ℝ), r • (1 : ℂ)) = r • ((0 : ℝ), (1 : ℂ)) by simp,
      show ((0 : ℝ), r • Complex.I) = r • ((0 : ℝ), Complex.I) by simp, map_smul, map_smul]
    have := hG.triple_pos x
    simp only [GaussIntegral.triple_def, PiLp.smul_apply, smul_eq_mul] at this ⊢
    nlinarith [mul_pos (mul_pos hr hr) this]

/-- Scaled coordinates are embedded on a tube that is wider in proportion. -/
lemma IsEmbeddedNear.scaledTube {G : ℝ → ℂ → E} (hG : ContDiff ℝ ∞ (uncurry G)) {r a b : ℝ}
    (hr : 0 < r) (h : IsEmbeddedNear G {p | ‖p.2‖ ≤ a}) (hb : r * b ≤ a) :
    IsEmbeddedNear (scaledTube G r) {p | ‖p.2‖ < b} := by
  have hm : ∀ p : ℝ × ℂ, ‖p.2‖ < b → ‖r • p.2‖ ≤ a := fun p hp => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  refine ⟨fun p hp q hq e => ?_, fun p hp v v' e => ?_⟩
  · obtain ⟨k, hk⟩ := h.1 (p.1, r • p.2) (hm p hp) (q.1, r • q.2) (hm q hq) e
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at hk
    exact ⟨k, Prod.ext hk.1 (by simpa using smul_right_injective ℂ hr.ne' hk.2)⟩
  · rw [fderiv_scaledTube hG, fderiv_scaledTube hG] at e
    have := h.2 (p.1, r • p.2) (hm p hp) e
    simp only [Prod.ext_iff] at this
    exact Prod.ext this.1 (smul_right_injective ℂ hr.ne' this.2)

namespace SpatialFramedLink

/-- In the coordinates `G` about the component `j`, which are an embedding of the tube of radius
three, component `i` of `L` runs along the nearer arc and that of `L'` along the further one,
both framed by `σ` times the normal direction; elsewhere the links agree and keep out of the tube
of radius two. -/
structure IsTubeExchangeVia (G : ℝ → ℂ → E) (L L' : SpatialFramedLink)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (i j : Fin L.numComponents) (σ : ℝ) :
    Prop where
  ne : i ≠ j
  sign : σ = 1 ∨ σ = -1
  isFrameMap : IsFrameMap G
  embedded : IsEmbeddedNear G {p | ‖p.2‖ < 3}
  axis : L.curve j = fun t => G t 0
  axis_framing : AreFramingsHomotopic (L.curve j) (L.framing j) (frameField G)
  others : ∀ k, k ≠ i → L'.curve (e k) = L.curve k ∧ L'.framing (e k) = L.framing k
  avoids : ∀ k, k ≠ i → k ≠ j → ∀ t x w, ‖w‖ < 2 → L.curve k t ≠ G x w
  inside : ∀ u ∈ Icc (0 : ℝ) (1 / 2), L.curve i u = uncurry G (nearArc (8 * u - 2)) ∧
    L.framing i u = σ • tubeNormal G (nearArc (8 * u - 2))
  inside' : ∀ u ∈ Icc (0 : ℝ) (1 / 2), L'.curve (e i) u = uncurry G (farArc (8 * u - 2)) ∧
    L'.framing (e i) u = σ • tubeNormal G (farArc (8 * u - 2))
  outside : ∀ u ∈ Icc (1 / 2 : ℝ) 1,
    L'.curve (e i) u = L.curve i u ∧ L'.framing (e i) u = L.framing i u
  outside_avoids : ∀ u ∈ Ioo (1 / 2 : ℝ) 1, ∀ x w, ‖w‖ < 2 → L.curve i u ≠ G x w

/-- Some component is exchanged in the coordinates `G` about another one. -/
def IsTubeExchange (G : ℝ → ℂ → E) (L L' : SpatialFramedLink) : Prop :=
  ∃ e i j σ, IsTubeExchangeVia G L L' e i j σ

/-- A stage of an ambient isotopy is isotopic. -/
lemma isIsotopic_stage (F : SpatialFramedLink) (ψ : AmbientIsotopy) :
    F.IsIsotopic (F.stage ψ 1) :=
  ⟨Equiv.refl _, ψ, fun _ => .id, fun _ _ => rfl,
    fun i => ((F.stage ψ 1).isFraming i).homotopic_refl⟩

variable {G G' : ℝ → ℂ → E} {L L' : SpatialFramedLink}

/-- An exchange only depends on the coordinates near the tube of radius two. -/
theorem IsTubeExchange.congr (h : IsTubeExchange G L L') (hG : IsFrameMap G')
    (hemb : IsEmbeddedNear G' {p | ‖p.2‖ < 3})
    (he : ∀ x w, ‖w‖ < 5 / 2 → G' x w = G x w) : IsTubeExchange G' L L' := by
  obtain ⟨e, i, j, σ, h⟩ := h
  have hev : ∀ p : ℝ × ℂ, ‖p.2‖ < 5 / 2 → uncurry G' =ᶠ[𝓝 p] uncurry G := fun p hp => by
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
    exact he _ _ hq
  have hff : frameField G' = frameField G := funext fun x => by
    simp only [frameField, (hev (x, 0) (by norm_num)).fderiv_eq]
  have harc : ∀ u ∈ Icc (0 : ℝ) (1 / 2), ∀ p, p = nearArc (8 * u - 2) ∨ p = farArc (8 * u - 2) →
      uncurry G' p = uncurry G p ∧ tubeNormal G' p = tubeNormal G p := fun u hu p hp => by
    have : ‖p.2‖ < 5 / 2 := by
      have := arcRadius_le_two (y := 8 * u - 2) (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rcases hp with rfl | rfl <;>
        simp only [nearArc, farArc, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (arcRadius_pos _)] <;> linarith
    exact ⟨he _ _ this, by simp only [tubeNormal, (hev p this).fderiv_eq]⟩
  refine ⟨e, i, j, σ, h.ne, h.sign, hG, hemb, ?_, hff ▸ h.axis_framing, h.others,
    fun k hki hkj t x w hw => he x w (by linarith) ▸ h.avoids k hki hkj t x w hw,
    fun u hu => ?_, fun u hu => ?_, h.outside,
    fun u hu x w hw => he x w (by linarith) ▸ h.outside_avoids u hu x w hw⟩
  · funext t
    rw [h.axis, he t 0 (by norm_num)]
  · rw [(harc u hu _ (Or.inl rfl)).1, (harc u hu _ (Or.inl rfl)).2]
    exact h.inside u hu
  · rw [(harc u hu _ (Or.inr rfl)).1, (harc u hu _ (Or.inr rfl)).2]
    exact h.inside' u hu

/-- An ambient isotopy carries exchanges to exchanges. -/
theorem IsTubeExchange.stage (h : IsTubeExchange G L L') (ψ : AmbientIsotopy) :
    IsTubeExchange (fun x w => ψ.toFun 1 (G x w)) (L.stage ψ 1) (L'.stage ψ 1) := by
  obtain ⟨e, i, j, σ, h⟩ := h
  set G' : ℝ → ℂ → E := fun x w => ψ.toFun 1 (G x w)
  have hd : ∀ p v, fderiv ℝ (uncurry G') p v =
      fderiv ℝ (ψ.toFun 1) (uncurry G p) (fderiv ℝ (uncurry G) p v) := fun p v =>
    DFunLike.congr_fun (((ψ.smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp p
      (h.isFrameMap.contDiff.differentiable (by simp) p).hasFDerivAt).fderiv v
  have hG : IsFrameMap G' := h.isFrameMap.isotopy_comp ψ 1
  refine ⟨e, i, j, σ, h.ne, h.sign, hG, ⟨fun p hp q hq hpq => ?_, fun p hp => ?_⟩, ?_, ?_,
    fun k hk => ?_, fun k hki hkj t x w hw hc => ?_, fun u hu => ?_, fun u hu => ?_,
    fun u hu => ?_, fun u hu x w hw hc => ?_⟩
  · exact h.embedded.1 p hp q hq (ψ.injective_at 1 hpq)
  · have hinj : Injective (fderiv ℝ (ψ.toFun 1) (uncurry G p)) := by
      refine LeftInverse.injective (g := fderiv ℝ (ψ.invFun 1) (ψ.toFun 1
          (uncurry G p))) fun v => ?_
      have h1 := ((ψ.smooth_inv_at 1).differentiable (by simp) _).hasFDerivAt.comp (uncurry G p)
        ((ψ.smooth_at 1).differentiable (by simp) (uncurry G p)).hasFDerivAt
      rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1)] at h1
      exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) v
    intro v v' hv
    rw [hd, hd] at hv
    exact h.embedded.2 p hp (hinj hv)
  · show (fun t => ψ.toFun 1 (L.curve j t)) = fun t => G' t 0
    simp [h.axis, G']
  · have := h.axis_framing.map (ψ.smooth_at 1) (ψ.smooth_inv_at 1) (ψ.left_inv 1) (L.smooth j)
      (L.periodic j)
    show AreFramingsHomotopic (fun t => ψ.toFun 1 (L.curve j t))
      (fun t => fderiv ℝ (ψ.toFun 1) (L.curve j t) (L.framing j t)) (frameField G')
    have hfe : frameField G' = fun t => fderiv ℝ (ψ.toFun 1) (L.curve j t) (frameField G t) :=
      funext fun t => by simp [frameField, hd, h.axis, uncurry]
    rwa [hfe]
  · obtain ⟨h1, h2⟩ := h.others k hk
    exact ⟨funext fun t => congrArg _ (congrFun h1 t), funext fun t => by
      show fderiv ℝ (ψ.toFun 1) (L'.curve (e k) t) (L'.framing (e k) t) =
        fderiv ℝ (ψ.toFun 1) (L.curve k t) (L.framing k t)
      rw [h1, h2]⟩
  · exact h.avoids k hki hkj t x w hw (ψ.injective_at 1 hc)
  · obtain ⟨h1, h2⟩ := h.inside u hu
    show ψ.toFun 1 (L.curve i u) = _ ∧ fderiv ℝ (ψ.toFun 1) (L.curve i u) (L.framing i u) = _
    rw [h1, h2, map_smul, tubeNormal, tubeNormal, hd]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := h.inside' u hu
    show ψ.toFun 1 (L'.curve (e i) u) = _ ∧
      fderiv ℝ (ψ.toFun 1) (L'.curve (e i) u) (L'.framing (e i) u) = _
    rw [h1, h2, map_smul, tubeNormal, tubeNormal, hd]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := h.outside u hu
    show ψ.toFun 1 (L'.curve (e i) u) = ψ.toFun 1 (L.curve i u) ∧
      fderiv ℝ (ψ.toFun 1) (L'.curve (e i) u) (L'.framing (e i) u) =
        fderiv ℝ (ψ.toFun 1) (L.curve i u) (L.framing i u)
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · exact h.outside_avoids u hu x w hw (ψ.injective_at 1 hc)

end SpatialFramedLink

/-- Exchanges in thinner coordinates keep the Fenn–Rourke class. -/
def HasTrivialExchanges (G : ℝ → ℂ → E) : Prop :=
  ∀ r, 0 < r → ∀ L L', SpatialFramedLink.IsTubeExchange (scaledTube G r) L L' →
    L.IsFennRourkeEquivalent L'

namespace SpatialFramedLink

variable {L L' A A' : SpatialFramedLink}

lemma IsIsotopic.isFennRourkeEquivalent (h : L.IsIsotopic L') : L.IsFennRourkeEquivalent L' :=
  .rel _ _ (Or.inl h.isIsotopicUnoriented)

/-- A family of tubes carries an exchange along; the links move by isotopies. -/
theorem IsTubeExchange.exists_of_family {G : ℝ → ℝ → ℂ → E}
    (hG : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2)
    (hper : ∀ u x w, G u (x + 1) w = G u x w)
    (hemb : ∀ u ∈ Icc (0 : ℝ) 1, IsEmbeddedNear (G u) {p | ‖p.2‖ < 3}) (hG1 : IsFrameMap (G 1))
    (h : IsTubeExchange (G 0) L L') :
    ∃ A A', L.IsIsotopic A ∧ L'.IsIsotopic A' ∧ IsTubeExchange (G 1) A A' := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_of_tubeFamily hG hper (r := 5 / 2) (by norm_num)
    (by norm_num) hemb
  exact ⟨_, _, isIsotopic_stage L ψ, isIsotopic_stage L' ψ, (h.stage ψ).congr hG1
    (hemb 1 (by simp)) fun x w hw => (hψ x w hw.le).symm⟩

/-- An exchange in wider coordinates is one in thinner coordinates. -/
theorem IsTubeExchange.exists_shrink {G : ℝ → ℂ → E} (hG : IsFrameMap G) {r s : ℝ} (hs : 0 < s)
    (hsr : s ≤ r) (h : IsTubeExchange (scaledTube G r) L L') :
    ∃ A A', L.IsIsotopic A ∧ L'.IsIsotopic A' ∧ IsTubeExchange (scaledTube G s) A A' := by
  obtain ⟨hr, hemb⟩ : 0 < r ∧ IsEmbeddedNear (scaledTube G r) {p | ‖p.2‖ < 3} :=
    let ⟨_, _, _, _, h⟩ := h
    ⟨hs.trans_le hsr, h.embedded⟩
  set σ := Real.smoothTransition
  have hrad : ∀ u, s ≤ (1 - σ u) * r + σ u * s ∧ (1 - σ u) * r + σ u * s ≤ r := fun u => by
    constructor <;> nlinarith [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hcoef : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => (1 - σ y.1) * r + σ y.1 * s :=
    (((contDiff_const (c := (1 : ℝ))).sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      contDiff_const).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  have h' := IsTubeExchange.exists_of_family (L := L) (L' := L')
    (G := fun u => scaledTube G ((1 - σ u) * r + σ u * s))
    (hG.contDiff.comp (contDiff_snd.fst.prodMk (hcoef.smul contDiff_snd.snd)))
    (fun u x w => hG.periodic x _) (fun u _ => ?_)
    (hG.scaledTube (hs.trans_le (hrad 1).1)) (by simpa [σ] using h)
  · simpa [σ] using h'
  · -- a thinner tube lies in the wider one
    set a := (1 - σ u) * r + σ u * s
    have ha : 0 < a := hs.trans_le (hrad u).1
    have hc : scaledTube G a = scaledTube (scaledTube G r) (a / r)
        := funext fun x => funext fun w =>
      congrArg (G x) (by rw [smul_smul, mul_div_cancel₀ a hr.ne'])
    refine ⟨fun p hp q hq e => ?_, fun p hp v v' e => ?_⟩
    all_goals
      have hle : ∀ p : ℝ × ℂ, ‖p.2‖ < 3 → ‖(a / r) • p.2‖ < 3 := fun p hp => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ha hr)]
        nlinarith [(div_le_one hr).2 (hrad u).2, norm_nonneg p.2]
      rw [hc] at e
    · obtain ⟨k, hk⟩ := hemb.1 (p.1, (a / r) • p.2) (hle p hp) (q.1, (a / r) • q.2) (hle q hq) e
      simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, add_zero] at hk
      exact ⟨k, Prod.ext hk.1 (by simpa using smul_right_injective ℂ (div_pos ha hr).ne' hk.2)⟩
    · rw [fderiv_scaledTube (hG.scaledTube hr).contDiff,
        fderiv_scaledTube (hG.scaledTube hr).contDiff] at e
      have := hemb.2 (p.1, (a / r) • p.2) (hle p hp) e
      simp only [Prod.ext_iff] at this
      exact Prod.ext this.1 (smul_right_injective ℂ (div_pos ha hr).ne' this.2)

end SpatialFramedLink

open SpatialFramedLink in
/-- Whether exchanges are trivial does not change along families of frame maps. -/
theorem isFamilyInvariant_hasTrivialExchanges : IsFamilyInvariant HasTrivialExchanges := by
  suffices key : ∀ G : ℝ → ℝ → ℂ → E,
      (ContDiff ℝ ∞ fun y : ℝ × ℝ × ℂ => G y.1 y.2.1 y.2.2) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsFrameMap (G u)) → HasTrivialExchanges (G 1) →
        HasTrivialExchanges (G 0) by
    intro G hG hGf
    refine ⟨fun h => ?_, key G hG hGf⟩
    have := key (fun u => G (1 - u))
      (hG.comp (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd))
      (fun u hu => hGf _ ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simpa using h)
    simpa using this
  intro G hG hGf hΦ r hr L L' h
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain ⟨δ, hδ, hδ0⟩ := (((eventually_isEmbeddedNear hG hGf).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  set s := min r (δ / 3)
  have hs : 0 < s := lt_min hr (div_pos hδ0 (by norm_num))
  obtain ⟨A, A', hA, hA', hAA⟩ := h.exists_shrink (hGf 0 (by simp)) hs (min_le_left _ _)
  obtain ⟨B, B', hB, hB', hBB⟩ := IsTubeExchange.exists_of_family (L := A) (L' := A')
    (G := fun u => scaledTube (G (σ u)) s)
    (hG.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_snd.fst.prodMk (contDiff_snd.snd.const_smul s))))
    (fun u x w => (hGf _ (hσ u)).periodic x _)
    (fun u _ => (hδ _ (hσ u)).scaledTube (hGf _ (hσ u)).contDiff hs
      (by linarith [min_le_right r (δ / 3)]))
    ((hGf _ (hσ 1)).scaledTube hs) (by simpa [σ] using hAA)
  exact .trans _ _ _ ((hA.trans hB).isFennRourkeEquivalent) <| .trans _ _ _
    (hΦ s hs B B' (by simpa [σ] using hBB))
    (.symm _ _ (hA'.trans hB').isFennRourkeEquivalent)

end Canon
