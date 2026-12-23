import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkingIsotopy

/-!
# Framing numbers are invariants of isotopy
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Canon

/-- Small shifts of `γ` along `v` have Gauss integral `k` with `γ`. -/
def HasPushOffLinking (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) (k : ℤ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), gaussLinkingIntegral γ (fun t => γ t + ε • v t) = k

lemma HasPushOffLinking.of_family {Γ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hΓ : ContDiff ℝ ∞ (Function.uncurry Γ)) (hW : ContDiff ℝ ∞ (Function.uncurry W))
    (hΓp : ∀ u, Function.Periodic (Γ u) 1) (hinj : ∀ u s t, Γ u s = Γ u t → ∃ k : ℤ, t = s + k)
    (hreg : ∀ u t, deriv (Γ u) t ≠ 0) (hfr : ∀ u, IsFraming (Γ u) (W u)) {k : ℤ}
    (h : HasPushOffLinking (Γ 0) (W 0) k) : HasPushOffLinking (Γ 1) (W 1) k := by
  obtain ⟨j, hj⟩ := eventually_gaussLinkingIntegral_pushOff_eq hΓ hW hΓp
    (fun u => (hfr u).periodic) hinj hreg fun u => (hfr u).ne_smul_deriv
  obtain ⟨ε, h1, h2⟩ := (hj.and h).exists
  have : j = k := Int.cast_injective ((h1 0 (left_mem_Icc.2 zero_le_one)).symm.trans h2)
  exact hj.mono fun ε hε => this ▸ hε 1 (right_mem_Icc.2 zero_le_one)

lemma Link.deriv_comp_circleReparam_ne_zero (L : Link) (i : Fin L.numComponents)
    (h : CircleReparam) (t : ℝ) : deriv (fun t => L.curve i (h.toFun t)) t ≠ 0 := by
  rw [show (fun t => L.curve i (h.toFun t)) = L.curve i ∘ h.toFun from rfl,
    ((L.smooth i).differentiable (by simp) _).hasDerivAt.scomp t
      (h.differentiable t).hasDerivAt |>.deriv]
  exact smul_ne_zero (h.deriv_pos t).ne' (L.deriv_ne_zero i _)

lemma Link.exists_int_of_comp_circleReparam_eq (L : Link) (i : Fin L.numComponents)
    (h : CircleReparam) {s t : ℝ} (e : L.curve i (h.toFun s) = L.curve i (h.toFun t)) :
    ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := (L.eq_imp i i _ _ e).2
  exact ⟨k, h.strictMono.injective (by rw [hk, h.map_add_int])⟩

namespace SpatialFramedLink

variable (F : SpatialFramedLink) (i : Fin F.numComponents)

lemma exists_hasPushOffLinking : ∃ k, HasPushOffLinking (F.curve i) (F.framing i) k := by
  obtain ⟨k, hk⟩ := eventually_gaussLinkingIntegral_pushOff_eq
    (Γ := fun _ => F.curve i) (W := fun _ => F.framing i)
    ((F.smooth i).comp contDiff_snd) ((F.isFraming i).smooth.comp contDiff_snd)
    (fun _ => F.periodic i) (fun _ => (F.isFraming i).periodic)
    (fun _ s t e => (F.eq_imp i i s t e).2) (fun _ => F.deriv_ne_zero i)
    fun _ => (F.isFraming i).ne_smul_deriv
  exact ⟨k, hk.mono fun ε hε => hε 0 (left_mem_Icc.2 zero_le_one)⟩

lemma framingNumber_eq_of_hasPushOffLinking {k : ℤ}
    (h : HasPushOffLinking (F.curve i) (F.framing i) k) : F.framingNumber i = k := by
  have h' : Tendsto (fun ε => gaussLinkingIntegral (F.curve i) (F.pushOff i ε)) (𝓝[>] 0)
      (𝓝 (k : ℝ)) := Tendsto.congr' (h.mono fun ε hε => hε.symm) tendsto_const_nhds
  rw [framingNumber, h'.limUnder_eq, round_intCast]

lemma hasPushOffLinking_framingNumber :
    HasPushOffLinking (F.curve i) (F.framing i) (F.framingNumber i) := by
  obtain ⟨k, hk⟩ := F.exists_hasPushOffLinking i
  rwa [F.framingNumber_eq_of_hasPushOffLinking i hk]

/-- The data of an isotopy of framed links carry each framing number along. -/
theorem framingNumber_eq_of_isotopy {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (ψ : AmbientIsotopy)
    (h : Fin F.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (F.curve i t) = G.curve (e i) ((h i).toFun t))
    (K : ∀ i, AreFramingsHomotopic (fun t => G.curve (e i) ((h i).toFun t))
      (fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t))
      (fun t => G.framing (e i) ((h i).toFun t))) (i : Fin F.numComponents) :
    G.framingNumber (e i) = F.framingNumber i := by
  refine G.framingNumber_eq_of_hasPushOffLinking _ ?_
  have hψu : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) := fun u =>
    ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψu' : ∀ u, ContDiff ℝ ∞ (ψ.invFun u) := fun u =>
    ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  have hW : ContDiff ℝ ∞ (Function.uncurry fun u t =>
      fderiv ℝ (ψ.toFun u) (F.curve i t) (F.framing i t)) := by
    have he : (Function.uncurry fun u t => fderiv ℝ (ψ.toFun u) (F.curve i t) (F.framing i t)) =
        fun p => fderiv ℝ (Function.uncurry ψ.toFun) (p.1, F.curve i p.2)
          (0, F.framing i p.2) := by
      funext p
      exact DFunLike.congr_fun ((ψ.smooth.differentiable (by simp) _).hasFDerivAt.comp
        (f := fun x => (p.1, x)) (F.curve i p.2)
        ((hasFDerivAt_const p.1 _).prodMk (hasFDerivAt_id _))).fderiv _
    rw [he]
    exact ((ψ.smooth.fderiv_right (by norm_num)).comp
      (contDiff_fst.prodMk ((F.smooth i).comp contDiff_snd))).clm_apply
      (contDiff_const.prodMk ((F.isFraming i).smooth.comp contDiff_snd))
  have h1 : HasPushOffLinking (fun t => ψ.toFun 1 (F.curve i t))
      (fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t)) (F.framingNumber i) := by
    refine .of_family (Γ := fun u t => ψ.toFun u (F.curve i t))
      (W := fun u t => fderiv ℝ (ψ.toFun u) (F.curve i t) (F.framing i t))
      (ψ.smooth.comp (contDiff_fst.prodMk ((F.smooth i).comp contDiff_snd))) hW
      (fun u => (F.periodic i).comp _) (fun u s t e => (F.eq_imp i i s t ?_).2) (fun u t => ?_)
      (fun u => (F.isFraming i).map (hψu u) (hψu' u) (ψ.left_inv u) (F.smooth i) (F.periodic i)) ?_
    · simpa [ψ.left_inv] using congrArg (ψ.invFun u) e
    · intro hz
      have hd := ((hψu u).differentiable (by simp) (F.curve i t)).hasFDerivAt.comp_hasDerivAt t
        ((F.smooth i).differentiable (by simp) t).hasDerivAt
      have hinv := ((hψu' u).differentiable (by simp)
        (ψ.toFun u (F.curve i t))).hasFDerivAt.comp_hasDerivAt t hd
      rw [show ψ.invFun u ∘ ψ.toFun u ∘ F.curve i = F.curve i from
        funext fun x => ψ.left_inv u _] at hinv
      refine F.deriv_ne_zero i t (hinv.deriv.trans ?_)
      rw [← hd.deriv, show ψ.toFun u ∘ F.curve i = fun t => ψ.toFun u (F.curve i t) from rfl, hz,
        map_zero]
    · have e0 : ψ.toFun 0 = id := funext ψ.map_zero
      simpa [e0] using F.hasPushOffLinking_framingNumber i
  simp only [H] at h1
  obtain ⟨W, hWs, hWf, hW0, hW1⟩ := K i
  rw [← hW0] at h1
  have h2 := h1.of_family (Γ := fun _ t => G.curve (e i) ((h i).toFun t)) (W := W)
    ((G.smooth _).comp ((h i).smooth.comp contDiff_snd)) hWs
    (fun _ => periodic_comp_circleReparam (G.periodic _) _)
    (fun _ s t e' => G.toLink.exists_int_of_comp_circleReparam_eq _ _ e')
    (fun _ => G.toLink.deriv_comp_circleReparam_ne_zero _ _) hWf
  rw [hW1] at h2
  have h3 : HasPushOffLinking (fun t => G.curve (e i) (((h i).path 0).toFun t))
      (fun t => G.framing (e i) (((h i).path 0).toFun t)) (F.framingNumber i) := by
    refine HasPushOffLinking.of_family
      (Γ := fun u t => G.curve (e i) (((h i).path (1 - u)).toFun t))
      (W := fun u t => G.framing (e i) (((h i).path (1 - u)).toFun t))
      ((G.smooth _).comp ((h i).contDiff_path.comp
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd)))
      ((G.isFraming _).smooth.comp ((h i).contDiff_path.comp
        (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd)))
      (fun _ => periodic_comp_circleReparam (G.periodic _) _)
      (fun _ s t e' => G.toLink.exists_int_of_comp_circleReparam_eq _ _ e')
      (fun _ => G.toLink.deriv_comp_circleReparam_ne_zero _ _)
      (fun u => (G.isFraming _).comp ((h i).path (1 - u)).smooth
        (fun t => ⟨1, by simp [((h i).path (1 - u)).map_add_one]⟩) (G.smooth _)) ?_ |>
      fun h => by simpa using h
    simpa [CircleReparam.path] using h2
  simpa [CircleReparam.path] using h3

/-- An isotopy of framed links preserves the framing number of every component. -/
theorem IsIsotopic.exists_framingNumber_eq {F G : SpatialFramedLink} (hFG : F.IsIsotopic G) :
    ∃ e : Fin F.numComponents ≃ Fin G.numComponents,
      ∀ i, G.framingNumber (e i) = F.framingNumber i :=
  let ⟨e, ψ, h, H, K⟩ := hFG
  ⟨e, framingNumber_eq_of_isotopy e ψ h H K⟩

end SpatialFramedLink

end Canon
