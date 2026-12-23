import Canon.Other.Proofs.Lemmas.Knot.FramingClassification
import Canon.Other.Proofs.Lemmas.Knot.GenericPlane
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram

/-!
# Framings with one framing number are deformations of each other

A framing of a knot is determined up to deformation by its framing number: an isotopy puts the
knot in general position, and there every framing is a turned blackboard field, with one more
turn for one more in the framing number.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.SpatialFramedLink

/-- Two framings of the components of one link with equal framing numbers are homotopic. -/
theorem areFramingsHomotopic_of_framingNumber_eq {L : Link}
    {v w : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (L.curve i) (v i)) (hw : ∀ i, IsFraming (L.curve i) (w i))
    (i : Fin L.numComponents)
    (h : (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i =
      (⟨L, w, hw⟩ : SpatialFramedLink).framingNumber i) :
    AreFramingsHomotopic (L.curve i) (v i) (w i) := by
  obtain ⟨L', ⟨e, ψ, g, H⟩, hL'⟩ := L.exists_isIsotopic_isGeneric
  have hψ : ContDiff ℝ ∞ (ψ.toFun 1) := ψ.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hψ' : ContDiff ℝ ∞ (ψ.invFun 1) := ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => ψ.toFun 1 (L.curve i t) with hγdef
  have hγH : γ = fun t => L'.curve (e i) ((g i).toFun t) := funext fun t => H i t
  have himm : IsShadowImmersed γ := by
    refine ⟨hψ.comp (L.smooth i), fun t => congrArg (ψ.toFun 1) (L.periodic i t), fun t => ?_⟩
    have hd : deriv γ t = deriv (g i).toFun t • deriv (L'.curve (e i)) ((g i).toFun t) := by
      rw [hγH]
      exact (((L'.smooth (e i)).differentiable (by simp) _).hasDerivAt.scomp t
        ((g i).differentiable t).hasDerivAt).deriv
    have h0 := (L'.isShadowImmersed hL'.immersed (e i)).sq_pos ((g i).toFun t)
    rw [hd]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    exact mul_pos (pow_pos ((g i).deriv_pos t) 2) h0
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t hst =>
    (L.eq_imp i i s t (by simpa [hγdef, ψ.left_inv] using congrArg (ψ.invFun 1) hst)).2
  obtain ⟨t₀, ht₀⟩ := hL'.exists_simple_parameter (e i)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁, (g i).toFun t₁ = t₀ :=
    ⟨(g i).symm.toFun t₀, (g i).toFun_symm t₀⟩
  obtain ⟨K, hK⟩ := himm.exists_hasPushOffLinking_turned hinj (t₀ := t₁) fun s e0 e1 => by
    rw [hγH] at e0 e1
    simp only [ht₁] at e0 e1
    obtain ⟨k, hk⟩ := ht₀ ((g i).toFun s) (by simp [Link.shadow, e0, e1])
    exact ⟨k, (g i).strictMono.injective (by rw [(g i).map_add_int, ht₁, hk])⟩
  -- each framing is carried to a turned field, whose turns give its framing number
  have key : ∀ u : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3),
      ∀ hu : ∀ i, IsFraming (L.curve i) (u i), ∃ k : ℤ,
        AreFramingsHomotopic γ (fun t => fderiv ℝ (ψ.toFun 1) (L.curve i t) (u i t))
            (turnedField γ fun t => k * (2 * Real.pi) * t) ∧
          (⟨L, u, hu⟩ : SpatialFramedLink).framingNumber i = K + k := fun u hu => by
    have hf : IsFraming γ fun t => fderiv ℝ (ψ.toFun 1) (L.curve i t) (u i t) :=
      (hu i).map hψ hψ' (ψ.left_inv 1) (L.smooth i) (L.periodic i)
    obtain ⟨k, hk⟩ := himm.exists_areFramingsHomotopic_turnedField hf
    have hhom := hk (fun t => k * (2 * Real.pi) * t) (contDiff_const.mul contDiff_id)
      fun t => by ring
    refine ⟨k, hhom, ?_⟩
    obtain ⟨W, hWs, hWf, hW0, hW1⟩ := hhom.symm
    have h1 := HasPushOffLinking.of_family (Γ := fun _ => γ) (W := W)
      ((hψ.comp (L.smooth i)).comp contDiff_snd) hWs (fun _ => himm.periodic) (fun _ => hinj)
      (fun _ t h => by simpa [h] using himm.sq_pos t) hWf (hW0 ▸ hK k)
    rw [hW1] at h1
    have h2 : HasPushOffLinking γ (fun t => fderiv ℝ (ψ.toFun 1) (L.curve i t) (u i t))
        ((⟨L, u, hu⟩ : SpatialFramedLink).framingNumber i) := by
      let L₁ : Link :=
        { numComponents := L.numComponents
          curve := fun j t => ψ.toFun 1 (L.curve j t)
          smooth := fun j => hψ.comp (L.smooth j)
          periodic := fun j t => congrArg (ψ.toFun 1) (L.periodic j t)
          deriv_ne_zero := fun j t => by
            rw [show (fun t => ψ.toFun 1 (L.curve j t)) = fun t => L'.curve (e j) ((g j).toFun t)
              from funext (H j)]
            exact L'.deriv_comp_circleReparam_ne_zero _ _ t
          eq_imp := fun j k s t hst =>
            L.eq_imp j k s t (by simpa [ψ.left_inv] using congrArg (ψ.invFun 1) hst) }
      let G : SpatialFramedLink :=
        ⟨L₁, fun j t => fderiv ℝ (ψ.toFun 1) (L.curve j t) (u j t),
          fun j => (hu j).map hψ hψ' (ψ.left_inv 1) (L.smooth j) (L.periodic j)⟩
      have hG := G.hasPushOffLinking_framingNumber i
      have hnum := framingNumber_eq_of_isotopy (F := ⟨L, u, hu⟩) (G := G) (Equiv.refl _) ψ
        (fun _ => .id) (fun j t => by simp [G, L₁, CircleReparam.id])
        (fun j => by
          simpa [G, L₁, CircleReparam.id] using
            ((hu j).map hψ hψ' (ψ.left_inv 1) (L.smooth j) (L.periodic j)).homotopic_refl) i
      rw [Equiv.refl_apply] at hnum
      rw [← hnum]
      exact hG
    obtain ⟨ε, ha, hb⟩ := (h1.and h2).exists
    exact_mod_cast hb.symm.trans ha
  obtain ⟨a, ha, hva⟩ := key v hv
  obtain ⟨b, hb, hwb⟩ := key w hw
  obtain rfl : a = b := by omega
  have hback := (ha.trans hb.symm).map hψ' hψ (ψ.right_inv 1) (hψ.comp (L.smooth i)) himm.periodic
  have hid : ∀ x y, fderiv ℝ (ψ.invFun 1) (ψ.toFun 1 x) (fderiv ℝ (ψ.toFun 1) x y) = y :=
    fun x y => by
      have h2 := (hψ'.differentiable (by simp) _).hasFDerivAt.comp x
        (hψ.differentiable (by simp) x).hasFDerivAt
      rw [show ψ.invFun 1 ∘ ψ.toFun 1 = id from funext (ψ.left_inv 1)] at h2
      exact DFunLike.congr_fun (h2.unique (hasFDerivAt_id _)) y
  simpa [hγdef, ψ.left_inv, hid] using hback

/-- The components of any link carry framings with any given framing numbers. -/
theorem exists_framingNumber_eq_apply (L : Link) (n : Fin L.numComponents → ℤ) :
    ∃ (v : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
      (hv : ∀ i, IsFraming (L.curve i) (v i)),
      ∀ i, (⟨L, v, hv⟩ : SpatialFramedLink).framingNumber i = n i := by
  -- a number common to all components is enough, as each number sees one component only
  have hex : ∀ i, ∃ v, IsFraming (L.curve i) v ∧ HasPushOffLinking (L.curve i) v (n i) := by
    intro i
    obtain ⟨⟨M, v, hv⟩, rfl, hn⟩ := exists_toLink_eq_framingNumber L (n i)
    refine ⟨v i, hv i, ?_⟩
    have h := hasPushOffLinking_framingNumber ⟨_, v, hv⟩ i
    rwa [hn i] at h
  choose v hv hn using hex
  exact ⟨v, hv, fun i => framingNumber_eq_of_hasPushOffLinking _ i (hn i)⟩

/-- An isotopy of the links that keeps the framing numbers is one of the framed links. -/
theorem isIsotopicVia_of_framingNumber_eq {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents) (ψ : AmbientIsotopy)
    (h : Fin F.numComponents → CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (F.curve i t) = G.curve (e i) ((h i).toFun t))
    (hn : ∀ i, G.framingNumber (e i) = F.framingNumber i) : F.IsIsotopicVia G e := by
  refine ⟨ψ, h, H, fun i => ?_⟩
  have hψ : ∀ u, ContDiff ℝ ∞ (ψ.toFun u) ∧ ContDiff ℝ ∞ (ψ.invFun u) := fun u =>
    ⟨ψ.smooth.comp (contDiff_const.prodMk contDiff_id),
      ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)⟩
  let M : Link :=
    { numComponents := F.numComponents
      curve := fun i t => G.curve (e i) ((h i).toFun t)
      smooth := fun i => (G.smooth _).comp (h i).smooth
      periodic := fun i => periodic_comp_circleReparam (G.periodic _) _
      deriv_ne_zero := fun i => G.toLink.deriv_comp_circleReparam_ne_zero _ _
      eq_imp := fun i k s t hst => F.eq_imp i k s t (by
        rw [← H, ← H] at hst
        simpa [ψ.left_inv] using congrArg (ψ.invFun 1) hst) }
  have hw : ∀ i, IsFraming (M.curve i)
      fun t => fderiv ℝ (ψ.toFun 1) (F.curve i t) (F.framing i t) := fun i => by
    have := (F.isFraming i).map (hψ 1).1 (hψ 1).2 (ψ.left_inv 1) (F.smooth i) (F.periodic i)
    rwa [show (fun t => ψ.toFun 1 (F.curve i t)) = M.curve i from funext (H i)] at this
  have hv : ∀ i, IsFraming (M.curve i) fun t => G.framing (e i) ((h i).toFun t) := fun i =>
    IsFraming.comp (h := (h i).toFun) (h i).smooth (fun t => ⟨1, by simp [(h i).map_add_one]⟩)
      (G.smooth _) (G.isFraming _)
  refine areFramingsHomotopic_of_framingNumber_eq hw hv i ?_
  have h₁ := framingNumber_eq_of_isotopy (F := F) (G := ⟨M, _, hw⟩) (Equiv.refl _) ψ
    (fun _ => .id) H (fun i => (hw i).homotopic_refl) i
  have h₂ := framingNumber_eq_of_isotopy (F := ⟨M, _, hv⟩) (G := G) e .refl h
    (fun i t => rfl) (fun i => by
      simpa [AmbientIsotopy.refl, M] using (hv i).homotopic_refl) i
  exact h₁.trans ((hn i).symm.trans h₂)

end Canon.SpatialFramedLink
