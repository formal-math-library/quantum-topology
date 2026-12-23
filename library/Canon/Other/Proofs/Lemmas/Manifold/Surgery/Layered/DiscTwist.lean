import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.Framing.OneTurn
import Canon.Other.Proofs.Lemmas.Manifold.Cylinder
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DiscBlowDown
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# A lowest twist along the rim of a disc below is removed

The lowest component of a layered link is framed one turn away from its surface. If it bounds a
disc below the levels from zero on, its shift upwards does not link it, so its framing number is
`±1` and a blow-down removes it. What remains is the layered link of the other letters, raised by
one level, which is moved down by an isotopy.

## Main definitions

* `LayerCollar.shift c r`: the collar with levels moved by `r`.

## Main results

* `LayerCollar.equivalent_cons_of_boundsDiscBelow`
-/

noncomputable section

open Set Function Metric Real
open scoped Manifold ContDiff

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- The collar with its levels moved by `r`. -/
def shift (r : ℝ) : LayerCollar F where
  toFun q := c.toFun (q.1, q.2 + r)
  isLocalDiffeomorph :=
    let τ : ℝ ≃ₘ⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ :=
      { toEquiv := Equiv.addRight r
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    c.isLocalDiffeomorph.comp ((Diffeomorph.refl (𝓡 2) F ∞).prodCongr τ).isLocalDiffeomorph
  injective _ _ h := by
    have e := Prod.ext_iff.1 (c.injective h)
    exact Prod.ext e.1 (by simpa using e.2)

/-- A band thickened at a raised level. -/
theorem thickBand_add (b : SignedBand F) (z r : ℝ) :
    c.thickBand b (z + r) = fun p => c.thickBand b z (p + ((0, 0), r)) := funext fun p => by
  show c.toFun (b.band p.1, z + r + p.2) = c.toFun (b.band (p.1 + 0), z + (p.2 + r))
  rw [add_zero, add_comm p.2, add_assoc]

/-- A band thickened along a shifted collar. -/
theorem thickBand_shift (b : SignedBand F) (z r : ℝ) :
    (c.shift r).thickBand b z = c.thickBand b (z + r) := funext fun p => by
  simp [thickBand, shift, add_right_comm]

/-- The curves of a shifted layered link. -/
theorem layeredLink_shift_curve (v : List (SignedBand F)) (r : ℝ) (i : Fin v.length) (t : ℝ) :
    ((c.shift r).layeredLink v).curve i t = c.thickBand v[i] i ((t, 0), r) := by
  show (c.shift r).thickBand v[i] i _ = _
  rw [thickBand_shift, thickBand_add]
  simp

/-- The framings of a shifted layered link. -/
theorem layeredLink_shift_framing (v : List (SignedBand F)) (r : ℝ) (i : Fin v.length) (t : ℝ) :
    ((c.shift r).layeredLink v).framing i t =
      fderiv ℝ (c.thickBand v[i] i) ((t, 0), r) (turn (v[i]).sign t) := by
  show fderiv ℝ ((c.shift r).thickBand v[i] i) _ _ = _
  rw [thickBand_shift, thickBand_add, fderiv_comp_add_right]
  simp

/-- Moving all levels by one does not change the layered link up to isotopy. -/
theorem isIsotopic_shift_one (v : List (SignedBand F)) :
    ((c.shift 1).layeredLink v).IsIsotopic (c.layeredLink v) := by
  let H : Fin v.length → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u t =>
    c.thickBand v[i] i ((t, 0), 1 - u)
  have hH : ∀ i, ContDiff ℝ ∞ (uncurry (H i)) := fun i =>
    (c.contDiff_thickBand v[i] i).comp
      ((contDiff_snd.prodMk contDiff_const).prodMk (contDiff_const.sub contDiff_fst))
  have hHu : ∀ i u, ((c.shift (1 - u)).layeredLink v).curve i = H i u := fun i u =>
    funext (c.layeredLink_shift_curve v (1 - u) i)
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family hH (a := 0) (b := 1)
    fun u _ => ⟨((c.shift (1 - u)).layeredLink v).toLink, Equiv.refl _, fun i => hHu i u⟩
  have hcurve : ∀ i t, (c.layeredLink v).curve i t = H i 1 t := fun i t => by
    simp [H, layeredLink, thickBand]
  refine ⟨Equiv.refl _, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (F := (c.shift 1).layeredLink v) (G := c.layeredLink v) (Equiv.refl _) ψ
    (fun _ => .id) (fun i t => ?_) fun i => ?_⟩
  · show ψ.toFun 1 (((c.shift 1).layeredLink v).curve i t) = (c.layeredLink v).curve i t
    have h1 := congrFun (hHu i 0) t
    rw [sub_zero] at h1
    exact ((congrArg (ψ.toFun 1) h1).trans (hψ i t)).trans (hcurve i t).symm
  refine (c.layeredLink v).framingNumber_eq_of_hasPushOffLinking i ?_
  have hW : ContDiff ℝ ∞ (uncurry fun u t => ((c.shift (1 - u)).layeredLink v).framing i t) := by
    rw [show (uncurry fun u t => ((c.shift (1 - u)).layeredLink v).framing i t) = fun p =>
      fderiv ℝ (c.thickBand v[i] i) ((p.2, 0), 1 - p.1) (turn (v[i]).sign p.2) from
        funext fun p => c.layeredLink_shift_framing v _ i p.2]
    exact (((c.contDiff_thickBand v[i] i).fderiv_right le_rfl).comp
      ((contDiff_snd.prodMk contDiff_const).prodMk (contDiff_const.sub contDiff_fst))).clm_apply
      ((contDiff_const.prodMk (contDiff_const.mul contDiff_snd).cos).prodMk
        (contDiff_const.mul (contDiff_const.mul contDiff_snd).sin))
  have h := HasPushOffLinking.of_family (Γ := H i)
    (W := fun u t => ((c.shift (1 - u)).layeredLink v).framing i t) (hH i) hW
    (fun u => hHu i u ▸ ((c.shift (1 - u)).layeredLink v).periodic i)
    (fun u s t e => (((c.shift (1 - u)).layeredLink v).eq_imp i i s t (by rwa [hHu i u])).2)
    (fun u => hHu i u ▸ ((c.shift (1 - u)).layeredLink v).deriv_ne_zero i)
    (fun u => hHu i u ▸ ((c.shift (1 - u)).layeredLink v).isFraming i)
    (k := ((c.shift 1).layeredLink v).framingNumber i) (by
      rw [← hHu i 0, sub_zero]
      exact ((c.shift 1).layeredLink v).hasPushOffLinking_framingNumber i)
  have e : (fun t => ((c.shift (1 - 1)).layeredLink v).framing i t) = (c.layeredLink v).framing i :=
    funext fun t => (c.layeredLink_shift_framing v _ i t).trans (by rw [sub_self]; rfl)
  rw [← funext (hcurve i), e] at h
  exact h

/-- The disc below meets no positive level. -/
theorem apply_ne_disc {x : SimpleClosedCurve (𝓡 2) F} {d : ℂ → EuclideanSpace ℝ (Fin 3)}
    (hrim : d '' sphere 0 1 = (fun p => c.toFun (p, 0)) '' x.range)
    (hbelow : Disjoint (d '' ball 0 1) (c.toFun '' (univ ×ˢ Ici 0))) (p : F) {r : ℝ} (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : c.toFun (p, r) ≠ d z := fun e => by
  rcases hz.eq_or_lt with h | h
  · obtain ⟨q, -, hq⟩ : d z ∈ (fun p => c.toFun (p, 0)) '' x.range :=
      hrim ▸ mem_image_of_mem d (mem_sphere_zero_iff_norm.2 h)
    exact hr.ne (Prod.ext_iff.1 (c.injective (hq.trans e.symm))).2
  · exact disjoint_left.1 hbelow (mem_image_of_mem d (mem_ball_zero_iff.2 h))
      (e ▸ mem_image_of_mem c.toFun ⟨mem_univ p, hr.le⟩)

/-- The lowest component over a disc below has framing number `±1`. -/
theorem framingNumber_zero_of_boundsDiscBelow (b : SignedBand F) (v : List (SignedBand F))
    (h : c.BoundsDiscBelow b.core) :
    (c.layeredLink (b :: v)).framingNumber (⟨0, by simp [layeredLink]⟩) = 1 ∨
      (c.layeredLink (b :: v)).framingNumber (⟨0, by simp [layeredLink]⟩) = -1 := by
  obtain ⟨d, hd, himm, hinj, hrim, hbelow⟩ := h
  set B := c.layeredLink (b :: v)
  set i₀ : Fin B.numComponents := ⟨0, by simp [B, layeredLink]⟩
  -- flatten the disc
  obtain ⟨Θ, hcircle, -⟩ := exists_ambientIsotopy_flatDisc isClosed_empty hd himm hinj
    fun z _ => notMem_empty _
  set T := c.thickBand b 0
  let G : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => Θ.toFun 1 (T p)
  have hT : ContDiff ℝ ∞ T := c.contDiff_thickBand b 0
  have hG : ContDiff ℝ ∞ G := (Θ.smooth_at 1).comp hT
  have hGd : ∀ p, fderiv ℝ G p = (fderiv ℝ (Θ.toFun 1) (T p)).comp (fderiv ℝ T p) := fun p =>
    fderiv_comp p ((Θ.smooth_at 1).differentiable (by simp) _) (hT.differentiable (by simp) _)
  have hGi : ∀ p, Injective (fderiv ℝ G p) := fun p => by
    have e : T = Θ.invFun 1 ∘ G := funext fun q => (Θ.left_inv 1 _).symm
    have h := c.injective_fderiv_thickBand b 0 p
    rw [show c.thickBand b 0 = Θ.invFun 1 ∘ G from e,
      fderiv_comp p ((Θ.smooth_inv_at 1).differentiable (by simp) _)
        (hG.differentiable (by simp) _)] at h
    exact Injective.of_comp h
  set γ := (B.stage Θ 1).curve i₀
  have hγT : ∀ t, B.curve i₀ t = T ((t, 0), 0) := fun t => by simp [B, i₀, T, layeredLink]
  have hγ : ∀ t, γ t = G ((t, 0), 0) := fun t => congrArg (Θ.toFun 1) (hγT t)
  have hdγ : ∀ t, deriv γ t = fderiv ℝ G ((t, 0), 0) ((1, 0), 0) := fun t => by
    rw [funext hγ]
    exact (((hG.differentiable (by simp)) ((t, 0), 0)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk
        (hasDerivAt_const t (0 : ℝ)))).deriv
  -- the image is the flat circle
  have hrange : range (B.curve i₀) = d '' sphere 0 1 := by
    rw [hrim, funext hγT, SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext fun t => by simp [T, thickBand, SignedBand.core])
  have hflat : ∀ t, γ t ∈ horizontalUnitCircle := fun t => by
    rw [← hcircle, ← hrange, ← range_comp]
    exact mem_range_self (f := Θ.toFun 1 ∘ B.curve i₀) t
  have hinjγ : ∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k := fun s t e =>
    ((B.stage Θ 1).eq_imp i₀ i₀ s t e).2
  have hzero : ∀ t, deriv γ t 2 = 0 := fun t => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (((B.stage Θ 1).smooth i₀).differentiable (by simp) t).hasDerivAt)
    rw [show (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ γ = fun _ => (0 : ℝ) from
      funext fun s => (hflat s).2] at h
    exact h.unique (hasDerivAt_const t 0)
  have hshadow : IsShadowImmersed γ := by
    refine ⟨(B.stage Θ 1).smooth i₀, (B.stage Θ 1).periodic i₀, fun t => ?_⟩
    by_contra hle
    refine (B.stage Θ 1).deriv_ne_zero i₀ t (PiLp.ext fun j => ?_)
    have h0 : deriv γ t 0 = 0 := by nlinarith [sq_nonneg (deriv γ t 1), sq_nonneg (deriv γ t 0)]
    have h1 : deriv γ t 1 = 0 := by nlinarith [sq_nonneg (deriv γ t 1), sq_nonneg (deriv γ t 0)]
    fin_cases j
    exacts [h0, h1, hzero t]
  have h₀ : ∀ s, γ s 0 = γ 0 0 → γ s 1 = γ 0 1 → ∃ k : ℤ, s = 0 + k := fun s e0 e1 => by
    refine hinjγ 0 s (PiLp.ext fun j => ?_)
    fin_cases j
    exacts [e0.symm, e1.symm, (hflat 0).2.trans (hflat s).2.symm]
  -- the two vectors of the frame
  have hper : ∀ q, G (q + ((1, 0), 0)) = G q := fun q => congrArg (Θ.toFun 1) (by
    simp only [T, thickBand, Prod.fst_add, Prod.snd_add, add_zero]
    rw [show q.1 + ((1 : ℝ), (0 : ℝ)) = (q.1.1 + 1, q.1.2) from Prod.ext rfl (add_zero _),
      b.isAnnularBand.periodic])
  have hDp : ∀ t, fderiv ℝ G ((t + 1, 0), 0) = fderiv ℝ G ((t, 0), 0) := fun t => by
    rw [show (((t + 1, 0), 0) : (ℝ × ℝ) × ℝ) = ((t, 0), 0) + ((1, 0), 0) by simp,
      ← fderiv_comp_add_right, funext hper]
  let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => G ((q.1, 0), q.2)
  have hP : ContDiff ℝ ∞ P :=
    hG.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  have hPd : ∀ t, fderiv ℝ P (t, 0) (0, 1) = fderiv ℝ G ((t, 0), 0) ((0, 0), 1) := fun t => by
    have h := ((hG.differentiable (by simp)) ((t, 0), 0)).hasFDerivAt.comp (t, (0 : ℝ))
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).prodMk
        (hasFDerivAt_const (0 : ℝ) (t, (0 : ℝ)))).prodMk hasFDerivAt_snd)
    rw [show P = G ∘ fun q : ℝ × ℝ => ((q.1, 0), q.2) from rfl, h.fderiv]
    simp
  set a := fun t => fderiv ℝ G ((t, 0), 0) ((0, 1), 0)
  have hab : ∀ (t x y r : ℝ), x • a t + y • fderiv ℝ G ((t, 0), 0) ((0, 0), 1) = r • deriv γ t →
      x = 0 ∧ y = 0 := fun t x y r e => by
    rw [hdγ, ← map_smul, ← map_smul, ← map_smul, ← map_add] at e
    have := hGi _ e
    simp at this
    exact ⟨this.1.2, this.2⟩
  have hb : IsFraming γ fun t => fderiv ℝ P (t, 0) (0, 1) := by
    simp only [hPd]
    refine ⟨((hG.fderiv_right le_rfl).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply contDiff_const,
      fun t => by simp only [hDp], fun t r e => ?_⟩
    exact one_ne_zero (hab t 0 1 r (by simpa using e)).2
  have hb0 := hshadow.hasPushOffLinking_zero_of_disc hinjγ hP
    (fun η t => by simpa [P] using hper ((t, 0), η))
    (fun t => (hγ t).symm) hb ((Θ.smooth_at 1).continuous.comp hd.continuous)
    ((Θ.injective_at 1).injOn.comp hinj (mapsTo_univ _ _))
    (fun t => by
      obtain ⟨z, hz, e⟩ := hrange ▸ mem_range_self (f := B.curve i₀) t
      exact ⟨z, sphere_subset_closedBall hz, congrArg (Θ.toFun 1) e⟩)
    fun η hη t z hz e => c.apply_ne_disc hrim hbelow _ hη hz (by
      simpa [T, thickBand] using Θ.injective_at 1 e)
  simp only [hPd] at hb hb0
  set s : ℤ := -(b.sign : ℤ)
  have hs : s = 1 ∨ s = -1 := by
    rcases Int.units_eq_one_or b.sign with e | e <;> simp [s, e]
  have hfr : (B.stage Θ 1).framing i₀ = fun t => cos (2 * π * t) • a t +
      ((s : ℝ) * sin (2 * π * t)) • fderiv ℝ G ((t, 0), 0) ((0, 0), 1) := funext fun t => by
    have e : B.framing i₀ t = fderiv ℝ T ((t, 0), 0) (turn b.sign t) := by
      simp [B, i₀, T, layeredLink]
    show fderiv ℝ (Θ.toFun 1) (B.curve i₀ t) (B.framing i₀ t) = _
    rw [e, hγT, ← map_smul, ← map_smul, ← map_add, hGd, ContinuousLinearMap.comp_apply]
    simp [turn, s]
  obtain ⟨k, hk, hlk⟩ := hshadow.exists_hasPushOffLinking_oneTurn hinjγ h₀
    (((hG.continuous_fderiv (by simp)).comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)).clm_apply continuous_const)
    (fun t => congrArg (· ((0, 1), 0)) (hDp t)) hb hab hb0 hs (hfr ▸ (B.stage Θ 1).isFraming i₀)
  have hnum := (B.stage Θ 1).framingNumber_eq_of_hasPushOffLinking i₀ (hfr ▸ hlk)
  have hvia : B.IsIsotopicVia (B.stage Θ 1) (Equiv.refl _) :=
    ⟨Θ, fun _ => .id, fun _ _ => rfl, fun j => ((B.stage Θ 1).isFraming j).homotopic_refl⟩
  rw [← hvia.framingNumber_eq i₀]
  exact hnum.symm ▸ hk

/-- A lowest letter along the rim of a disc below may be left out. -/
theorem equivalent_cons_of_boundsDiscBelow (b : SignedBand F) (v : List (SignedBand F))
    (h : c.BoundsDiscBelow b.core) : c.Equivalent (b :: v) v := by
  have hf := c.framingNumber_zero_of_boundsDiscBelow b v h
  obtain ⟨d, hd, himm, hinj, hrim, hbelow⟩ := h
  have hblow : ((c.shift 1).layeredLink v).IsBlowUp (c.layeredLink (b :: v)) := by
    refine SpatialFramedLink.isBlowUp_of_disc (finSuccEquiv v.length).symm (fun k => ⟨?_, ?_⟩)
      hd himm hinj ?_ (fun z hz k t e => ?_) hf
    · refine funext fun t => Eq.trans ?_ (c.layeredLink_shift_curve v 1 k t).symm
      show c.thickBand v[(k : ℕ)] (((k : ℕ) + 1 : ℕ) : ℝ) ((t, 0), 0) = _
      rw [Nat.cast_succ, thickBand_add]
      simp
      rfl
    · refine funext fun t => Eq.trans ?_ (c.layeredLink_shift_framing v 1 k t).symm
      show fderiv ℝ (c.thickBand v[(k : ℕ)] (((k : ℕ) + 1 : ℕ) : ℝ)) ((t, 0), 0)
        (turn (v[(k : ℕ)]).sign t) = _
      rw [Nat.cast_succ, thickBand_add, fderiv_comp_add_right]
      simp
      rfl
    · show range (fun t => c.thickBand b ((0 : ℕ) : ℝ) ((t, 0), 0)) = _
      rw [hrim, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext fun t => by simp [thickBand, SignedBand.core])
    · replace e := (c.layeredLink_shift_curve v 1 k t).symm.trans e
      exact c.apply_ne_disc hrim hbelow _ (by positivity : (0 : ℝ) < (k : ℕ) + 1) hz e
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (.inr (.inl hblow))))
    (.rel _ _ (.inl (c.isIsotopic_shift_one v).isIsotopicUnoriented))

end Canon.LayerCollar
