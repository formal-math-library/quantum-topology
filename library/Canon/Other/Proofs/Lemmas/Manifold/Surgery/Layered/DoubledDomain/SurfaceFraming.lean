import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.Domain
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar

/-!
# The framing of layered cores on doubles of discs with holes

Along a curve on the double with immersed shadow the normal plane of the surface meets the plane
of the blackboard and vertical fields in the line of `(z, w)`, with `w` the change of the potential
along the blackboard field. The framing of a band's core turned once is therefore the blackboard
framing turned as often as that vector, give or take one.

## Main results

* `HoledDisc.exists_turn_homotopic`.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A field is a multiple of the velocity and a normal field of the blackboard and vertical
vectors. -/
theorem IsShadowImmersed.exists_decomposition {γ v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : IsShadowImmersed γ) (hv : ContDiff ℝ ∞ v) (hvp : Periodic v 1) :
    ∃ a b c : ℝ → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ c ∧
      Periodic a 1 ∧ Periodic b 1 ∧ Periodic c 1 ∧
      ∀ t, v t = a t • deriv γ t + normalField γ b c t := by
  have hd := contDiff_euclidean.1 hγ.contDiff_deriv
  have hv' := contDiff_euclidean.1 hv
  set D : ℝ → ℝ := fun t => deriv γ t 0 ^ 2 + deriv γ t 1 ^ 2 with hD
  have hD0 : ∀ t, D t ≠ 0 := fun t => (hγ.sq_pos t).ne'
  have hDs : ContDiff ℝ ∞ D := ((hd 0).pow 2).add ((hd 1).pow 2)
  set a : ℝ → ℝ := fun t => (v t 0 * deriv γ t 0 + v t 1 * deriv γ t 1) / D t with ha
  set b : ℝ → ℝ := fun t => (v t 1 * deriv γ t 0 - v t 0 * deriv γ t 1) / D t with hb
  set c : ℝ → ℝ := fun t => v t 2 - a t * deriv γ t 2 with hc
  have hap : Periodic a 1 := fun t => by simp [ha, hD, hvp t, hγ.periodic_deriv]
  refine ⟨a, b, c, (((hv' 0).mul (hd 0)).add ((hv' 1).mul (hd 1))).div hDs hD0,
    (((hv' 1).mul (hd 0)).sub ((hv' 0).mul (hd 1))).div hDs hD0,
    (hv' 2).sub (((((hv' 0).mul (hd 0)).add ((hv' 1).mul (hd 1))).div hDs hD0).mul (hd 2)), hap,
    fun t => by simp [hb, hD, hvp t, hγ.periodic_deriv],
    fun t => by simp [hc, hvp t, hap t, hγ.periodic_deriv], fun t => ?_⟩
  ext j
  fin_cases j <;> simp [normalField, blackboardField, hc] <;>
    (simp only [ha, hb]; field_simp [hD0 t]; simp only [hD]; ring)

/-- Adding a multiple of the velocity keeps a framing. -/
theorem IsFraming.add_smul_deriv {γ v : ℝ → EuclideanSpace ℝ (Fin 3)} {a : ℝ → ℝ}
    (hv : IsFraming γ v) (hγ : ContDiff ℝ ∞ (deriv γ)) (hγp : Periodic (deriv γ) 1)
    (ha : ContDiff ℝ ∞ a) (hap : Periodic a 1) :
    IsFraming γ fun t => a t • deriv γ t + v t where
  smooth := (ha.smul hγ).add hv.smooth
  periodic t := by simp [hap t, hγp t, hv.periodic t]
  ne_smul_deriv t r h := hv.ne_smul_deriv t (r - a t) (by rw [sub_smul, ← h, add_sub_cancel_left])

/-- A nowhere vanishing continuous function has one sign. -/
theorem exists_sign_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ t, f t ≠ 0) :
    ∃ s : ℤˣ, ∀ t, 0 < ((s : ℤ) : ℝ) * f t := by
  rcases (h 0).lt_or_gt with h0 | h0
  · refine ⟨-1, fun t => ?_⟩
    by_contra hc
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn
      (mem_uIcc.2 (.inl ⟨h0.le, by simpa using hc⟩) : (0 : ℝ) ∈ uIcc (f 0) (f t))
    exact h x hx
  · refine ⟨1, fun t => ?_⟩
    by_contra hc
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := t) hf.continuousOn
      (mem_uIcc.2 (.inr ⟨by simpa using hc, h0.le⟩) : (0 : ℝ) ∈ uIcc (f 0) (f t))
    exact h x hx

namespace HoledDisc

variable {g : ℕ} (D : HoledDisc g)

/-- The differential of the function of the double. -/
theorem fderiv_height_apply (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ D.height x v = x 2 * v 2 - fderiv ℝ D.potential (planar x) (planar v) := by
  have h1 := (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt (x := x)).pow 2).mul_const
    (2⁻¹ : ℝ)
  have h2 := ((D.contDiff_potential.differentiable (by simp) (planar x)).hasFDerivAt).comp x
    planar.hasFDerivAt
  have h : HasFDerivAt D.height _ x := (h1.sub h2).congr_of_eventuallyEq
    (.of_forall fun y => show D.height y = _ by simp [height, div_eq_mul_inv])
  rw [h.fderiv]
  simp
  ring

/-- The change of the potential along the blackboard field of a curve. -/
def normalSlope (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  fderiv ℝ D.potential (planar (γ t)) (planar (blackboardField γ t))

/-- The projected blackboard field is the projected velocity turned by a quarter. -/
theorem planar_blackboardField (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    planar (blackboardField γ t) = Complex.I * planar (deriv γ t) :=
  Complex.ext (by simp [blackboardField]) (by simp [blackboardField])

/-- The slope is smooth. -/
theorem contDiff_normalSlope {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsShadowImmersed γ) :
    ContDiff ℝ ∞ (D.normalSlope γ) := by
  have h : ContDiff ℝ ∞ fun t => planar (blackboardField γ t) := by
    simp only [planar_blackboardField]
    exact contDiff_const.mul (planar.contDiff.comp hγ.contDiff_deriv)
  exact ((D.contDiff_potential.fderiv_right le_rfl).comp
    (planar.contDiff.comp hγ.smooth)).clm_apply h

/-- The slope has period one. -/
theorem periodic_normalSlope {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : IsShadowImmersed γ) :
    Periodic (D.normalSlope γ) 1 := fun t => by
  simp [normalSlope, planar_blackboardField, hγ.periodic t, hγ.periodic_deriv]

/-- The differential of the function on a field along a curve of the surface. -/
theorem fderiv_height_normalField {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (b c : ℝ → ℝ) (t : ℝ) :
    fderiv ℝ D.height (γ t) (normalField γ b c t) =
      γ t 2 * c t - b t * D.normalSlope γ t := by
  have hp : planar (normalField γ b c t) = b t • planar (blackboardField γ t) := by
    apply Complex.ext <;>
      simp [normalField, blackboardField]
  rw [fderiv_height_apply, hp, map_smul, normalSlope, smul_eq_mul]
  simp [normalField, blackboardField]

/-- The turned framing of a band's core on the double, read in the blackboard frame: its turns are
those of `(z, w)` and one more or one less. -/
theorem exists_turn_homotopic (C : D.regularFunction.LevelCollar) (b : SignedBand D.Surface)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hcore : ∀ t, C.layerCollar.thickBand b 0 ((t, 0), 0) = γ t)
    (hγ : IsShadowImmersed γ) (hne : ∀ t, γ t 2 ≠ 0 ∨ D.normalSlope γ t ≠ 0) {l : ℝ → ℂ} {k : ℤ}
    (hl : ContDiff ℝ ∞ l)
    (hexp : ∀ t, Complex.exp (l t) = (γ t 2 : ℂ) + (D.normalSlope γ t : ℂ) * Complex.I)
    (hlk : ∀ t, l (t + 1) = l t + k * (2 * π * Complex.I)) :
    ∃ s : ℤˣ, ∀ ε : ℤˣ, ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ →
      (∀ t, θ (t + 1) = θ t + (k - (ε : ℤ) * (s : ℤ) : ℤ) * (2 * π)) →
      AreFramingsHomotopic γ
        (fun t => fderiv ℝ (C.layerCollar.thickBand b 0) ((t, 0), 0) (LayerCollar.turn ε t))
        (turnedField γ θ) := by
  set c := C.layerCollar with hc
  set T := c.thickBand b 0 with hT
  have hTs : ContDiff ℝ ∞ T := c.contDiff_thickBand b 0
  set L : ℝ → ((ℝ × ℝ) × ℝ →L[ℝ] E3) := fun t => fderiv ℝ T ((t, 0), 0) with hLdef
  have hper : ∀ v, Periodic (fun t => L t v) 1 := fun v t => by
    have h := c.fderiv_thickBand_add_int b 0 ((t, 0), 0) 1
    simp only [Prod.mk_add_mk, Int.cast_one, add_zero] at h
    exact congrArg (fun A : (ℝ × ℝ) × ℝ →L[ℝ] E3 => A v) h
  have hLs : ∀ v, ContDiff ℝ ∞ fun t => L t v := fun v =>
    ((hTs.fderiv_right le_rfl).comp
      ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply contDiff_const
  have hV : ∀ t, deriv γ t = L t ((1, 0), 0) := fun t => by
    rw [← funext hcore]
    exact (c.hasDerivAt_thickBand b 0 t).deriv
  obtain ⟨aA, bA, cA, haA, hbA, hcA, haAp, hbAp, hcAp, hA⟩ :=
    hγ.exists_decomposition (hLs ((0, 1), 0)) (hper _)
  obtain ⟨aR, bR, cR, haR, hbR, hcR, haRp, hbRp, hcRp, hR⟩ :=
    hγ.exists_decomposition (hLs ((0, 0), 1)) (hper _)
  -- the function kills what lies along the surface and changes upwards
  have hdT : ∀ t v, HasDerivAt (fun r : ℝ => D.height (T (((t, 0), 0) + r • v)))
      (fderiv ℝ D.height (γ t) (L t v)) 0 := fun t v => by
    have h1 : HasDerivAt (fun r : ℝ => T (((t, 0), 0) + r • v)) (L t v) 0 :=
      (hTs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (((t, 0), 0) : (ℝ × ℝ) × ℝ))
        (by simp)
    exact ((D.contDiff_height.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h1 (by simp [← hcore, hT]))
  have h0T : ∀ q : ℝ × ℝ, D.height (T (q, 0)) = 0 := fun q => by
    show D.regularFunction.toFun _ = 0
    simp only [hT, LayerCollar.thickBand, hc, RegularFunction.LevelCollar.layerCollar, add_zero,
      C.apply_zero]
    exact RegularFunction.toFun_incl _
  have hkill : ∀ t (v : ℝ × ℝ), fderiv ℝ D.height (γ t) (L t (v, 0)) = 0 := fun t v => by
    refine (hdT t (v, 0)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun r => ?_))
    simpa using h0T ((t, 0) + r • v)
  have hkillV : ∀ t, fderiv ℝ D.height (γ t) (deriv γ t) = 0 := fun t => hV t ▸ hkill t (1, 0)
  have hspan : ∀ t v, ∃ r : (ℝ × ℝ) × ℝ, L t r = v := fun t v =>
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (L t).toLinearMap)
      (by simp)).1 (c.injective_fderiv_thickBand b 0 _) v
  have hup : ∀ t, fderiv ℝ D.height (γ t) (L t ((0, 0), 1)) ≠ 0 := fun t h => by
    refine D.fderiv_height_ne_zero (γ t) (by simpa [← hcore t, hT] using h0T (t, 0)) ?_
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨r, rfl⟩ := hspan t v
    rw [show r = ((r.1, 0) : (ℝ × ℝ) × ℝ) + r.2 • (((0, 0), 1) : (ℝ × ℝ) × ℝ) by
      ext <;> simp, map_add, map_add, map_smul, map_smul, hkill t r.1, h]
    simp
  -- the coefficients along the normals `(z, w)` and `(-w, z)`
  set z : ℝ → ℝ := fun t => γ t 2 with hz
  set w := D.normalSlope γ with hw
  have hzs : ContDiff ℝ ∞ z := contDiff_euclidean.1 hγ.smooth 2
  have hws : ContDiff ℝ ∞ w := D.contDiff_normalSlope hγ
  have hn0 : ∀ t, z t ^ 2 + w t ^ 2 ≠ 0 := fun t h => by
    rcases hne t with h' | h' <;> exact h' (by nlinarith [sq_nonneg (z t), sq_nonneg (w t)])
  set α : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b c t => (b t * z t + c t * w t) / (z t ^ 2 + w t ^ 2)
    with hα
  set β : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ := fun b c t => (c t * z t - b t * w t) / (z t ^ 2 + w t ^ 2)
    with hβ
  have hαs : ∀ {b c}, ContDiff ℝ ∞ b → ContDiff ℝ ∞ c → ContDiff ℝ ∞ (α b c) := fun hb hc =>
    ((hb.mul hzs).add (hc.mul hws)).div ((hzs.pow 2).add (hws.pow 2)) hn0
  have hβs : ∀ {b c}, ContDiff ℝ ∞ b → ContDiff ℝ ∞ c → ContDiff ℝ ∞ (β b c) := fun hb hc =>
    ((hc.mul hzs).sub (hb.mul hws)).div ((hzs.pow 2).add (hws.pow 2)) hn0
  have hzp : Periodic z 1 := fun t => by simp [hz, hγ.periodic t]
  have hwp : Periodic w 1 := D.periodic_normalSlope hγ
  have hsplit : ∀ b c t, b t = α b c t * z t - β b c t * w t ∧
      c t = α b c t * w t + β b c t * z t := fun b c t => by
    constructor <;> (simp only [hα, hβ]; field_simp [hn0 t]; ring)
  have hdh : ∀ (a b c : ℝ → ℝ) (t : ℝ), fderiv ℝ D.height (γ t) (a t • deriv γ t + normalField γ b c t) =
      β b c t * (z t ^ 2 + w t ^ 2) := fun a b c t => by
    rw [map_add, map_smul, hkillV, smul_zero, zero_add, D.fderiv_height_normalField]
    simp only [hβ, hz, ← hw]
    rw [div_mul_cancel₀ _ (hn0 t)]
    ring
  have hβA : ∀ t, β bA cA t = 0 := fun t => by
    have h := hkill t (0, 1)
    rw [show L t ((0, 1), 0) = _ from hA t, hdh] at h
    exact (mul_eq_zero.1 h).resolve_right (hn0 t)
  have hβR : ∀ t, β bR cR t ≠ 0 := fun t h => hup t (by
    rw [show L t ((0, 0), 1) = _ from hR t, hdh, h, zero_mul])
  have hαA : ∀ t, α bA cA t ≠ 0 := fun t h => by
    obtain ⟨e1, e2⟩ := hsplit bA cA t
    rw [h, hβA t] at e1 e2
    have := hA t
    rw [show normalField γ bA cA t = 0 by simp [normalField, e1, e2], add_zero, hV, ← map_smul]
      at this
    have h' := c.injective_fderiv_thickBand b 0 _ this
    simp [Prod.ext_iff] at h'
  obtain ⟨sa, hsa⟩ := exists_sign_of_ne_zero (hαs hbA hcA).continuous hαA
  obtain ⟨sb, hsb⟩ := exists_sign_of_ne_zero (hβs hbR hcR).continuous hβR
  refine ⟨sa * sb, fun ε θ hθ hθk => ?_⟩
  -- the family: drop the velocity, straighten the coefficients
  set σ := Real.smoothTransition
  set e : ℝ := ((ε : ℤ) : ℝ) with he
  set ra : ℝ := ((sa : ℤ) : ℝ) with hra
  set rb : ℝ := ((sb : ℤ) : ℝ) with hrb
  set ga : ℝ × ℝ → ℝ := fun q => cos (2 * π * q.2) * ((1 - σ q.1) * α bA cA q.2 + σ q.1 * ra) -
    (1 - σ q.1) * e * sin (2 * π * q.2) * α bR cR q.2 with hga
  set gb : ℝ × ℝ → ℝ := fun q => -e * sin (2 * π * q.2) *
    ((1 - σ q.1) * β bR cR q.2 + σ q.1 * rb) with hgb
  set av : ℝ × ℝ → ℝ := fun q => (1 - σ q.1) *
    (cos (2 * π * q.2) * aA q.2 - e * sin (2 * π * q.2) * aR q.2) with hav
  have hσ : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have harg : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.2 := contDiff_const.mul contDiff_snd
  have hgas : ContDiff ℝ ∞ ga :=
    (harg.cos.mul (((contDiff_const.sub hσ).mul ((hαs hbA hcA).comp contDiff_snd)).add
      (hσ.mul contDiff_const))).sub
      ((((contDiff_const.sub hσ).mul contDiff_const).mul harg.sin).mul
        ((hαs hbR hcR).comp contDiff_snd))
  have hgbs : ContDiff ℝ ∞ gb := (contDiff_const.mul harg.sin).mul
    (((contDiff_const.sub hσ).mul ((hβs hbR hcR).comp contDiff_snd)).add
      (hσ.mul contDiff_const))
  have havs : ContDiff ℝ ∞ av := (contDiff_const.sub hσ).mul
    ((harg.cos.mul (haA.comp contDiff_snd)).sub
      (((contDiff_const.mul harg.sin)).mul (haR.comp contDiff_snd)))
  set Bf : ℝ × ℝ → ℝ := fun q => ga q * z q.2 - gb q * w q.2 with hBf
  set Cf : ℝ × ℝ → ℝ := fun q => ga q * w q.2 + gb q * z q.2 with hCf
  have hBs : ContDiff ℝ ∞ Bf :=
    (hgas.mul (hzs.comp contDiff_snd)).sub (hgbs.mul (hws.comp contDiff_snd))
  have hCs : ContDiff ℝ ∞ Cf :=
    (hgas.mul (hws.comp contDiff_snd)).add (hgbs.mul (hzs.comp contDiff_snd))
  have hpt : ∀ t : ℝ, cos (2 * π * (t + 1)) = cos (2 * π * t) ∧
      sin (2 * π * (t + 1)) = sin (2 * π * t) := fun t => by
    rw [mul_add, mul_one]
    exact ⟨cos_add_two_pi _, sin_add_two_pi _⟩
  have hαp : ∀ {b c : ℝ → ℝ}, Periodic b 1 → Periodic c 1 → Periodic (α b c) 1 :=
    fun hb hc t => by simp only [hα, hb t, hc t, hzp t, hwp t]
  have hβp : ∀ {b c : ℝ → ℝ}, Periodic b 1 → Periodic c 1 → Periodic (β b c) 1 :=
    fun hb hc t => by simp only [hβ, hb t, hc t, hzp t, hwp t]
  have hgap : ∀ u t, ga (u, t + 1) = ga (u, t) := fun u t => by
    simp only [hga, (hpt t).1, (hpt t).2, hαp hbAp hcAp t, hαp hbRp hcRp t]
  have hgbp : ∀ u t, gb (u, t + 1) = gb (u, t) := fun u t => by
    simp only [hgb, (hpt t).2, hβp hbRp hcRp t]
  have hpos : ∀ (x : ℝ) (r : ℤˣ) (u : ℝ), 0 < ((r : ℤ) : ℝ) * x →
      (1 - σ u) * x + σ u * ((r : ℤ) : ℝ) ≠ 0 := fun x r u hx h => by
    have h1 : ((r : ℤ) : ℝ) * ((r : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or r with rfl | rfl <;> norm_num
    have h2 : (1 - σ u) * (((r : ℤ) : ℝ) * x) + σ u = 0 := by
      have := congrArg (((r : ℤ) : ℝ) * ·) h
      simp only [mul_zero, mul_add] at this
      rw [mul_left_comm _ (σ u), h1, mul_one] at this
      linear_combination this
    rcases (Real.smoothTransition.nonneg u).lt_or_eq with h3 | h3
    · nlinarith [Real.smoothTransition.le_one u]
    · rw [show σ u = 0 from h3.symm] at h2
      linarith
  have he0 : e ≠ 0 := by simp [he]
  have hfr : ∀ u, IsFraming γ fun t => av (u, t) • deriv γ t +
      normalField γ (fun t => Bf (u, t)) (fun t => Cf (u, t)) t := fun u => by
    refine IsFraming.add_smul_deriv (hγ.isFraming_normalField
      (hBs.comp (contDiff_const.prodMk contDiff_id)) (hCs.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by simp only [hBf, hgap, hgbp, hzp t, hwp t])
      (fun t => by simp only [hCf, hgap, hgbp, hzp t, hwp t]) fun t => ?_) hγ.contDiff_deriv
      hγ.periodic_deriv (havs.comp (contDiff_const.prodMk contDiff_id))
      (fun t => by simp only [hav, (hpt t).1, (hpt t).2, haAp t, haRp t])
    by_contra hzero
    push Not at hzero
    simp only [hBf, hCf] at hzero
    have hg1 : ga (u, t) = 0 := by
      have : ga (u, t) * (z t ^ 2 + w t ^ 2) = 0 := by
        linear_combination z t * hzero.1 + w t * hzero.2
      exact (mul_eq_zero.1 this).resolve_right (hn0 t)
    have hg2 : gb (u, t) = 0 := by
      have : gb (u, t) * (z t ^ 2 + w t ^ 2) = 0 := by
        linear_combination z t * hzero.2 - w t * hzero.1
      exact (mul_eq_zero.1 this).resolve_right (hn0 t)
    have hsin : sin (2 * π * t) = 0 := by
      simp only [hgb] at hg2
      exact (mul_eq_zero.1 ((mul_eq_zero.1 hg2).resolve_right (hpos _ sb u (hsb t)))).resolve_left
        (neg_ne_zero.2 he0)
    simp only [hga, hsin, mul_zero, zero_mul, sub_zero] at hg1
    have := sin_sq_add_cos_sq (2 * π * t)
    rw [hsin, (mul_eq_zero.1 hg1).resolve_right (hpos _ sa u (hsa t))] at this
    norm_num at this
  have hstart : (fun t => L t (LayerCollar.turn ε t)) = fun t => av (0, t) • deriv γ t +
      normalField γ (fun t => Bf (0, t)) (fun t => Cf (0, t)) t := by
    funext t
    rw [show LayerCollar.turn ε t = cos (2 * π * t) • (((0, 1), 0) : (ℝ × ℝ) × ℝ) +
      (-e * sin (2 * π * t)) • (((0, 0), 1) : (ℝ × ℝ) × ℝ) by simp [LayerCollar.turn, he],
      map_add, map_smul, map_smul, show L t ((0, 1), 0) = _ from hA t,
      show L t ((0, 0), 1) = _ from hR t]
    obtain ⟨eA1, eA2⟩ := hsplit bA cA t
    obtain ⟨eR1, eR2⟩ := hsplit bR cR t
    rw [hβA t] at eA1 eA2
    simp only [normalField, hBf, hCf, hga, hgb, hav, σ, Real.smoothTransition.zero]
    rw [eA1, eA2, eR1, eR2]
    module
  have hfirst : AreFramingsHomotopic γ (fun t => L t (LayerCollar.turn ε t))
      (normalField γ (fun t => Bf (1, t)) fun t => Cf (1, t)) := by
    refine ⟨fun u t => av (u, t) • deriv γ t +
      normalField γ (fun t => Bf (u, t)) (fun t => Cf (u, t)) t, ?_, hfr, hstart.symm, ?_⟩
    · exact (havs.smul (hγ.contDiff_deriv.comp contDiff_snd)).add (hγ.contDiff_normalField hBs hCs)
    · funext t
      simp [hav, σ, normalField]
  refine hfirst.trans ?_
  -- the last field is the logarithm's turned by one more turn
  obtain ⟨φ₀, hcφ, hsφ⟩ : ∃ φ₀ : ℝ, cos φ₀ = ra ∧ sin φ₀ = 0 := by
    rcases Int.units_eq_one_or sa with rfl | rfl
    · exact ⟨0, by simp [hra], by simp⟩
    · exact ⟨π, by simp [hra], by simp⟩
  set ψ : ℝ → ℝ := fun t => (l t).im + φ₀ + (-(e * ra * rb)) * (2 * π * t) with hψ
  have hlast : ∀ t, Bf (1, t) = Real.exp (l t).re * cos (ψ t) ∧
      Cf (1, t) = Real.exp (l t).re * sin (ψ t) := fun t => by
    have := hexp t
    simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im] at this
    obtain ⟨h1, h2⟩ := this
    have hsq : rb = ra * (ra * rb) ∧ ra * rb * (ra * rb) = 1 := by
      rcases Int.units_eq_one_or sa with rfl | rfl <;>
        rcases Int.units_eq_one_or sb with rfl | rfl <;> norm_num [hra, hrb]
    have hee : ∃ η : ℤˣ, e * ra * rb = ((η : ℤ) : ℝ) :=
      ⟨ε * sa * sb, by simp [he, hra, hrb]⟩
    obtain ⟨η, hη⟩ := hee
    have hη' : ra * ((η : ℤ) : ℝ) = e * rb := by
      rw [← hη]
      rcases Int.units_eq_one_or sa with rfl | rfl <;> simp [hra]
    have hcη : cos (-((η : ℤ) : ℝ) * (2 * π * t)) = cos (2 * π * t) ∧
        sin (-((η : ℤ) : ℝ) * (2 * π * t)) = -((η : ℤ) : ℝ) * sin (2 * π * t) := by
      rcases Int.units_eq_one_or η with rfl | rfl <;> simp
    simp only [hBf, hCf, hga, hgb, σ, Real.smoothTransition.one, hψ, cos_add, sin_add, hcφ, hsφ,
      hη, hcη.1, hcη.2, hz, ← h1, ← h2]
    constructor
    · linear_combination -(Real.exp (l t).re * sin (l t).im * sin (2 * π * t)) * hη'
    · linear_combination (Real.exp (l t).re * cos (l t).im * sin (2 * π * t)) * hη'
  rw [show (fun t => Bf (1, t)) = fun t => Real.exp ((l t).re) * cos (ψ t) from
    funext fun t => (hlast t).1,
    show (fun t => Cf (1, t)) = fun t => Real.exp ((l t).re) * sin (ψ t) from
    funext fun t => (hlast t).2]
  refine hγ.areFramingsHomotopic_turnedField (Complex.reCLM.contDiff.comp hl) (fun t => ?_)
    (((Complex.imCLM.contDiff.comp hl).add contDiff_const).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id))) hθ (fun t => ?_) hθk
  · simp [hlk t]
  · simp [hψ, hlk t, he, hra, hrb]
    ring

end HoledDisc

end Canon
