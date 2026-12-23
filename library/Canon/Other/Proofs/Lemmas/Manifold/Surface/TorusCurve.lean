import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Torus.Surface
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Other.Proofs.Lemmas.Skein.TorusLongitudes
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.Surface.CircleReparam

/-!
# A curve that does not separate a torus is a longitude

A closed surface of genus one with a simple closed curve whose complement is connected is the
product of two circles in such a way that the curve, with its parameter, is the first factor.

## Main results

* `Canon.SimpleClosedCurve.exists_diffeomorph_prod_circle`: the diffeomorphism.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

/-- The complement of a longitude of the torus is connected. -/
theorem Skein.Torus.isConnected_compl_range_longitudeAt (c : Circle) :
    IsConnected (Skein.Torus.longitudeAt c).rangeᶜ := by
  have hc : IsConnected ({c}ᶜ : Set Circle) := by
    have h : ({c}ᶜ : Set Circle) = (fun t => c * Circle.exp t) '' Ioo 0 (2 * Real.pi) := by
      ext z
      constructor
      · intro hz
        have hne : z / c ≠ 1 := fun h => hz (div_eq_one.1 h)
        rcases lt_trichotomy (Complex.arg ((z / c : Circle) : ℂ)) 0 with h | h | h
        · refine ⟨Complex.arg ((z / c : Circle) : ℂ) + 2 * Real.pi,
            ⟨by linarith [Complex.neg_pi_lt_arg ((z / c : Circle) : ℂ), Real.pi_pos],
              by linarith⟩, ?_⟩
          show c * Circle.exp _ = z
          rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg, mul_div_cancel]
        · exact absurd ((Circle.exp_arg _).symm.trans (by rw [h, Circle.exp_zero])) hne
        · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi ((z / c : Circle) : ℂ), Real.pi_pos]⟩,
            by show c * Circle.exp _ = z; rw [Circle.exp_arg, mul_div_cancel]⟩
      · rintro ⟨t, ⟨ht, ht'⟩, rfl⟩ h
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((mul_eq_left.1 h).trans Circle.exp_zero.symm)
        have h1 : (0 : ℤ) < m := by
          by_contra hle
          have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hle
          nlinarith [Real.pi_pos]
        have h2 : m < 1 := by
          by_contra hle
          have : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hle
          nlinarith [Real.pi_pos]
        omega
    rw [h]
    exact (isConnected_Ioo (by positivity)).image _ (by fun_prop)
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  rw [show (Skein.Torus.longitudeAt c).rangeᶜ = (univ : Set Circle) ×ˢ ({c}ᶜ : Set Circle) by
    ext z
    simp [Skein.Torus.mem_range_longitude]]
  exact isConnected_univ.prod hc

namespace SimpleClosedCurve

/-- A curve of the product of two circles with the points of the longitude at `1` is that
longitude after a change of parameter of the first factor. -/
theorem exists_diffeomorph_circle_of_snd_eq_one
    (γ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (hγ : γ.range = {z | z.2 = 1}) :
    ∃ K : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle, ∀ t, γ t = (K (Circle.exp (2 * Real.pi * t)), 1) := by
  have hsnd : ∀ t, (γ t).2 = 1 := fun t => hγ.le ⟨t, rfl⟩
  let σ : ℝ → Circle := fun t => (γ t).1
  have hσ : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ σ := contMDiff_fst.comp γ.contMDiff_toFun
  have hγσ : γ.toFun = fun t => (σ t, (1 : Circle)) := funext fun t => Prod.ext rfl (hsnd t)
  let K : Circle → Circle := fun z => σ (Complex.arg (z : ℂ) / (2 * Real.pi))
  have hK : ∀ t, K (Circle.exp (2 * Real.pi * t)) = σ t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
    show σ _ = σ t
    rw [hm, add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
      mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
    simp only [σ]
    exact congrArg Prod.fst (by simpa using γ.periodic.int_mul m t)
  have hexp : ∀ s, K (Circle.exp s) = σ (s / (2 * Real.pi)) := fun s => by
    rw [← hK, mul_div_cancel₀ _ Real.two_pi_pos.ne']
  have hKc : ContMDiff (𝓡 1) (𝓡 1) ∞ K := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    refine (TQFT.isLocalDiffeomorph_circleExp s).contMDiffAt_comp_iff_o.1 ?_
    rw [show K ∘ Circle.exp = fun s => σ (s / (2 * Real.pi)) from funext hexp]
    exact (hσ.comp (contDiff_id.div_const _).contMDiff) s
  have hKinj : Injective K := fun z w h => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    rw [hexp, hexp] at h
    obtain ⟨n, hn⟩ := γ.injective_mod _ _
      (Prod.ext h ((hsnd _).trans (hsnd _).symm) : γ (s / (2 * Real.pi)) = γ (t / (2 * Real.pi)))
    refine Circle.exp_eq_exp.2 ⟨-n, ?_⟩
    field_simp at hn
    push_cast
    linarith
  have hKsurj : Surjective K := fun z => by
    obtain ⟨t, ht⟩ : (z, (1 : Circle)) ∈ γ.range := hγ.ge rfl
    exact ⟨_, (hK t).trans (congrArg Prod.fst ht)⟩
  have hKb : ∀ z, Bijective (mfderiv (𝓡 1) (𝓡 1) K z) := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    set t := s / (2 * Real.pi) with ht
    have hs : 2 * Real.pi * t = s := mul_div_cancel₀ _ Real.two_pi_pos.ne'
    have hc : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ fun u : ℝ => Circle.exp (2 * Real.pi * u) :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    have hdσ : mfderiv 𝓘(ℝ) (𝓡 1) σ t (1 : ℝ) ≠ 0 := fun h0 => by
      refine γ.immersion t ?_
      rw [hγσ, MDifferentiableAt.mfderiv_prod (hσ.mdifferentiableAt (by simp))
        mdifferentiableAt_const, mfderiv_const]
      exact Prod.ext h0 rfl
    have hcomp := mfderiv_comp t (hKc.mdifferentiableAt (x := Circle.exp (2 * Real.pi * t))
      (by simp)) (hc.mdifferentiableAt (x := t) (by simp))
    rw [show K ∘ (fun u : ℝ => Circle.exp (2 * Real.pi * u)) = σ from funext hK, hs] at hcomp
    set D : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      mfderiv (𝓡 1) (𝓡 1) K (Circle.exp s)
    obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 1), D w ≠ 0 := by
      refine ⟨mfderiv 𝓘(ℝ) (𝓡 1) (fun u : ℝ => Circle.exp (2 * Real.pi * u)) t (1 : ℝ),
        fun h => hdσ ?_⟩
      rw [hcomp]
      exact h
    have hDinj : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
      have hw0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin hw0 v
      rw [map_smul, smul_eq_zero] at hv
      rw [hv.resolve_right hw, zero_smul]
    exact ⟨hDinj, LinearMap.surjective_of_injective (f := D.toLinearMap) hDinj⟩
  exact ⟨(isLocalDiffeomorph_of_bijective_mfderiv hKc hKb).diffeomorphOfBijective
    ⟨hKinj, hKsurj⟩, fun t => Prod.ext (hK t).symm (hsnd t)⟩

/-- A simple closed curve that does not separate a closed surface of genus one is the first factor
of a splitting of the surface as a product of two circles, with its parameter. -/
theorem exists_diffeomorph_prod_circle {T : ClosedOrientedManifold 2}
    (hT : IsSurfaceOfType 1 0 T.carrier) (γ : SimpleClosedCurve (𝓡 2) T.carrier)
    (hγ : IsConnected γ.rangeᶜ) :
    ∃ ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      ∀ t, ψ (γ t) = (Circle.exp (2 * Real.pi * t), 1) := by
  obtain ⟨e₁, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  obtain ⟨e₂, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  let Ψ := (e₁.trans e₂.symm).trans FlatTorus.torusDiffeomorph
  let δ := (Skein.Torus.longitudeAt 1).mapDiffeomorph Ψ.symm
  have hδ : IsConnected δ.rangeᶜ := by
    rw [range_mapDiffeomorph, ← image_compl_eq (f := ⇑Ψ.symm) Ψ.symm.bijective]
    exact (Skein.Torus.isConnected_compl_range_longitudeAt 1).image _
      Ψ.symm.continuous.continuousOn
  have hcut : ∀ c : SimpleClosedCurve (𝓡 2) T.carrier, IsConnected c.rangeᶜ →
      IsCutSystem (n := 1) fun _ => c := fun c hc =>
    ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, by rwa [iUnion_const]⟩
  obtain ⟨F, hF, him⟩ := exists_isTwistGenerated_image_eq T.orientation (hcut δ hδ) (hcut γ hγ)
  obtain ⟨F', hF', hl, hr⟩ := hF.exists_inverse
  let Φ : T.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier := ⟨⟨F, F', hl, hr⟩, hF.contMDiff, hF'.contMDiff⟩
  let c := γ.mapDiffeomorph (Φ.trans Ψ)
  have hc : c.range = {z | z.2 = 1} := by
    rw [range_mapDiffeomorph, show ⇑(Φ.trans Ψ) = Ψ ∘ F from rfl, image_comp, him 0,
      range_mapDiffeomorph, ← image_comp]
    ext z
    simp [Skein.Torus.mem_range_longitude]
  obtain ⟨K, hK⟩ := c.exists_diffeomorph_circle_of_snd_eq_one hc
  refine ⟨(Φ.trans Ψ).trans (K.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)), fun t => ?_⟩
  show (K.symm (c t).1, (c t).2) = _
  rw [hK, K.symm_apply_apply]

end SimpleClosedCurve

end Canon

end
