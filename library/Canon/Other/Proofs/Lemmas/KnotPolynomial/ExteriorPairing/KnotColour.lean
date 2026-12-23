import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Knot.KnotFramingNumber
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CollarPairing
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket

/-!
# The coloured Jones function as the bracket of a coloured core

A knot in space is the core of a positively embedded solid torus whose product framing has
framing number zero, and the bracket of the colour `n - 1` of that core is the coloured Jones
polynomial at `n` up to its sign.

## Main results

* `Canon.KnotPolynomial.exists_colouredTube`
-/

noncomputable section

open Set Function Filter Polynomial
open Canon.Skein (IsNormalField IsAngle)
open Canon.Skein.SpaceBracket (spaceBracket spaceBracket_threadEach threadValue evalAt)
open scoped Manifold ContDiff Topology

namespace Canon.KnotPolynomial

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The longitude of a tube along the framing of a component links it as often as the framing
number says. -/
theorem gaussLinkingIntegral_coreLongitude (F : SpatialFramedLink) (i : Fin F.numComponents)
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ)
    (hτi : Injective τ) {a : ℝ} (ha : 0 < a)
    (hd : ∀ t : ℝ, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ
      (SolidTorus.coverPoint (2 * Real.pi * t, 0) (0, (⟨1, 0⟩ : ℂ))) =
        ⟨F.curve i t, a • F.framing i t⟩) :
    gaussLinkingIntegral (F.curve i) (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) =
      F.framingNumber i := by
  set Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun p => τ (Circle.exp (2 * Real.pi * p.2), (p.1 : ℂ)) with hΦdef
  set ℓ : ℝ × ℝ → ℝ × ℂ := fun p => (2 * Real.pi * p.2, (p.1 : ℂ)) with hℓdef
  have hℓ : ContDiff ℝ ∞ ℓ := by simp only [ℓ]; exact
    (contDiff_const.mul contDiff_snd).prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst)
  have hτc : ContDiff ℝ ∞ (τ ∘ SolidTorus.cover) :=
    (hτ.comp SolidTorus.contMDiff_cover).contDiff
  have hΦ : ContDiff ℝ ∞ Φ := hτc.comp hℓ
  have hΦp : ∀ ε t, Φ (ε, t + 1) = Φ (ε, t) := fun ε t => by
    simp [Φ, mul_add, Circle.exp_add]
  have h0 : ∀ t, Φ (0, t) = F.curve i t := fun t => by
    have := congrArg Bundle.TotalSpace.proj (hd t)
    simpa [Φ, SolidTorus.coverPoint, SolidTorus.cover, tangentMap] using this
  have hw : ∀ t, fderiv ℝ Φ (0, t) (1, 0) = a • F.framing i t := fun t => by
    have hℓ' : fderiv ℝ ℓ (0, t) (1, 0) = (0, (⟨1, 0⟩ : ℂ)) := by
      have h1 := (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), t))).const_mul (2 * Real.pi)).prodMk
        (Complex.ofRealCLM.hasFDerivAt.comp ((0 : ℝ), t) (hasFDerivAt_fst (𝕜 := ℝ))))
      rw [show fderiv ℝ ℓ (0, t) = _ from h1.fderiv]
      simp [Complex.ext_iff]
    rw [show Φ = (τ ∘ SolidTorus.cover) ∘ ℓ from rfl,
      fderiv_comp _ (hτc.differentiable (by simp) _) (hℓ.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, hℓ', show ℓ (0, t) = (2 * Real.pi * t, 0) by simp [ℓ]]
    have h := hd t
    rw [SolidTorus.coverPoint, ← tangentMap_comp_at _ (hτ.mdifferentiableAt (by simp))
      (SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)), tangentMap, mfderiv_eq_fderiv] at h
    exact eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
  have hfr : IsFraming (F.curve i) fun t => a • F.framing i t :=
    { smooth := (F.isFraming i).smooth.const_smul a
      periodic := fun t => congrArg (a • ·) ((F.isFraming i).periodic t)
      ne_smul_deriv := fun t c e => (F.isFraming i).ne_smul_deriv t (a⁻¹ * c) (by
        rw [mul_smul, ← e, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]) }
  have hdis : ∀ r : Ioi (0 : ℝ), AreDisjointLoops (F.curve i) fun t => Φ ((r : ℝ), t) := fun r =>
    { contDiff_left := (F.smooth i).of_le (by simp)
      contDiff_right := (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      periodic_left := F.periodic i
      periodic_right := fun t => hΦp _ t
      apply_ne := fun s t e => r.2.ne' (by
        have := congrArg Prod.snd (hτi ((h0 s).trans e))
        exact Complex.ofReal_eq_zero.1 (this.symm.trans (by simp))) }
  have hscale : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const a).tendsto' 0 0 (zero_mul a)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun ε hε => mul_pos hε ha⟩
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((eventually_gaussLinkingIntegral_eq_of_family hΦ hΦp h0 hw hfr
    (fun s t e => (F.eq_imp i i s t e).2) (F.deriv_ne_zero i)).and
      (hscale.eventually (F.hasPushOffLinking_framingNumber i))).and self_mem_nhdsWithin).exists
  have : PreconnectedSpace (Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioi
  have key := gaussLinkingIntegral_eq_of_homotopy (Γ := fun _ : Ioi (0 : ℝ) => F.curve i)
    (Δ := fun r t => Φ ((r : ℝ), t))
    ((F.smooth i).continuous.comp continuous_snd)
    (((F.smooth i).continuous_deriv (by simp)).comp continuous_snd)
    (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((contDiff_deriv_snd (f := fun r t => Φ (r, t)) hΦ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) hdis
    ⟨1, mem_Ioi.2 one_pos⟩ ⟨ε, hε⟩
  rw [show (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = fun t => Φ (1, t) by simp [Φ], key, h1,
    show (fun t => F.curve i t + ε • a • F.framing i t) =
      fun t => F.curve i t + (ε * a) • F.framing i t from funext fun t => by rw [smul_smul]]
  exact h2

/-- A knot in space is the core of a tube in which the bracket of the coloured core is the
coloured Jones function of every diagram of the knot. -/
theorem exists_colouredTube {K : Link} (hK : K.IsKnot) :
    ∃ (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hτi : Injective τ)
      (hτo : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ),
      (∀ i, range (fun z : Circle => τ (z, 0)) = range (K.curve i)) ∧
      (∀ i, gaussLinkingIntegral (K.curve i)
        (fun t => τ (Circle.exp (2 * Real.pi * t), 1)) = 0) ∧
      ∀ (D : LinkDiagram), D.Represents K → ∀ n : ℤ,
        colourSign n * spaceBracket A (SkeinModule.map R A hτ hτi hτo
          (LensSpace.shellMap R A (coreElement A (n - 1)))) =
          evalAt A (D.coloredJones n) := by
  classical
  obtain ⟨F, hF, hFn⟩ := SpatialFramedLink.exists_toLink_eq_framingNumber K 0
  subst hF
  have hsub : Subsingleton (Fin F.toFramedLink.numComponents) := by
    rw [show F.toFramedLink.numComponents = 1 from hK]; infer_instance
  let i₀ : Fin F.toFramedLink.numComponents := ⟨0, lt_of_lt_of_eq Nat.one_pos hK.symm⟩
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨τ, a, u, ha, hτ, hτi, hτo, -, hu, hupos, hτd⟩ :=
    SolidTorus.exists_coreTube hE (standardOrientation 3) F.toFramedLink i₀
  refine ⟨τ, hτ, hτi, hτo, fun i => ?_, fun i => ?_, fun D hD n => ?_⟩
  · rw [show i = i₀ from hsub.elim _ _]
    have hmid : ∀ t : ℝ, τ (Circle.exp (2 * Real.pi * t), 0) = F.curve i₀ t := fun t =>
      congrArg Bundle.TotalSpace.proj (hτd t 0 0)
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
      show F.curve i₀ _ = _
      rw [← hmid, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, hmid t⟩
  · rw [show i = i₀ from hsub.elim _ _]
    refine (gaussLinkingIntegral_coreLongitude F i₀ hτ hτi ha fun t => ?_).trans
      (by rw [hFn i₀, Int.cast_zero])
    refine (hτd t 1 0).trans ?_
    simp only [mul_one, mul_zero, zero_smul, add_zero]
    rfl
  · obtain ⟨E, hrep⟩ := F.exists_representsFramed
    obtain ⟨κ, -, hκ⟩ := hrep.exists_evalAt_coloredBracket_eq A
    have hw : E.writhe = 0 := by
      rw [Skein.SpaceBracket.writhe_eq_sum_linkingMatrix hrep]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [hsub.elim j i]
      exact (dif_pos rfl).trans (hFn i)
    have hjones : D.coloredJones n = E.coloredJones n :=
      LinkDiagram.coloredJones_eq_of_isIsotopic hD hrep.represents F.toLink.isIsotopic_refl
        ((LinkDiagram.Represents.isKnotDiagram_iff hD).2 hK) n
    have hsign : evalAt A (E.coloredJones n) =
        colourSign n * evalAt A (E.coloredBracket fun _ => n - 1) := by
      rw [LinkDiagram.coloredJones, hw, add_zero, mul_one, mul_zero, neg_zero, map_mul, map_mul,
        LaurentPolynomial.T_zero, map_one, mul_one, evalAt, LaurentPolynomial.eval₂_C, colourSign,
        Int.negOnePow_def]
      congr 1
      rw [← MonoidHom.coe_coe (Int.castRingHom R), ← Units.coe_map, map_zpow]
      simp
    have hb := hκ fun _ => n - 1
    rw [show ((fun _ => n - 1) ∘ κ : E.Component → ℤ) = fun _ => n - 1 from rfl] at hb
    rw [hjones, hsign, hb, ← spaceBracket_threadEach]
    refine congrArg (colourSign n * spaceBracket A ·) ?_
    -- scale the framing to the product framing of the tube
    have h0 : IsAngle (fun _ => (0 : ℝ)) 0 := ⟨contDiff_const, fun t => by simp⟩
    have hfam := SkeinModule.isSmoothFamily_turn (o := standardOrientation 3) hE hu hu hupos hupos
      h0 h0 ha
    let P : Fin F.numComponents → R[X] := fun _ => Polynomial.Chebyshev.S R (n - 1)
    have hzero : SkeinModule.threadEach (standardOrientation 3) A F.toFramedLink P =
        SkeinModule.threadEach (standardOrientation 3) A (hfam.member 0) P := by
      refine (SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := A)
        (K := F.toFramedLink) (K' := hfam.member 0)
        (Equiv.refl _) (fun _ => false) (fun j t => ?_) P).symm
      show Function.update F.toFramedLink.band i₀ _ j t = F.toFramedLink.band j t
      rw [show j = i₀ from hsub.elim _ _, Function.update_self]
      simp only [Real.smoothTransition.zero, sub_zero, zero_mul, add_zero, Real.cos_zero,
        Real.sin_zero, mul_one, mul_zero, one_smul, zero_smul]
    have hone : SkeinModule.threadEach (standardOrientation 3) A (hfam.member 1) P =
        SkeinModule.threadEach (standardOrientation 3) A
          ((SolidTorus.coreLink 0).map hτ hτi hτo.injective_mfderiv)
          fun _ => Polynomial.Chebyshev.S R (n - 1) := by
      have h := SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := A)
        (K := (SolidTorus.coreLink 0).map hτ hτi hτo.injective_mfderiv) (K' := hfam.member 1)
        (finCongr hK.symm) (fun _ => false) (fun (j : Fin 1) t => ?_)
        fun _ => Polynomial.Chebyshev.S R (n - 1)
      · exact h
      show Function.update F.toFramedLink.band i₀ _ (finCongr hK.symm j) t =
        tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ (SolidTorus.coverPoint
          (SolidTorus.windingCurve 1 0 0 t) (SolidTorus.windingFraming 0 0 1 t))
      rw [show finCongr hK.symm j = i₀ from hsub.elim _ _, update_self,
        show SolidTorus.windingCurve 1 0 0 t = (2 * Real.pi * t, 0) by
          simp [SolidTorus.windingCurve],
        show SolidTorus.windingFraming 0 0 1 t = (0, (⟨1, 0⟩ : ℂ)) by
          simp [SolidTorus.windingFraming, SolidTorus.turn, Complex.ext_iff], hτd]
      simp only [Real.smoothTransition.one, sub_self, zero_add, mul_zero, Real.cos_zero,
        Real.sin_zero, one_mul, mul_one, zero_smul]
    rw [show SkeinModule.threadEach (standardOrientation 3) A F.toFramedLink
        (fun _ => Polynomial.Chebyshev.S R (n - 1)) = _ from hzero,
      hfam.threadEach_eq (o := standardOrientation 3) (A := A) P 0 1, hone, coreElement_eq,
      ← SolidTorus.threadEach_coreLink]
    exact (SkeinModule.threadEach_map _ _ hτ hτi hτo).symm

end Canon.KnotPolynomial

end
