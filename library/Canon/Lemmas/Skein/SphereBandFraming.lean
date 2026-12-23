/-
The framing of the band of a knot in the 3-sphere is an isotopy invariant.
-/
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.SphereIsotopy
import Canon.Lemmas.Skein.TubeBand
import Canon.Knot.IntFramed
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Analysis.GaussLinking.Similarity

/-!
# The framing of a band in the 3-sphere

The band of a tube around a knot in the 3-sphere has as its framing the linking number of the
knot with the parallel of the tube.  Isotopic bands have the same framing: away from a suitable
point the isotopy becomes one of framed links of `ℝ³`, where the total framing is invariant.

## Main results

* `Skein.exists_framing_eq_sphereLinkingNumber`: the projection to `ℝ³` of the band of a tube
  from a point off the band has as framing the linking number of the tube.
* `Knot.Tube.sphereLinkingNumber_corePair_eq_of_isotopicB_band`: tubes around knots in the
  3-sphere whose bands are isotopic have the same linking number of knot and parallel.
-/

open Set Function Metric
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective stereoProj linkingIntegral)
open GaussLinking (gaussLinking)

/-- Let the band of a tube `T` around a knot of the 3-sphere lie below the height `1 - 2 η` after
the rotation `R 1` at the end of a path of rotations.  Its image under the cut-off projection is a
framed link of `ℝ³` whose framing is the linking number of the knot with its parallel. -/
theorem exists_framing_eq_sphereLinkingNumber
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube L)
    {R : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hR0 : R 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
    (hRs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) => R q.1 q.2)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ y ∈ (T.band (Embedding.refl (Fin 1)) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      Injective (mfderiv (𝓡 3) (𝓡 3) (cutoffProjection 1 η (R 1)) y))
    (hlow : ∀ y ∈ (T.band (Embedding.refl (Fin 1)) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η) :
    ∃ K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (K : Set (EuclideanSpace ℝ (Fin 3))) = cutoffProjection 1 η (R 1) ''
          (T.band (Embedding.refl (Fin 1)) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
        K.framing = (T.corePair 0).sphereLinkingNumber 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set g := cutoffProjection 1 η (R 1) with hg
  set b₀ : Fin 1 → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun j q => T j (2 * Real.pi * q.1, (q.2 : ℂ)) with hb₀
  have hset : (T.band (Embedding.refl (Fin 1)) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      bandSet b₀ := (T.bandSet_rescale id).symm
  rw [hset] at hd hlow ⊢
  have hb : IsBandFamily (𝓡 3) fun i q => g (b₀ i q) :=
    (T.isBandFamily injective_id).comp_of_injOn (contMDiff_cutoffProjection 1 hη (R 1))
      ((injOn_cutoffProjection (by norm_num) hη (R 1)).mono hlow) hd
      fun _ _ => BoundarylessManifold.isInteriorPoint
  let K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, 1, _, hb, rfl⟩
  refine ⟨K, bandSet_comp g b₀, ?_⟩
  have hmem : ∀ s w : ℝ, |w| ≤ 1 → T 0 (s, (w : ℂ)) ∈ bandSet b₀ := by
    intro s w hw
    refine ⟨0, s / (2 * Real.pi), w, hw, ?_⟩
    show T 0 (2 * Real.pi * (s / (2 * Real.pi)), (w : ℂ)) = T 0 (s, (w : ℂ))
    rw [mul_div_cancel₀ _ (by positivity)]
  -- the knot and its parallel, projected
  have hlow' : ∀ (j : Fin 2) (t : ℝ),
      (R 1 ((T 0 (t, ((j : ℕ) : ℂ)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η := by
    intro j t
    refine hlow _ ?_
    have h := hmem t ((j : ℕ) : ℝ) (by fin_cases j <;> simp)
    rwa [Complex.ofReal_natCast] at h
  obtain ⟨k, hk, hkv⟩ := ((T.corePair 0).rotate (R 1)).exists_toSphere_eq fun j t h => by
    have h3 := hlow' j t
    have h4 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 3) h
    simp only [Knot.Link.coe_rotate_apply] at h4
    change (R 1 (T 0 (t, ((j : ℕ) : ℂ)) : EuclideanSpace ℝ (Fin 4))) 3 = _ at h4
    rw [h4] at h3
    simp [Knot.spherePole] at h3
    linarith
  have hlk : (T.corePair 0).sphereLinkingNumber 0 1 = k.linkingNumber 0 1 := by
    rw [((T.corePair 0).isotopic_rotate_of_path hR0 hRs).sphereLinkingNumber_eq, ← hk,
      Knot.Link.sphereLinkingNumber_toSphere]
  have hgT : ∀ (j : Fin 2) (t : ℝ), k j t = g (T 0 (t, ((j : ℕ) : ℂ))) := by
    intro j t
    rw [hkv, hg, cutoffProjection, cutStereo_of_le hη (le_of_lt (hlow' j t)), one_smul]
    rfl
  -- the second edge moves to the core inside the band
  have hsm : ∀ {w : ℝ → ℝ}, ContDiff ℝ 2 w →
      ContDiff ℝ 2 fun q : ℝ × ℝ => g (T 0 (q.2, (w q.1 : ℂ))) := by
    intro w hw
    have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => g (T 0 q) := by
      have h' := (contMDiff_cutoffProjection 1 hη (R 1)).comp (T.contMDiff 0)
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h'
      exact contMDiff_iff_contDiff.1 h'
    exact (h.of_le ENat.LEInfty.out).comp
      (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp (hw.comp contDiff_fst)))
  have hfam := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun _ s => g (T 0 (s, ((1 : ℝ) : ℂ))))
    (g₂ := fun v t => g (T 0 (t, (((Real.sin v - 1) / 2 : ℝ) : ℂ))))
    (hsm (w := fun _ => 1) contDiff_const)
    (hsm (w := fun v => (Real.sin v - 1) / 2) ((Real.contDiff_sin.sub contDiff_const).div_const 2))
    (fun _ s => congrArg g (T.periodic 0 s _)) (fun _ t => congrArg g (T.periodic 0 t _))
    (fun v s t h => by
      have hv : |(Real.sin v - 1) / 2| ≤ 1 :=
        abs_le.2 ⟨by linarith [Real.neg_one_le_sin v], by linarith [Real.sin_le_one v]⟩
      have h1 := injOn_cutoffProjection (ε := 1) (by norm_num) hη (R 1)
        (hlow _ (hmem s 1 (by simp))) (hlow _ (hmem t _ hv)) h
      have h2 := Complex.ofReal_injective (T.injective h1).2.1
      linarith [Real.sin_le_one v])
    (-(Real.pi / 2)) (Real.pi / 2)
  simp only [Real.sin_neg, Real.sin_pi_div_two, sub_self, zero_div] at hfam
  have hscale := GaussLinking.gaussLinking_comp_mul_left
    (show (2 : ℝ) * Real.pi ≠ 0 by positivity)
    (2 * Real.pi) (fun s => coords3 (g (T 0 (s, ((1 : ℝ) : ℂ)))))
    (fun t => coords3 (g (T 0 (t, (((-1 : ℝ) : ℝ) : ℂ)))))
  rw [div_self (by positivity)] at hscale
  obtain ⟨m, hm⟩ := k.exists_int_linkingIntegral (i := 1) (j := 0) (by decide)
  rw [hlk, k.linkingNumber_symm, k.linkingNumber_eq_of_linkingIntegral_eq (by decide) hm]
  refine K.framing_eq_of_framingIntegral_eq hb rfl ?_
  rw [← hm, framingIntegral, Fin.sum_univ_one]
  refine hscale.trans ?_
  have e0 : (k 0 : ℝ → _) = fun t => g (T 0 (t, ((0 : ℝ) : ℂ))) := funext fun t => by simp [hgT]
  have e1 : (k 1 : ℝ → _) = fun t => g (T 0 (t, ((1 : ℝ) : ℂ))) := funext fun t => by simp [hgT]
  rw [e0, e1]
  convert hfam using 1
  norm_num [linkingIntegral]

end Skein

namespace Knot.Tube

/-- **Isotopic bands have the same framing.**  Two tubes around knots of the 3-sphere whose bands
are isotopic framed links have the same linking number of the knot and its parallel. -/
theorem sphereLinkingNumber_corePair_eq_of_isotopicB_band
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Tube L) (T' : Tube L')
    (h : (T.band (Embedding.refl (Fin 1))).IsotopicB (T'.band (Embedding.refl (Fin 1)))) :
    (T.corePair 0).sphereLinkingNumber 0 1 = (T'.corePair 0).sphereLinkingNumber 0 1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ι, hι, G, hG, hp⟩ := h.projIsotopic
  obtain ⟨p, hpn, -, hpG⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ × ℝ) hG
    (by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)
    (x := EuclideanSpace.single 3 1) (by simp) one_pos
  obtain ⟨η, hη, hL, hL', hiso⟩ := hp p hpn hpG
  obtain ⟨R, hR0, hR1, hRs⟩ := Skein.exists_rotation_path_pole ⟨p, mem_sphere_zero_iff_norm.2 hpn⟩
  have hsymm : (R 1).symm (EuclideanSpace.single 3 1) = p := by
    rw [← hR1, LinearIsometryEquiv.symm_apply_apply]
  have haway : Skein.awayFrom p η = {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      (R 1 (y : EuclideanSpace ℝ (Fin 4))) 3 < 1 - 2 * η} := by
    rw [Skein.setOf_apply_three_lt_eq_awayFrom, hsymm]
  obtain ⟨ε, hε, hεo⟩ : ∃ ε : ℝ, ε = 1 ∧ (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.sphereOrientation 3) (Skein.signedStereoInv ε) := by
    refine ⟨1, rfl, ?_⟩
    rw [show Skein.signedStereoInv 1 = stereoInv from funext fun x => by
      simp [Skein.signedStereoInv]]
    exact preserves_stereoInv
  subst hε
  have hd : ∀ y ∈ Skein.awayFrom p η,
      Injective (mfderiv (𝓡 3) (𝓡 3) (Skein.cutoffProjection 1 η (R 1)) y) := fun y hy =>
    Skein.injective_mfderiv_of_preservesAt (Skein.preservesAt_cutoffProjection (by norm_num) hεo hη
      (Skein.preserves_sphereEquiv_of_det_pos _ (R 1) (Skein.det_pos_of_path hR0 hRs 1))
      (haway.subset hy))
  obtain ⟨K, hK, hKf⟩ := Skein.exists_framing_eq_sphereLinkingNumber T hR0 hRs hη
    (fun y hy => hd y (hL hy)) fun y hy => haway.subset (hL hy)
  obtain ⟨K', hK', hKf'⟩ := Skein.exists_framing_eq_sphereLinkingNumber T' hR0 hRs hη
    (fun y hy => hd y (hL' hy)) fun y hy => haway.subset (hL' hy)
  rw [← hKf, ← hKf']
  exact (hiso _ (Skein.contMDiff_cutoffProjection 1 hη (R 1))
    (haway ▸ Skein.injOn_cutoffProjection (by norm_num) hη (R 1)) hd K K' hK hK').framing_eq

end Knot.Tube
