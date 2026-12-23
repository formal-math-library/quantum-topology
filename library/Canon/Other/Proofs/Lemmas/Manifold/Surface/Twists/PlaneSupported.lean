import Canon.Other.Proofs.Lemmas.Analysis.PlaneSmale
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Diffeomorphisms supported in a plane chart

By Smale's theorem a diffeomorphism of the plane with compact support is the end of a supported
diffeotopy, so a diffeomorphism of a surface that moves no point outside a compact part of an
embedded plane is isotopic to the identity inside that plane.

## Main results

* `isSupportedDiffeotopic_of_plane`: Smale's theorem on `EuclideanSpace ℝ (Fin 2)`;
* `isIsotopicToIdIn_of_supported_plane`: its form on surfaces.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A diffeomorphism of the plane equal to the identity outside a compact set is the end of a
supported diffeotopy. -/
theorem isSupportedDiffeotopic_of_plane
    {f fi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hf : ContDiff ℝ ∞ f)
    (hfi : ContDiff ℝ ∞ fi) (hl : LeftInverse fi f) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hfK : ∀ z ∉ K, f z = z) : IsSupportedDiffeotopic f := by
  let J : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  obtain ⟨G, Gi, hG, hGi, hGiG, -, hG0, hG1, L, hL, hGL⟩ :=
    exists_isotopy_to_compactlySupported (f := fun z => J.symm (f (J z)))
      (fi := fun z => J.symm (fi (J z))) (J.symm.contDiff.comp (hf.comp J.contDiff))
      (J.symm.contDiff.comp (hfi.comp J.contDiff)) (fun z => by simp [hl (J z)])
      (hK.image J.symm.continuous) fun z hz => by
        rw [hfK _ fun h => hz ⟨J z, h, J.symm_apply_apply z⟩, J.symm_apply_apply]
  refine ⟨fun s q => J (G s (J.symm q)), J '' L, hL.image J.continuous,
    J.contDiff.comp (hG.comp (contDiff_fst.prodMk (J.symm.contDiff.comp contDiff_snd))),
    fun s q hq => ?_, fun q => by simp [hG0], funext fun q => by simp [hG1], fun s a b h => ?_,
    fun s q => ?_⟩
  · change J (G s (J.symm q)) = q
    rw [hGL s _ fun h => hq ⟨J.symm q, h, J.apply_symm_apply q⟩, J.apply_symm_apply]
  · simpa [hGiG] using congrArg (Gi s) (J.injective h)
  · have hi : ∀ a, J (Gi s (J.symm (J (G s (J.symm a))))) = a := fun a => by simp [hGiG]
    have d₁ : Differentiable ℝ fun q => J (G s (J.symm q)) := (J.contDiff.comp ((hG.comp
      (contDiff_const.prodMk contDiff_id)).comp J.symm.contDiff)).differentiable (by simp)
    have d₂ : Differentiable ℝ fun q => J (Gi s (J.symm q)) := (J.contDiff.comp ((hGi.comp
      (contDiff_const.prodMk contDiff_id)).comp J.symm.contDiff)).differentiable (by simp)
    have hid : (fun x => J (Gi s (J.symm x))) ∘ (fun x => J (G s (J.symm x))) = id := funext hi
    have e := ((d₂ (J (G s (J.symm q)))).hasFDerivAt.comp q (d₁ q).hasFDerivAt).unique
      (hid.symm ▸ hasFDerivAt_id q)
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [T2Space F]

/-- A diffeomorphism of a surface that moves no point outside a compact part of an embedded
plane is isotopic to the identity inside that plane. -/
theorem isIsotopicToIdIn_of_supported_plane {e : EuclideanSpace ℝ (Fin 2) → F}
    (he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e) (hinj : Injective e)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C) (h : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    (hh : ∀ x ∉ e '' C, h x = x) : IsIsotopicToIdIn (𝓡 2) (range e) h := by
  have key : ∀ k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, (∀ x ∉ e '' C, k x = x) →
      (∀ q, e (invFun e (k (e q))) = k (e q)) ∧
        ContDiff ℝ ∞ fun q => invFun e (k (e q)) := by
    intro k hk
    have hmem : ∀ q, k (e q) ∈ range e := fun q => by
      by_contra hn
      have := k.injective (hk _ fun h' => hn (image_subset_range e C h'))
      exact hn ⟨q, this.symm⟩
    refine ⟨fun q => invFun_eq (hmem q), ?_⟩
    refine contMDiff_iff_contDiff.1 fun q => ?_
    set p := invFun e (k (e q))
    have hp : e p = k (e q) := invFun_eq (hmem q)
    have hev : invFun e =ᶠ[𝓝 (e p)] (he p).localInverse := by
      filter_upwards [((he p).localInverse.open_source).mem_nhds (he p).localInverse_mem_source]
        with y hy
      conv_lhs => rw [← (he p).localInverse_right_inv hy]
      exact leftInverse_invFun hinj _
    have hat := (he p).localInverse_contMDiffAt.congr_of_eventuallyEq hev
    rw [hp] at hat
    exact hat.comp q (f := fun q => k (e q)) (k.contMDiff.comp he.contMDiff).contMDiffAt
  have hh' : ∀ x ∉ e '' C, h.symm x = x := fun x hx => by
    conv_lhs => rw [← hh x hx]
    exact h.symm_apply_apply x
  obtain ⟨hG₁, hG⟩ := key h hh
  obtain ⟨-, hGi⟩ := key h.symm hh'
  have hsup := isSupportedDiffeotopic_of_plane hG hGi
    (fun q => by
      show invFun e (h.symm (e (invFun e (h (e q))))) = q
      rw [hG₁, h.symm_apply_apply, leftInverse_invFun hinj])
    hC (fun q hq => by
      rw [hh _ (fun ⟨q', hq', e'⟩ => hq (hinj e' ▸ hq')), leftInverse_invFun hinj])
  convert isIsotopicToIdIn_extendById_of_supported he hinj subset_rfl hsup using 1
  funext x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [extendById_apply hinj, hG₁]
  · rw [show extendById e _ x = x from extend_apply' _ _ _ hx]
    exact hh x fun h' => hx (image_subset_range e C h')

end Canon
