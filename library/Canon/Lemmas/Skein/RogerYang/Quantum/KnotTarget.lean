/-
From the skein algebra of the punctured surface with scalar loops to arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.KnotBase
import Canon.Lemmas.Skein.RogerYang.Quantum.PunctureLoop
import Canon.Lemmas.Skein.RogerYang.Span.Ends
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Ball

/-!
# The map out of the target of the induction

A link of the punctured surface is disjoint from a small ball around each puncture, so the puncture
relation makes the product with the loop around a puncture equal to the scalar multiple: the map
from the skein algebra of the punctured surface passes to the quotient by the loop relations.

## Main results

* `Skein.RogerYang.Quantum.exists_linearMap_loopQuotient`: the map.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {U : TopologicalSpace.Opens Sbar}

/-- A small loop around any puncture can be added to a link of the punctured surface. -/
theorem exists_isPunctureLoopUnion_pushLink (o : Manifold.Orientation (𝓡 2) Sbar)
    (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U) (hV : V.Finite) {v : Sbar} (hv : v ∈ V)
    (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ)) :
    ∃ K' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (U × ℝ),
      IsPunctureLoopUnion o v (pushLink hU K) (pushLink hU K') := by
  obtain ⟨χ, hχ⟩ := exists_isEndChart v (hV.subset sdiff_subset).isClosed
  obtain ⟨σ, r₀, hσ, hr₀, hball⟩ := Merge.exists_isPunctureBall o hχ hv
  -- a radius at which the box lies under no point of the link
  have hcl : IsClosed (Prod.fst '' (pushLink hU K).1) :=
    ((K.isCompact_coe.image contMDiff_pushPt.continuous).image continuous_fst).isClosed
  have hvK : v ∉ Prod.fst '' (pushLink hU K).1 := by
    rintro ⟨p, ⟨x, -, rfl⟩, hp⟩
    exact hU x.1 (by rw [show (x.1 : Sbar) = v from hp]; exact hv)
  have h0 : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  have hs0 : χ.symm 0 = v := by rw [← hχ.map_self, χ.left_inv hχ.mem_source]
  obtain ⟨ε, hε, hεK⟩ := Metric.mem_nhds_iff.1 ((χ.continuousAt_symm h0).preimage_mem_nhds
    (hs0.symm ▸ hcl.isOpen_compl.mem_nhds hvK))
  have hr : min r₀ (ε / 8) ∈ Ioc 0 r₀ := ⟨lt_min hr₀ (by linarith), min_le_left _ _⟩
  obtain ⟨φ, hφ, -, hφp⟩ := hball _ hr id contDiff_id fun t => by simp
  have hdisj : Disjoint (φ '' standardBall) (pushLink hU K).1 := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ h
    refine hεK (Metric.mem_ball.2 ?_) ⟨φ p, h, congrArg Prod.fst (hφp p hp).2⟩
    rw [dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 := hp 0
    have h2 := hp 1
    simp only [abs_mul, hσ, abs_of_pos hr.1, mul_one]
    nlinarith [hr.1, min_le_right r₀ (ε / 8)]
  -- the link with the flat band added
  obtain ⟨⟨hφs, hφo, hφi⟩, ψ, h, -, -, -, hmem⟩ := id hφ
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  have hcP : IsLinkParam V (fun i => pushPt ∘ b i) Fin.elim0 := isLinkParam_pushPt hU hb _
  have hLc : (pushLink hU K).1 = bandSet fun i => pushPt ∘ b i :=
    (congrArg (pushPt '' ·) hK).trans (bandSet_comp _ _).symm
  have hf : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => φ ∘ tiltedBand 0 :=
    (isBandFamily_tiltedBand 0).comp_of_injOn hφs
      (hφi.mono (bandSet_tiltedBand_subset_standardBall 0))
      (fun y _ => injective_mfderiv_of_preserves hφo y) fun _ _ =>
        BoundarylessManifold.isInteriorPoint
  have hset : bandSet (fun _ : Fin 1 => φ ∘ tiltedBand 0) = φ '' standardAnnulus :=
    (bandSet_comp φ fun _ : Fin 1 => tiltedBand 0).trans (congrArg (φ '' ·) bandSet_tiltedBand_zero)
  have hsub : φ '' standardAnnulus ⊆ φ '' standardBall := by
    rw [← bandSet_tiltedBand_zero]
    exact image_mono (bandSet_tiltedBand_subset_standardBall 0)
  have hfV : ∀ p ∈ bandSet (fun _ : Fin 1 => φ ∘ tiltedBand 0), p.1 ∉ V := by
    rintro _ ⟨j, θ, t, ht, rfl⟩ hpV
    obtain ⟨h0, h1⟩ := (hmem _ (tiltedBand_mem_standardBall 0 ht)).1 hpV
    have hρ := one_le_tiltedBand_radius (a := 0) ht
    have e0 : (3 / 2 + t / 2 * Real.cos 0) * Real.cos (2 * Real.pi * θ) = 0 := h0
    have e1 : (3 / 2 + t / 2 * Real.cos 0) * Real.sin (2 * Real.pi * θ) = 0 := h1
    have hρ0 : 3 / 2 + t / 2 * Real.cos 0 ≠ 0 := by linarith
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
    rw [(mul_eq_zero.1 e0).resolve_left hρ0, (mul_eq_zero.1 e1).resolve_left hρ0] at this
    norm_num at this
  have hd : Disjoint (bandSet fun i => pushPt ∘ b i)
      (bandSet fun _ : Fin 1 => φ ∘ tiltedBand 0) := hset ▸ hLc ▸ (hdisj.mono_left hsub).symm
  let L' : Link V := ⟨_, _, _, _, Fin.elim0,
    isLinkParam_append_band hcP.1 hcP.2.1 hf hfV hd Fin.elim0, rfl⟩
  have hL' : L'.1 = (pushLink hU K).1 ∪ φ '' standardAnnulus := by
    change bandSystemSet _ _ = _
    rw [bandSystemSet_fin_zero_right, TangleStack.bandSet_append, hset, hLc]
  obtain ⟨K', hK'⟩ := exists_pushLink_eq hU hU' L' fun p hp => by
    rw [hL', ← hset, hLc] at hp
    exact hp.elim (hcP.2.1 p) (hfV p)
  exact ⟨K', φ, hφ, hdisj, hK' ▸ hL'⟩

variable (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- **The map from the target of the induction.**  The map from the skein algebra of the punctured
surface kills the relations of the loops around the punctures. -/
theorem exists_linearMap_loopQuotient (hU : ∀ x : U, x.1 ∉ V) (hU' : ∀ x, x ∉ V → x ∈ U)
    (hV : V.Finite)
    {P : V → Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2)}
    (hP : IsPeripheralClass o R (s ^ 2) P) :
    ∃ f : (Skein.SkeinModule (thickenedOrientation (o.restrictOpens U)) R (s ^ 2) ⧸
        loopSubmodule P (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) →ₗ[R] SkeinModule o R s u,
      ∀ K, f (Submodule.Quotient.mk (Skein.SkeinModule.mk _ R (s ^ 2) K)) =
        SkeinModule.mk o R s u (pushLink hU K) := by
  obtain ⟨f, hf⟩ := exists_linearMap_skeinModule o R s u hU
  refine ⟨Submodule.liftQ _ f (iSup_le fun v => ?_), hf⟩
  rw [LinearMap.range_le_ker_iff]
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun Q => LinearMap.ext_ring ?_)
  obtain ⟨K, rfl⟩ := Quot.exists_rep Q
  change f (P v * Skein.SkeinModule.mk _ R (s ^ 2) K -
    ((((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R))) • Skein.SkeinModule.mk _ R (s ^ 2) K) = 0
  obtain ⟨K', hK'⟩ := exists_isPunctureLoopUnion_pushLink o hU hU' hV v.2 K
  obtain ⟨γ, hinj, hsm, himm, hper, hmk⟩ :=
    exists_circle_of_isPunctureLoopUnion_pushLink hU hU' o R (s ^ 2) v.2 hK'
  rw [← hP v γ hinj hsm himm hper, ← hmk, map_sub, map_smul, hf, hf, sub_eq_zero]
  have h0 := mk_relator_eq_zero o R s u (Or.inr ⟨v, _, _, hK', rfl⟩)
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero] at h0
  exact h0

end Skein.RogerYang.Quantum
