/-
Small changes of the analytic choices run backwards.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Records.SmoothDependence
import Canon.Lemmas.FurtherNotions.JoinedChoices.Agreement
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.SmoothFamily
import Canon.StatementNotions.SignedPerturbation

/-!
# Small changes run backwards

A path of choices for one embedded diagram can be read on each of its records.  Read on the last one
and run backwards it leads back to the first.

## Main results

* `StatementNotions.isSmallChange_symm`.
-/

open scoped Manifold ContDiff
open FloerAnalysis HeegaardFloer Set FurtherNotions FurtherProofs.FloerNaturality

noncomputable section

namespace StatementNotions

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
  {D D' D'' : AnalyticDiagram X.orientation} {J : D.StructurePath} {J' : D'.StructurePath}

/-- The identity between the records of one embedded diagram can be composed. -/
theorem isImageDiagram_refl_trans {h : D.Surface ≃ₜ D'.Surface} {k : D'.Surface ≃ₜ D''.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h)
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D' D'' k) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D'' (h.trans k) := by
  simp only [IsImageDiagram, Diffeomorph.coe_refl, image_id, Function.id_comp] at hh hk ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hh
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hk
  refine ⟨k1.trans h1, h2.trans k2, h3.trans k3, ?_, h5.trans k5, h6.trans k6,
    (congrArg k h7).trans k7⟩
  rw [← h4, ← k4]
  rfl

/-- The identity of the embedded surface, on unordered tuples. -/
theorem exists_identityMap {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h) :
    ∃ F : D.SymProduct → D'.SymProduct, Continuous F ∧ (∀ x, Carries h x (F x)) ∧
      (∀ x, F x ∈ repeatedTuples D'.Surface (D'.genus + 1 - 1) ↔
        x ∈ repeatedTuples D.Surface (D.genus + 1 - 1)) ∧
      ∀ x ∉ repeatedTuples D.Surface (D.genus + 1 - 1), IsLocalDiffeomorphAt
        𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) ∞ F x := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := D'
  obtain rfl : g = D.genus := hh.1
  refine ⟨SymmetricProductSpace.map h, ?_, fun x => ?_, fun x => ?_, fun x hx =>
    FurtherTheory.FloerNaturality.isLocalDiffeomorphAt_map (identityDiffeo hh) hx⟩
  · exact SymmetricProductSpace.isQuotientMap_mk.continuous_iff.2
      ((SymmetricProductSpace.isQuotientMap_mk.continuous.comp (continuous_pi fun i =>
        h.continuous.comp (continuous_apply i))).congr fun p =>
          (SymmetricProductSpace.map_mk h p).symm)
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (SymmetricProductSpace.map_mk _ _).symm⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    rw [SymmetricProductSpace.map_mk]
    constructor
    · rintro ⟨q, hq, e⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e.symm
      exact ⟨p, fun hp => hq ((h.injective.comp hp).comp σ.injective), rfl⟩
    · rintro ⟨q, hq, e⟩
      obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e.symm
      exact ⟨h ∘ p, fun hp => hq (hp.of_comp.comp σ.injective), rfl⟩

/-- **Small changes can be run backwards.** -/
theorem isSmallChange_symm (H : AreJoinedBySmallChanges f s J J') :
    AreJoinedBySmallChanges f s J' J := by
  obtain ⟨E, K, h, F, V, hV, hdiag, h0, h1, H, hh, hK⟩ := H
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
  obtain rfl := eq_of_heq h1
  have hI : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht => ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have key : ∀ t u : ℝ, t = u →
      (⟨E t, K t⟩ : (C : AnalyticDiagram X.orientation) × C.StructurePath) = ⟨E u, K u⟩ := by
    rintro t _ rfl
    rfl
  have hi := isImageDiagram_symm (H 1 ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨G, hGc, hG, hGr, hGd⟩ := exists_identityMap hi
  refine ⟨fun t => E (1 - t), fun t => K (1 - t), fun t => (h 1).symm.trans (h (1 - t)),
    fun t => F (1 - t) ∘ G, G ⁻¹' V, hV.preimage hGc, fun x hx => hdiag ((hGr x).2 hx),
    key _ _ (sub_zero 1), (key _ _ (sub_self 1)).trans h0, fun t ht => ?_, ?_, ?_⟩
  · obtain ⟨h2, -, h3, -, h4, h5⟩ := H _ (hI ht)
    have h6 := isImageDiagram_refl_trans hi h2
    obtain ⟨F', -, hF', -, hd⟩ := exists_identityMap h6
    obtain rfl : F' = F (1 - t) ∘ G :=
      funext fun x => (hF' x).unique ((hG x).trans (h3 (G x)))
    exact ⟨h6, (identityDiffeo h6).isLocalDiffeomorph, fun x => (hG x).trans (h3 (G x)),
      fun x => hd x x.2, h4.comp (mapsTo_preimage G V), h5⟩
  · exact (hh.comp_param (contDiff_const.sub contDiff_id) hI).comp (m := (h 1).symm)
      (mapsTo_univ _ _) (fun z _ => (identityDiffeo hi).isLocalDiffeomorph z)
      fun t ht z _ => (identityDiffeo (H _ (hI ht)).1).mdifferentiable (by simp) z
  · refine (hK.comp_param (φ := fun q : ℝ × ℝ => (1 - q.1, q.2))
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd) fun q hq => ⟨hI hq.1, hq.2⟩).comp
      (m := G) (fun x hx hGx => hx ((hGr x).1 hGx)) (fun x hx => hGd x hx) fun q hq x hx => ?_
    obtain ⟨F', -, hF', -, hd⟩ := exists_identityMap (H _ (hI hq.1)).1
    obtain rfl : F' = F (1 - q.1) := funext fun x => (hF' x).unique ((H _ (hI hq.1)).2.2.1 x)
    exact (hd x hx).mdifferentiableAt (by simp)

end StatementNotions

end
