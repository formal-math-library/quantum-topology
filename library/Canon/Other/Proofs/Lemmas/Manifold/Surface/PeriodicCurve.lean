import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CurveIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Representatives which keep a periodic curve

A curve isotopic to another in the complement of finitely many marked points is carried onto it by
a diffeomorphism isotopic to the identity rel the marked points, so a class with a periodic curve
has a power with a representative which keeps an essential curve.

## Main results

* `Canon.SimpleClosedCurve.IsIsotopicRel.exists_image_eq`: isotopic curves differ by the trivial
  mapping class.
* `Canon.HasPeriodicCurve.exists_image_eq`: some power keeps an essential curve.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : ManifoldOrientation (𝓡 2) F} {P : Set F}

omit [T2Space F] in
/-- A diffeomorphism isotopic to the identity inside the complement of the marked points is a
representative of the trivial mapping class. -/
theorem IsIsotopicToIdIn.exists_markedDiffeomorphism (o : ManifoldOrientation (𝓡 2) F) {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) Pᶜ h) :
    ∃ k : markedDiffeomorphismGroup o P, MappingClassGroup.mk o P k = 1 ∧
      ∀ x, (k : F ≃ₜ F) x = h x := by
  have hor : IsOrientationPreserving o o h := hh.isCompactlyIsotopicToId.isOrientationPreserving
  obtain ⟨Φ, hΦ, hΨ, h0, rfl, K, -, hKP, hfix⟩ := hh
  have hP : ∀ t, ∀ p ∈ P, Φ t p = p := fun t p hp => hfix t p fun hK => hKP hK hp
  refine ⟨⟨(Φ 1).toHomeomorph, ⟨(Φ 1).contMDiff, (Φ 1).symm.contMDiff⟩, hor, ?_⟩, ?_,
    fun x => rfl⟩
  · exact (image_congr fun p hp => hP 1 p hp).trans (image_id P)
  · exact MappingClassGroup.mk_eq_one_iff.2 ⟨fun z => Φ z.1 z.2, fun z => (Φ z.1).symm z.2, hΦ,
      hΨ, fun t => (Φ t).symm_apply_apply, fun t => (Φ t).apply_symm_apply, hP, h0, fun x => rfl⟩

/-- A curve isotopic to another in the complement of closed marked points is carried onto it by a
representative of the trivial mapping class. -/
theorem SimpleClosedCurve.IsIsotopicRel.exists_image_eq (o : ManifoldOrientation (𝓡 2) F)
    (hP : IsClosed P) {c d : SimpleClosedCurve (𝓡 2) F} (h : c.IsIsotopicRel d P) :
    ∃ k : markedDiffeomorphismGroup o P, MappingClassGroup.mk o P k = 1 ∧
      (k : F ≃ₜ F) '' c.range = d.range := by
  obtain ⟨Φ, hΦ, hΦP, h0, h1⟩ := h
  obtain ⟨g, hg, hgc⟩ := exists_isIsotopicToIdIn_of_family o
    (H := fun p : ℝ × ℝ => Φ p.1 p.2)
    (hΦ.comp (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff))
    (fun u _ => ⟨Φ u, fun _ => rfl⟩) (fun u t => (Φ u).periodic t) hP.isOpen_compl
    (fun u _ t hp => disjoint_left.1 (hΦP u) ⟨t, rfl⟩ hp)
  obtain ⟨k, hk, hkg⟩ := hg.exists_markedDiffeomorphism o
  refine ⟨k, hk, ?_⟩
  rw [← h1]
  change (k : F ≃ₜ F) '' Set.range c.toFun = Set.range (Φ 1).toFun
  rw [← range_comp, ← h0]
  exact congrArg Set.range (funext fun t => (hkg _).trans (hgc t))

/-- A class with a periodic curve has a positive power with a representative which keeps an
essential curve as a set. -/
theorem HasPeriodicCurve.exists_image_eq (hP : IsClosed P) {φ : MappingClassGroup o P}
    (h : HasPeriodicCurve φ) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : markedDiffeomorphismGroup o P, MappingClassGroup.mk o P f = φ ^ m ∧
      ∃ c : SimpleClosedCurve (𝓡 2) F, c.IsEssentialRel P ∧ (f : F ≃ₜ F) '' c.range = c.range := by
  obtain ⟨m, hm, f, hf, c, d, hc, hd, hcd⟩ := h
  obtain ⟨k, hk, hkd⟩ := hcd.exists_image_eq o hP
  refine ⟨m, hm, k⁻¹ * f, by rw [map_mul, map_inv, hk, inv_one, one_mul, hf], c, hc, ?_⟩
  change (fun x => (k : F ≃ₜ F).symm ((f : F ≃ₜ F) x)) '' c.range = c.range
  rw [← image_image (k : F ≃ₜ F).symm (f : F ≃ₜ F), ← hd, ← hkd]
  exact (k : F ≃ₜ F).toEquiv.symm_image_image c.range

end Canon

end
