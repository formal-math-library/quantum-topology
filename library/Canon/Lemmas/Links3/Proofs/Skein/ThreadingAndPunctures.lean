/-
The Chebyshev–Frobenius homomorphism and puncture invariants in the two skein algebras.
-/
import Canon.Lemmas.Links2.Proofs.Skein.CurveClass
import Canon.Lemmas.Links3.Proofs.Skein.SurfaceCurves
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureLoop
import Canon.Lemmas.Surface.InteriorType
import Canon.Other.Proofs.Skein.ClassicalShadow
import Canon.Skein.ChebyshevFrobeniusHom
import Canon.Skein.ClassicalShadow

/-!
# Threading and puncture invariants in the two skein algebras

For every oriented surface, with or without boundary, the two skein algebras are isomorphic
(`Published2.Links.SkeinBoundary.algebraEquiv`), and the isomorphism carries the skein of a simple
closed curve to its class.  So a homomorphism threads the curves with the Chebyshev polynomial of
the order of `ζ⁴` in one algebra exactly when it is the Chebyshev–Frobenius homomorphism of the
other, and a representation has the same puncture invariants.

## Main results

* `Published3.Links.SurfaceSkein.isChebyshevFrobeniusHom_iff`
* `Published3.Links.SurfaceSkein.isPunctureInvariant_iff`
-/

noncomputable section

open scoped Manifold ContDiff
open Set Skein
open Published2.Links.SkeinBoundary (algebraEquiv algebraEquiv_skein)

namespace Published3.Links.SurfaceSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F] (o : Manifold.Orientation I F) (hE : Module.finrank ℝ E = 2)

/-- A homomorphism of the skein algebras, read in the other skein algebras, is the
Chebyshev–Frobenius homomorphism at `ζ` exactly when `ζ` is a root of unity and the homomorphism
threads the simple closed curves with the Chebyshev polynomial of the order of `ζ⁴`. -/
theorem isChebyshevFrobeniusHom_iff (ζ : ℂˣ)
    (Ch : Canon.SkeinAlgebra o.toOther ℂ (IsChebyshevFrobeniusHom.parameter ζ) →ₐ[ℂ]
      Canon.SkeinAlgebra o.toOther ℂ ζ) :
    IsChebyshevFrobeniusHom o ζ ((algebraEquiv o hE ℂ _).arrowCongr
        (algebraEquiv o hE ℂ ζ) Ch) ↔
      IsOfFinOrder ζ ∧ Canon.IsChebyshevThreading (orderOf (ζ ^ 4)) Ch := by
  have key : ∀ γ : Canon.SimpleClosedCurve I F,
      (algebraEquiv o hE ℂ _).arrowCongr (algebraEquiv o hE ℂ ζ) Ch
          (curveClass o ℂ (IsChebyshevFrobeniusHom.parameter ζ) γ.range) =
        Polynomial.aeval (curveClass o ℂ ζ γ.range) (IsChebyshevFrobeniusHom.polynomial ζ) ↔
      Ch (γ.skein o.toOther ℂ _) = Polynomial.aeval (γ.skein o.toOther ℂ ζ)
        (Polynomial.Chebyshev.C ℂ (orderOf (ζ ^ 4))) := fun γ => by
    rw [← algebraEquiv_skein o hE, ← algebraEquiv_skein o hE,
      Polynomial.aeval_algHom_apply, AlgEquiv.arrowCongr_apply]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    exact (algebraEquiv o hE ℂ ζ).injective.eq_iff
  refine and_congr_right fun _ => ⟨fun h γ => (key γ).1 ?_, fun h K _ => ?_⟩
  · obtain ⟨Φ, hΦ⟩ := exists_isInwardPush_link (SurfaceCurve.single γ)
    obtain ⟨K, hK, hint⟩ := hΦ.exists_link_image
    rw [← SurfaceCurve.carrier_single, curveClass_eq_curveClass_image o ℂ _ _ hΦ,
      curveClass_eq_curveClass_image o ℂ ζ _ hΦ, ← hK]
    exact h K (hint 0)
  · rw [← SurfaceCurve.range_ofLink_zero]
    exact (key _).2 (h _)

section Puncture

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [SecondCountableTopology F] in
/-- A smooth regular injective circle runs along a simple closed curve. -/
theorem exists_range_eq_of_circle (γ : C(Circle, F)) (hi : Function.Injective γ)
    (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hd : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) :
    ∃ c : Canon.SimpleClosedCurve I F, c.range = range γ := by
  obtain ⟨c, hc, hper, hcd, hinj, hcr⟩ := exists_periodic_of_circle γ hi hs hd
  exact ⟨⟨c, hc, hper, hinj, fun t h => hcd t (ContinuousLinearMap.ext_ring h)⟩, hcr⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {U : TopologicalSpace.Opens S}

omit [FiniteDimensional ℝ E] in
/-- A curve goes around `v` in one library exactly when its image does in the other. -/
theorem isPeripheralAt_iff (γ : Canon.SimpleClosedCurve I U) (v : S) :
    γ.IsPeripheralAt v ↔
      Surface.IsPeripheralLoopAround (range (Subtype.val : U → S))ᶜ v (Subtype.val '' γ.range) := by
  have hU : range (Subtype.val : U → S) = U := Subtype.range_coe
  rw [Surface.isPeripheralLoopAround_iff, hU]
  refine ⟨fun ⟨f, hf, hC, hv⟩ => ⟨?_, f, hf, hC, hv⟩, fun ⟨_, f, hf, hC, hv⟩ => ⟨f, hf, hC, hv⟩⟩
  rintro ⟨x, -, rfl⟩
  exact (hv.ge rfl).2 x.2

omit [FiniteDimensional ℝ E] in
/-- A closed surface with finitely many points removed has no boundary points. -/
theorem boundarylessManifold_of_isPuncturedSurface (hE : Module.finrank ℝ E = 2) {g s : ℕ}
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → S) g s) : BoundarylessManifold I U where
  isInteriorPoint' x := by
    obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := hU.1
    obtain rfl := Finset.card_eq_zero.1 hP
    rw [← Surface.isPlanarAt_iff_isInteriorPoint I hE]
    refine (Surface.isPlanarAt_subtype_iff U.isOpen).1 ((Surface.isPlanarAt_homeomorph_iff e).1 ?_)
    exact (Surface.isPlanarAt_subtype_iff (by simp)).1 (Surface.StandardModel.exists_chart g _)

/-- **Puncture invariants.**  A number is the puncture invariant of a representation of the skein
algebra at a point exactly when the surface is a closed surface with finitely many points removed
and the number is the puncture invariant of the same representation of the other skein algebra. -/
theorem isPunctureInvariant_iff [IsManifold I ∞ S] [T2Space U] [SecondCountableTopology U]
    (o : Manifold.Orientation I U) (hE : Module.finrank ℝ E = 2) {A : ℂˣ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : SkeinAlgebra o ℂ A →ₐ[ℂ] Module.End ℂ V) (v : S) (p : ℂ) :
    IsPunctureInvariant o A ρ (Subtype.val : U → S) v p ↔
      (∃ g s, Surface.IsPuncturedSurface (Subtype.val : U → S) g s) ∧
        Canon.SkeinAlgebra.IsPunctureInvariant (ρ.comp (algebraEquiv o hE ℂ A).toAlgHom) v p := by
  have key : ∀ γ : Canon.SimpleClosedCurve I U,
      ρ.comp (algebraEquiv o hE ℂ A).toAlgHom
        (Canon.SkeinAlgebra.mk o.toOther ℂ A γ.flatLift) = ρ (curveClass o ℂ A γ.range) :=
    fun γ => congrArg ρ (algebraEquiv_skein o hE ℂ A γ)
  constructor
  · rintro ⟨⟨g, s, hgs⟩, hv, h⟩
    have := boundarylessManifold_of_isPuncturedSurface (I := I) hE hgs
    refine ⟨⟨g, s, hgs⟩, ?_, fun γ hγ => ?_⟩
    · obtain ⟨γ, hi, hs, hd, -, f, hf, hC, hr, -⟩ :=
        KCF.exists_smooth_isPeripheralLoopAround o _ hgs hv Filter.univ_mem
      obtain ⟨c, hc⟩ := exists_range_eq_of_circle γ hi hs hd
      exact ⟨c, f, hf, by rw [hC, hc], by rw [← hr, Subtype.range_coe]; rfl⟩
    · obtain ⟨c, hci, hcs, hcd, hcr⟩ := exists_circle_of_periodic γ.contMDiff_toFun γ.periodic
        (fun t h0 => γ.immersion t (by rw [h0]; rfl)) γ.injective_mod
      have hr : range c = γ.range := hcr
      rw [key, ← hr]
      refine h c hci hcs hcd (fun _ => BoundarylessManifold.isInteriorPoint) ?_
      rw [hr]
      exact (isPeripheralAt_iff γ v).1 hγ
  · rintro ⟨hU, ⟨γ, hγ⟩, h⟩
    refine ⟨hU, ((isPeripheralAt_iff γ v).1 hγ).1, fun γ hi hs hd _ hv => ?_⟩
    obtain ⟨c, hc⟩ := exists_range_eq_of_circle γ hi hs hd
    rw [← hc] at hv ⊢
    rw [← key]
    exact h c ((isPeripheralAt_iff c v).2 hv)

end Puncture

end Published3.Links.SurfaceSkein
