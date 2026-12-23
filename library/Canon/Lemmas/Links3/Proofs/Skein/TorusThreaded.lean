import Canon.Bridge.Proofs.Skein.CurveSkein
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Other.Proofs.Skein.Torus.Threaded
import Canon.Skein.TorusThreaded

/-!
# Threaded curves of the torus

The torus carries the same orientation in the two parts of the library, so thickening links is an isomorphism
of its two skein algebras.  It carries the threaded curve of each pair of integers to the threaded
curve of the same pair.

## Main results

* `Published3.Links.TorusThreaded.toOther_torusOrientation`: the orientations of the torus agree.
* `Published3.Links.TorusThreaded.exists_algEquiv_threaded`: the threaded curves agree.
-/

open Module Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.TorusThreaded

open Canon Canon.Skein.Torus in
/-- **The orientations of the torus agree**: the product of the anticlockwise orientations of the
circles is the orientation by angle coordinates. -/
theorem toOther_torusOrientation :
    Surface.torusOrientation.toOther = Canon.Skein.Torus.orientation := by
  suffices h : Manifold.Orientation.ofOther Canon.Skein.Torus.orientation =
      Surface.torusOrientation by rw [← h, Manifold.Orientation.toOther_ofOther]
  refine Surface.eq_torusOrientation_of_preserves_torusCover fun v => ?_
  rw [Manifold.Orientation.preservesAt_iff_other]
  have h1 : (Prod.map Circle.exp Circle.exp : ℝ × ℝ → Circle × Circle) = angleMap 1 :=
    funext fun w => by simp [angleMap, Prod.map]
  have h2 : differential (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v =
      differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) v := by
    rw [differential, differential, modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  have h3 := preservesOrientation_push (LinearEquiv.ofBijective
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap (angleMap 1 v)) 0).toLinearMap
      (differential_angleMap_bijective _)) planeOrientation
  have h4 : ((Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
        (finCongr (finrank_self ℝ).symm)).orientation)).toFun v = planeOrientation :=
    Orientation.prod_singleton_orientation
  rw [h1, h2, differential_angleMap_eq, h4]
  exact h3

/-- The straight curve of a coprime slope through the unit has the points `(z ^ p, z ^ q)`. -/
theorem range_curve_one {p q : ℤ} (h : IsCoprime p q) :
    (Canon.Skein.Torus.curve 1 p q h).range = torusCurve p q := by
  have key : ∀ s : ℝ, Canon.Skein.Torus.curve 1 p q h (s / (2 * Real.pi)) =
      (Circle.exp s ^ p, Circle.exp s ^ q) := fun s => by
    have e : ∀ r : ℤ, 2 * Real.pi * r * (s / (2 * Real.pi)) = r * s := fun r => by
      field_simp
    show Canon.Skein.Torus.line 1 p q _ = _
    simp only [Canon.Skein.Torus.line, e, Prod.fst_one, Prod.snd_one, one_mul,
      Circle.exp_intCast_mul]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * t), (key _).symm.trans (by
      rw [mul_div_cancel_left₀ _ (by positivity)])⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * Real.pi), key s⟩

/-- **The threaded curves of the torus agree**: the isomorphism of the skein algebras of the torus
that thickens links along their framings sends `(p, q)_T` to `(p, q)_T`, for all integers. -/
theorem exists_algEquiv_threaded (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R]
        SkeinAlgebra Surface.torusOrientation R A,
      (∀ K U, OtherBridge.thickeningClass K = Quotient.mk _ U →
        e (Canon.SkeinAlgebra.mk _ R A K) = SkeinModule.mk _ R A U) ∧
      ∀ p q : ℤ, e (Canon.Skein.Torus.threaded A p q) = torusThreaded R A (p, q) := by
  have main : ∀ o, o = Manifold.Orientation.ofOther Canon.Skein.Torus.orientation →
      ∃ e : Canon.SkeinAlgebra Canon.Skein.Torus.orientation R A ≃ₐ[R] SkeinAlgebra o R A,
        (∀ K U, OtherBridge.thickeningClass K = Quotient.mk _ U →
          e (Canon.SkeinAlgebra.mk _ R A K) = SkeinModule.mk _ R A U) ∧
        ∀ γ : Canon.SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) Canon.Torus,
          e (Canon.SkeinAlgebra.mk _ R A γ.flatLift) = curveClass o R A γ.range := by
    intro o ho
    have ho' : o.toOther = Canon.Skein.Torus.orientation := by rw [ho]; rfl
    rw [← ho']
    have hF : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by simp
    exact ⟨OtherBridge.skeinAlgebraEquiv R A o hF, OtherBridge.skeinAlgebraEquiv_mk R A o hF,
      OtherBridge.algEquivOfThickens_skein o _ _⟩
  obtain ⟨e, he, hc⟩ := main Surface.torusOrientation (by
    rw [← toOther_torusOrientation, Manifold.Orientation.ofOther_toOther])
  refine ⟨e, he, fun p q => ?_⟩
  rw [Canon.Skein.Torus.threaded, torusThreaded]
  split_ifs with h
  · rw [h, Nat.cast_zero, Polynomial.Chebyshev.C_zero]
    exact (map_ofNat e 2).trans (map_ofNat (Polynomial.aeval _) 2).symm
  · rw [← Polynomial.aeval_algHom_apply, hc, range_curve_one]

end Published3.Links.TorusThreaded
