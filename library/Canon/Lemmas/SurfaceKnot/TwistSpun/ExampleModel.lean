/-
The twice twist-spun surface of the trefoil arc and the state sums of its diagrams.
-/
import Canon.SurfaceKnot.StateSum
import Canon.Algebra.Quandle.DihedralCocycle
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.SurfaceKnot.TwistSpun.ExampleArc
import Canon.Lemmas.SurfaceKnot.TwistSpun.Generic
import Canon.Lemmas.SurfaceKnot.TwistSpun.Outer
import Canon.Lemmas.SurfaceKnot.TwistSpun.ProfileExists
import Canon.Lemmas.SurfaceKnot.TwistSpun.StateSum

/-!
# The twice twist spin of the trefoil arc

The surface spun from the example arc and its image under a linear change of coordinates with
positive determinant, whose projection is generic.

## Main results

* `SurfaceKnot.TwistSpun.exists_stateSum_exampleArc`: a twice twist spin of the example arc is
  equivalent to a surface-knot with generic projection and state sum `3 + 6t²`, and its reverse
  to one with state sum `3 + 6t`.
-/

noncomputable section

open Real Set Quandle Multiplicative
open scoped Manifold ContDiff

namespace SurfaceKnot.TwistSpun

-- The numerals are those of the ring `ZMod 3`, not of the field.
attribute [local instance 10] DivisionRing.toRing DivisionSemiring.toSemiring
  Semifield.toCommSemiring

/-- The sphere spun from a profile of the example arc, with the standard orientation of the
sphere, is a twice twist spin of it and is equivalent to a model, with both orientations. -/
theorem exists_isModel_spun : ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (K L : SurfaceKnot S2),
    IsProfile exampleArc 1 γ ∧ K.toFun = spun γ ∧
      K.orientation = Manifold.sphereOrientation 2 ∧
      IsTwistSpin 2 exampleArc K ∧ K.Equivalent L ∧ K.reverse.Equivalent L.reverse ∧
      IsModel L 1 ∧ IsModel L.reverse (-1) := by
  obtain ⟨γ, hγ⟩ := exists_isProfile exampleArc (σ := 1) (one_pow 2)
  set P := modelCoordinates
  have hP : IsOrientationPreserving P.toDiffeomorph := fun x => by
    change 0 < (fderiv ℝ P x).det
    rw [P.fderiv, det_modelCoordinates]
    exact one_pos
  let K := hγ.isSpinProfile.spunKnot (Manifold.sphereOrientation 2)
  let L : SurfaceKnot S2 :=
    { orientation := Manifold.sphereOrientation 2
      toFun := fun u => P (spun γ u)
      contMDiff := P.contDiff.contMDiff.comp K.contMDiff
      injective := P.injective.comp K.injective
      mfderiv_injective := fun a => by
        rw [show (fun u => P (spun γ u)) = ⇑P ∘ K.toFun from rfl,
          mfderiv_comp a (P.differentiableAt.mdifferentiableAt)
            (K.contMDiff.mdifferentiable (by simp) a), mfderiv_eq_fderiv, P.fderiv]
        exact P.injective.comp (K.mfderiv_injective a) }
  have htwist : IsTwistSpin 2 exampleArc K := by
    show range (spun γ) = (fun q : ℝ × ℝ =>
      spinPoint q.1 (ballTurn (((2 : ℤ) : ℝ) * q.1) (exampleArc.knot 0 q.2))) '' (univ ×ˢ Icc 0 π)
    have himg : γ '' Icc 0 π = exampleArc.knot 0 '' Icc 0 π := by
      rw [hγ.image_eq, ← exampleArc_image_window, ← image_union]
      congr 1
      refine Subset.antisymm (union_subset sdiff_subset
        (Icc_subset_Icc (by positivity) (by linarith [pi_pos]))) fun v hv => ?_
      by_cases hw : v ∈ window
      · exact Or.inr (Ioo_subset_Icc_self hw)
      · exact Or.inl ⟨hv, hw⟩
    have key : ∀ f : ℝ → EuclideanSpace ℝ (Fin 3),
        (fun q : ℝ × ℝ => spinPoint q.1 (ballTurn (2 * q.1) (f q.2))) '' (univ ×ˢ Icc 0 π) =
          (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => spinPoint q.1 (ballTurn (2 * q.1) q.2)) ''
            (univ ×ˢ (f '' Icc 0 π)) := fun f => by
      rw [show univ ×ˢ (f '' Icc 0 π) = Prod.map id f '' (univ ×ˢ Icc (0 : ℝ) π) by
        rw [Set.prodMap_image_prod, image_id], image_image]
      rfl
    rw [hγ.isSpinProfile.range_spun, Int.cast_ofNat]
    simp only [spunPoint]
    rw [key γ, key (exampleArc.knot 0), himg]
  refine ⟨γ, K, L, hγ, rfl, rfl, htwist,
    ⟨P.toDiffeomorph, Diffeomorph.refl _ _ _, hP, Manifold.Orientation.Preserves.id _,
      funext fun _ => rfl⟩,
    ⟨P.toDiffeomorph, Diffeomorph.refl _ _ _, hP, Manifold.Orientation.Preserves.id _,
      funext fun _ => rfl⟩,
    ⟨Or.inl rfl, ?_, IsProfile.toFun_sheetPoint L hγ rfl, hγ.outer L rfl⟩,
    ⟨Or.inr rfl, ?_, IsProfile.toFun_sheetPoint L hγ rfl, hγ.outer L rfl⟩⟩
  · simp [L, signedOrientation]
  · simp [L, signedOrientation, SurfaceKnot.reverse]

/-- A twice twist spin of the example arc is equivalent to a model, with both orientations. -/
theorem exists_isModel_exampleArc : ∃ K L : SurfaceKnot S2,
    IsTwistSpin 2 exampleArc K ∧ K.Equivalent L ∧ K.reverse.Equivalent L.reverse ∧
      IsModel L 1 ∧ IsModel L.reverse (-1) :=
  let ⟨_, K, L, _, _, _, h⟩ := exists_isModel_spun
  ⟨K, L, h⟩

/-- **The value of the twist-spun trefoil.**  A twice twist spin of the example arc is equivalent
to a surface-knot with a generic projection and state sum `3 + 6t²`; the reversed one has a
generic projection and state sum `3 + 6t`. -/
theorem exists_stateSum_exampleArc : ∃ K L : SurfaceKnot S2,
    IsTwistSpin 2 exampleArc K ∧ K.Equivalent L ∧ K.reverse.Equivalent L.reverse ∧
      L.HasGenericProjection ∧ L.reverse.HasGenericProjection ∧
      L.stateSum dihedralThreeCocycle =
        MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3) ^ 2) 6 ∧
      L.reverse.stateSum dihedralThreeCocycle =
        MonoidAlgebra.single 1 3 + MonoidAlgebra.single (ofAdd (1 : ZMod 3)) 6 := by
  obtain ⟨K, L, htwist, hKL, hKL', hL, hL'⟩ := exists_isModel_exampleArc
  have hplus := hL.stateSum_eq (pos := true) (by simp)
  have hminus := hL'.stateSum_eq (pos := false) (by simp)
  simp only [if_true, Bool.false_eq_true, if_false] at hplus hminus
  exact ⟨K, L, htwist, hKL, hKL', hL.hasGenericProjection, hL'.hasGenericProjection, hplus, hminus⟩

end SurfaceKnot.TwistSpun

end
