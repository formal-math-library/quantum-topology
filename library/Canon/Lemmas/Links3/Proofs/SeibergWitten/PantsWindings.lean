import Canon.Lemmas.Checks.Manifold.WindingClass
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.Manifold.WindingHomGenerator
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.PantsClasses

/-!
# The homology of a pair of pants times a circle and circle-valued maps

The identification of the first homology, modulo torsion, of the plane less the points `0` and `1`
times a circle with `ℤ³` is the only one whose coordinates are the classes of the directions of `z`
and of `z - 1` and of the projection to the circle.
-/

open AlgebraicTopology SingularHomology SeibergWitten.TorsionSide SeibergWitten.TorsionSide.Pants
open Manifold3.EightResolution (circleH1Equiv freeCoordinate freeCoordinate_ne_zero)

noncomputable section

namespace Published3.Links.PantsWindings

/-- The class of the identity of the circle is the identification of its first homology with the
integers. -/
theorem isWindingHom_circleH1Equiv :
    IsWindingHom (fun v : Circle => (v : ℂ))
      (circleH1Equiv.toAddEquiv : integralH1 Circle →+ ℤ) := by
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  have h : α.toAddMonoidHom = (circleH1Equiv.toAddEquiv : integralH1 Circle →+ ℤ) := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨k, rfl⟩ := integralH1.exists_zsmul_circleGenerator c
    rw [map_zsmul, map_zsmul]
    exact congrArg (k • ·)
      (hα.apply_circleGenerator.trans integralH1.circleHomologyOneEquiv_circleGenerator.symm)
  exact h ▸ hα

/-- The direction of a coordinate has the corresponding winding number as its class. -/
theorem isWindingHom_winding (k : Fin 3) :
    IsWindingHom (fun x => freeCoordinate k (toFreePiece x) / ‖freeCoordinate k (toFreePiece x)‖)
      ((circleH1Equiv.toAddEquiv : integralH1 Circle →+ ℤ).comp
        ((integralH1.map (Circle.unitDirection (freeCoordinate k)
          (freeCoordinate_ne_zero k))).toAddMonoidHom.comp
            (integralH1.map toFreePiece).toAddMonoidHom)) :=
  (isWindingHom_circleH1Equiv.comp_continuousMap (Circle.unitDirection (freeCoordinate k)
    (freeCoordinate_ne_zero k))).comp_continuousMap toFreePiece

/-- **The identification of the homology of the piece by circle-valued maps.** -/
theorem eq_homologyEquiv_iff (φ : piece.H →+ ℤ × ℤ × ℤ) :
    φ = (homologyEquiv : piece.H →+ ℤ × ℤ × ℤ) ↔
      IsWindingHom (fun x => (plane x).2 / ‖(plane x).2‖)
        ((AddMonoidHom.fst ℤ (ℤ × ℤ)).comp (φ.comp piece.classMap)) ∧
      IsWindingHom (fun x => ((plane x).2 - 1) / ‖(plane x).2 - 1‖)
        (((AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))).comp (φ.comp piece.classMap)) ∧
      IsWindingHom (fun x => ((plane x).1 : ℂ))
        (((AddMonoidHom.snd ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))).comp
          (φ.comp piece.classMap)) := by
  have h0 := isWindingHom_winding 1
  have h1 := isWindingHom_winding 2
  have h2 := isWindingHom_winding 0
  have e : (fun x => freeCoordinate 0 (toFreePiece x) / ‖freeCoordinate 0 (toFreePiece x)‖) =
      fun x => ((plane x).1 : ℂ) := funext fun x => by
    show ((plane x).1 : ℂ) / ‖((plane x).1 : ℂ)‖ = _
    rw [Circle.norm_coe, Complex.ofReal_one, div_one]
  rw [e] at h2
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨h0, h1, h2⟩
  · have u {F α β} (hα : IsWindingHom F α) (hβ : IsWindingHom F β) : α = β :=
      (Checks.WindingClass.existsUnique_isWindingHom (X := piece.carrier) hα.1 hα.2.1).unique hα hβ
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨c, rfl⟩ := piece.surjective_classMap y
    exact Prod.ext (DFunLike.congr_fun (u h.1 h0) c)
      (Prod.ext (DFunLike.congr_fun (u h.2.1 h1) c) (DFunLike.congr_fun (u h.2.2 h2) c))

end Published3.Links.PantsWindings
