/-
The first homology of a solid torus, read for differences of structures.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Cut

/-!
# The first homology of the solid tori of a surgery

A solid torus has the classes of its core only, so a map of its homology factors through the
classes modulo torsion, which inject as soon as the core is not a torsion class.

## Main results

* `SeibergWitten.TorsionSide.FillingTorus.exists_hom_comp_classMap`: maps out of a solid torus.
-/

open Set SingularHomology

namespace SeibergWitten.TorsionSide

namespace FillingTorus

variable {E M : TorusManifold} {f : TorusFilling E M} (T : FillingTorus f)

/-- **A solid torus has only the multiples of its core.** -/
theorem exists_eq_zsmul_core (x : integralH1 T.piece.carrier) :
    ∃ k : ℤ, x = k • integralH1.map (T.tube.comp (zeroSection Circle ℂ))
      integralH1.circleGenerator := by
  have hmem : ∀ y, T.incl y ∈ range f.solidTorus := fun y => T.range_incl.le (mem_range_self y)
  let g : C(T.piece.carrier, Circle × ℂ) :=
    liftThrough f.isOpenEmbedding_solidTorus.isEmbedding T.incl hmem
  have hg : T.tube.comp g = ContinuousMap.id _ := ContinuousMap.ext fun y =>
    T.isOpenEmbedding_incl.injective <|
      (congrArg (fun e : C(Circle × ℂ, M.carrier) => e (g y)) T.incl_comp_tube).trans
        (congrArg (fun e : C(T.piece.carrier, M.carrier) => e y)
          (comp_liftThrough f.isOpenEmbedding_solidTorus.isEmbedding T.incl hmem))
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator
    (integralH1.map (ContinuousMap.fst.comp g) x)
  refine ⟨k, ?_⟩
  conv_lhs => rw [← LinearMap.id_apply (R := ℤ) x, ← integralH1.map_id, ← hg,
    integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl T.tube).comp
      (homotopic_zeroSection g)), ← ContinuousMap.comp_assoc, integralH1.map_comp_apply]
  rw [hk, map_zsmul]

/-- **A map out of a solid torus factors through the classes modulo torsion** when the core is no
torsion class. -/
theorem exists_hom_comp_classMap (hc : T.core ≠ 0) {G : Type*} [AddCommGroup G]
    (F : integralH1 T.piece.carrier →+ G) :
    ∃ F' : T.piece.H →+ G, ∀ x, F' (T.piece.classMap x) = F x := by
  set c := integralH1.map (T.tube.comp (zeroSection Circle ℂ)) integralH1.circleGenerator
  refine ⟨QuotientAddGroup.lift _ F fun x hx => ?_, fun x => rfl⟩
  obtain ⟨k, rfl⟩ := T.exists_eq_zsmul_core x
  have h0 : k • T.core = 0 := (map_zsmul T.piece.classMap k c).symm.trans
    ((QuotientAddGroup.eq_zero_iff _).2 hx)
  rw [(smul_eq_zero.1 h0).resolve_right hc, zero_smul]
  exact zero_mem _

/-- **The classes of a solid torus inject** when the image of the core is no torsion class. -/
theorem eq_zero_of_mapH_eq_zero {X : TorusManifold} (Φ : C(T.piece.carrier, X.carrier))
    (hc : TorusManifold.mapH Φ T.core ≠ 0) {y : T.piece.H}
    (hy : TorusManifold.mapH Φ y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := T.piece.surjective_classMap y
  obtain ⟨k, rfl⟩ := T.exists_eq_zsmul_core x
  rw [map_zsmul, show T.piece.classMap _ = T.core from rfl, map_zsmul] at hy
  rw [(smul_eq_zero.1 hy).resolve_right hc, zero_smul, map_zero]

end FillingTorus

end SeibergWitten.TorsionSide
