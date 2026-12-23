import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors

/-!
# Covectors on changed bundles whose variation is a loop

A loop changes a bundle on a curve with a section on the disc into another bundle.  When the first
bundle varies by a loop, and the changing loop varies, too, the values of covectors of the changed
bundle are those of their linear form at the sum of the two variations.

## Main results

* `ClassicalLanglands.Glueing.value_moveHom_moveTo`: the value at a product of loops.
* `ClassicalLanglands.Glueing.toFun_hom_tangentLoop`: the values in terms of the linear form.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite HopfAlgebra LanglandsStatement
open DerivedGeometry (tangentVectors expansionAlong)
open DerivedGeometry.ClassicalPrestack
open LaurentSeries (mapCoeffAlgHom)
open scoped MonObj LaurentSeries

namespace ClassicalLanglands.Glueing

open OffPoint

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [QuasiCompact X.hom]
  {N : OffPoint (hopfGroup k H) C} {y : C.meet.obj (op N.algebra) ⟶ hopfGroup k H}
  {F : Glueing (N.move y)} (φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun)
  {a l u : C.meet.obj (op (dualNumbers N.algebra)) ⟶ hopfGroup k H}

/-- **The value when only the changing loop varies**: the value of the variation of the loop. -/
theorem value_moveHom_ofConstant (hl : C.meet.map N.ofConstant.map.op ≫ l = y)
    (hu : l = (C.meet.map (toDualNumbers N.algebra).op ≫ y) * u)
    (w : C.meet.map (ofDualNumbers N.algebra).op ≫ u = 1) :
    value φ (moveHom N.ofConstant hl) (dualVector N.algebra) = loopValue φ u w := by
  subst hu
  have hh : C.meet.map N.ofConstant.map.op ≫ C.meet.map (toDualNumbers N.algebra).op ≫ y = y :=
    map_comp_loop (n := N.ofConstant) y rfl
  let c := moveHom N.ofConstant hh
  have hw : C.meet.map c.map.op ≫ u = 1 := w
  have hj : moveMul (N.push (toDualNumbers N.algebra)) _ u ≫ moveTo c hw =
      moveHom N.ofConstant hl := Hom.ext (Category.id_comp _) (Category.comp_id _)
  have he : C.meet.map (CommAlgCat.ofHom (expansionAlong c.map.hom (dualVector N.algebra))).op ≫ u =
      u := DiscFamily.map_expansionAlong_comp u
  -- the constant variation has the value zero
  let v := N.constantMap (ofDualNumbers N.algebra ≫ toDualNumbers N.algebra) rfl
  have hv : v ≫ N.ofConstant = N.ofConstant := N.constantMap_ofConstant _ rfl rfl
  have hv' : C.meet.map v.map.op ≫ C.meet.map (toDualNumbers N.algebra).op ≫ y =
      C.meet.map (toDualNumbers N.algebra).op ≫ y := by
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  have h₀ : value φ c (dualVector N.algebra) = 0 := value_eq_zero φ (u := moveHom v hv')
    (Hom.ext (congrArg (·.map) hv) (congrArg (·.torsor.hom) hv)) fun _ => rfl
  have h₁ : value φ (moveHom N.ofConstant hl) (dualVector N.algebra) =
      value φ (moveTo c hw) (dualVector N.algebra) := value_eq φ hj fun _ => rfl
  exact h₁.trans ((value_moveTo φ c hw (dualVector N.algebra) ((congrArg (_ ≫ ·) he).trans w)).trans
    ((congrArg₂ (· + ·) h₀ (loopValue_congr φ he _ w)).trans (zero_add _)))

/-- **The value at a variation by a loop**, changed by another one. -/
theorem value_moveHom_moveTo (ha : C.meet.map N.ofConstant.map.op ≫ a = 1)
    (hl : C.meet.map (moveTo N.ofConstant ha).map.op ≫ l = y)
    (hu : a * l = (C.meet.map (toDualNumbers N.algebra).op ≫ y) * u)
    (w : C.meet.map (ofDualNumbers N.algebra).op ≫ u = 1) :
    value φ (moveHom (moveTo N.ofConstant ha) hl) (dualVector N.algebra) = loopValue φ u w := by
  have h : C.meet.map N.ofConstant.map.op ≫ (a * l) = y :=
    (MonObj.comp_mul _ _ _).trans ((congrArg₂ (· * ·) ha hl).trans (one_mul y))
  have h' : value φ (moveHom N.ofConstant h) (dualVector N.algebra) =
      value φ (moveHom (moveTo N.ofConstant ha) hl) (dualVector N.algebra) :=
    value_eq φ (m := moveMul (N.push (toDualNumbers N.algebra)) a l)
      (Hom.ext (Category.id_comp _) (Category.comp_id _)) fun _ => rfl
  exact h'.symm.trans (value_moveHom_ofConstant φ h hu w)

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {N : OffPoint (hopfGroup k H) (pointCover ht)}

omit [Algebra.FiniteType k H] in
/-- The changing loop `g (1 + ε w)` is `g` at `ε = 0`. -/
theorem map_loopSection_mul_tangentLoop (g : LoopGroup k H N.algebra)
    (w : tangentSpace k H N.algebra⸨X⸩) :
    (pointCover ht).meet.map (ofDualNumbers N.algebra).op ≫ loopSection k H (dualNumbers N.algebra)
      (pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g * tangentLoop w) =
        loopSection k H N.algebra g := by
  have h : pointsMap k H (mapCoeffAlgHom (ofDualNumbers N.algebra).hom)
      (pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g) = g :=
    Points.toAlgHom_injective (AlgHom.ext fun _ => HahnSeries.ext rfl)
  have h' : pointsMap k H (mapCoeffAlgHom (ofDualNumbers N.algebra).hom)
      (pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g * tangentLoop w) = g := by
    rw [map_mul, h, map_tangentLoop, mul_one]
  exact (puncturedDiscOverMap_loopSection k H (ofDualNumbers N.algebra) _).trans
    (congrArg (loopSection k H N.algebra) h')

/-- **The values of covectors of a changed bundle**, at a variation of the first bundle by the loop
`1 + ε v` and of the changing loop `g` to `g (1 + ε w)`. -/
theorem toFun_hom_tangentLoop {g : LoopGroup k H N.algebra}
    {F : Glueing (N.move (loopSection k H N.algebra g))}
    (φ : Covector (X := bunStack X (hopfGroup k H)) F.toBun) (v w : tangentSpace k H N.algebra⸨X⸩)
    {a : LoopGroup k H (dualNumbers N.algebra)}
    (ha : a = pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g * tangentLoop w)
    (hl : (pointCover ht).meet.map
      (moveTo N.ofConstant (map_loopSection_tangentLoop v)).map.op ≫
        loopSection k H (dualNumbers N.algebra) a = loopSection k H N.algebra g)
    (G : Glueing (((N.push (toDualNumbers N.algebra)).move (loopSection k H (dualNumbers N.algebra)
      (tangentLoop v))).move (loopSection k H (dualNumbers N.algebra) a))) :
    φ.toFun (G.hom F (moveHom (moveTo N.ofConstant (map_loopSection_tangentLoop v)) hl))
        (dualVector N.algebra) =
      SatakeTheory.MainEquivalence.loopForm (SatakeTheory.MainEquivalence.discFrame F) φ
        (tangentAdjoint g⁻¹ v + w) := by
  subst ha
  refine (toFun_hom φ G _ _).trans (Eq.trans ?_
    (SatakeTheory.MainEquivalence.loopForm_discFrame F φ _).symm)
  refine value_moveHom_moveTo φ _ hl ?_ (map_loopSection_tangentLoop _)
  have h : tangentLoop v * (pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g *
      tangentLoop w) = pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) g *
        tangentLoop (tangentAdjoint g⁻¹ v + w) := by
    rw [tangentLoop_add, tangentLoop_tangentAdjoint, map_inv, inv_inv]
    group
  exact (loopSection_mul k H _ _ _).symm.trans ((congrArg _ h).trans
    ((loopSection_mul k H _ _ _).trans (congrArg (· * _)
      (puncturedDiscOverMap_loopSection k H (toDualNumbers N.algebra) g).symm)))

end ClassicalLanglands.Glueing

end
