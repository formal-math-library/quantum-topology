import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationBaseChange.LocalAlong
import Canon.Lemmas.FurtherTheory.IntegralKernel.TwoPoints
import Canon.Lemmas.LanglandsTheory.RepresentationTests.FamilyLaws

/-!
# Twists by local systems that act as nothing up to homotopy

Let `V` act on `W`.  If a local system with values in `V` acts on `W` as nothing, up to homotopy,
then the twist of representations by it is equivalent to the identity.  For this `V` is doubled, and
the second copy acts as nothing: acting by the local system and then by its copy is acting by it.

## Main definitions and results

* `MainEquivalence.gluedMaps`: two maps, glued along a map to two points.
* `MainEquivalence.copyAction`: the action of two copies, of which one acts as nothing.
* `MainEquivalence.areNaturallyEquivalentOver_twist`: the twist is equivalent to the identity.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  DerivedGeometry InfinityCat LanglandsStatement LanglandsTheory SSet
open FurtherTheory.IntegralKernel (bits bitOf bitOf_map)

noncomputable section

namespace MainEquivalence

section Glue

variable {T Y Z Z' : SSet.{u + 1}} (b : Y ⟶ bits.{u}) (f g : Y ⟶ Z)

/-- Two maps, glued along a map to two points. -/
def gluedMaps : Y ⟶ Z where
  app n := ↾fun y => if bitOf (b.app n y) then f.app n y else g.app n y
  naturality n m φ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    change (if bitOf (b.app m (Y.map φ y)) then f.app m (Y.map φ y) else g.app m (Y.map φ y)) =
      Z.map φ (if bitOf (b.app n y) then f.app n y else g.app n y)
    rw [NatTrans.naturality_apply b, bitOf_map, NatTrans.naturality_apply f,
      NatTrans.naturality_apply g, apply_ite (Z.map φ)]

variable (T) in
/-- The constant map to one of two points. -/
abbrev constBit (i : Bool) : T ⟶ bits.{u} :=
  SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up i)))

variable {b f g}

/-- Glued maps at the first point. -/
theorem comp_gluedMaps_true {t : T ⟶ Y} (h : t ≫ b = constBit T true) :
    t ≫ gluedMaps b f g = t ≫ f := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y => if_pos ?_
  exact congrArg (fun s : T ⟶ bits => bitOf (s.app n y)) h

/-- Glued maps at the second point. -/
theorem comp_gluedMaps_false {t : T ⟶ Y} (h : t ≫ b = constBit T false) :
    t ≫ gluedMaps b f g = t ≫ g := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y => if_neg ?_
  exact Bool.not_eq_true _ ▸ congrArg (fun s : T ⟶ bits => bitOf (s.app n y)) h

/-- Glued maps that agree after a map. -/
theorem gluedMaps_comp (p : Z ⟶ Z') (h : f ≫ p = g ≫ p) : gluedMaps b f g ≫ p = g ≫ p := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_
  change p.app n (if _ then _ else _) = _
  rw [apply_ite (p.app n)]
  exact (if_congr Iff.rfl (congrArg (fun s : Y ⟶ Z' => s.app n y) h) rfl).trans (ite_self _)

end Glue

instance : KanComplex bits.{u} :=
  letI : Groupoid.{u + 1} (Discrete (ULift.{u + 1} Bool)) := Groupoid.ofIsGroupoid
  HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} Bool))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W V V' : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V)

/-- Twists depend only on the action at points. -/
theorem representationTwist_congr {m' : Over.mk (pullback.fst W.proj V'.proj ≫ W.proj) ⟶ W.obj}
    {τ' : schemeDeRham X ⟶ V'} (h : actAt m τ = actAt m' τ') :
    representationTwist X m τ = representationTwist X m' τ' := by
  refine congrArg mappingFibration.postcompAt (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (twistAt_left m τ).trans ?_
    rw [h]
    exact (twistAt_left m' τ').symm
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

variable (V) in
/-- Two copies of a prestack. -/
abbrev twoCopies : Prestack k := FurtherTheory.LocalizationBaseChange.tensorSpace V bits

/-- The action of two copies, of which one acts as nothing. -/
def copyAction : Over.mk (pullback.fst W.proj (twoCopies V).proj ≫ W.proj) ⟶ W.obj :=
  Over.homMk (gluedMaps (pullback.snd _ _ ≫ snd _ _)
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm) ≫ m.left) (pullback.fst _ _))
    (gluedMaps_comp _ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans
      (pullback.lift_fst_assoc _ _ _ _))))

/-- A local system in one of the copies. -/
def copySystem (i : Bool) : schemeDeRham X ⟶ twoCopies V :=
  ObjectProperty.homMk (Over.homMk (lift (Prestack.Hom.points τ) (constBit _ i))
    ((lift_fst_assoc _ _ _).trans (Prestack.Hom.points_proj τ)))

/-- The copy of its values. -/
theorem copySystem_snd (i : Bool) :
    pullback.lift (pullback.fst W.proj (schemeDeRham X).proj)
      (pullback.snd _ _ ≫ Prestack.Hom.points (copySystem τ i))
        (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition]) ≫
      pullback.snd W.proj (twoCopies V).proj ≫ snd _ _ = constBit _ i :=
  (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (lift_snd _ _)).trans (SSet.comp_const _ _)))

/-- The local system acts in the first copy. -/
theorem actAt_copySystem_true : actAt (copyAction m) (copySystem τ true) = actAt m τ := by
  refine (comp_gluedMaps_true (copySystem_snd τ true)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (_ ≫ ·) (lift_fst _ _)).trans (pullback.lift_snd _ _ _).symm

/-- It acts as nothing in the second copy. -/
theorem actAt_copySystem_false : actAt (copyAction m) (copySystem τ false) = pullback.fst _ _ :=
  (comp_gluedMaps_false (copySystem_snd τ false)).trans (pullback.lift_fst _ _ _)

/-- **The twist by a local system that acts as nothing up to homotopy** is equivalent to the
identity, over the operators. -/
theorem areNaturallyEquivalentOver_twist [CharZero k]
    (K : pullback W.proj (schemeDeRham X).proj ⊗ Δ[1] ⟶ W.points)
    (hK : K ≫ W.proj = fst _ _ ≫ pullback.fst _ _ ≫ W.proj)
    (hK₀ : SSet.ι₀ ≫ K = pullback.fst _ _) (hK₁ : SSet.ι₁ ≫ K = actAt m τ) :
    AreNaturallyEquivalentOver (representationFamily.proj X W) (𝟙 _)
      (representationFamily.twist X m τ) := by
  have h := areNaturallyEquivalentOver_twist_comp (copyAction m) (copySystem τ true)
    (copySystem τ false) K hK hK₀ (hK₁.trans ?_)
  · rw [representationFamily_twist_eq_id _ _ _ (actAt_copySystem_false m τ), Category.id_comp] at h
    have h' := representationTwist_congr _ _ (actAt_copySystem_true m τ)
    simpa only [representationFamily.twist, h'] using h
  · rw [actAt_copySystem_false, actPoint]
    exact (actAt_copySystem_true m τ).symm.trans (pullback.lift_fst _ _ _).symm

end MainEquivalence

end
