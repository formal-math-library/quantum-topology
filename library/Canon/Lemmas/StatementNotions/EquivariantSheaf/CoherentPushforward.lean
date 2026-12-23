/-
The right adjoint of the pullback along a projection, on bounded derived categories.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.CoherentDerived
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover.Instances
import Canon.Lemmas.StatementNotions.EquivariantSheaf.PushforwardAdjunction
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# The pushforward along a projective factor, on bounded derived categories

The functors between bounded derived categories of coherent sheaves are restrictions of functors
between derived categories of all modules.  The right adjoint of the pullback along the projection
`X × Y ⟶ Y`, for a projective `X`, is the restriction of the Čech pushforward.

## Main definitions

* `FurtherTheory.EquivariantSheaf.pullbackToModules`, `tensorToModules`, `twistToModules`
* `FurtherTheory.EquivariantSheaf.pushforwardSnd`: the pushforward.
* `FurtherTheory.EquivariantSheaf.pushforwardSndAdjunction`: it is right adjoint to the pullback.
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram (Map derivedPullback derivedTensor derivedPushforwardSnd)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

section Operations

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P} {Y : GradedRingDiagram Q}
  [IsSmoothVariety X] [IsSmoothVariety Y]

/-- The derived pullback of complexes of coherent sheaves is that of complexes of modules. -/
def pullbackToModules (φ : Map X Y) :
    pullback φ ⋙ toModules X ≅ toModules Y ⋙ derivedPullback φ :=
  Functor.essImage.liftFunctorCompIso ..

/-- The derived tensor product of complexes of coherent sheaves is that of complexes of modules. -/
def tensorToModules (L : BoundedDerived X) :
    tensor L ⋙ toModules X ≅ toModules X ⋙ (derivedTensor X).flip.obj ((toModules X).obj L) :=
  Functor.essImage.liftFunctorCompIso ..

/-- The twist of complexes of coherent sheaves is that of complexes of modules. -/
def twistToModules (k : ℤ) :
    twist k ⋙ toModules X ≅ toModules X ⋙ X.derivedTwist (-k) :=
  Functor.essImage.liftFunctorCompIso ..

end Operations

variable {ι Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Preorder Q]
  (X : GradedRingDiagram {s : Finset ι // s.Nonempty}) (Y : GradedRingDiagram Q)
  [IsSmoothProjective X] [IsSmoothVariety Y]

/-- The pushforward along the projection `X × Y ⟶ Y`. -/
def pushforwardSnd : BoundedDerived (X.prod Y) ⥤ BoundedDerived Y :=
  Functor.essImage.liftFunctor (toModules (X.prod Y) ⋙ derivedPushforwardSnd X Y) (toModules Y)
    fun K => mem_essImage_toModules
      (isBoundedCoherent_derivedPushforwardSnd (isBoundedCoherent_toModules K))

/-- It is the Čech pushforward of complexes of modules. -/
def pushforwardSndToModules :
    pushforwardSnd X Y ⋙ toModules Y ≅ toModules (X.prod Y) ⋙ derivedPushforwardSnd X Y :=
  Functor.essImage.liftFunctorCompIso ..

/-- The pushforward is right adjoint to the pullback. -/
def pushforwardSndAdjunction : pullback (Map.snd X Y) ⊣ pushforwardSnd X Y :=
  (derivedPullbackSndAdjunction X Y).restrictFullyFaithful (.ofFullyFaithful _)
    (.ofFullyFaithful _) (pullbackToModules (Map.snd X Y)).symm (pushforwardSndToModules X Y).symm

omit [LinearOrder ι] [Fintype ι] [Nonempty ι] in
/-- **The pullback along a projective factor has a right adjoint.** -/
instance : (pullback (Map.snd X Y)).IsLeftAdjoint := by
  have hX : IsSmoothVariety X := inferInstance
  have := hX.finite
  obtain ⟨s⟩ := hX.nonempty
  have : Nonempty ι := ⟨s.2.choose⟩
  have : Finite ι := .of_injective (fun i : ι => chart i) fun i j h =>
    Finset.singleton_injective (congrArg Subtype.val h)
  have := Fintype.ofFinite ι
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  exact ⟨_, ⟨pushforwardSndAdjunction X Y⟩⟩

/-- The right adjoint of the pullback is the Čech pushforward of complexes of modules. -/
def rightAdjointToModules :
    (pullback (Map.snd X Y)).rightAdjoint ⋙ toModules Y ≅
      toModules (X.prod Y) ⋙ derivedPushforwardSnd X Y :=
  Functor.isoWhiskerRight (Adjunction.rightAdjointUniq (Adjunction.ofIsLeftAdjoint _)
    (pushforwardSndAdjunction X Y)) (toModules Y) ≪≫ pushforwardSndToModules X Y

end FurtherTheory.EquivariantSheaf

end
