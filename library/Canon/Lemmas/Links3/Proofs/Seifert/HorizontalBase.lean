import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Base
import Canon.Lemmas.Links3.Proofs.Seifert.BorderedGroup
import Canon.Published3.Seifert.BorderedBase

/-!
# Bases with boundary and without cone points

The proofs on geometrisation use the group of a surface with boundary circles, as an orbifold group
with all orders zero, and the group of the fibration without exceptional fibres over it. They are
special cases of the official groups, and the isomorphisms respect the orientation characters, the
boundary circles and the projection of the second group onto the first.

There is only one list `p` of no exceptional fibres; the statements hold for it in every form.

## Main definitions

* `Published3.Links.HorizontalBase.baseEquiv`, `liftEquiv`: the isomorphisms.

## Main results

* `Published3.Links.HorizontalBase.orientationCharacter_baseEquiv`, `baseEquiv_basePeriph`.
* `Published3.Links.HorizontalBase.toOrbifold_liftEquiv`.
-/

noncomputable section

open LowDimensionalTopology.Fibred Published3.Seifert

namespace Published3.Links.HorizontalBase

open SeifertPresentation

variable {ε : Bool} {g n : ℕ} (p : Fin 0 → ℕ × ℤ)

/-- Without cone points all orders are zero. -/
theorem baseOrders_eq : BorderedGroup.baseOrders p n = fun _ => 0 := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.natAdd 0 j := ⟨Fin.cast (by omega) i, by simp⟩
  exact Fin.append_right _ _ _

/-- The group of a surface with boundary is the official group of a base without cone points. -/
def baseEquiv (ε : Bool) (g n : ℕ) :
    HorizontalBase ε g n ≃* OrbifoldGroup ε g (BorderedGroup.baseOrders p n) :=
  presentedGroupCongr (generatorEquiv g (0 + n) ε) (by rw [image_orbifoldRels, baseOrders_eq])

/-- The group of the fibration without exceptional fibres over a surface with boundary. -/
def liftEquiv (ε : Bool) (g n : ℕ) : BaseLift ε g n ≃* BorderedGroup ε g n p :=
  presentedGroupCongr (Equiv.optionCongr (generatorEquiv g (0 + n) ε))
    ((SeifertBordered.normalClosure_image_borderedRels _ _).trans
      (congrArg (fun p => Subgroup.normalClosure (borderedRelators ε g n p))
        (Subsingleton.elim _ _)))

/-- The first isomorphism sends generators to the corresponding generators. -/
theorem baseEquiv_of (x : NormalSurfaces.SeifertClass.Gen ε g (0 + n)) :
    baseEquiv p ε g n (PresentedGroup.of x) = PresentedGroup.of (generatorEquiv g (0 + n) ε x) :=
  presentedGroupCongr_of _ _ x

/-- The second isomorphism sends generators to the corresponding generators. -/
theorem liftEquiv_of (x : Option (NormalSurfaces.SeifertClass.Gen ε g (0 + n))) :
    liftEquiv p ε g n (PresentedGroup.of x) =
      PresentedGroup.of (x.map (generatorEquiv g (0 + n) ε)) :=
  presentedGroupCongr_of _ _ x

/-- **The orientation character** of the surface. -/
theorem orientationCharacter_baseEquiv (x : HorizontalBase ε g n) :
    orientationCharacter _ (baseEquiv p ε g n x) = baseChar x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (orientationCharacter _).comp
    (baseEquiv p ε g n).toMonoidHom) (ψ := baseChar) fun y => ?_) x
  refine (congrArg (orientationCharacter _) (baseEquiv_of p y)).trans ?_
  exact (PresentedGroup.toGroup.of _).trans
    ((sign_generatorEquiv y).trans (PresentedGroup.toGroup.of _).symm)

/-- **The projection onto the group of the surface**, which kills the fibre. -/
theorem toOrbifold_liftEquiv (x : BaseLift ε g n) :
    BorderedGroup.toOrbifold p (liftEquiv p ε g n x) = baseEquiv p ε g n (baseQuot x) := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := (BorderedGroup.toOrbifold p).comp
    (liftEquiv p ε g n).toMonoidHom) (ψ := (baseEquiv p ε g n).toMonoidHom.comp baseQuot)
    fun y => ?_) x
  refine (congrArg (BorderedGroup.toOrbifold p) (liftEquiv_of p y)).trans ?_
  refine (PresentedGroup.toGroup.of _).trans (Eq.trans ?_
    (congrArg (baseEquiv p ε g n) (PresentedGroup.toGroup.of _)).symm)
  cases y with
  | none => exact (map_one _).symm
  | some y => exact (baseEquiv_of p y).symm

/-- **The boundary circles** of the surface are the official loops round its holes. -/
theorem baseEquiv_basePeriph (j : Fin n) : baseEquiv p ε g n (basePeriph j) =
    BorderedGroup.toOrbifold p (BorderedGroup.boundaryLoop j) := by
  refine (baseEquiv_of p _).trans (Eq.trans ?_ (PresentedGroup.toGroup.of _).symm)
  rw [generatorEquiv_cone]
  rfl

end Published3.Links.HorizontalBase
