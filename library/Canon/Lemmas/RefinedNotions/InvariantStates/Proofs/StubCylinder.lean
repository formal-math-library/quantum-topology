/-
The cylinder with a transparent strand that begins inside, in a theory.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.CollarBall
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Readings
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.StubDrawing
import Canon.Lemmas.RefinedNotions.InvariantStates.Proofs.Transport

/-!
# A transparent end more

In a Reshetikhin–Turaev theory the cylinder with a strand of the colour of the unit that begins
inside carries the ball of a state to the ball of the state with one more transparent end, and no
vector is lost.

## Main definitions

* `RefinedNotions.InvariantStates.stubTo`: the drawing of the cylinder.

## Main results

* `RefinedNotions.InvariantStates.map_stub_ballState`: balls go to balls.
* `RefinedNotions.InvariantStates.bijective_ballState`: every vector is a ball with one coupon.
* `RefinedNotions.InvariantStates.injective_map_stub`: no vector is lost.
-/

open BordismB BordismB.MarkedSurface BordismPresentation.ModularFunctor CategoryTheory DGGPR
  DefectTQFT.RTDefect Function MonoidalCategory RibbonDiagramB Set TensorCat
open DefectTQFT.MappingCylinder
open FarTopology.ConformalBlocks FarTopology.ConformalBlocks.Skein
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions.InvariantStates

/-- The stub between given words. -/
def stubTo {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C] {L L' : List C}
    (h : L' = L ++ [𝟙_ C]) : RibbonDiagramB C (wordRow L) (wordRow L') :=
  h ▸ stub L

theorem eval_stubTo {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) {L L' : List C} (h : L' = L ++ [𝟙_ C]) :
    (stubTo h).eval θ = eqToHom (obj_wordRow L) ≫ wordUnit L ≫
      eqToHom (congrArg tensorWord h.symm) ≫ eqToHom (obj_wordRow L').symm := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  exact eval_stub θ L

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : ℂ}
  (Z : DefectTQFT.RTTheory ℂ θ r) (M₀ : CGP.UnitBall.Model) {n : ℕ}

/-- **The cylinder with a transparent strand that begins inside** carries the ball of a state to the
ball of the state with one more transparent end. -/
theorem map_stub_ballState (X : Fin n → C) (u : 𝟙_ C ⟶ orderedTensor X) :
    (Z.map (faceCylinder (stubTo (rowWord_eq X)))).hom
        (ballState Z M₀ (u ≫ eqToHom (orderedTensor_eq X))) =
      ballState Z M₀ (u ≫ (rowIso X).hom) := by
  have hθ := Z.isModular
  obtain ⟨rigid⟩ := hθ.1.1.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  have e := map_drawnBall_comp (θ := θ) M₀ Z.isGraphTQFT.1
    (fun _ _ => Z.map_eq_of_isEqualInCalculus hθ Z.sq_eq_premodularDim) (stubTo (rowWord_eq X))
    ((u ≫ eqToHom (orderedTensor_eq X)) ≫ eqToHom (obj_wordRow _).symm)
  have h : ((u ≫ eqToHom (orderedTensor_eq X)) ≫ eqToHom (obj_wordRow _).symm) ≫
      (stubTo (rowWord_eq X)).eval θ = (u ≫ (rowIso X).hom) ≫ eqToHom (obj_wordRow _).symm := by
    rw [eval_stubTo, rowIso_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [h] at e
  exact congrArg (fun f => (Z.unit.hom ≫ f).hom (1 : ℂ)) e

/-- The balls with a coupon are all vectors of a sphere with marked points, each once. -/
theorem bijective_ballState (c : Fin (n + 1) → C) :
    Bijective (ballState Z M₀ (L := List.ofFn fun k => c k.rev)) := by
  let δ : SurfaceDecoration (standardSphere (n + 1)) := fun p =>
    ⟨_, ((standardSphere (n + 1)).ray p).someVector_ne_zero,
      ((standardSphere (n + 1)).ray p).someVector_ray⟩
  obtain ⟨R, ⟨g, hg⟩, _⟩ := exists_reading Z M₀ δ
  obtain ⟨⟨K, hK⟩, h⟩ := hg c
  have hi := injective_map_of_isMappingCylinder Z hK
    (AlgebraicTopology.subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl)
  refine ⟨fun u v e => (R c).injective ?_, fun w => ?_⟩
  · exact (h K hK u).trans ((congrArg (Z.map K).hom e).trans (h K hK v).symm)
  · obtain ⟨u, hu⟩ := (R c).surjective ((Z.map K).hom w)
    exact ⟨u, hi ((h K hK u).symm.trans hu)⟩

/-- No vector is lost when a transparent end is added. -/
theorem injective_map_stub (X : Fin (n + 1) → C) :
    Injective (Z.map (faceCylinder (stubTo (rowWord_eq X)))).hom := by
  obtain ⟨M₀⟩ := CGP.UnitBall.nonempty_model
  have hX : (fun k : Fin (n + 1) => X k.rev.rev) = X := funext fun k => by rw [Fin.rev_rev]
  have hs : Surjective (ballState Z M₀ (L := List.ofFn X)) :=
    (congrArg (fun Y : Fin (n + 1) → C => Surjective (ballState Z M₀ (L := List.ofFn Y))) hX).mp
      (bijective_ballState Z M₀ fun k => X k.rev).surjective
  have key (u : 𝟙_ C ⟶ tensorWord (List.ofFn X)) :
      (Z.map (faceCylinder (stubTo (rowWord_eq X)))).hom (ballState Z M₀ u) =
        ballState Z M₀ ((u ≫ eqToHom (orderedTensor_eq X).symm) ≫ (rowIso X).hom) := by
    rw [← map_stub_ballState, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  intro a b h
  obtain ⟨u, rfl⟩ := hs a
  obtain ⟨v, rfl⟩ := hs b
  have h' := (bijective_ballState Z M₀ (rowColour X)).injective
    ((key u).symm.trans (h.trans (key v)))
  rw [cancel_mono, cancel_mono] at h'
  rw [h']

end RefinedNotions.InvariantStates
