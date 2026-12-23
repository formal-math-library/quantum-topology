/-
Braids of punctures act on the states of a Reshetikhin–Turaev theory by the braiding.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusMap
import Canon.Lemmas.RefinedNotions.PunctureMotions.Action

/-!
# Braids of punctures in a Reshetikhin–Turaev theory

## Main results

* `RefinedNotions.PunctureMotions.exists_braid_cylinder`: over an algebraically closed field a braid
  of the punctures of a sphere acts, through a mapping cylinder, on the solid balls with a coupon
  by the braiding.
-/

universe v u

open BraidRep CategoryTheory DGGPR DefectTQFT Supplements MonoidalCategory

noncomputable section

namespace RefinedNotions.PunctureMotions

/-- **Braids of the punctures act by the braiding**: for every braid `β` of `n` punctures of one
colour there is a diffeomorphism of the sphere whose mapping cylinder takes the solid ball with the
coupon `v` to that with `v` followed by `β`. -/
theorem exists_braid_cylinder {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} {r : k} (Z : RTTheory k θ r) (B : BallModel) (X : C) (n : ℕ)
    (β : Braid.BraidGroup n) :
    ∃ (g : SurfaceIso (sphere B (row X n)) (sphere B (row X n)))
      (M : DecoratedCobordism (sphere B (row X n)) (sphere B (row X n))),
      M.IsMappingCylinder g.toDiffeomorph ∧ ∀ v : 𝟙_ C ⟶ tensorPow X n,
        Z.map (ball B (v ≫ (rowPow X n).inv)) ≫ Z.map M =
          Z.map (ball B (v ≫ (rep X n β).hom ≫ (rowPow X n).inv)) := by
  obtain ⟨g, hg⟩ := exists_operator_braid B Z.isGraphTQFT.1
    (fun _ _ => Z.map_eq_of_isEqualInCalculus Z.isModular Z.sq_eq_premodularDim) X n β
  obtain ⟨M, -, hM⟩ := DecoratedCobordism.exists_isMappingCylinder g
  exact ⟨g, M, hM, fun v => by rw [MappingCylinder.map_eq_operator Z.isGraphTQFT.1 hM, hg]⟩

end RefinedNotions.PunctureMotions

end
