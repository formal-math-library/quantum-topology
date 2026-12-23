/-
The surgery invariant as a functional on the skein module.
-/
import Canon.Homfly.GraphBasis.Proofs.Theory.DiagramSubstitution
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CubeColumn
import Canon.Lemmas.ReshetikhinTuraev.Proofs.GraphIsotopy
import Canon.Lemmas.RibbonDiagram.CouponDiagram

/-!
# The surgery invariant on the skein module

The surgery invariant of ribbon graphs in a closed connected manifold is unchanged by isotopy and
satisfies the skein relations, so it is a linear functional on the skein module.

## Main results

* `ReshetikhinTuraev.sum_mul_eq_zero_of_isRelationInstance`: the skein relations.
* `ReshetikhinTuraev.exists_skeinModule_functional`: the functional.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonSkein
open SkeinStructure SkeinStructure.GraphBasis
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {M : BordismB.ClosedOrientedManifold 3}
  [ConnectedSpace M.carrier]

/-- **The invariant satisfies the skein relations.** -/
theorem sum_mul_eq_zero_of_isRelationInstance {n : ℕ} {c : Fin n → k}
    {T : Fin n → InManifold C M.orientation} {β : ℝ × ℝ × ℝ → M.carrier}
    {X Y : FreeMonoidalCategory (C × Bool)} {E : Fin n → RibbonDiagramB C X Y}
    (h : IsRelationInstance θ M.orientation c T β E) {z : Fin n → k}
    (hz : ∀ i, IsGraphInvariant k θ D (T i) 0 (z i)) : ∑ i, c i * z i = 0 := by
  cases isEmpty_or_nonempty (Fin n)
  · exact Finset.sum_eq_zero fun i _ => isEmptyElim i
  obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
  obtain ⟨-, hβ, hout, hin, hsum⟩ := h
  choose F hF using fun i => (E i).isDrawn
  obtain ⟨χ, U, rest, hU, hcU, hχ, hinj, hor, hr₁, hr₂, hfig⟩ :=
    FurtherTheorems.GeneralisedOrbifolds.exists_column_of_cube hβ F (fun i => (T i).figure) hout
      fun i => (hin i).trans (congrArg _ (hF i).symm)
  obtain ⟨z', hz', hzero⟩ := exists_isGraphInvariant_sum_eq_zero_of_deformable
    (IsGraphInvariant.isModular (hz i₀)) (IsGraphInvariant.isSimpleObject (hz i₀))
    (IsGraphInvariant.sq_eq (hz i₀)) F (fun a => ⟨F a, .refl _, hF a⟩) T hU hcU hχ hinj hor hr₁ hr₂
    hfig c hsum
  rw [show z = z' from funext fun i =>
    hasUniqueInvariant (IsGraphInvariant.isModular (hz i₀)) M (T i) _ _ (hz i) (hz' i)]
  exact hzero

variable (k θ D M) in
/-- **The invariant is a functional on the skein module** of a closed connected manifold. -/
theorem exists_skeinModule_functional : ∃ f : skeinModule k θ M.orientation →ₗ[k] k,
    ∀ T z, IsGraphInvariant k θ D T 0 z → f (skeinModule.mk k θ T) = z := by
  by_cases h : ∃ (T : InManifold C M.orientation) (z : k), IsGraphInvariant k θ D T 0 z
  · obtain ⟨_, _, h⟩ := h
    choose Z hZ using exists_isGraphInvariant (M := M) (IsGraphInvariant.isModular h)
      (IsGraphInvariant.isSimpleObject h) (IsGraphInvariant.sq_eq h)
    have huniq := hasUniqueInvariant (D := D) (IsGraphInvariant.isModular h) M
    refine ⟨skeinModule.lift k θ Z (fun T T' hT => huniq T' _ _
      ((isGraphInvariant_iff_of_isotopic hT).1 (hZ T)) (hZ T'))
      (fun n c T β X Y E hE => sum_mul_eq_zero_of_isRelationInstance hE fun i => hZ (T i)),
      fun T z hz => ?_⟩
    rw [skeinModule.lift_mk]
    exact huniq T _ _ (hZ T) hz
  · exact ⟨0, fun T z hz => (h ⟨T, z, hz⟩).elim⟩

end ReshetikhinTuraev
