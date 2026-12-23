import Canon.Lemmas.HigherCat.Equivariant
import Canon.StatementNotions.Supercohomology
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Superspaces on the classifying space of a group

An action of `Bℤ/2` on the classifying space of a group `G` is given by a central element of `G`
whose square is the unit.  So the finite supergroups `(G, ε)` are the superspaces on the classifying
spaces of finite groups.

## Main results

* `StatementNotions.existsUnique_classifyingSuperspace_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion

namespace StatementNotions

/-- A map from a product of nerves to a nerve comes from a functor. -/
theorem exists_functor_of_map_nerve {C D E : Type} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] (φ : nerve C ⊗ nerve D ⟶ nerve E) :
    ∃ F : C × D ⥤ E, ∀ (n : SimplexCategoryᵒᵖ) (x : (nerve C).obj n) (y : (nerve D).obj n),
      φ.app n (x, y) = Functor.prod' x y ⋙ F := by
  let ψ : nerveFunctor.obj (Cat.of (C × D)) ⟶ nerveFunctor.obj (Cat.of E) :=
    { app n := ↾fun s => φ.app n (s ⋙ CategoryTheory.Prod.fst C D, s ⋙ CategoryTheory.Prod.snd C D)
      naturality n m f := by
        ext s
        exact congrArg (fun g => g (s ⋙ CategoryTheory.Prod.fst C D,
          s ⋙ CategoryTheory.Prod.snd C D)) (φ.naturality f) }
  exact ⟨(nerveFunctor.preimage ψ).toFunctor, fun n x y =>
    congrArg (fun χ => χ.app n (Functor.prod' x y)) (nerveFunctor.map_preimage ψ).symm⟩

/-- **The superspaces on the classifying space of a finite group** are those of finite supergroups:
every action of `Bℤ/2` on the classifying space of `G` makes it the classifying superspace of
`(G, ε)`, for exactly one `ε`. -/
theorem existsUnique_classifyingSuperspace_eq {G : Type} [Group G] [Finite G]
    [m : ModObj BZTwo.{0}.X (nerve (SingleObj G))] :
    ∃! ε : {ε : G // ε ∈ Subgroup.center G ∧ ε * ε = 1},
      classifyingSuperspace ⟨G, ε.1, ε.2.1, ε.2.2⟩ = .mk (nerve (SingleObj G)) := by
  obtain ⟨F, hF⟩ := exists_functor_of_map_nerve m.smul
  let P (a : Parity.{0}) (g : G) : G :=
    F.map (X := (SingleObj.star _, SingleObj.star _)) (Y := (SingleObj.star _, SingleObj.star _))
      (a, g)
  have hone (g : G) : P 1 g = g := by
    have h := HigherCat.oneApp_smulApp BZTwo.{0}.X (nerve (SingleObj G)) (n := op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)
    have h' := (hF _ _ _).symm.trans h
    exact congrArg ComposableArrows.hom h'
  have hmul (a b : Parity.{0}) (g h : G) : P (a * b) (g * h) = P a g * P b h :=
    F.map_comp (X := (SingleObj.star _, SingleObj.star _))
      (Y := (SingleObj.star _, SingleObj.star _)) (Z := (SingleObj.star _, SingleObj.star _))
      (b, h) (a, g)
  let z : Parity.{0} := ⟨Multiplicative.ofAdd 1⟩
  have hz (a : Parity.{0}) : a = 1 ∨ a = z := by
    obtain ⟨a⟩ := a
    revert a
    decide
  have hz1 : z ≠ 1 := by decide
  have hcent : P z 1 ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g => by
    conv_lhs => rw [← hone g, ← hmul, one_mul, mul_one]
    conv_rhs => rw [← hone g, ← hmul, mul_one, one_mul]
  have hsq : P z 1 * P z 1 = 1 := by
    rw [← hmul, mul_one, show z * z = 1 by decide, hone]
  refine ⟨⟨P z 1, hcent, hsq⟩, ?_, ?_⟩
  · let θ := parityInvolution ⟨G, P z 1, hcent, hsq⟩
    have hθ : F = θ.actFunctor := CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change P f.1 f.2 = (θ.pow f.1 _ : G) * f.2
      obtain h | h := hz f.1
      · rw [h, hone]
        exact (one_mul _).symm
      · rw [h, IdInvolution.pow, if_neg hz1]
        have := hmul z 1 1 f.2
        rwa [mul_one, one_mul, hone] at this
    have e : m.smul = θ.modObj.smul := by
      ext n x
      exact (hF n x.1 x.2).trans (congrArg (Functor.prod' x.1 x.2 ⋙ ·) hθ)
    obtain ⟨s, _, _⟩ := m
    obtain rfl := e
    rfl
  · rintro ⟨ε, hε⟩ h
    have e := eq_of_heq (CategoryTheory.Mod.mk.inj h).2
    subst e
    have h' := hF (op ⦋1⦌)
      (ComposableArrows.mk₁ (X₀ := SingleObj.star Parity.{0}) (X₁ := SingleObj.star Parity.{0}) z)
      (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) 1)
    refine Subtype.ext (Eq.trans ?_ (congrArg ComposableArrows.hom h'))
    change ε = ((parityInvolution ⟨G, ε, hε.1, hε.2⟩).pow z (SingleObj.star G) : G) * 1
    rw [mul_one, IdInvolution.pow, if_neg hz1]
    rfl

end StatementNotions
