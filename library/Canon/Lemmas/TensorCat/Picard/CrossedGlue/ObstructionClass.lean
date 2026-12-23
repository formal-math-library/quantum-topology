/-
The fourth obstruction over a non-degenerate braided fusion category.
-/
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Obstruction
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.PicardClosed
import Canon.Lemmas.TensorCat.Picard.InvertibleModuleBimodule
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.Transport

/-!
# The fourth obstruction of a lift

Over a non-degenerate braided fusion category every lift has a realisation, its products
associate and any two realisations compare, so the fourth obstruction is one class, which
vanishes exactly when some realisation has associativity isomorphisms satisfying the pentagon.

* `TensorCat.LiftRealisation.existsUnique_isFourthObstruction`: the class exists and is unique.
* `TensorCat.LiftRealisation.isFourthObstruction_eq_zero_iff`: when it vanishes.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w t

namespace LiftRealisation

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type (max w t)} [Group G]
  {L : MonoidalFunctor (Discrete G) (BraidedAutGroupoid k C.carrier)}

/-- The module categories of a realisation are invertible bimodule categories. -/
theorem isInvertible_revBimod (hC : HasTrivialMugerCenter C.carrier) (R : LiftRealisation L)
    (g : G) : (R.module g).revBimod.IsInvertible :=
  @SemisimpleModuleCat.IsInvertible.toBimod k _ _ _ C (reverseBraiding C.carrier) _ (R.module g)
    (hasTrivialMugerCenter_reverseBraiding hC) (R.isInvertible g)

/-- Two realisations are joined by equivalences induced on the products. -/
theorem exists_equivalence_isInduced (hC : HasTrivialMugerCenter C.carrier)
    (R R' : LiftRealisation L) : ∃ Φ : ∀ g, (R.module g).revBimod ⟶ (R'.module g).revBimod,
      (∀ g, (Φ g).toFunctor.IsEquivalence) ∧
        ∀ {g h f : G} (e : g * h = f),
          (R.product e).IsInduced (R'.product e) (Φ g) (Φ h) (Φ f) := by
  obtain ⟨Φ⟩ := nonempty_comparison hC R R'
  exact ⟨Φ.functor, Φ.isEquivalence, Φ.isInduced⟩

variable (L) in
/-- **The fourth obstruction of a lift exists and is one class.** -/
theorem existsUnique_isFourthObstruction (hC : HasTrivialMugerCenter C.carrier) :
    ∃! x : groupCohomology (trivialUnitsModule.{w, t} k G) 4, IsFourthObstruction L x :=
  have : Simple (𝟙_ C.carrier) := IsFusion.simple_unit k C.carrier
  TensorCat.existsUnique_isFourthObstruction (fun R g => R.isInvertible_revBimod hC g)
    (nonempty L hC) (fun R => R.nonempty_assocIso hC) (exists_equivalence_isInduced hC)

/-- **The fourth obstruction vanishes exactly when some realisation satisfies the pentagon.** -/
theorem isFourthObstruction_eq_zero_iff (hC : HasTrivialMugerCenter C.carrier)
    {x : groupCohomology (trivialUnitsModule.{w, t} k G) 4} (hx : IsFourthObstruction L x) :
    x = 0 ↔ ∃ (R : LiftRealisation L)
      (a : ∀ {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
        (q' : g * hl = m),
        BimodClass.AssocIso (R.product p) (R.product p') (R.product q) (R.product q')),
      ∀ {g h l n gh hl ln ghl hln m : G} (p₁ : g * h = gh) (p₂ : h * l = hl)
        (p₃ : l * n = ln) (p₄ : gh * l = ghl) (p₅ : g * hl = ghl) (p₆ : hl * n = hln)
        (p₇ : h * ln = hln) (p₈ : ghl * n = m) (p₉ : gh * ln = m) (p₁₀ : g * hln = m)
        (b₁ : (R.module g).revBimod.carrier) (b₂ : (R.module h).revBimod.carrier)
        (b₃ : (R.module l).revBimod.carrier) (b₄ : (R.module n).revBimod.carrier),
        ((a p₄ p₃ p₈ p₉).iso (((R.product p₁).functor.functor.obj b₁).obj b₂) b₃ b₄).hom ≫
            ((a p₁ p₇ p₉ p₁₀).iso b₁ b₂ (((R.product p₃).functor.functor.obj b₃).obj b₄)).hom =
          ((R.product p₈).functor.functor.map ((a p₁ p₂ p₄ p₅).iso b₁ b₂ b₃).hom).app b₄ ≫
            ((a p₅ p₆ p₈ p₁₀).iso b₁ (((R.product p₂).functor.functor.obj b₂).obj b₃) b₄).hom ≫
              ((R.product p₁₀).functor.functor.obj b₁).map ((a p₂ p₃ p₆ p₇).iso b₂ b₃ b₄).hom :=
  IsFourthObstruction.eq_zero_iff hx fun _ hy =>
    (existsUnique_isFourthObstruction L hC).unique hy hx

end LiftRealisation

end TensorCat

end
