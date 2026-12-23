/-
The monoidal structure of the canonical functor from two centres in terms of the two factors.
-/
import Canon.TensorCat.BimoduleEndCentre.Opposite

/-!
# The tensorators of the canonical functor from two centres

The canonical functor from `Z(C) × Z(D)` to the centre of the bimodule endofunctors of `M` sends a
pair to the product of the images of its entries under the canonical monoidal functors of the two
centres.  Its monoidal structure is the only one that multiplies the tensorators of these functors,
the two middle factors being exchanged by the braiding.

## Main results

* `CategoryTheory.Functor.Monoidal.eq_of_μ_eq`: the tensorators determine a monoidal structure.
* `TensorCat.FinBimodCat.eq_oppositeEndCentreFunctorMonoidal_iff`: the tensorators of the canonical
  functor.
-/

noncomputable section

namespace CategoryTheory.Functor.Monoidal

open MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- A monoidal structure on a functor is determined by its tensorators. -/
theorem eq_of_μ_eq {F : C ⥤ D} {m m' : F.Monoidal} (h : ∀ X Y, m.μ X Y = m'.μ X Y) : m = m' := by
  have : IsIso (m.μ (𝟙_ C) (𝟙_ C)) := ⟨_, m.μ_δ _ _, m.δ_μ _ _⟩
  have : IsIso m.ε := ⟨_, m.ε_η, m.η_ε⟩
  have h1 : m.ε ▷ F.obj (𝟙_ C) = m'.ε ▷ F.obj (𝟙_ C) := by
    rw [← cancel_mono (m.μ (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom)]
    have h2 := m'.left_unitality (𝟙_ C)
    rw [← h] at h2
    exact (m.left_unitality (𝟙_ C)).symm.trans h2
  refine toLaxMonoidal_injective _ (LaxMonoidal.ext ((whiskerRight_iff _ _).1 ?_)
    (funext fun X => funext (h X)))
  rw [← cancel_mono (F.obj (𝟙_ C) ◁ m.ε), ← whisker_exchange, ← whisker_exchange, h1]

end CategoryTheory.Functor.Monoidal

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M : FinBimodCat k C D}

/-- **The monoidal structure of the canonical functor** from `Z(C) × Z(D)` is the only one whose
tensorators are the products of those of the canonical functors of `Z(C)` and `Z(D)`, after an
exchange of the two middle factors by the braiding of the centre. -/
theorem eq_oppositeEndCentreFunctorMonoidal_iff {m : M.oppositeEndCentreFunctor.Monoidal} :
    m = M.oppositeEndCentreFunctorMonoidal ↔
      ∀ (z z' : DrinfeldCenter C.carrier) (w w' : DrinfeldCenter D.carrier),
        m.μ (z, w) (z', w') =
          tensorμ (M.leftCentreFunctor.obj z) (M.rightCentreFunctor.obj w)
            (M.leftCentreFunctor.obj z') (M.rightCentreFunctor.obj w') ≫
              (μ M.leftCentreFunctor z z' ⊗ₘ μ M.rightCentreFunctor w w') :=
  ⟨fun h _ _ _ _ => h ▸ rfl, fun h => Functor.Monoidal.eq_of_μ_eq fun _ _ => h _ _ _ _⟩

end TensorCat.FinBimodCat

end
