import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.PointSimplices

/-!
# Mapping simplices of contractible members

The mapping simplex of a monotone family of weakly contractible subcomplexes models its index.

## Main results

* `SSet.mappingSimplex.isWeakEquivalence_fst_of_pivot`
* `SSet.mappingSimplex.isWeakEquivalence_fst_of_isContractible`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet.mappingSimplex

open Canon

variable {T K : SSet.{u}} {F : T _⦋0⦌ → K.Subcomplex}

/-- The mapping simplex of contractible members projects by a weak equivalence to its index when
each simplex has a vertex with smallest member. -/
theorem isWeakEquivalence_fst_of_pivot
    (hpivot : ∀ {n : ℕ} (t : T _⦋n⦌), ∃ i₀, ∀ i,
      F (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i₀).op t) ≤
        F (T.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op t))
    (hc : ∀ t, IsContractibleSSet (F t : SSet.{u})) :
    IsWeakEquivalence ((mappingSimplex F).ι ≫ fst _ _) := by
  let E : T _⦋0⦌ → (Δ[0] : SSet.{u}).Subcomplex := fun _ ↦ ⊤
  let g := stdSimplex.isTerminalObj₀.from K
  have hle : ∀ t, F t ≤ (E t).preimage g := fun _ _ _ _ ↦ trivial
  have h₁ : IsWeakEquivalence (map hle) := by
    refine isWeakEquivalence_map_of_pivot hle
      (fun t ↦ (hpivot t).imp fun _ h i ↦ ⟨h i, le_rfl⟩) fun t ↦
      isWeakEquivalence_of_isContractibleSSet _ (hc t) ?_
    have : IsIso (stdSimplex.isTerminalObj₀.from (E t : SSet.{u})) :=
      ⟨{ app := fun L ↦ ↾fun x ↦ ⟨x, trivial⟩
         naturality := fun _ _ _ ↦ rfl },
        SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
          Subtype.ext (SSet.eq_of_stdSimplex_zero _ _),
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact IsWeakEquivalence.of_isIso _
  have : IsIso ((mappingSimplex E).ι ≫ fst _ _) :=
    ⟨Subcomplex.lift (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _))
        (fun _ _ _ _ ↦ trivial),
      SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun
        (x : (mappingSimplex E : SSet.{u}).obj L) ↦ by
          refine Subtype.ext (Prod.ext ?_ (SSet.eq_of_stdSimplex_zero _ _))
          rfl,
      SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ rfl⟩
  have e' : map hle ≫ (mappingSimplex E).ι = (mappingSimplex F).ι ≫ T ◁ g := rfl
  have e : map hle ≫ (mappingSimplex E).ι ≫ fst _ _ = (mappingSimplex F).ι ≫ fst _ _ := by
    rw [reassoc_of% e', CartesianMonoidalCategory.whiskerLeft_fst]
  rw [← e]
  exact h₁.comp (IsWeakEquivalence.of_isIso ((mappingSimplex E).ι ≫ fst _ _))

/-- The mapping simplex of contractible members of a monotone family models its index. -/
theorem isWeakEquivalence_fst_of_isContractible (hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e))
    (hc : ∀ t, IsContractibleSSet (F t : SSet.{u})) :
    IsWeakEquivalence ((mappingSimplex F).ι ≫ fst _ _) :=
  isWeakEquivalence_fst_of_pivot (fun {n} t ↦ ⟨0, le_vertex (m := op ⦋n⦌) hF t⟩) hc

end SSet.mappingSimplex
