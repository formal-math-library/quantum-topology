/-
The fusion rules of the even part of an inclusion with the Haagerup principal graph.
-/
import Canon.Lemmas.Subfactor.HaagerupLabels
import Canon.Lemmas.TensorCat.HaagerupGraphRules
import Canon.Subfactor.EvenPart

/-!
# The fusion rules of the even part of a Haagerup inclusion

Let `N` be a subalgebra of a complex algebra `M` whose category of even bimodules is a fusion
category, and let a labelling exhibit the first graph of the Haagerup pair as the principal
graph. The bimodules `S v` that label the vertices `0, 2, 4, 6, 7, 9` are the simple objects of
the even part. If the dimensions of the spaces of bimodule maps `S v ⊗_N M ⟶ S v'` are the
numbers of common neighbours in the graph, and `M ⊗_N α ≅ M` for the label `α` of the vertex
`6` if `α` is invertible and `α ⊗_N M ≅ M ⊗_N α`, then the even part has the Haagerup fusion
rules.

* `Subfactor.hasHaagerupFusionRules_evenBimod`: the statement for `Subfactor.EvenBimod N`, with
  all hypotheses stated for bimodules over `N`.
-/

namespace Subfactor

open CategoryTheory MonoidalCategory MulOpposite Module ModuleCat.Algebra

universe u

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- **The Haagerup fusion rules of the even bimodules.** Let the even bimodules of `N` in `M`
form a fusion category in which an object is simple exactly when it is a simple bimodule, let the
tensor powers of `M` over `N` be semisimple bimodules over `N`, and let a labelling `X` exhibit
the first graph of the Haagerup pair as the principal graph. Suppose that for the bimodules
`S v` that label the vertices `0, 2, 4, 6, 7, 9` the dimension of the space of bimodule maps
`S v ⊗_N M ⟶ S v'` is the number of common neighbours of `v` and `v'`, and that
`M ⊗_N α ≅ M` for the bimodule `α` that labels the vertex `6`, if it has an even inverse under
the tensor product over `N` and `α ⊗_N M ≅ M ⊗_N α`. Then the category of even bimodules has
the Haagerup fusion rules. -/
theorem hasHaagerupFusionRules_evenBimod [TensorCat.IsFusion ℂ (EvenBimod N)]
    (hsimple : ∀ Y : EvenBimod N, Simple Y ↔ Simple Y.obj)
    (hss : ∀ j : ℕ, IsSemisimpleModule (TensorProduct ℂ ↥N (↥N)ᵐᵒᵖ) (TensorPowerSucc N j))
    (X : Fin 10 → Label N N) (hX : IsLabelling N N PointedGraph.haagerup X)
    (h0 : (X PointedGraph.haagerup.base).Iso (Sum.inl (unitSubBimodule N N N)))
    (hG : ∀ (v v' : Fin 10) (S S' : SubBimodule N N N), X v = Sum.inl S → X v' = Sum.inl S' →
      finrank ℂ (bimodTensor (A := ↥N) (B := ↥N) (C := ↥N) (SubBimodule.obj S)
          (inclusionBimodule N) ⟶ SubBimodule.obj S') =
        ∑ w, PointedGraph.haagerup.adj v w * PointedGraph.haagerup.adj v' w)
    (hcomm : ∀ (S : SubBimodule N N N) (α β : BimodCatB ℂ N), X 6 = Sum.inl S →
      Nonempty (α ≅ (SubBimodule.obj S : BimodCatB ℂ N)) → IsEvenBimodule N β →
      Nonempty (α ⊗ β ≅ 𝟙_ (BimodCatB ℂ N)) → Nonempty (β ⊗ α ≅ 𝟙_ (BimodCatB ℂ N)) →
      Nonempty (α ⊗ inclusionBimodule N ≅ inclusionBimodule N ⊗ α) →
      Nonempty (inclusionBimodule N ⊗ α ≅ inclusionBimodule N)) :
    TensorCat.HasHaagerupFusionRules (EvenBimod N) := by
  obtain ⟨S, hXS, -, hS, hinj, hsurj, hS0⟩ := exists_haagerup_even_labels hss X hX h0
  have : TensorCat.IsFusion ℂ (IsEvenBimodule N).FullSubcategory :=
    ‹TensorCat.IsFusion ℂ (EvenBimod N)›
  exact TensorCat.hasHaagerupFusionRules_fullSubcategory ℂ (IsEvenBimodule N) hsimple
    (inclusionBimodule N) (isEvenBimodule_inclusionBimodule N)
    (fun v => (SubBimodule.obj (S v) : BimodCatB ℂ N)) (fun v hv => (hS v hv).1)
    (fun v hv => (hS v hv).2) hinj hsurj hS0
    (fun v hv v' hv' => hG v v' (S v) (S v') (hXS v hv) (hXS v' hv'))
    (fun β hβ => hcomm (S 6) (SubBimodule.obj (S 6)) β (hXS 6 (by decide)) ⟨Iso.refl _⟩ hβ)

end Subfactor
