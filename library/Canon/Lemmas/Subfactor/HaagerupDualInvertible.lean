import Canon.Lemmas.Subfactor.DualGraphInvertible
import Canon.Lemmas.Subfactor.EvenPartFusion
import Canon.Lemmas.Subfactor.HaagerupLabels

/-!
# Invertible bimodules and the dual graph of the Haagerup pair

Let `N` be a subalgebra of a complex algebra `M` whose dual principal graph is the second graph
of the Haagerup pair, `PointedGraph.haagerupDual`. In that graph the neighbour `1` of the base
vertex is the only vertex labelled by an `M`-`N` bimodule from which exactly two paths of length
two return. So an invertible `N`-`N` bimodule `α` in a tensor power that commutes with the
bimodule `M` satisfies `M ⊗_N α ≅ M`
(`Subfactor.nonempty_iso_inclusionBimodule_tensor_of_haagerupDual`, and
`Subfactor.nonempty_tensor_iso_inclusionBimodule_of_haagerupDual` in the tensor category of
`N`-`N` bimodules). For the Haagerup subfactor this shows that the nontrivial invertible objects
of the even part do not commute with `M`.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

universe u

namespace Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

open bimodTensor in
/-- For a subalgebra `N` of `M` whose dual principal graph is `PointedGraph.haagerupDual`, with
labelling `X`, whose tensor powers are semisimple `N`-`N` and `M`-`N` bimodules with scalar
endomorphisms on the simple ones, and for which the maps `T ⊗_N M ⟶ T` of the `M`-`N` labels `T`
form spaces of dimension `∑ w, adj x w ^ 2`: an `N`-`N` bimodule `α` that is isomorphic to a
sub-bimodule of a tensor power, has an inverse `β` and commutes with the bimodule `M` satisfies
`M ⊗_N α ≅ M`. -/
theorem nonempty_iso_inclusionBimodule_tensor_of_haagerupDual
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hMN : TensorPowerSucc.IsSchurSemisimple N ⊤ N) {X : Fin 8 → Label N ⊤}
    (hX : IsLabelling N ⊤ PointedGraph.haagerupDual X)
    (hbase : (X PointedGraph.haagerupDual.base).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤)))
    (huni : ∀ (x : Fin 8) (T : SubBimodule N ⊤ N), X x = Sum.inl T →
      Module.finrank ℂ (bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T.obj) =
        ∑ w, PointedGraph.haagerupDual.adj x w * PointedGraph.haagerupDual.adj x w)
    (T : SubBimodule N N N) (α β : ModuleCat.{u} (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ))
    (eT : α ≅ T.obj)
    (e₁ : bimodTensor α β ≅ regularBimod ℂ ↥N) (e₂ : bimodTensor β α ≅ regularBimod ℂ ↥N)
    (e₃ : bimodTensor α (inclusionBimodule N).toModuleCat ≅
      bimodTensor (inclusionBimodule N).toModuleCat α) :
    Nonempty (bimodTensor (inclusionBimodule N).toModuleCat α ≅
      (inclusionBimodule N).toModuleCat) := by
  refine nonempty_iso_inclusionBimodule_tensor_of_dualGraph hNN hMN hX hbase 1 (by decide)
    (by decide) (fun x T' hx hsum => ?_) huni T α β eT e₁ e₂ e₃
  have h0 : (X 0).isLeft = false := by
    rcases h : X 0 with S | S
    · have hb : (X 0).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤)) := hbase
      rw [h] at hb
      exact hb.elim
    · rfl
  have h1 : (X 1).isLeft = true := by
    rw [hX.isLeft_eq_not_of_adj_ne_zero (v := 0) (w := 1) (by decide), h0]
    rfl
  have h2 : (X 2).isLeft = false := by
    rw [hX.isLeft_eq_not_of_adj_ne_zero (v := 1) (w := 2) (by decide), h1]
    rfl
  have key : ∀ y : Fin 8, ∑ w, PointedGraph.haagerupDual.adj y w *
      PointedGraph.haagerupDual.adj y w = ∑ w, PointedGraph.haagerupDual.adj 1 w *
      PointedGraph.haagerupDual.adj 1 w → y = 1 ∨ y = 2 := by decide
  have hx12 : x = 1 ∨ x = 2 := key x hsum
  rcases hx12 with rfl | rfl
  · rfl
  · rw [hx] at h2
    exact absurd h2 (by simp)

/-- The same in the tensor category of `N`-`N` bimodules: for a subalgebra `N` of `M` whose dual
principal graph is `PointedGraph.haagerupDual`, an invertible object `α` that is isomorphic to a
sub-bimodule of a tensor power and commutes with the bimodule `M` satisfies `M ⊗ α ≅ M`. -/
theorem nonempty_tensor_iso_inclusionBimodule_of_haagerupDual
    (hNN : TensorPowerSucc.IsSchurSemisimple N N N)
    (hMN : TensorPowerSucc.IsSchurSemisimple N ⊤ N) {X : Fin 8 → Label N ⊤}
    (hX : IsLabelling N ⊤ PointedGraph.haagerupDual X)
    (hbase : (X PointedGraph.haagerupDual.base).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤)))
    (huni : ∀ (x : Fin 8) (T : SubBimodule N ⊤ N), X x = Sum.inl T →
      Module.finrank ℂ (bimodTensor T.obj (inclusionBimodule N).toModuleCat ⟶ T.obj) =
        ∑ w, PointedGraph.haagerupDual.adj x w * PointedGraph.haagerupDual.adj x w)
    (T : SubBimodule N N N) (α β : BimodCatB ℂ N) (eT : α ≅ (T.obj : BimodCatB ℂ N))
    (e₁ : α ⊗ β ≅ 𝟙_ (BimodCatB ℂ N)) (e₂ : β ⊗ α ≅ 𝟙_ (BimodCatB ℂ N))
    (e₃ : α ⊗ inclusionBimodule N ≅ inclusionBimodule N ⊗ α) :
    Nonempty (inclusionBimodule N ⊗ α ≅ inclusionBimodule N) :=
  nonempty_iso_inclusionBimodule_tensor_of_haagerupDual hNN hMN hX hbase huni T α β eT e₁ e₂ e₃

end Subfactor
