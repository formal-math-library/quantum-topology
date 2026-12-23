/-
Partial simplices of the nerve from maps out of subcomplexes of a standard simplex.
-/
import Canon.Lemmas.TensorCat.Picard.Nerve.Extension
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Maps out of subcomplexes of standard simplices into the nerve

* `TensorCat.BimodClass.PartialSimplex.ofHom`: the partial simplex of a map out of a subcomplex.
* `TensorCat.BimodClass.PartialSimplex.ι_comp_symm_eq_of_extends`: a simplex that extends it
  gives an extension of the map.
* `TensorCat.BimodClass.PartialSimplex.mem_ofHom_horn_iff`: the tuples of a horn.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory Simplicial Opposite

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  {S : BimodClass.{w, w, w + 1, t} k C}

namespace PartialSimplex

variable {N : ℕ} {A : (Δ[N] : SSet.{max t (w + 1)}).Subcomplex} (g : (A : SSet) ⟶ S.sSet)

/-- The partial simplex of a map out of a subcomplex. -/
def ofHom : PartialSimplex S (Fin (N + 1)) where
  Mem {m} f := SSet.stdSimplex.objMk (n := ⦋N⦌) (m := op ⦋m⦌) f ∈ A.obj (op ⦋m⦌)
  mem_comp {_ _ _} h hf := A.map (SimplexCategory.mkHom h).op hf
  simplex {m} f hf := g.app (op ⦋m⦌) ⟨SSet.stdSimplex.objMk f, hf⟩
  simplex_comp {m _} f hf h :=
    NatTrans.naturality_apply g (SimplexCategory.mkHom h).op
      (⟨SSet.stdSimplex.objMk f, hf⟩ : (A : SSet).obj (op ⦋m⦌))

/-- A simplex that extends the partial simplex extends the map. -/
theorem ι_comp_symm_eq_of_extends {x : S.Simplex (Fin (N + 1))}
    (hx : (ofHom g).Extends x) :
    A.ι ≫ SSet.yonedaEquiv.symm (x : S.sSet.obj (op ⦋N⦌)) = g := by
  ext ⟨m⟩ ⟨s, hs⟩
  obtain ⟨f, rfl⟩ := SSet.stdSimplex.objMk_bijective.2 s
  exact hx (n := m.len) f hs

variable {n : ℕ} {i : Fin (n + 2)}
  (h : (Λ[n + 1, i] : SSet.{max t (w + 1)}) ⟶ S.sSet)

theorem mem_ofHom_horn_iff {m : ℕ} (f : Fin (m + 1) →o Fin (n + 2)) :
    (ofHom h).Mem f ↔ ∃ j : Fin (n + 2), j ≠ i ∧ ∀ s, f s ≠ j := by
  change SSet.stdSimplex.objMk (n := ⦋n + 1⦌) (m := op ⦋m⦌) f ∈ (SSet.horn (n + 1) i).obj _ ↔ _
  rw [SSet.mem_horn_iff_notMem_range]
  simp only [Set.mem_range, not_exists, exists_prop]
  rfl

theorem hasVertices_ofHom_horn (hn : 1 ≤ n) : (ofHom h).HasVertices := fun a =>
  (mem_ofHom_horn_iff h _).2 <| by
    obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, j ∉ ({i, a} : Finset (Fin (n + 2))) :=
      Finset.exists_mem_notMem_of_card_lt_card (by
        have := Finset.card_le_two (a := i) (b := a)
        rw [Finset.card_fin]
        omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact ⟨j, hj.1, fun _ => fun e => hj.2 e.symm⟩

end PartialSimplex

end TensorCat.BimodClass
