/-
Degenerate edges and 2-simplices of the simplicial set of locally presentable linear
categories.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.TransferInstance
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.CoherentTriangle

/-!
# 2-simplices of the simplicial set of locally presentable linear categories

* `PrOp.σ_zero_vertex`: the degenerate edge at the vertex of a family is the edge of the
  identity.
* `PrOp.exists_two_simplex_iff_comp`: there is a 2-simplex with edges `f`, `g` and `h` if and
  only if `h` has the index map of the composite `f ≫ g` and a functor isomorphic to the
  composite of the functors of `f` and `g`.
* `PrOp.exists_two_simplex_comp`: in particular the composite gives a 2-simplex.
* `shiftedSelf k`: a module over `k` that is isomorphic to `k` and distinct from it.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

namespace PrTensor

variable {k : Type w} [CommRing k]

namespace PrOp

open PrOp.Fam

/-- The degenerate edge at the vertex of a family is the edge of the identity of the family. -/
theorem σ_zero_vertex (X : PrOp.Fam.{w} k) : (PrOp.{w} k).σ 0 (vertex X) = edge (𝟙 X) :=
  (SSet.σ_naturality_apply (CoherentNerve.ofNerve (PrOp.Fam.{w} k)) (0 : Fin 1)
    (nerveEquiv.symm X)).symm.trans (congrArg _ (nerve.σ_zero_nerveEquiv_symm X))

/-- There is a 2-simplex of `PrOp k` whose edges from the vertex `0` to `1`, from `1` to `2`
and from `0` to `2` are the edges of `f`, `g` and `h` if and only if `h` has the same index
map as the composite `f ≫ g` and its functor is isomorphic to the composite of the functors of
`f` and `g`. -/
theorem exists_two_simplex_iff_comp {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z) :
    (∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge f ∧ (PrOp.{w} k).δ 0 σ = edge g ∧
        (PrOp.{w} k).δ 1 σ = edge h) ↔
      Hom.index h = Hom.index (f ≫ g) ∧
        Nonempty (Hom.functor h ≅ Hom.functor f ⋙ Hom.functor g) := by
  rw [← Hom.functor_comp, ← Fam.nonempty_hom_iff, ← Fam.exists_edge_iff_nonempty_hom]
  constructor
  · rintro ⟨σ, h2, h0, h1⟩
    obtain ⟨m, ε, hm, hε1, hε0⟩ := CoherentNerve.exists_edge_of_two_simplex_of_faces f h σ h2 h1
    obtain rfl : m = g := edge_injective (hm.symm.trans h0)
    exact ⟨ε, hε1, hε0⟩
  · rintro ⟨e, he1, he0⟩
    refine ⟨CoherentNerve.triangle f g e he0, CoherentNerve.δ_two_triangle f g e he0,
      CoherentNerve.δ_zero_triangle f g e he0, ?_⟩
    refine (CoherentNerve.δ_one_triangle f g e he0).trans ?_
    rw [he1, Equiv.symm_apply_apply]
    rfl

/-- Two composable morphisms of families and their composite are the edges of a 2-simplex. -/
theorem exists_two_simplex_comp {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ σ : (PrOp.{w} k) _⦋2⦌, (PrOp.{w} k).δ 2 σ = edge f ∧ (PrOp.{w} k).δ 0 σ = edge g ∧
      (PrOp.{w} k).δ 1 σ = edge (f ≫ g) :=
  (exists_two_simplex_iff_comp f g (f ≫ g)).2 ⟨rfl, ⟨Iso.refl _⟩⟩

end PrOp

/-! ### A module isomorphic to the ring and distinct from it -/

/-- The module over `k` whose elements are those of `k`, with the operations carried over
along the bijection `x ↦ x + 1`: its zero is `-1`. -/
noncomputable def shiftedSelf (k : Type w) [CommRing k] : ModuleCat.{w} k :=
  @ModuleCat.of k _ k (Equiv.addRight (1 : k)).addCommGroup
    ((Equiv.addRight (1 : k)).module k)

/-- The module `shiftedSelf k` is isomorphic to `k`. -/
noncomputable def shiftedSelfIso (k : Type w) [CommRing k] : shiftedSelf k ≅ ModuleCat.of k k :=
  @LinearEquiv.toModuleIso k _ k k (Equiv.addRight (1 : k)).addCommGroup _
    ((Equiv.addRight (1 : k)).module k) _ ((Equiv.addRight (1 : k)).linearEquiv k)

/-- The module `shiftedSelf k` is not the module `k`, unless `k` is the zero ring: their zero
elements differ. -/
theorem shiftedSelf_ne (k : Type w) [CommRing k] [Nontrivial k] :
    shiftedSelf k ≠ ModuleCat.of k k := by
  intro h
  have key : ∀ M N : ModuleCat.{w} k, M = N → HEq (0 : M) (0 : N) := by
    rintro M _ rfl
    rfl
  have h0 : ((Equiv.addRight (1 : k)).symm 0 : k) = 0 := eq_of_heq (key _ _ h)
  simp at h0

end PrTensor
