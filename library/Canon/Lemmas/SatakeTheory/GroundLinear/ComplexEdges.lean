import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingEdges
import Canon.Lemmas.SatakeTheory.GroundLinear.UniversalEdges

/-!
# The coCartesian edges between tuples of complexes of vector spaces

A coCartesian edge of the operator category of complexes of vector spaces is universal also among
the maps to complexes of modules over an algebra, and constant forms keep it coCartesian.

## Main results

* `SatakeTheory.ActionTuple.isUniversalMap_ofComplexes`
* `SatakeTheory.ActionTuple.isCoCartesianEdge_constantForms`
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace SatakeTheory.ActionTuple

section Edges

variable {k : Type u} [CommRing k] {X Y : SemifreeOperators (groundAlgebra k)}

/-- The morphism of positions of an edge between tuples of complexes of `k`-modules. -/
theorem arrowBelow_toNFin_complexes (φ : X ⟶ Y) :
    arrowBelow (D := FinPtd.{u + 1}) (SemifreeOperators.toNFin _) (nerve.edgeMk φ) =
      (SemifreeOperators.toFinPtd _).map φ :=
  (congrArg nerve.homEquiv (Edge.ext (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) :
    (nerve.edgeMk φ).map (SemifreeOperators.toNFin _) =
      nerve.edgeMk ((SemifreeOperators.toFinPtd _).map φ))).trans (nerve.homEquiv_edgeMk _)

/-- Edges of the nerve with equal classes in the homotopy category have equal morphisms. -/
theorem complexes_eq_of_homMk_eq {f g : X ⟶ Y}
    (h : Truncated.HomotopyCategory.homMk (nerve.edgeMk f).toTruncated =
      Truncated.HomotopyCategory.homMk (nerve.edgeMk g).toTruncated) : f = g := by
  let p : nerve (SemifreeOperators (groundAlgebra k)) ⟶ nerve _ := 𝟙 _
  have hp : ∀ r : X ⟶ Y, arrowBelow p (nerve.edgeMk r) = r := fun r =>
    (congrArg nerve.homEquiv (Edge.ext rfl :
      (nerve.edgeMk r).map p = nerve.edgeMk r)).trans (nerve.homEquiv_edgeMk r)
  have h' := congrArg (indexFunctor p).map h
  exact (hp f).symm.trans (((indexFunctor_map p (nerve.edgeMk f)).symm.trans
    (h'.trans (indexFunctor_map p (nerve.edgeMk g)))).trans (hp g))

end Edges

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A]

/-- Tensor products of complexes of vector spaces are universal also among the multilinear maps to
complexes of `A`-modules. -/
theorem exists_universal_complexes (X : SemifreeOperators (groundAlgebra k)) {m : ℕ}
    (α : X.index ⟶ FinPtd.of.{u} m) :
    ∃ (W : Fin m → SemifreeModule (groundAlgebra k).obj) (u : X ⟶ ⟨FinPtd.of m, W⟩),
      u.1.indexHom = α ∧ IsUniversalMap ((ofComplexes k A).map u) := by
  obtain ⟨T, u, hu, huniv⟩ := exists_universal ((ofComplexes k A).obj X) α
    fun j => (Finset.sum_eq_zero fun _ _ => rfl).trans_le zero_le_one
  have hT : ∀ j, ∃ W, T j = .inl W := fun j => by
    have h : 0 = (T j).isRight.toNat :=
      (Finset.sum_eq_zero fun _ _ => rfl).symm.trans (u.2 j).1
    cases hj : T j with
    | inl W => exact ⟨W, rfl⟩
    | inr K => simp [hj] at h
  choose W hW using hT
  obtain rfl : T = fun j => .inl (W j) := funext hW
  exact ⟨W, ⟨u.1, groundAlgebra_hom_ext _ _⟩, hu, huniv⟩

/-- **A coCartesian edge between tuples of complexes of vector spaces** is universal. -/
theorem isUniversalMap_ofComplexes {X Y : SemifreeOperators (groundAlgebra k)} (φ : X ⟶ Y)
    (hφ : IsCoCartesianEdge (SemifreeOperators.toNFin _) (ComposableArrows.mk₁ φ)) :
    IsUniversalMap ((ofComplexes k A).map φ) := by
  have he : IsCoCartesianEdge (SemifreeOperators.toNFin _) (nerve.edgeMk φ).edge := hφ
  obtain ⟨W, u, hu, huniv⟩ := exists_universal_complexes (A := A) X (m := Y.index.card)
    φ.1.indexHom
  obtain ⟨r, hr, ⟨s⟩⟩ := IsCoCartesianEdge.exists_comp_eq (D := FinPtd.{u + 1}) he
    (nerve.edgeMk u) (𝟙 _) (((Category.comp_id _).trans (arrowBelow_toNFin_complexes φ)).trans
      (hu.symm.trans (arrowBelow_toNFin_complexes u).symm))
  obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective r
  have hχ : χ.1.indexHom = 𝟙 Y.index := (arrowBelow_toNFin_complexes χ).symm.trans hr
  have hs : φ ≫ χ = u := (nerve.nonempty_compStruct_iff φ χ u).1 ⟨s⟩
  obtain ⟨G, ⟨hG, hcomp⟩, -⟩ := huniv.existsUnique_comp (Z := (ofComplexes k A).obj Y)
    (𝟙 Y.index) ((ofComplexes k A).map φ) ((Category.comp_id _).trans hu).symm
  let G' : (⟨FinPtd.of Y.index.card, W⟩ : SemifreeOperators (groundAlgebra k)) ⟶ Y :=
    ⟨G.1, groundAlgebra_hom_ext _ _⟩
  have hG' : φ ≫ χ ≫ G' = φ := by
    rw [← Category.assoc, hs]
    exact Subtype.ext (show u.1 ≫ G.1 = φ.1 from congrArg Subtype.val hcomp)
  have h₁ : G ≫ (ofComplexes k A).map χ = 𝟙 _ := by
    refine (huniv.existsUnique_comp (Z := (ofComplexes k A).obj ⟨FinPtd.of Y.index.card, W⟩)
      (𝟙 (FinPtd.of.{u} Y.index.card)) ((ofComplexes k A).map u)
      (Category.comp_id _).symm).unique ⟨?_, ?_⟩ ⟨rfl, Category.comp_id _⟩
    · exact (congrArg₂ (· ≫ ·) hG hχ).trans (Category.comp_id _)
    · rw [← Category.assoc, hcomp, ← Functor.map_comp, hs]
  have h₂ : χ ≫ G' = 𝟙 Y := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff φ (χ ≫ G') φ).2 hG'
    obtain ⟨t'⟩ := (nerve.nonempty_compStruct_iff φ (𝟙 Y) φ).2 (Category.comp_id φ)
    refine complexes_eq_of_homMk_eq (IsCoCartesianEdge.eq_of_comp_eq (D := FinPtd.{u + 1}) he ?_
      ((Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans
        (Truncated.HomotopyCategory.homMk_comp_homMk t'.toTruncated).symm))
    refine (arrowBelow_toNFin_complexes _).trans (Eq.trans ?_
      (arrowBelow_toNFin_complexes _).symm)
    exact (congrArg₂ (· ≫ ·) hχ hG).trans (Category.comp_id _)
  exact hcomp ▸ huniv.comp_iso
    ⟨G, (ofComplexes k A).map χ, h₁, congrArg (ofComplexes k A).map h₂⟩

/-- Constant forms keep the tensor products of complexes of vector spaces. -/
theorem isCoCartesianEdge_constantForms [CharZero k]
    (e : (nerve (SemifreeOperators (groundAlgebra k))) _⦋1⦌)
    (he : IsCoCartesianEdge (SemifreeOperators.toNFin _) e) :
    IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
      ((constantForms (groundSemifree k)).app (op ⦋1⦌) e) := by
  obtain ⟨_, _, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h := (isUniversalMap_ofComplexes (A := k) φ he).isCoCartesianEdge_toComplexes
  refine (congrArg (fun x => IsCoCartesianEdge (modProj (algebraVertex (groundSemifree k)))
    ((constantForms (groundSemifree k)).app (op ⦋1⦌) x)) ?_).mpr h
  refine (congrArg (fun G => ComposableArrows.mk₁ φ ⋙ G)
    (ofComplexes_toComplexes (k := k) (A := k))).symm.trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end SatakeTheory.ActionTuple
