import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits

/-!
# Simplices, homotopies and colimit cylinders along trivial fibrations

A trivial fibration is surjective, lifts homotopies between given lifts of their ends, and reflects
invertibility, cores and colimit cylinders.

## Main results

* `SSet.exists_homotopy_of_rlp`
* `SSet.range_comp_le_core_iff_of_rlp`
* `SSet.isColimitCylinder_comp_iff_of_rlp`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet.modelCategoryQuillen

universe u

namespace SSet

variable {K Z E B : SSet.{u}} {p : E ⟶ B}

/-- A trivial fibration lifts every map into its base. -/
theorem exists_hom_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) (v : K ⟶ B) :
    ∃ l : K ⟶ E, l ≫ p = v := by
  obtain ⟨l, -, hl⟩ := exists_lift_of_family hp (ι := Empty) (Z := fun _ ↦ K)
    (fun i ↦ i.elim) (fun i ↦ i.elim) v (fun i ↦ i.elim) fun i ↦ i.elim
  exact ⟨l, hl⟩

/-- A trivial fibration is surjective. -/
theorem exists_app_eq_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {m : SimplexCategoryᵒᵖ} (x : B.obj m) : ∃ y, p.app m y = x := by
  obtain ⟨m⟩ := m
  obtain ⟨l, hl⟩ := exists_hom_of_rlp hp (yonedaEquiv.symm x)
  exact ⟨yonedaEquiv l, by rw [← yonedaEquiv_comp, hl, Equiv.apply_symm_apply]⟩

/-- A trivial fibration lifts homotopies between given lifts of their ends. -/
theorem exists_homotopy_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {f g : K ⟶ E} {f' g' : K ⟶ B} (H : Homotopy f' g') (hf : f ≫ p = f') (hg : g ≫ p = g') :
    ∃ H' : Homotopy f g, H'.h ≫ p = H.h := by
  obtain ⟨L, hL, hL'⟩ := exists_lift_of_family hp (ι := Fin 2) (Z := fun _ ↦ K)
    (fun c ↦ lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm c))) ![f, g] H.h
    (fun c ↦ match c with
      | 0 => hf.trans H.h₀.symm
      | 1 => hg.trans H.h₁.symm)
    fun c c' m z z' h ↦ by
      obtain rfl : z = z' := congrArg Prod.fst h
      obtain rfl : c = c' := congrArg
        (fun r : (K ⊗ Δ[1] : SSet.{u}).obj m ↦ stdSimplex.asOrderHom r.2 0) h
      rfl
  exact ⟨{ h := L
           rel := by ext _ ⟨⟨_, e⟩, _⟩; exact e.elim
           h₀ := hL 0
           h₁ := hL 1 }, hL'⟩

/-- A homotopy lying over an invertible one along a trivial fibration is invertible. -/
theorem Homotopy.IsInvertible.of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {f g : K ⟶ E} {f' g' : K ⟶ B} {H : Homotopy f g} {H' : Homotopy f' g'}
    (e : H.h ≫ p = H'.h) (hH : H'.IsInvertible) : H.IsInvertible := fun x ↦ by
  refine isEquivalenceEdge_of_rlp hp (isEquivalenceEdge_of_edge_eq ?_ (hH x))
  exact congrArg (fun φ : K ⊗ Δ[1] ⟶ B ↦
    φ.app (op ⦋1⦌) ((Edge.id x).edge, stdSimplex.objMk₁ 1)) e.symm

/-- Along a trivial fibration a map lands in the core exactly when its composite does. -/
theorem range_comp_le_core_iff_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (g : Z ⟶ E) : Subcomplex.range (g ≫ p) ≤ core B ↔ Subcomplex.range g ≤ core E := by
  constructor
  · rintro h m _ ⟨z, rfl⟩ f
    refine isEquivalenceEdge_of_rlp hp (isEquivalenceEdge_of_edge_eq ?_
      (h m ⟨z, rfl⟩ f))
    exact (NatTrans.naturality_apply p f.op (g.app m z)).symm
  · rintro h m _ ⟨z, rfl⟩
    exact core_le_preimage p m (h m ⟨z, rfl⟩)

/-- Along a trivial fibration a cylinder is colimit exactly when its composite is. -/
theorem isColimitCylinder_comp_iff_of_rlp (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    {F : K ⟶ E} {z : E _⦋0⦌} (H : Homotopy F (const z)) :
    IsColimitCylinder (H.h ≫ p) (p.app _ z) ↔ IsColimitCylinder H.h z :=
  ((isColimitCylinder_comp_iff H p).trans (isColimitCocone_map_iff_of_rlp F hp _)).trans
    (isColimitCylinder_iff H).symm

/-- A cylinder is colimit if its composite with an isomorphism is. -/
theorem IsColimitCylinder.of_comp_isIso [IsIso p] {k : K ⊗ Δ[1] ⟶ E} {z : E _⦋0⦌}
    (h : IsColimitCylinder (k ≫ p) (p.app _ z)) : IsColimitCylinder k z := by
  obtain ⟨H', hH', -⟩ := h.exists_homotopy
  have h₁ : ι₁ ≫ k = const z := (cancel_mono p).1
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hH'.symm).trans
      (H'.h₁.trans (const_comp z p).symm)))
  exact (isColimitCylinder_comp_iff_of_rlp (fun _ _ _ _ ↦ inferInstance)
    ({ h := k
       rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim
       h₀ := rfl
       h₁ := h₁ } : Homotopy (ι₀ ≫ k) (const z))).1 h

end SSet
