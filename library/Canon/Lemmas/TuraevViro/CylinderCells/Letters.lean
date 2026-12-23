/-
The letters of the 2-cells of a combinatorial 3-manifold, and dual bases of their colours.
-/
import Canon.Lemmas.StringNet.JoinBases
import Canon.Lemmas.TuraevViro.CylinderCells.FaceErasure.Value
import Canon.Lemmas.TuraevViro.CylinderCells.SideBases

/-!
# The letters of the 2-cells

The colours of a 2-cell depend on its letters, the signs and labels of its sides.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.letters`: the letters of a 2-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.faceLetters_partner`: the letters of the other side.
* `TuraevViro.CombinatorialThreeManifold.exists_dualBasis`: dual bases on the two sides.
* `TuraevViro.CombinatorialThreeManifold.exists_copairing_of_letters_eq`: the evaluations of 2-cells
  with the same letters.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

/-- The letters of a 2-cell on the boundary of its 3-cell. -/
noncomputable abbrev letters (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) {C : Type u} (X : M.toCellGluing.MEdge → C) (i : Σ p, M.Face p) :
    List (Bool × C) :=
  faceLetters (M.sphere i.1) (o.onCell i.1) (M.cellLabel X i.1) (b.1 i.1).1 i.2

/-- The letters of the other side of an interior 2-cell. -/
theorem faceLetters_partner (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) {C : Type u} (X : M.toCellGluing.MEdge → C) {i : Σ p, M.Face p}
    (hi : M.partner b i ≠ i) :
    M.letters o b X (M.partner b i) = (M.letters o b X i).reverse.map fun p => (!p.1, p.2) := by
  rw [letters, letters, faceLetters_eq_map_sides, faceLetters_eq_map_sides, M.sides_partner b hi,
    List.map_map, ← List.map_reverse, List.map_map]
  refine List.map_congr_left fun y hy => ?_
  have hy' := M.isInterior_of_mem_sides b hi (List.mem_reverse.1 hy)
  exact Prod.ext (o.2.2 y hy') (congrArg X (M.edgeOf_glue hy'))

/-- The letters of the other side of an interior 2-cell, seen from outside. -/
theorem map_faceLetters_partner (M : CombinatorialThreeManifold) (o : M.EdgeOrientation)
    (b : M.FirstSides) {C : Type u} (X : M.toCellGluing.MEdge → C) {i : Σ p, M.Face p}
    (hi : M.partner b i ≠ i) :
    ((M.letters o b X (M.partner b i)).reverse.map fun p => (!p.1, p.2)) = M.letters o b X i := by
  rw [M.faceLetters_partner o b X hi]
  simp [← List.map_reverse, Function.comp_def]

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- The word of a 2-cell seen from outside, in terms of its letters. -/
theorem outerWord_eq (i : Σ p, M.Face p) :
    boundaryWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
        (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (M.cellLabel X i.1) i.2 =
      listObj (fun p : Bool × C => signed p.1 p.2)
        ((M.letters o b X i).reverse.map fun p => (!p.1, p.2)) := by
  rw [boundaryWord_mirror_eq_letters, listObj_map]

/-- The word of the other side of an interior 2-cell, seen from outside. -/
theorem outerWord_partner {i : Σ p, M.Face p} (hi : M.partner b i ≠ i) :
    boundaryWord (M.sphere (M.partner b i).1).mirror (mirrorOrientation _ (o.onCell _))
        (mirrorBase _ (b.1 _)).1 (M.cellLabel X _) (M.partner b i).2 =
      boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2 := by
  rw [outerWord_eq, M.map_faceLetters_partner o b X hi, boundaryWord_eq_letters]

end Word

section Colours

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- Dual bases of the colours of an interior 2-cell on its two sides. -/
theorem exists_dualBasis [MonoidalPreadditive C] [MonoidalLinear k C]
    (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
    (X : M.toCellGluing.MEdge → C) {i : Σ p, M.Face p} (hi : M.partner b i ≠ i) :
    ∃ (n : ℕ) (x : Fin n → M.outerColours o b X i)
      (y : Fin n → M.outerColours o b X (M.partner b i)) (z : Fin n → M.faceColours o b X i),
      (∀ a, HEq (y a) (z a)) ∧
      (∀ ζ, ∑ a, M.coFaceColours k o b X i.1 i.2 ζ (z a) • x a = ζ) ∧
      ∀ u v, M.sidePairing o b X k i hi u v = ∑ a,
        M.coFaceColours k o b X i.1 i.2 (x a) u * M.coFaceColours k o b X _ _ (y a) v := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  let e := Module.finBasis k (M.faceColours o b X i)
  have he (ζ : M.outerColours o b X i) : ∑ a, M.coFaceColours k o b X i.1 i.2 ζ (e a) •
      (M.coFaceColours k o b X i.1 i.2).symm (e.coord a) = ζ := by
    refine (M.coFaceColours k o b X i.1 i.2).injective ?_
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact e.sum_dual_apply_smul_coord _
  exact ⟨_, _, fun a => e a ≫ eqToHom (M.outerWord_partner o b X hi).symm, e,
    fun a => comp_eqToHom_heq _ _, he,
    M.sidePairing_eq_sum k o b X hi _ _ _ (fun a => comp_eqToHom_heq _ _) he⟩

variable {M M' : CombinatorialThreeManifold} {o : M.EdgeOrientation} {b : M.FirstSides}
  {X : M.toCellGluing.MEdge → C} {o' : M'.EdgeOrientation} {b' : M'.FirstSides}
  {X' : M'.toCellGluing.MEdge → C}

/-- The evaluations of 2-cells with the same letters are the same sums of products. -/
theorem exists_copairing_of_letters_eq {i : Σ p, M.Face p} {i' : Σ p, M'.Face p}
    (hi : M.partner b i ≠ i) (hi' : M'.partner b' i' ≠ i')
    (h : M'.letters o' b' X' i' = M.letters o b X i) {J : Type*} [Fintype J]
    {x' : J → M'.outerColours o' b' X' i'} {y' : J → M'.outerColours o' b' X' (M'.partner b' i')}
    (hxy : ∀ u v, M'.sidePairing o' b' X' k i' hi' u v = ∑ a,
      M'.coFaceColours k o' b' X' _ _ (x' a) u * M'.coFaceColours k o' b' X' _ _ (y' a) v) :
    ∃ (x : J → M.outerColours o b X i) (y : J → M.outerColours o b X (M.partner b i)),
      (∀ a, HEq (x' a) (x a)) ∧ (∀ a, HEq (y' a) (y a)) ∧
      ∀ u v, M.sidePairing o b X k i hi u v = ∑ a,
        M.coFaceColours k o b X _ _ (x a) u * M.coFaceColours k o b X _ _ (y a) v := by
  have h' : M'.letters o' b' X' (M'.partner b' i') = M.letters o b X (M.partner b i) := by
    rw [faceLetters_partner _ _ _ _ hi, faceLetters_partner _ _ _ _ hi', h]
  have hw {j j'} (h : M'.letters o' b' X' j' = M.letters o b X j) :
      boundaryWord (M.sphere j.1) (o.onCell j.1) (b.1 j.1).1 (M.cellLabel X j.1) j.2 =
        boundaryWord (M'.sphere j'.1) (o'.onCell j'.1) (b'.1 j'.1).1 (M'.cellLabel X' j'.1) j'.2 :=
    (boundaryWord_eq_letters _ _ _ _ _).trans
      ((congrArg (listObj _) h.symm).trans (boundaryWord_eq_letters _ _ _ _ _).symm)
  have hw' {j j'} (h : M'.letters o' b' X' j' = M.letters o b X j) :
      boundaryWord (M'.sphere j'.1).mirror (mirrorOrientation _ (o'.onCell _))
          (mirrorBase _ (b'.1 _)).1 (M'.cellLabel X' _) j'.2 =
        boundaryWord (M.sphere j.1).mirror (mirrorOrientation _ (o.onCell _))
          (mirrorBase _ (b.1 _)).1 (M.cellLabel X _) j.2 := by
    rw [outerWord_eq, outerWord_eq, h]
  refine ⟨fun a => x' a ≫ eqToHom (hw' h), fun a => y' a ≫ eqToHom (hw' h'),
    fun a => (comp_eqToHom_heq _ _).symm, fun a => (comp_eqToHom_heq _ _).symm, fun u v => ?_⟩
  refine Eq.trans ?_ ((hxy (u ≫ eqToHom (hw h)) (v ≫ eqToHom (hw h'))).trans
    (Finset.sum_congr rfl fun a _ => congrArg₂ _ ?_ ?_))
  · exact (faceDuality_congr k h ((comp_eqToHom_heq _ _).trans
      ((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _).symm)) (comp_eqToHom_heq _ _)).symm
  · exact faceDuality_congr k h (comp_eqToHom_heq _ _).symm (comp_eqToHom_heq _ _)
  · exact faceDuality_congr k h' (comp_eqToHom_heq _ _).symm (comp_eqToHom_heq _ _)

omit [Preadditive C] [PivotalCategoryB C] in
/-- Colours of the free 2-cells and of the two sides of every interior one are colours of all
2-cells. -/
theorem exists_colours_of_equiv (S : M.SideChoice b) {T : Type*} (e : T ≃ S.chosen)
    {J : T → Type*} (x : ∀ t, J t → M.outerColours o b X (e t).1)
    (y : ∀ t, J t → M.outerColours o b X (M.partner b (e t).1))
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1) :
    ∃ χ : (∀ t, J t) → ∀ i, M.outerColours o b X i, (∀ a (t : M.BoundaryFace), χ a t.1 = ψ t) ∧
      (∀ a t, χ a (e t).1 = x t (a t)) ∧ ∀ a t, χ a (M.partner b (e t).1) = y t (a t) := by
  choose χ h₁ h₂ h₃ using fun a : ∀ t, J t => exists_colours S (J := fun _ => Unit)
    (fun s _ => Equiv.piCongrLeft (fun s : S.chosen => M.outerColours o b X s.1) e
      (fun t => x t (a t)) s)
    (fun s _ => Equiv.piCongrLeft (fun s : S.chosen => M.outerColours o b X (M.partner b s.1)) e
      (fun t => y t (a t)) s) ψ
  exact ⟨fun a => χ a fun _ => (), fun a => h₁ a _,
    fun a t => (h₂ a _ (e t)).trans (Equiv.piCongrLeft_apply_apply _ e _ t),
    fun a t => (h₃ a _ (e t)).trans (Equiv.piCongrLeft_apply_apply
      (fun s : S.chosen => M.outerColours o b X (M.partner b s.1)) e _ t)⟩

end Colours

end TuraevViro.CombinatorialThreeManifold
