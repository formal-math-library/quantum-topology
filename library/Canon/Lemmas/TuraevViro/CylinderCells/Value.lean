/-
The invariant of a labelled combinatorial 3-manifold in terms of the values of graphs.
-/
import Canon.Lemmas.PiTensorProduct.PairValue
import Canon.Lemmas.TuraevViro.CellUnit
import Canon.TuraevViro.StateSumInvariant

/-!
# The labelled invariant in terms of the values of graphs

The pairings of the vector of a labelled combinatorial 3-manifold are sums of products of values of
graphs on the boundary spheres of the 3-cells: the sum runs over the elements of dual bases on the
two sides of every interior 2-cell.

## Main definitions

* `TuraevViro.CombinatorialThreeManifold.outerColours`: the colours of a 2-cell seen from outside
  its 3-cell.

## Main results

* `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant_of_equiv`,
  `TuraevViro.CombinatorialThreeManifold.dualDistrib_labelledInvariant`: the value formula.
* `TuraevViro.CombinatorialThreeManifold.exists_copairing`: dual bases exist.
* `TuraevViro.CombinatorialThreeManifold.ext_of_outerColours`: the pairings determine a vector.
-/

universe w v u

namespace TuraevViro.CombinatorialThreeManifold

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- The colours of the 2-cell `i.2` on the boundary of the 3-cell `i.1`, seen from outside. -/
abbrev outerColours (i : Σ p, M.Face p) : Type v :=
  𝟙_ C ⟶ boundaryWord (M.sphere i.1).mirror (mirrorOrientation (M.sphere i.1) (o.onCell i.1))
    (mirrorBase (M.sphere i.1) (b.1 i.1)).1 (M.cellLabel X i.1) i.2

omit [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A manifold has finitely many free 2-cells. -/
instance finite_boundaryFace : Finite M.BoundaryFace :=
  inferInstanceAs (Finite {_f : Σ p, M.Face p // _})

section Contraction

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The contraction is the one for any choice of the sides that come first. -/
theorem contractInterior_eq (S : M.SideChoice b) :
    M.contractInterior b k o X = M.contractAlong b k o X S :=
  PiTensorProduct.ext <| MultilinearMap.ext fun ψ =>
    (M.contractInterior_tprod b k o X S ψ).trans (M.contractAlong_tprod b k o X S ψ).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The evaluation of an interior 2-cell is a sum of products of functionals, by dual bases. -/
theorem exists_copairing {i : Σ p, M.Face p} (h : M.partner b i ≠ i) :
    ∃ (n : ℕ) (x : Fin n → M.outerColours o b X i)
      (y : Fin n → M.outerColours o b X (M.partner b i)),
      ∀ u v, M.sidePairing o b X k i h u v =
        ∑ a, M.coFaceColours k o b X i.1 i.2 (x a) u * M.coFaceColours k o b X _ _ (y a) v := by
  have := IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  let e := Module.finBasis k (M.faceColours o b X i)
  refine ⟨_, fun a => (M.coFaceColours k o b X i.1 i.2).symm (e.coord a), fun a =>
    (M.coFaceColours k o b X _ _).symm (M.sidePairing o b X k i h (e a)), fun u v => ?_⟩
  have h' := congrArg (fun z => M.sidePairing o b X k i h z v) (e.sum_repr u)
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, ← h', map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A vector of the labelled boundary is determined by its pairings with vectors of the 2-cells seen
from outside. -/
theorem ext_of_outerColours {z z' : ⨂[k] t : M.BoundaryFace, M.faceColours o b X t.1}
    (h : ∀ ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1,
      PiTensorProduct.dualDistrib
          (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t)) z =
        PiTensorProduct.dualDistrib
          (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t)) z') : z = z' := by
  have := fun t : M.BoundaryFace => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere t.1.1) (o.onCell t.1.1) (b.1 t.1.1).1 (M.cellLabel X t.1.1) t.1.2)
  refine PiTensorProduct.ext_of_pairing fun φ => ?_
  have h' := h fun t => (M.coFaceColours k o b X t.1.1 t.1.2).symm (φ t)
  simpa only [LinearEquiv.apply_symm_apply] using h'

end Contraction

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (M : CombinatorialThreeManifold) (o : M.EdgeOrientation) (b : M.FirstSides)
  (X : M.toCellGluing.MEdge → C)

/-- **The value formula.**  Let the evaluation of every interior 2-cell, with the side `e t` first,
be the sum over `a` of the products of the functionals given by `x t a` and `y t a`, with the
weights `w t a`.  Then the pairing of the vector of the labelled manifold with vectors `ψ` of the
free 2-cells is the weighted sum, over the choices of an `a` for every interior 2-cell, of the
products over the 3-cells of the values of the graphs dual to their boundaries, with the chosen
vectors in the interior 2-cells and `ψ` in the free ones. -/
theorem dualDistrib_labelledInvariant_of_equiv [hM : Fintype M.Cell] (S : M.SideChoice b)
    {T : Type*} [Fintype T] [DecidableEq T] (e : T ≃ S.chosen) {J : T → Type*} [∀ t, Fintype (J t)]
    (w : ∀ t, J t → k) (x : ∀ t, J t → M.outerColours o b X (e t).1)
    (y : ∀ t, J t → M.outerColours o b X (M.partner b (e t).1))
    (hxy : ∀ t u v, M.sidePairing o b X k (e t).1 (S.partner_ne _ (e t).2) u v =
      ∑ a, w t a * (M.coFaceColours k o b X (e t).1.1 (e t).1.2 (x t a) u *
        M.coFaceColours k o b X _ _ (y t a) v))
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1)
    (χ : (∀ t, J t) → ∀ i, M.outerColours o b X i) (hψ : ∀ a (t : M.BoundaryFace), χ a t.1 = ψ t)
    (hx : ∀ a t, χ a (e t).1 = x t (a t)) (hy : ∀ a t, χ a (M.partner b (e t).1) = y t (a t)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) =
      ∑ a, (∏ t, w t (a t)) * ∏ p, graphEvaluation k (M.sphere p).mirror
        (M.hasGenus_sphere p).mirror (mirrorOrientation (M.sphere p) (o.onCell p))
        (mirrorBase (M.sphere p) (b.1 p)) (M.cellLabel X p) fun f => χ a ⟨p, f⟩ := by
  have hfin := fun i : Σ p, M.Face p => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord (M.sphere i.1) (o.onCell i.1) (b.1 i.1).1 (M.cellLabel X i.1) i.2)
  obtain rfl : hM = Fintype.ofFinite M.Cell := Subsingleton.elim _ _
  unfold labelledInvariant
  rw [M.contractInterior_eq o b X k S]
  refine (PiTensorProduct.dualDistrib_reindex (V := fun t : {i // M.partner b i = i} =>
      M.faceColours o b X t.1) (Equiv.subtypeEquivRight (M.partner_eq_self_iff b)) _
    (fun t => M.coFaceColours k o b X t.1.1 t.1.2 (ψ ⟨t.1, (M.partner_eq_self_iff b t.1).1 t.2⟩))
    (fun t => rfl) _).trans ?_
  refine (PiTensorProduct.dualDistrib_pairContraction _ _ _ _ _ _ e w
    (fun a i => M.coFaceColours k o b X i.1 i.2 (χ a i)) _
    (fun t a => M.coFaceColours k o b X _ _ (x t a))
    (fun t a => M.coFaceColours k o b X _ _ (y t a)) hxy ?_ ?_ ?_ _).trans ?_
  · exact fun a t => congrArg _ (hψ a ⟨t.1, (M.partner_eq_self_iff b t.1).1 t.2⟩)
  · exact fun a t => congrArg _ (hx a t)
  · exact fun a t => congrArg _ (hy a t)
  refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
  let _ := Fintype.ofFinite M.Cell
  refine (PiTensorProduct.dualDistrib_sigmaProd _ _).trans ?_
  exact Finset.prod_congr rfl fun p _ => M.cellVector_pairing k o b X p fun f => χ a ⟨p, f⟩

/-- **The value formula without weights**, with an index for every chosen side. -/
theorem dualDistrib_labelledInvariant [Fintype M.Cell] (S : M.SideChoice b) [Fintype S.chosen]
    [DecidableEq S.chosen] {J : S.chosen → Type*} [∀ s, Fintype (J s)]
    (x : ∀ s : S.chosen, J s → M.outerColours o b X s.1)
    (y : ∀ s : S.chosen, J s → M.outerColours o b X (M.partner b s.1))
    (hxy : ∀ (s : S.chosen) u v, M.sidePairing o b X k s.1 (S.partner_ne s.1 s.2) u v =
      ∑ a, M.coFaceColours k o b X s.1.1 s.1.2 (x s a) u * M.coFaceColours k o b X _ _ (y s a) v)
    (ψ : ∀ t : M.BoundaryFace, M.outerColours o b X t.1)
    (χ : (∀ s, J s) → ∀ i, M.outerColours o b X i) (hψ : ∀ a (t : M.BoundaryFace), χ a t.1 = ψ t)
    (hx : ∀ a (s : S.chosen), χ a s.1 = x s (a s))
    (hy : ∀ a (s : S.chosen), χ a (M.partner b s.1) = y s (a s)) :
    PiTensorProduct.dualDistrib
        (⨂ₜ[k] t : M.BoundaryFace, M.coFaceColours k o b X t.1.1 t.1.2 (ψ t))
        (M.labelledInvariant k o b X) =
      ∑ a, ∏ p, graphEvaluation k (M.sphere p).mirror (M.hasGenus_sphere p).mirror
        (mirrorOrientation (M.sphere p) (o.onCell p)) (mirrorBase (M.sphere p) (b.1 p))
        (M.cellLabel X p) fun f => χ a ⟨p, f⟩ := by
  have h := M.dualDistrib_labelledInvariant_of_equiv k o b X S (.refl _) (fun _ _ => 1) x y
    (fun s u v => (hxy s u v).trans (Finset.sum_congr rfl fun _ _ => (one_mul _).symm)) ψ χ hψ hx hy
  simpa only [Finset.prod_const_one, one_mul] using h

end TuraevViro.CombinatorialThreeManifold
