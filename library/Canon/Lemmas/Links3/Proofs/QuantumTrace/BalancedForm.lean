import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.SignedAdjacencyCorners
import Canon.Lemmas.Links3.Proofs.Surface.BalancedExponents
import Canon.Lemmas.QuantumTeichmuller.Polygon
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Published3.QuantumTrace.WeilPeterssonForm

/-!
# The Weil–Petersson form on a Farey set and on the surface

The proofs on Hiatt's coordinate changes read an ideal triangulation on its lift to the universal
cover, a Farey set, and use the form `FareySet.IdealTriangulation.balancedForm` on its balanced
weights. It is the Weil–Petersson form of the ideal triangulation of the surface: the balanced
weights are the same integer weights on the edges, and the forms have the same values. Every ideal
triangulation on a Farey set is such a lift, and every ideal triangulation of a connected surface
has one.

## Main results

* `Published3.Links.BalancedForm.weilPeterssonForm_eq_balancedForm`
* `Published3.Links.BalancedForm.exists_weilPeterssonForm_eq`
* `Published3.Links.BalancedForm.exists_balancedForm_eq`
-/

open FareySet FareySet.IdealTriangulation

namespace Published3.Links.BalancedForm

section Lift

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι]

/-- The edge form of a triangulation on a Farey set is the edge form of the triangles of the
surface over which its faces lie. -/
theorem edgeForm_eq_of_liesOver (T : FareySet.IdealTriangulation G p cusp ι) {F : Type*} [Fintype F]
    {side : F → Fin 3 → ι} (h : LiesOver G T.label side) :
    T.edgeForm = Surface.edgeForm side := by
  classical
  have hij (i j : ι) :
      T.adjacency i j = Surface.edgeForm side (Pi.single i 1) (Pi.single j 1) := by
    rw [← neg_neg (T.adjacency i j), ← h.skewAdjacency_eq i j]
    simp only [Surface.skewAdjacency, Surface.edgeForm, Matrix.of_apply, AddMonoidHom.mk'_apply,
      ← Finset.sum_neg_distrib, neg_sub, Pi.single_apply]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_and, ite_mul, one_mul, zero_mul]
    congr 1
    split_ifs <;> rfl
  refine AddMonoidHom.functions_ext _ _ _ fun i x => AddMonoidHom.functions_ext _ _ _ fun j y => ?_
  rw [Skein.ChekhovFock.edgeForm_single_single, ← hij]
  exact (Finset.sum_sum_mul_single_mul_single T.adjacency i j x y).trans (by ring)

/-- For balanced weights `x` and `y` of a triangulation `T` on a Farey set, the Weil–Petersson form
of an ideal triangulation `T₀` of the surface over which `T` lies has on these weights the value
of the form of `T`. -/
theorem weilPeterssonForm_eq_balancedForm (T : FareySet.IdealTriangulation G p cusp ι) {F : Type*}
    [Fintype F] (T₀ : Surface.IdealTriangulation S F ι) (h : LiesOver G T.label T₀.side)
    (x y : T.balancedExponents) :
    weilPeterssonForm T₀ (AddEquiv.addSubgroupCongr (balancedExponents_eq_of_liesOver T h) x)
      (AddEquiv.addSubgroupCongr (balancedExponents_eq_of_liesOver T h) y) =
        T.balancedForm x y := by
  rw [balancedForm_apply, edgeForm_eq_of_liesOver T h]
  rfl

/-- Every ideal triangulation on a Farey set lies over an ideal triangulation of the surface, with
the same balanced weights, and its form is the Weil–Petersson form of that triangulation. -/
theorem exists_weilPeterssonForm_eq (T : FareySet.IdealTriangulation G p cusp ι) :
    ∃ (n : ℕ) (T₀ : Surface.IdealTriangulation S (Fin n) ι), LiesOver G T.label T₀.side ∧
      ∃ h : T.balancedExponents = Surface.balancedExponents T₀.side, ∀ x y : T.balancedExponents,
        weilPeterssonForm T₀ (AddEquiv.addSubgroupCongr h x) (AddEquiv.addSubgroupCongr h y) =
          T.balancedForm x y := by
  obtain ⟨n, T₀, h⟩ := T.exists_liesOver
  exact ⟨n, T₀, h, balancedExponents_eq_of_liesOver T h, weilPeterssonForm_eq_balancedForm T T₀ h⟩

end Lift

/-- Every ideal triangulation of a connected surface has a lift to a Farey set, with the same
balanced weights, and its Weil–Petersson form is the form of that lift. -/
theorem exists_balancedForm_eq {S : Type*} [TopologicalSpace S] [ConnectedSpace S] {n : ℕ}
    {ι : Type*} [Fintype ι] (T₀ : Surface.IdealTriangulation S (Fin n) ι) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E) (p : E → S)
      (cusp : C → Filter E) (T : FareySet.IdealTriangulation G p cusp ι),
      LiesOver G T.label T₀.side ∧
      ∃ h : T.balancedExponents = Surface.balancedExponents T₀.side, ∀ x y : T.balancedExponents,
        weilPeterssonForm T₀ (AddEquiv.addSubgroupCongr h x) (AddEquiv.addSubgroupCongr h y) =
          T.balancedForm x y := by
  obtain ⟨G, C, i₁, i₂, i₃, E, i₄, i₅, i₆, p, cusp, T, π, hπ, -⟩ := exists_lift_of_surface T₀
  have h : LiesOver G T.label T₀.side := ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩
  exact ⟨G, C, i₁, i₂, i₃, E, i₄, i₅, i₆, p, cusp, T, h, balancedExponents_eq_of_liesOver T h,
    weilPeterssonForm_eq_balancedForm T T₀ h⟩

end Published3.Links.BalancedForm
