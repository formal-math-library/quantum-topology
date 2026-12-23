/-
Isotopic ideal triangulations of an oriented surface have the same cyclic order of sides.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.FareySet.SignedAdjacency
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Isotopic ideal triangulations of an oriented surface

Two ideal triangulations of a surface are isotopic (`Surface.IdealTriangulation.IsIsotopic`) when an
isotopy carries the edges of one onto those of the other.  When both are turned in the direction of
one orientation of the surface, the sides of their faces also follow each other in the same cyclic
order, so that the two triangulations have the same antisymmetric form.  The orientation is given by
the cyclic order of the cusps of a universal cover: an ideal triangulation is turned in its
direction when it lifts to a triangulation on these cusps.

## Main results

* `RefinedNotions.exists_side_eq_of_isIsotopic`: the faces correspond, with their sides in order.
* `RefinedNotions.edgeForm_eq_of_isIsotopic`: the forms agree.
-/

open FareySet FareySet.IdealTriangulation

namespace RefinedNotions

variable {S : Type*} [TopologicalSpace S] {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X] {p : X → S}
  {cusp : C → Filter X} {ι : Type*} {n n' : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {T₀' : Surface.IdealTriangulation S (Fin n') ι} {π : C × C × C → Fin n × Fin 3}
  {π' : C × C × C → Fin n' × Fin 3}

/-- Let two isotopic ideal triangulations of a surface, the edges with the same label corresponding,
lift to one universal cover with the same cyclically ordered cusps.  Then their faces correspond,
and the sides of corresponding faces follow each other in the same cyclic order. -/
theorem exists_side_eq_of_isIsotopic (T T' : FareySet.IdealTriangulation G p cusp ι)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hπ' : IsCornerMap G T'.label T₀'.side π') (hL' : HasFaceLifts p cusp T'.label T₀' π')
    (hiso : T₀.IsIsotopic T₀' (Equiv.refl ι)) : ∃ (τ : Fin n ≃ Fin n') (r : Fin n → Fin 3),
      ∀ f k, T₀'.side (τ f) (k + r f) = T₀.side f k := by
  have := T₀.t2Space
  have := T₀.locallyCompactSpace
  have := T₀.locallyConnectedSpace
  have hlabel : T'.label = T.label := label_eq_of_isIsotopic T.isQuotientCoveringMap
    T.disjoint_cusp T.map_smul_cusp T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc)
    ⟨T.label_smul, T.exists_smul_eq, T.label_eq_none_of_isDiag, T.not_crosses, T.finite_crosses,
      T.exists_crosses, T.exists_three⟩
    ⟨T'.label_smul, T'.exists_smul_eq, T'.label_eq_none_of_isDiag, T'.not_crosses,
      T'.finite_crosses, T'.exists_crosses, T'.exists_three⟩ hπ hπ' hL hL' hiso
  rw [hlabel] at hπ'
  obtain ⟨ε, hrot, hside⟩ := LiesOver.exists_sideEquiv (G := G) (label := T.label)
    (side := T₀.side) (side' := T₀'.side) ⟨π, hπ.label_eq, hπ.rotate, hπ.surj, hπ.eq_iff⟩
    ⟨π', hπ'.label_eq, hπ'.rotate, hπ'.surj, hπ'.eq_iff⟩
  have key : ∀ f k, ε (f, k) = ((ε (f, 0)).1, k + (ε (f, 0)).2) := fun f k => by
    have h1 : ε (f, 1) = ((ε (f, 0)).1, (ε (f, 0)).2 + 1) := hrot (f, 0)
    have h2 : ε (f, 2) = ((ε (f, 1)).1, (ε (f, 1)).2 + 1) := hrot (f, 1)
    rw [h1] at h2
    fin_cases k
    · exact Prod.ext rfl (zero_add _).symm
    · exact h1.trans (Prod.ext rfl (add_comm _ _))
    · exact h2.trans (Prod.ext rfl ((add_assoc _ _ _).trans (add_comm _ _)))
  refine ⟨Equiv.ofBijective (fun f => (ε (f, 0)).1) ⟨fun f g h => ?_, fun f' => ?_⟩,
    fun f => (ε (f, 0)).2, fun f k => ?_⟩
  · have h1 : ε (f, (ε (g, 0)).2 - (ε (f, 0)).2) = ε (g, 0) :=
      (key _ _).trans (Prod.ext h (sub_add_cancel _ _))
    exact congrArg Prod.fst (ε.injective h1)
  · refine ⟨(ε.symm (f', 0)).1, ?_⟩
    have h1 := key (ε.symm (f', 0)).1 (ε.symm (f', 0)).2
    rw [Prod.mk.eta, ε.apply_symm_apply] at h1
    exact (congrArg Prod.fst h1).symm
  · have h1 := hside (f, k)
    rwa [key f k] at h1

/-- **The form.**  Two isotopic ideal triangulations of a surface, the edges with the same label
corresponding, have the same antisymmetric form when both lift to one universal cover with the same
cyclically ordered cusps, so that both are turned in the direction of one orientation. -/
theorem edgeForm_eq_of_isIsotopic (T T' : FareySet.IdealTriangulation G p cusp ι)
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (hπ' : IsCornerMap G T'.label T₀'.side π') (hL' : HasFaceLifts p cusp T'.label T₀' π')
    (hiso : T₀.IsIsotopic T₀' (Equiv.refl ι)) :
    Surface.edgeForm T₀'.side = Surface.edgeForm T₀.side := by
  obtain ⟨τ, r, hs⟩ := exists_side_eq_of_isIsotopic T T' hπ hL hπ' hL' hiso
  ext a b
  change ∑ f, ∑ k : Fin 3, (a (T₀'.side f (k + 1)) * b (T₀'.side f k) -
    a (T₀'.side f k) * b (T₀'.side f (k + 1))) = ∑ f, ∑ k : Fin 3, (a (T₀.side f (k + 1)) *
      b (T₀.side f k) - a (T₀.side f k) * b (T₀.side f (k + 1)))
  refine (Fintype.sum_equiv τ _ _ fun f =>
    Fintype.sum_equiv (Equiv.addRight (r f)) _ _ fun k => ?_).symm
  rw [Equiv.coe_addRight, add_right_comm, hs, hs]

end RefinedNotions
