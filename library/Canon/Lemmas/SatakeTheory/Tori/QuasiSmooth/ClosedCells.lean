import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Fibre
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Cells
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.DerivedGeometry.SingularSupport.PointAlgebra

/-!
# Closed cells of degree one keep quasi-smoothness

Attaching finitely many closed cells of degree one to a semifree algebra adds a free module in
degree one, without differential, to its linear complex, and keeps `H₀`.  So it keeps
quasi-smoothness.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, 2.1.

* `DerivedGeometry.CellExtension.finiteType_isQuasiSmooth_total`
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

open Amplitude

attribute [local instance] CellExtension.order FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (E : CellExtension A)
  (G : FreeGenerators A) (hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0)
  (hdeg : ∀ j, E.degree j = 1) (hd : ∀ j, E.total.obj.d (E.gen j) = 0)

include hneg hdeg hd in
/-- Closed cells of degree one do not change `H₀`. -/
theorem bijective_mapZeroHomology_incl : Function.Bijective (mapZeroHomology E.incl) := by
  obtain ⟨r, hr, -⟩ := E.exists_lift_zero (𝟙 A) (fun _ => 0)
    (fun i => (E.d_gen i).symm.trans ((hd i).trans (map_zero _).symm)) fun _ => map_zero _
  refine ⟨fun x y h => ?_, E.surjective_mapZeroHomology_incl hneg fun j => (hdeg j).ge⟩
  have hr' : ∀ x, mapZeroHomology r (mapZeroHomology E.incl x) = x := fun x => by
    rw [← mapZeroHomology_comp_apply, hr, mapZeroHomology_id_apply]
  rw [← hr' x, h, hr']

section

variable (N : Type u) [AddCommGroup N] [Module E.total.zeroHomology N] [Module A.zeroHomology N]
  (hN : ∀ (c : A.zeroHomology) (y : N), c • y = mapZeroHomology E.incl c • y)
include hd hN

/-- Chains of closed cells are cycles. -/
theorem linearDWith_cells_eq_zero (ξ : E.Index →₀ N) :
    (E.generators G).linearDWith N (ξ.mapDomain (E.cellIndex G)) = 0 := by
  rw [E.linearDWith_mapDomain_cell G (z := fun _ => 0) (fun j => (hd j).trans (map_zero _).symm) N
    hN, show E.cellBoundary G (z := fun _ => 0) N ξ = 0 from Finsupp.ext fun i => by
      rw [E.cellBoundary_apply]
      exact Finset.sum_eq_zero fun _ _ => by simp, Finsupp.mapDomain_zero]

/-- The old components of a cycle with coefficients form a cycle. -/
theorem linearDWith_comapDomain_eq_zero {w : (E.generators G).Index →₀ N}
    (hw : (E.generators G).linearDWith N w = 0) :
    G.linearDWith N (w.comapDomain (E.baseIndex G)
      fun _ _ _ _ h => (E.baseIndex_inj G).1 h) = 0 := by
  rw [E.eq_mapDomain_add G N w, map_add, E.linearDWith_mapDomain G N hN,
    E.linearDWith_cells_eq_zero G hd N hN, add_zero] at hw
  exact Finsupp.mapDomain_injective (fun _ _ h => (E.baseIndex_inj G).1 h)
    (hw.trans Finsupp.mapDomain_zero.symm)

end

include hdeg hd in
/-- Closed cells of degree one keep exactness above degree one. -/
theorem isExactAfterTensor_of_closed (h : IsExactAfterTensor G) :
    IsExactAfterTensor (E.generators G) := by
  refine Amplitude.isExactAfterTensor _ fun N _ _ d hd' w hw hdw => ?_
  let : Module A.zeroHomology N := Module.compHom N (mapZeroHomology E.incl).toRingHom
  obtain ⟨η, hη, hdη⟩ := h.exists_linearDWith N hd' _ (fun i hi => hw (E.baseIndex G i) hi)
    (E.linearDWith_comapDomain_eq_zero G hd N (fun _ _ => rfl) hdw)
  refine ⟨η.mapDomain (E.baseIndex G), fun l hl => E.mapDomain_apply_of_degree G hη hl, ?_⟩
  have hcell : w.comapDomain (E.cellIndex G) (fun _ _ _ _ h => (E.cellIndex_inj G).1 h) = 0 :=
    Finsupp.ext fun j => hw _ (by rw [E.degree_cellIndex, hdeg]; omega)
  rw [E.linearDWith_mapDomain G N (fun _ _ => rfl), hdη]
  conv_rhs => rw [E.eq_mapDomain_add G N w, hcell, Finsupp.mapDomain_zero, add_zero]

include hneg hdeg hd in
/-- Finitely many closed cells of degree one keep finiteness in degree one. -/
theorem isFiniteDegreeOne_of_closed [Finite E.Index] (h : IsFiniteDegreeOne G) :
    IsFiniteDegreeOne (E.generators G) := by
  classical
  let T := E.total.zeroHomology
  let GE := E.generators G
  let : Module A.zeroHomology T := Module.compHom T (mapZeroHomology E.incl).toRingHom
  have hN : ∀ (c : A.zeroHomology) (y : T), c • y = mapZeroHomology E.incl c • y := fun _ _ => rfl
  let e : A.zeroHomology ≃ₗ[A.zeroHomology] T := LinearEquiv.ofBijective
    { toFun := mapZeroHomology E.incl, map_add' := map_add _, map_smul' := map_mul _ }
    (E.bijective_mapZeroHomology_incl hneg hdeg hd)
  obtain ⟨m, z, hz, hspan⟩ := h
  let ι := Finsupp.mapRange.linearMap (α := G.Index) e.toLinearMap
  let Z : Fin m ⊕ E.Index → GE.LinearModule := Sum.elim
    (fun j => (ι (z j)).mapDomain (E.baseIndex G)) fun i => Finsupp.single (E.cellIndex G i) 1
  have hZ : ∀ s, Z s ∈ GE.linearPiece 1 ⊓ LinearMap.ker GE.linearD := by
    rintro (j | i)
    · refine ⟨(GE.mem_linearPiece).2 fun _ hl => E.mapDomain_apply_of_degree G (fun i hi => ?_) hl,
        ?_⟩
      · show e (z j i) = 0
        rw [(G.mem_linearPiece).1 (hz j).1 i hi, map_zero]
      · show GE.linearD _ = 0
        rw [← GE.linearDWith_self]
        refine (E.linearDWith_mapDomain G T hN _).trans ?_
        rw [linearDWith_mapRange, G.linearDWith_self, (hz j).2, map_zero, Finsupp.mapDomain_zero]
    · refine ⟨(GE.mem_linearPiece).2 fun l hl => Finsupp.single_eq_of_ne ?_, ?_⟩
      · rintro rfl
        exact hl ((E.degree_cellIndex G i).trans (hdeg i))
      · show GE.linearD _ = 0
        rw [← GE.linearDWith_self]
        exact (congrArg _ Finsupp.mapDomain_single.symm).trans
          (E.linearDWith_cells_eq_zero G hd T hN (Finsupp.single i 1))
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Submodule.fg_span (R := T) (Set.finite_range Z))
  have hvZ : ∀ j, v j ∈ GE.linearPiece 1 ⊓ LinearMap.ker GE.linearD := fun j =>
    Submodule.span_le.2 (Set.range_subset_iff.2 hZ) (hv.le (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨n, v, fun j => ⟨(hvZ j).1, (hvZ j).2⟩, fun w hw hdw => ?_⟩
  rw [← GE.linearDWith_self] at hdw ⊢
  -- the old components, with coefficients over the base
  let w₁ := w.comapDomain (E.baseIndex G) fun _ _ _ _ h => (E.baseIndex_inj G).1 h
  let w₀ := Finsupp.mapRange.linearMap (α := G.Index) e.symm.toLinearMap w₁
  have hι : ι w₀ = w₁ := Finsupp.ext fun i => e.apply_symm_apply _
  have hinj : Function.Injective ι := Finsupp.mapRange_injective _ (map_zero _) e.injective
  obtain ⟨c, η, hη, hc⟩ := hspan w₀ ((G.mem_linearPiece).2 fun i hi => by
      show e.symm (w (E.baseIndex G i)) = 0
      rw [(GE.mem_linearPiece).1 hw (E.baseIndex G i) hi, map_zero]) (hinj (by
      rw [← G.linearDWith_self, ← linearDWith_mapRange, map_zero, hι]
      exact E.linearDWith_comapDomain_eq_zero G hd T hN hdw))
  have hw₁ : w₁.mapDomain (E.baseIndex G) = ∑ j, e (c j) • Z (Sum.inl j) +
      GE.linearDWith T ((ι η).mapDomain (E.baseIndex G)) := by
    rw [E.linearDWith_mapDomain G T hN, linearDWith_mapRange, G.linearDWith_self, ← hι, hc, map_add,
      map_sum, Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    exact Finsupp.mapDomain_smul _ _
  let w₂ := w.comapDomain (E.cellIndex G) fun _ _ _ _ h => (E.cellIndex_inj G).1 h
  have hw₂ : w₂.mapDomain (E.cellIndex G) = w₂.sum fun i a => a • Z (Sum.inr i) :=
    Finsupp.sum_congr fun i _ => by simp [Z]
  have hmem : ∑ j, e (c j) • Z (Sum.inl j) + w₂.mapDomain (E.cellIndex G) ∈
      Submodule.span T (Set.range v) := by
    rw [hv, hw₂]
    exact add_mem (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun T).1 hmem
  refine ⟨b, (ι η).mapDomain (E.baseIndex G), (GE.mem_linearPiece).2 fun l hl =>
    E.mapDomain_apply_of_degree G (fun i hi => ?_) hl, ?_⟩
  · show e (η i) = 0
    rw [(G.mem_linearPiece).1 hη i hi, map_zero]
  · rw [hb, add_right_comm, ← hw₁]
    exact E.eq_mapDomain_add G T w

/-- **Closed cells of degree one keep quasi-smoothness.** -/
theorem finiteType_isQuasiSmooth_total [IsNoetherianRing k] [Finite E.Index]
    (hdeg : ∀ j, E.degree j = 1) (hd : ∀ j, E.total.obj.d (E.gen j) = 0) (hA : IsSemifree A)
    (h : Algebra.FiniteType k A.zeroHomology ∧ DG.IsQuasiSmoothAlgebra ⟨A, hA⟩) :
    Algebra.FiniteType k E.total.zeroHomology ∧
      DG.IsQuasiSmoothAlgebra ⟨E.total, E.isSemifree_total hA⟩ := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hA
  have hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, a = 0 := fun _ hm _ ha =>
    G.eq_zero_of_neg hm ha
  have := h.1
  have hft : Algebra.FiniteType k E.total.zeroHomology :=
    Algebra.FiniteType.of_surjective (mapZeroHomology E.incl)
      (E.bijective_mapZeroHomology_incl hneg hdeg hd).2
  have hG := (isQuasiSmoothAlgebra_iff G).1 h.2
  exact ⟨hft, (isQuasiSmoothAlgebra_iff (E.generators G)).2
    ⟨E.isExactAfterTensor_of_closed G hdeg hd hG.1,
      E.isFiniteDegreeOne_of_closed G hneg hdeg hd hG.2⟩⟩

end DerivedGeometry.CellExtension
