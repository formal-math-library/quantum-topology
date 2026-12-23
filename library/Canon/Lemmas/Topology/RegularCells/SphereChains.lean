/-
Simplicial chains of triangulated spheres.
-/
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.Triangulation.CellularBases

/-!
# Simplicial chains of triangulated spheres

In a triangulation of a space homeomorphic to a sphere of dimension `m` the simplicial chains are
exact outside the degree `m`, and when there is no simplex of dimension above `m` the cycles of
degree `m` are the multiples of one of them.

* `Topology.sphereHomeomorphOfContinuousLinearEquiv`: the unit spheres of two norms.
* `TriangulationB.simplexBoundary`: the simplicial boundary of a chain.
* `TriangulationB.exists_boundary_eq_of_sphere`, `TriangulationB.exists_eq_zero_sum_of_sphere`:
  exactness; `TriangulationB.exists_generator_of_sphere`: the top cycles.
-/

open CategoryTheory Metric Set Topology Topology.RelCWComplex AlgebraicTopology

noncomputable section

namespace Topology

/-- A linear homeomorphism of normed spaces, normalised, identifies their unit spheres. -/
def sphereHomeomorphOfContinuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E ≃L[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨‖L x‖⁻¹ • L x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere x])⟩
  invFun y := ⟨‖L.symm y‖⁻¹ • L.symm y, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere y])⟩
  left_inv x := by
    have hx : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere x])
    refine Subtype.ext ?_
    simp only [map_smul, L.symm_apply_apply, norm_smul, norm_inv, norm_norm, hx, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hL, one_smul]
  right_inv y := by
    have hy : ‖(y : F)‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
    have hL : ‖L.symm y‖ ≠ 0 := norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere y])
    refine Subtype.ext ?_
    simp only [map_smul, L.apply_symm_apply, norm_smul, norm_inv, norm_norm, hy, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hL, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun x => ?_) ?_) _
    · exact (L.continuous.comp continuous_subtype_val).norm
    · exact norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere x])
    · exact L.continuous.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun x => ?_) ?_) _
    · exact (L.symm.continuous.comp continuous_subtype_val).norm
    · exact norm_ne_zero_iff.2 (by simp [ne_zero_of_mem_unit_sphere x])
    · exact L.symm.continuous.comp continuous_subtype_val

end Topology

namespace TriangulationB

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] (T : TriangulationB Y)

/-- The boundary of an integral simplicial chain. -/
def simplexBoundary (q : ℕ) (z : T.Simplex (q + 1) → ℤ) (t : T.Simplex q) : ℤ :=
  ∑ s, ∑ i : Fin (q + 2), if s.face i = t then (-1 : ℤ) ^ (i : ℕ) * z s else 0

omit [T2Space Y] in
/-- A linear map given on vectors by signed sums, on a combination of these vectors. -/
theorem map_sum_smul_eq {R : Type*} [CommRing R] {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Fintype ι] [Fintype κ] [DecidableEq κ] {k : ℕ}
    (L : M →ₗ[R] N) (v : ι → M) (w : κ → N) (f : ι → Fin k → κ) (σ : Fin k → R)
    (hL : ∀ s, L (v s) = ∑ i, σ i • w (f s i)) (z : ι → R) :
    L (∑ s, z s • v s) = ∑ t, (∑ s, ∑ i, if f s i = t then σ i * z s else 0) • w t := by
  simp only [map_sum, map_smul, hL, Finset.sum_smul, Finset.smul_sum, ite_smul, zero_smul]
  rw [Finset.sum_comm (γ := κ)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm (γ := κ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [smul_smul, mul_comm]

/-- The cellular differential in a basis of simplices is the simplicial boundary. -/
theorem repr_d_eq_simplexBoundary (b : letI := T.cwComplex
      ∀ n, Module.Basis (T.Simplex n) ℤ
        ((cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).X n))
    (hb : letI := T.cwComplex
      ∀ (n : ℕ) (q : T.Simplex (n + 1)),
        ((cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).d (n + 1) n).hom (b (n + 1) q) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b n (q.face i))
    (q : ℕ) (z : T.Simplex (q + 1) → ℤ) :
    letI := T.cwComplex
    ((cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).d (q + 1) q).hom
      ((b (q + 1)).equivFun.symm z) = (b q).equivFun.symm (T.simplexBoundary q z) := by
  let _ := T.cwComplex
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  exact map_sum_smul_eq
    ((cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)).d (q + 1) q).hom (b (q + 1)) (b q)
    (fun s i => s.face i) (fun i => (-1 : ℤ) ^ (i : ℕ))
    (fun s => (hb q s).trans (Finset.sum_congr rfl fun i _ => (int_smul_eq_zsmul _ _ _).symm)) z

omit [T2Space Y] in
/-- A space homeomorphic to a sphere has the homology of the sphere. -/
theorem nonempty_homology_linearEquiv_sphere {m : ℕ}
    (h : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (q : ℕ) :
    Nonempty ((singularChainComplexB ℤ Y).homology q ≃ₗ[ℤ]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)))) :=
  ⟨singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) q h⟩

/-- In a triangulated sphere of dimension `m` a cycle of positive degree other than `m` is a
boundary. -/
theorem exists_boundary_eq_of_sphere {m : ℕ}
    (h : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) {q : ℕ} (hq : q + 1 ≠ m)
    (z : T.Simplex (q + 1) → ℤ) (hz : T.simplexBoundary q z = 0) :
    ∃ w, T.simplexBoundary (q + 1) w = z := by
  let _ := T.cwComplex
  have := TriangulationB.finite_cwComplex T
  obtain ⟨b, hb⟩ := exists_bases_cellularChainComplexB_d ℤ T
  obtain ⟨f, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := Y) (q + 1)
  obtain ⟨g⟩ := nonempty_homology_linearEquiv_sphere h (q + 1)
  have := subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (Nat.succ_ne_zero q) hq
  have := (f.trans g).toEquiv.subsingleton
  have hc : IsCycle ℤ (cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)) (q + 1)
      ((b (q + 1)).equivFun.symm z) := by
    rw [isCycle_succ_iff, T.repr_d_eq_simplexBoundary b hb, hz, map_zero]
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ (q + 1) _ hc).1 (Subsingleton.elim _ _)
  refine ⟨(b (q + 2)).equivFun w, (b (q + 1)).equivFun.symm.injective ?_⟩
  rw [← T.repr_d_eq_simplexBoundary b hb, LinearEquiv.symm_apply_apply, hw]

/-- In a triangulated sphere of positive dimension a chain of degree zero with sum zero is a
boundary. -/
theorem exists_eq_zero_sum_of_sphere {m : ℕ}
    (h : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) (hm : m ≠ 0)
    (z : T.Simplex 0 → ℤ) (hz : ∑ v, z v = 0) : ∃ w, T.simplexBoundary 0 w = z := by
  let _ := T.cwComplex
  have := TriangulationB.finite_cwComplex T
  obtain ⟨b, hb⟩ := exists_bases_cellularChainComplexB_d ℤ T
  obtain ⟨f, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := Y) 0
  obtain ⟨g⟩ := nonempty_homology_linearEquiv_sphere h 0
  obtain ⟨u⟩ := nonempty_singularHomology_zero_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) hm
  let φ := ((f.trans g).trans u).trans (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  let K := cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)
  let aug : K.X 0 →ₗ[ℤ] ℤ := (b 0).constr ℤ fun _ => (1 : ℤ)
  have haug : ∀ y, aug ((b 0).equivFun.symm y) = ∑ v, y v := fun y => by
    simp [aug, Module.Basis.constr_apply_fintype]
  have hd : K.d 1 0 ≫ ModuleCat.ofHom aug = 0 := by
    refine ModuleCat.hom_ext ((b 1).ext fun s => ?_)
    show aug ((K.d 1 0).hom (b 1 s)) = 0
    rw [hb 0 s, Fin.sum_univ_two]
    simp only [map_add, map_zsmul, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_smul, aug, Module.Basis.constr_basis, add_neg_cancel]
  rcases isEmpty_or_nonempty (T.Simplex 0) with he | ⟨⟨v₀⟩⟩
  · exact ⟨0, funext fun v => isEmptyElim v⟩
  have hv : ∀ y, IsCycle ℤ K 0 y := fun y => isCycle_zero ℤ y
  let H := (homologyDesc ℤ 0 (ModuleCat.ofHom aug) hd).hom ∘ₗ φ.symm.toLinearMap
  have hH : ∀ a, H a = a * H 1 := fun a => by
    conv_lhs => rw [← mul_one a, ← smul_eq_mul, map_zsmul, smul_eq_mul]
  have h1 : H 1 ≠ 0 := by
    intro h0
    have h2 : H (φ (cycleClass ℤ K 0 (b 0 v₀))) = 0 := by rw [hH, h0, mul_zero]
    simp only [H, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply] at h2
    have h3 : aug (b 0 v₀) = 0 := (homologyDesc_cycleClass ℤ 0 _ hd _ (hv (b 0 v₀))).symm.trans h2
    simp [aug] at h3
  have hzero : cycleClass ℤ K 0 ((b 0).equivFun.symm z) = 0 := by
    have h2 : H (φ (cycleClass ℤ K 0 ((b 0).equivFun.symm z))) = 0 := by
      simp only [H, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearEquiv.symm_apply_apply]
      exact (homologyDesc_cycleClass ℤ 0 _ hd _ (hv _)).trans ((haug z).trans hz)
    rw [hH, mul_eq_zero, or_iff_left h1] at h2
    exact φ.map_eq_zero_iff.1 h2
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ℤ 0 _ (hv _)).1 hzero
  refine ⟨(b 1).equivFun w, (b 0).equivFun.symm.injective ?_⟩
  rw [← T.repr_d_eq_simplexBoundary b hb, LinearEquiv.symm_apply_apply, hw]

omit [T2Space Y] in
/-- In a chain complex whose homology in a degree is free of rank one and that has no chains in
the next degree, the cycles of that degree are the multiples of one of them. -/
theorem exists_generator_of_homology_linearEquiv {R : Type} [CommRing R]
    (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) {ι : Type} [Fintype ι]
    (b : Module.Basis ι R (K.X (n + 1))) [Subsingleton (K.X (n + 2))]
    (φ : K.homology (n + 1) ≃ₗ[R] R) :
    ∃ z₀, ∀ z : ι → R, (K.d (n + 1) n).hom (b.equivFun.symm z) = 0 → ∃ a : R, z = a • z₀ := by
  obtain ⟨y₀, hy₀, hy⟩ := exists_cycleClass R (n + 1) (φ.symm 1 : K.homology (n + 1))
  refine ⟨b.equivFun y₀, fun z hz => ⟨φ (cycleClass R K (n + 1) (b.equivFun.symm z)), ?_⟩⟩
  set y := b.equivFun.symm z
  set a := φ (cycleClass R K (n + 1) y)
  have hc : IsCycle R K (n + 1) y := (isCycle_succ_iff R n _).2 hz
  have hc' : IsCycle R K (n + 1) (y + (-a) • y₀) := hc.add R _ (hy₀.smul R _ _)
  have h0 : cycleClass R K (n + 1) (y + (-a) • y₀) = 0 := by
    rw [cycleClass_add R _ _ _ hc (hy₀.smul R _ _), cycleClass_smul R _ _ _ hy₀, hy]
    apply φ.injective
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one,
      add_neg_cancel]
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff R (n + 1) _ hc').1 h0
  rw [Subsingleton.elim w 0, map_zero, neg_smul, ← sub_eq_add_neg] at hw
  have h := congrArg b.equivFun (sub_eq_zero.1 hw.symm)
  rwa [LinearEquiv.apply_symm_apply, map_smul] at h

/-- In a triangulated sphere of dimension `n + 1` without simplices of higher dimension the top
cycles are the multiples of one of them. -/
theorem exists_generator_of_sphere {n : ℕ}
    (h : Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
    (htop : IsEmpty (T.Simplex (n + 2))) :
    ∃ z₀, ∀ z : T.Simplex (n + 1) → ℤ, T.simplexBoundary n z = 0 → ∃ a : ℤ, z = a • z₀ := by
  let _ := T.cwComplex
  have := TriangulationB.finite_cwComplex T
  obtain ⟨b, hb⟩ := exists_bases_cellularChainComplexB_d ℤ T
  obtain ⟨f, -⟩ := exists_linearEquiv_isCellularRepresentative_id ℤ (X := Y) (n + 1)
  obtain ⟨g⟩ := nonempty_homology_linearEquiv_sphere h (n + 1)
  obtain ⟨u⟩ := nonempty_singularHomology_sphere_linearEquiv
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (Nat.succ_ne_zero n)
  have := (b (n + 2)).equivFun.toEquiv.subsingleton
  obtain ⟨z₀, hz₀⟩ := exists_generator_of_homology_linearEquiv
    (cellularChainComplexB ℤ (id : Y → Y) (univ : Set Y)) n (b (n + 1))
    (((f.trans g).trans u).trans (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
  refine ⟨z₀, fun z hz => hz₀ z ?_⟩
  rw [T.repr_d_eq_simplexBoundary b hb, hz, map_zero]

end TriangulationB
