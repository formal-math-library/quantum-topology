/-
The peripheral homology of an ideal triangulation is the singular homology of its boundary.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.CWComplex.CellularComparison.Core
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.RefinedNotions.PeripheralHomology.Bounding
import Canon.Lemmas.SpineCalculus.Peripheral.Surjective
import Canon.Lemmas.TuraevViro.IdealGluedSpaceHausdorff

/-!
# Peripheral homology as singular homology

For an oriented ideal triangulation the cycles of fluxes modulo their boundaries are the first
integral singular homology of the truncation surface, the boundary of the triangulated manifold.

## Main results

* `RefinedNotions.PeripheralHomology.exists_addEquiv_singularHomology`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus AlgebraicTopology
open CategoryTheory Opposite Finset Equiv Topology

universe u

namespace RefinedNotions.PeripheralHomology

section Class

variable {X : Type u} [TopologicalSpace X]

/-- The class of a singular cycle in singular homology, zero for a chain that is no cycle. -/
def singularClass (c : singularChain X 1) : singularHomology ℤ 1 X :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm c)

/-- The differential of the singular complex on finitely supported chains. -/
theorem d_symm (n : ℕ) (c : singularChain X (n + 1)) :
    ((singularChainComplexB ℤ X).d (n + 1) n).hom
        ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c) =
      (singularChainLinearEquivFinsupp ℤ X n).symm (singularChainBoundary X (n + 1) c) := by
  apply (singularChainLinearEquivFinsupp ℤ X n).injective
  have h := LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
    (X := X) n) ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  rw [LinearEquiv.apply_symm_apply, h]

theorem isCycle_symm_iff {c : singularChain X 1} :
    IsCycle ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm c) ↔
      singularChainBoundary X 1 c = 0 := by
  rw [isCycle_succ_iff, d_symm]
  exact LinearEquiv.map_eq_zero_iff _

/-- Two cycles have one class exactly when they differ by a boundary. -/
theorem singularClass_eq_iff {c d : singularChain X 1} (hc : singularChainBoundary X 1 c = 0)
    (hd : singularChainBoundary X 1 d = 0) :
    singularClass c = singularClass d ↔ ∃ z, singularChainBoundary X 2 z = c - d := by
  refine (cycleClass_eq_cycleClass_iff ℤ 1 _ _ (isCycle_symm_iff.2 hc)
    (isCycle_symm_iff.2 hd)).trans ?_
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨singularChainLinearEquivFinsupp ℤ X 2 w,
      (singularChainLinearEquivFinsupp ℤ X 1).symm.injective ?_⟩
    rw [map_sub, ← hw, ← d_symm, LinearEquiv.symm_apply_apply]
  · rintro ⟨z, hz⟩
    exact ⟨(singularChainLinearEquivFinsupp ℤ X 2).symm z, by rw [d_symm, hz, map_sub]⟩

/-- Every class is the class of a cycle. -/
theorem exists_singularClass_eq (ξ : singularHomology ℤ 1 X) :
    ∃ c : singularChain X 1, singularChainBoundary X 1 c = 0 ∧ singularClass c = ξ := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ X) 1 ξ
  refine ⟨singularChainLinearEquivFinsupp ℤ X 1 x, isCycle_symm_iff.1 ?_, ?_⟩
  · rwa [LinearEquiv.symm_apply_apply]
  · rw [singularClass, LinearEquiv.symm_apply_apply]

/-- The class of a sum of cycles. -/
theorem singularClass_add {c d : singularChain X 1} (hc : singularChainBoundary X 1 c = 0)
    (hd : singularChainBoundary X 1 d = 0) :
    singularClass (c + d) = singularClass c + singularClass d := by
  rw [singularClass, map_add]
  exact cycleClass_add ℤ 1 _ _ (isCycle_symm_iff.2 hc) (isCycle_symm_iff.2 hd)

end Class

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The chain of a cycle of fluxes is a cycle. -/
theorem singularChainBoundary_fluxChain (hI : ∀ t a, T.ideal t a) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) :
    singularChainBoundary T.truncationSurface 1 (fluxChain hI φ) = 0 := by
  classical
  let μ : M → singularChain T.truncationSurface 0 := fun y =>
    if h : y ∈ T.truncationSurface then Finsupp.single (SingularSimplex.vertexAt ⟨y, h⟩) 1 else 0
  have hμ : ∀ y : T.truncationSurface, Finsupp.single (SingularSimplex.vertexAt y) 1 = μ y.1 :=
    fun y => by simp only [μ, dif_pos y.2]
  simp only [fluxChain, map_sum, map_smul, singularChainBoundary_single_one, hμ,
    (toMap_surfaceSimplex_vertex hI _ _ _ _).1, (toMap_surfaceSimplex_vertex hI _ _ _ _).2,
    smul_sub, sum_sub_distrib, ← sum_smul, peripheralCycle_sum hφ, zero_smul, sub_zero]
  exact sum_smul_midDot_eq_zero hφ μ

/-- In the triangulated space it is the chain of the peripheral class. -/
theorem singularChainPush_fluxChain (hI : ∀ t a, T.ideal t a) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : ∀ t a, φ t a a = 0) :
    singularChainPush 1 ((ContinuousMap.id M).restrict T.truncationSurface) (fluxChain hI φ) =
      T.peripheralChain (ContinuousMap.id M) φ := by
  rw [fluxChain, peripheralChain]
  simp only [map_sum, map_smul, singularChainPush_single]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · subst hab
    rw [hφ, zero_smul]
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    refine congrArg (fun σ => Finsupp.single σ (φ t a b)) ?_
    refine SingularSimplex.ext_toMap fun z => ?_
    refine (toMap_surfaceSimplex hI t a _ z).trans ?_
    refine congrArg T.homeo (congrArg (fun p => Quot.mk _ (Sigma.mk t p)) (Subtype.ext ?_))
    funext d
    show (affineIn ![centreDot a, midDot a b] z).1 d =
      centreToSide a b (stdSimplexHomeomorphUnitInterval z) d
    have hz : z 0 = 1 - z 1 := eq_sub_of_add_eq (stdSimplex.add_eq_one z)
    have hs : (stdSimplexHomeomorphUnitInterval z : ℝ) = z 1 := rfl
    rw [affineIn_apply, hz]
    simp only [centreToSide, hs, centreDot, midDot]
    split_ifs <;> simp_all <;> ring

/-- **Peripheral homology is singular homology.**  For an oriented ideal triangulation, the
peripheral homology is the first integral singular homology of the union of the truncation
triangles, the boundary surface: a cycle of fluxes goes to the class of the chain on the surface
that runs, for each side of each triangle, from the centre of the triangle to the midpoint of the
side, with the outward flux through the side as multiplicity. -/
theorem exists_addEquiv_singularHomology (hT : T.IsOrientedIdeal) :
    ∃ e : T.PeripheralHomology ≃+ singularHomology ℤ 1 T.truncationSurface,
      ∀ φ : T.peripheralCycles, ∃ c : singularChain T.truncationSurface 1,
        singularChainPush 1 ((ContinuousMap.id M).restrict T.truncationSurface) c =
            T.peripheralChain (ContinuousMap.id M) φ.1 ∧
          singularChainBoundary T.truncationSurface 1 c = 0 ∧
            e (QuotientAddGroup.mk φ) = singularClass c := by
  have : T2Space (GluedSpace T.side T.perm T.ideal) := GluedSpace.t2Space_of_forall_ideal hT.1
  have : T2Space M := T.homeo.symm.isEmbedding.t2Space
  let ι : C(T.truncationSurface, M) := (ContinuousMap.id M).restrict T.truncationSurface
  have hι : Function.Injective ι := Subtype.val_injective
  have hcyc : ∀ φ : T.peripheralCycles,
      singularChainBoundary T.truncationSurface 1 (fluxChain hT.1 φ.1) = 0 := fun φ =>
    singularChainBoundary_fluxChain hT.1 φ.2
  have hpush : ∀ φ : T.peripheralCycles, singularChainPush 1 ι (fluxChain hT.1 φ.1) =
      T.peripheralChain (ContinuousMap.id M) φ.1 := fun φ =>
    singularChainPush_fluxChain hT.1 (peripheralCycle_self φ.2)
  -- chains of the surface that differ by a boundary there
  have hback : ∀ {c d : singularChain T.truncationSurface 1},
      chainClass T.truncationSurface (singularChainPush 1 ι c) =
        chainClass T.truncationSurface (singularChainPush 1 ι d) →
      ∃ z, singularChainBoundary T.truncationSurface 2 z = c - d := fun {c d} h => by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := chainClass_eq_iff.1 h
    refine ⟨z, singularChainPush_injective 1 hι ?_⟩
    rw [map_sub, hz]
    exact (singularChainBoundary_singularChainPush 2 ι z).symm
  let F : T.peripheralCycles →+ singularHomology ℤ 1 T.truncationSurface :=
    AddMonoidHom.mk' (fun φ => singularClass (fluxChain hT.1 φ.1)) fun φ ψ => by
      rw [← singularClass_add (hcyc φ) (hcyc ψ)]
      refine congrArg singularClass ?_
      simp only [fluxChain, ← sum_add_distrib, ← add_smul]
      rfl
  have hzero : (0 : singularHomology ℤ 1 T.truncationSurface) =
      singularClass (0 : singularChain T.truncationSurface 1) := by
    have h := singularClass_add (c := (0 : singularChain T.truncationSurface 1)) (d := 0)
      (map_zero _) (map_zero _)
    rw [add_zero] at h
    exact (left_eq_add.1 h).symm
  have hker : F.ker = T.peripheralBoundaries.addSubgroupOf T.peripheralCycles := by
    ext φ
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, hzero]
    refine (singularClass_eq_iff (hcyc φ) (map_zero _)).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨z, hz⟩
      exact mem_peripheralBoundaries_of_eq_boundary hT φ.2 (hz.trans (sub_zero _))
    · refine hback ?_
      rw [hpush, chainClass_peripheralChain_of_mem hT h, map_zero, map_zero]
  have hsurj : Function.Surjective F := fun ξ => by
    obtain ⟨c, hc, rfl⟩ := exists_singularClass_eq ξ
    obtain ⟨φ, hφ⟩ := exists_peripheralCycle_chainClass_eq hT.1
      (c := singularChainPush 1 ι c) ⟨c, rfl⟩ (by
        rw [singularChainBoundary_singularChainPush, hc, map_zero])
    exact ⟨φ, (singularClass_eq_iff (hcyc φ) hc).2 (hback (by rw [hpush, hφ]))⟩
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective F hsurj), fun φ =>
      ⟨fluxChain hT.1 φ.1, hpush φ, hcyc φ, rfl⟩⟩

end RefinedNotions.PeripheralHomology

end
