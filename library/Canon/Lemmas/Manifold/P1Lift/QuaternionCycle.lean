/-
The fundamental cycle of the unit quaternions and the complex orientation of its cone.
-/
import Canon.Lemmas.AlgebraicTopology.PrismOperator
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CubeValue
import Canon.Lemmas.Manifold.SphereFundamentalCycle.Core
import Mathlib.Analysis.Quaternion

/-!
# A cycle of the unit quaternions

The boundary of the cube `[-1, 1]⁴`, moved to the unit quaternions along the rays from the origin,
is a singular cycle of the three-sphere.  The cone over it in `ℂ²` has the value one on the complex
orientation.

## Main definitions and results

* `Manifold.P1Fibre.quaternionCone`: the cone over the unit quaternions in `ℂ²`.
* `Manifold.P1Fibre.exists_quaternionCycle`: the cycle.
-/

open AlgebraicTopology relativeCohomology Metric FurtherTheory ComparisonTheorems.FramingNumber
open scoped Quaternion unitInterval

noncomputable section

namespace Manifold.P1Fibre

/-- The cone over the unit quaternions in `ℂ²`: the quaternion `a + b i + c j + d k` goes to
`(a - c i, - b - d i)`. -/
def quaternionCone : C(I × sphere (0 : ℍ[ℝ]) 1, Fin 2 → ℂ) :=
  ⟨fun p => (p.1 : ℝ) • ![⟨(p.2 : ℍ[ℝ]).re, -(p.2 : ℍ[ℝ]).imJ⟩,
    ⟨-(p.2 : ℍ[ℝ]).imI, -(p.2 : ℍ[ℝ]).imK⟩], by
    have hv : Continuous fun p : I × sphere (0 : ℍ[ℝ]) 1 => (p.2 : ℍ[ℝ]) :=
      continuous_subtype_val.comp continuous_snd
    have hC {f g : I × sphere (0 : ℍ[ℝ]) 1 → ℝ} (hf : Continuous f) (hg : Continuous g) :
        Continuous fun p => (⟨f p, g p⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    refine (continuous_subtype_val.comp continuous_fst).smul (continuous_pi fun i => ?_)
    fin_cases i
    · exact hC (Quaternion.continuous_re.comp hv) (Quaternion.continuous_imJ.comp hv).neg
    · exact hC (Quaternion.continuous_imI.comp hv).neg (Quaternion.continuous_imK.comp hv).neg⟩

/-- Constant maps kill the cube. -/
theorem singularChainPush_const_cubeChain {S : Type} [TopologicalSpace S] (s : S) :
    singularChainPush 4 (ContinuousMap.const _ s)
      (cubeChain (ContinuousMap.id (Fin 4 → ℝ))) = 0 := by
  have h (π : Equiv.Perm (Fin 4)) : singularSimplexMap 4 (ContinuousMap.const (Fin 4 → ℝ) s)
      (SingularSimplex.affineSimplex (ContinuousMap.id (Fin 4 → ℝ)) (cubeCorner π)) =
      SingularSimplex.ofMap (ContinuousMap.const _ s) :=
    SingularSimplex.ext_toMap fun _ => rfl
  have h0 : ∑ π : Equiv.Perm (Fin 4), ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 0 := by
    decide
  simp only [cubeChain, map_sum, map_zsmul, singularChainPush_single, h, ← Finset.sum_smul, h0,
    zero_smul]

/-- Constant maps kill the singular cycles of degree four. -/
theorem singularChainPush_const_of_cycle {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {c : singularChain X 4} (hc : singularChainBoundary X 4 c = 0) :
    singularChainPush 4 (ContinuousMap.const X y) c = 0 := by
  let τ (n : ℕ) := SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin (n + 1))) y)
  have h (c : singularChain X 4) : ∃ m : ℤ,
      singularChainPush 4 (ContinuousMap.const X y) c = Finsupp.single (τ 4) m := by
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add f g hf hg =>
      obtain ⟨m, hm⟩ := hf
      obtain ⟨n, hn⟩ := hg
      exact ⟨m + n, by rw [map_add, hm, hn, Finsupp.single_add]⟩
    | single s a => exact ⟨a, singularChainPush_single 4 _ s a⟩
  obtain ⟨m, hm⟩ := h c
  have hδ (i : Fin 5) : (TopCat.toSSet.obj (TopCat.of Y)).δ i (τ 4) = τ 3 :=
    SingularSimplex.δ_ofMap _ _
  have h1 := singularChainBoundary_singularChainPush 4 (ContinuousMap.const X y) c
  rw [hc, map_zero, hm, singularChainBoundary_single_succ, Fin.sum_univ_five] at h1
  simp only [hδ] at h1
  have h2 := DFunLike.congr_fun h1 (τ 3)
  rw [hm, Finsupp.single_eq_zero]
  simpa using h2

/-- A singular cycle of degree four of `ℂ²` bounds. -/
theorem exists_boundary_eq {c : singularChain (Fin 2 → ℂ) 4}
    (hc : singularChainBoundary (Fin 2 → ℂ) 4 c = 0) :
    ∃ w, singularChainBoundary (Fin 2 → ℂ) 5 w = c := by
  let H : C(I × (Fin 2 → ℂ), Fin 2 → ℂ) := ⟨fun p => (p.1 : ℝ) • p.2, by fun_prop⟩
  refine ⟨prismOperator H 4 c, (singularChainBoundary_prismOperator_succ H 3 c).trans ?_⟩
  have h1 : homotopySlice H 1 = ContinuousMap.id _ := ContinuousMap.ext fun x => one_smul ℝ x
  have h0 : homotopySlice H 0 = ContinuousMap.const _ 0 := ContinuousMap.ext fun x => zero_smul ℝ x
  have hid : singularChainPush 4 (ContinuousMap.id (Fin 2 → ℂ)) c = c := by
    have h : singularSimplexMap 4 (ContinuousMap.id (Fin 2 → ℂ)) = id :=
      funext fun s => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
  rw [hc, map_zero, sub_zero, h1, h0, singularChainPush_const_of_cycle _ hc, sub_zero, hid]

/-- The quaternion which `quaternionCone` sends to the vector of `ℂ²` with the real coordinates
`x`. -/
def toQuaternion (x : Fin 4 → ℝ) : ℍ[ℝ] :=
  ⟨x 0, -x 2, -x 1, -x 3⟩

theorem continuous_toQuaternion : Continuous toQuaternion := by
  have h : Continuous fun x : Fin 4 → ℝ => ![x 0, -x 2, -x 1, -x 3] := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 2).neg
    · exact (continuous_apply 1).neg
    · exact (continuous_apply 3).neg
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp h)

theorem toQuaternion_ne_zero {x : Fin 4 → ℝ} (hx : x ≠ 0) : toQuaternion x ≠ 0 := by
  refine fun h => hx (funext fun i => ?_)
  fin_cases i
  · exact congrArg QuaternionAlgebra.re h
  · exact neg_eq_zero.1 (congrArg QuaternionAlgebra.imJ h)
  · exact neg_eq_zero.1 (congrArg QuaternionAlgebra.imI h)
  · exact neg_eq_zero.1 (congrArg QuaternionAlgebra.imK h)

/-- The projection from the origin to the unit quaternions. -/
def radial : C(({0}ᶜ : Set (Fin 4 → ℝ)), sphere (0 : ℍ[ℝ]) 1) :=
  ⟨fun x => ⟨‖toQuaternion x‖⁻¹ • toQuaternion x, by
      rw [mem_sphere_zero_iff_norm]
      exact norm_smul_inv_norm (𝕜 := ℝ) (toQuaternion_ne_zero x.2)⟩, by
    have h : Continuous fun x : ({0}ᶜ : Set (Fin 4 → ℝ)) => toQuaternion x :=
      continuous_toQuaternion.comp continuous_subtype_val
    exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.2 (toQuaternion_ne_zero x.2)).smul h).subtype_mk
      _⟩

/-- The homotopy on `ℝ⁴` without the origin from the real coordinates of `ℂ²` to the projection to
the unit quaternions, read in `ℂ²`. -/
def radialHomotopy : C(I × ({0}ᶜ : Set (Fin 4 → ℝ)), Fin 2 → ℂ) :=
  ⟨fun p => ((1 - (p.1 : ℝ)) + p.1 * ‖toQuaternion p.2‖⁻¹) • complexOfReal 2 p.2, by
    have h : Continuous fun p : I × ({0}ᶜ : Set (Fin 4 → ℝ)) => ‖toQuaternion p.2‖⁻¹ :=
      (continuous_toQuaternion.comp (continuous_subtype_val.comp continuous_snd)).norm.inv₀
        fun p => norm_ne_zero_iff.2 (toQuaternion_ne_zero p.2.2)
    fun_prop⟩

theorem radialHomotopy_ne_zero (x : ({0}ᶜ : Set (Fin 4 → ℝ))) (t : I) :
    radialHomotopy (t, x) ≠ 0 := by
  refine smul_ne_zero (ne_of_gt ?_) (mapsTo_complexOfReal 2 x.2)
  have h : 0 < ‖toQuaternion x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (toQuaternion_ne_zero x.2))
  obtain ht | ht := t.2.1.eq_or_lt
  · simp [← ht]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 t.2.2) (mul_pos ht h)

theorem homotopySlice_radialHomotopy_zero : homotopySlice radialHomotopy 0 =
    (complexOfReal 2).comp ((ContinuousMap.id _).restrict {0}ᶜ) := by
  ext1 x
  change ((1 - (0 : ℝ)) + 0 * ‖toQuaternion x‖⁻¹) • complexOfReal 2 x = complexOfReal 2 x
  rw [sub_zero, zero_mul, add_zero, one_smul]

theorem homotopySlice_radialHomotopy_one : homotopySlice radialHomotopy 1 =
    (homotopySlice quaternionCone 1).comp radial := by
  ext x i
  change (((1 - (1 : ℝ)) + 1 * ‖toQuaternion x‖⁻¹) • complexOfReal 2 x) i =
    ((1 : ℝ) • ![(⟨(‖toQuaternion x‖⁻¹ • toQuaternion x).re,
      -(‖toQuaternion x‖⁻¹ • toQuaternion x).imJ⟩ : ℂ),
      ⟨-(‖toQuaternion x‖⁻¹ • toQuaternion x).imI,
        -(‖toQuaternion x‖⁻¹ • toQuaternion x).imK⟩]) i
  have h0 : (toQuaternion x).re = (x : Fin 4 → ℝ) 0 := rfl
  have h1 : (toQuaternion x).imI = -(x : Fin 4 → ℝ) 2 := rfl
  have h2 : (toQuaternion x).imJ = -(x : Fin 4 → ℝ) 1 := rfl
  have h3 : (toQuaternion x).imK = -(x : Fin 4 → ℝ) 3 := rfl
  fin_cases i <;> apply Complex.ext <;> simp [h0, h1, h2, h3, complexOfReal]

/-- **The fundamental cycle of the unit quaternions.**  Constant maps kill it, and the cone over it
has the value one on the complex orientation. -/
theorem exists_quaternionCycle : ∃ z : singularChain (sphere (0 : ℍ[ℝ]) 1) 3,
    singularChainBoundary _ 3 z = 0 ∧
    (∀ (S : Type) [TopologicalSpace S] (s : S),
      singularChainPush 3 (ContinuousMap.const _ s) z = 0) ∧
    ∃ h : singularChainBoundary _ 4 (prismOperator quaternionCone 3 z) ∈
        singularChainsIn (Fin 2 → ℂ) {0}ᶜ 3,
      evalChain ℤ ℤ (prismOperator quaternionCone 3 z) h (complexGenerator 2) = 1 := by
  obtain ⟨Z, hZ⟩ := singularChainBoundary_cubeChain_id_mem 4
  let j : C(({0}ᶜ : Set (Fin 4 → ℝ)), Fin 4 → ℝ) := (ContinuousMap.id _).restrict {0}ᶜ
  let C := cubeChain (ContinuousMap.id (Fin 4 → ℝ))
  replace hZ : singularChainPush 3 j Z = singularChainBoundary _ 4 C := hZ
  have hZ0 : singularChainBoundary _ 3 Z = 0 := by
    have h : Function.Injective (singularChainPush 2 j) :=
      Finsupp.mapDomain_injective (singularSimplexMap_injective 2 Subtype.val_injective)
    refine h ?_
    rw [map_zero, ← singularChainBoundary_singularChainPush 3 j Z, hZ]
    exact singularChainBoundary_singularChainBoundary 2 C
  have hconst (S : Type) [TopologicalSpace S] (s : S) :
      singularChainPush 3 (ContinuousMap.const _ s) (singularChainPush 3 radial Z) = 0 := by
    rw [← singularChainPush_comp]
    have h := singularChainPush_comp 3 (ContinuousMap.const (Fin 4 → ℝ) s) j Z
    rw [hZ, ← singularChainBoundary_singularChainPush 4, singularChainPush_const_cubeChain,
      map_zero] at h
    exact h
  have hz : singularChainBoundary _ 3 (singularChainPush 3 radial Z) = 0 := by
    rw [singularChainBoundary_singularChainPush, hZ0, map_zero]
  have hP : singularChainBoundary _ 4 (prismOperator quaternionCone 3
      (singularChainPush 3 radial Z)) = singularChainPush 3 (homotopySlice radialHomotopy 1) Z := by
    have h0 : homotopySlice quaternionCone 0 = ContinuousMap.const _ 0 :=
      ContinuousMap.ext fun x => zero_smul ℝ _
    rw [singularChainBoundary_prismOperator_succ, hz, map_zero, sub_zero, h0, hconst, sub_zero,
      homotopySlice_radialHomotopy_one, singularChainPush_comp]
  have hmem := singularChainPush_mem_singularChainsIn_of_forall 3 (homotopySlice radialHomotopy 1)
    (T := {0}ᶜ) (fun x => radialHomotopy_ne_zero x 1) Z
  refine ⟨_, hz, hconst, hP ▸ hmem, ?_⟩
  have hK : singularChainBoundary _ 4 (prismOperator radialHomotopy 3 Z) =
      singularChainPush 3 (homotopySlice radialHomotopy 1) Z -
        singularChainBoundary _ 4 (singularChainPush 4 (complexOfReal 2) C) := by
    rw [singularChainBoundary_prismOperator_succ, hZ0, map_zero, sub_zero,
      homotopySlice_radialHomotopy_zero, singularChainPush_comp,
      singularChainBoundary_singularChainPush]
    exact congrArg (fun c => _ - singularChainPush 3 (complexOfReal 2) c) hZ
  obtain ⟨w, hw⟩ := exists_boundary_eq (c := prismOperator quaternionCone 3
      (singularChainPush 3 radial Z) - singularChainPush 4 (complexOfReal 2) C -
        prismOperator radialHomotopy 3 Z) (by
    rw [map_sub, map_sub, hP, hK, sub_self])
  have hval := evalChain_complexGenerator_cubeChain 2
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ (complexGenerator 2)
  rw [← hφ, map_mk, evalChain_mk] at hval
  rw [← hφ, evalChain_mk]
  have h := linearCombination_singularCoboundary_eq (R := ℤ) 4 φ.1 w
  rw [show singularCoboundary ℤ _ ℤ 4 φ.1 = 0 from φ.2.2, hw, map_sub, map_sub,
    linearCombination_singularChainPush,
    linearCombination_eq_zero_of_mem_relativeCochains φ.2.1
      (prismOperator_mem_singularChainsIn radialHomotopy 3 (S := Set.univ)
        (fun x _ t => radialHomotopy_ne_zero x t)
        ((mem_singularChainsIn_iff _).2 fun _ _ _ => trivial)), sub_zero,
    Finsupp.linearCombination_zero_apply] at h
  exact (sub_eq_zero.1 h.symm).trans hval

end Manifold.P1Fibre
