/-
Smooth maps from a manifold to an exterior algebra over the real or complex numbers.
-/
import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Smooth maps to an exterior algebra

For `𝕜` the real or complex numbers, the maps from a manifold to the exterior algebra of `𝕜^a` whose
coefficients in the products of generators are smooth form an algebra. Over an open subset of `ℝ^p`
it is the algebra of functions of a superdomain of dimension `p|a`.

## Main definitions

* `Published5.SmoothExterior.algebra 𝕜 I M a`: the algebra of smooth maps from `M` to the exterior
  algebra of `𝕜^a`.

## Main results

* `Published5.SmoothExterior.map_mem`: a smooth family of linear maps sends smooth maps to smooth
  maps.
* `Published5.SmoothExterior.mem_of_cover`: smoothness is local.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published5.SmoothExterior

variable {𝕜 : Type} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {a b : ℕ}

variable (𝕜 a) in
/-- The basis of the exterior algebra of `𝕜^a` by the products of distinct generators. -/
abbrev productBasis :
    Module.Basis (Finset (Fin a)) 𝕜 (ExteriorAlgebra 𝕜 (Fin a → 𝕜)) :=
  (Pi.basisFun 𝕜 (Fin a)).ExteriorAlgebra

/-- The product of smooth functions with values in `𝕜`. -/
theorem mul_contMDiff {f g : M → 𝕜} (hf : ContMDiff I 𝓘(ℝ, 𝕜) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, 𝕜) ∞ g) : ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun x => f x * g x :=
  ContDiff.comp_contMDiff (g := fun z : 𝕜 × 𝕜 => z.1 * z.2) contDiff_mul (hf.prodMk_space hg)

variable (𝕜 I M a) in
/-- The maps to the exterior algebra of `𝕜^a` with smooth coefficients. -/
def algebra : Subalgebra 𝕜 (M → ExteriorAlgebra 𝕜 (Fin a → 𝕜)) where
  carrier := {w | ∀ s, ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun x => (productBasis 𝕜 a).repr (w x) s}
  mul_mem' {f g} hf hg s := by
    have h : ∀ x, (productBasis 𝕜 a).repr ((f * g) x) s = ∑ i, ∑ j,
        (productBasis 𝕜 a).repr (f x) i * (productBasis 𝕜 a).repr (g x) j *
          (productBasis 𝕜 a).repr (productBasis 𝕜 a i * productBasis 𝕜 a j) s := fun x => by
      conv_lhs => rw [Pi.mul_apply, ← (productBasis 𝕜 a).sum_repr (f x),
        ← (productBasis 𝕜 a).sum_repr (g x)]
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        smul_mul_assoc, mul_smul_comm, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h]
    exact contMDiff_finsetSum fun i _ => contMDiff_finsetSum fun j _ =>
      mul_contMDiff (mul_contMDiff (hf i) (hg j)) contMDiff_const
  add_mem' {f g} hf hg s := by
    simp only [Pi.add_apply, map_add, Finsupp.coe_add]
    exact (hf s).add (hg s)
  algebraMap_mem' r s := by
    simpa only [Pi.algebraMap_apply] using contMDiff_const

/-- Maps with smooth coefficients composed with a smooth map. -/
theorem comp_mem {w : M → ExteriorAlgebra 𝕜 (Fin a → 𝕜)}
    (hw : w ∈ algebra 𝕜 I M a) {f : N → M} (hf : ContMDiff J I ∞ f) :
    w ∘ f ∈ algebra 𝕜 J N a := fun s => (hw s).comp hf

/-- A linear form applied to a map with smooth coefficients. -/
theorem contMDiff_apply {w : M → ExteriorAlgebra 𝕜 (Fin a → 𝕜)} (hw : w ∈ algebra 𝕜 I M a)
    (l : ExteriorAlgebra 𝕜 (Fin a → 𝕜) →ₗ[𝕜] 𝕜) : ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun x => l (w x) := by
  have h : ∀ x, l (w x) = ∑ s, (productBasis 𝕜 a).repr (w x) s * l (productBasis 𝕜 a s) :=
    fun x => by
      conv_lhs => rw [← (productBasis 𝕜 a).sum_repr (w x)]
      simp only [map_sum, map_smul, smul_eq_mul]
  simp only [h]
  exact contMDiff_finsetSum fun s _ => mul_contMDiff (hw s) contMDiff_const

/-- A smooth function as a map to the exterior algebra. -/
theorem algebraMap_mem {g : M → 𝕜} (hg : ContMDiff I 𝓘(ℝ, 𝕜) ∞ g) :
    (fun x => algebraMap 𝕜 (ExteriorAlgebra 𝕜 (Fin a → 𝕜)) (g x)) ∈ algebra 𝕜 I M a := fun s => by
  simp only [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_contMDiff hg contMDiff_const

/-- A map with smooth components as a map to the exterior algebra. -/
theorem ι_mem {v : M → Fin a → 𝕜} (hv : ∀ j, ContMDiff I 𝓘(ℝ, 𝕜) ∞ fun x => v x j) :
    (fun x => ExteriorAlgebra.ι 𝕜 (v x)) ∈ algebra 𝕜 I M a := fun s => by
  have h : ∀ x, (productBasis 𝕜 a).repr (ExteriorAlgebra.ι 𝕜 (v x)) s = ∑ j, v x j *
      (productBasis 𝕜 a).repr (ExteriorAlgebra.ι 𝕜 (Pi.single j 1)) s := fun x => by
    conv_lhs => rw [(pi_eq_sum_univ' (v x))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  simp only [h]
  exact contMDiff_finsetSum fun j _ => mul_contMDiff (hv j) contMDiff_const

/-- A smooth family of linear maps, applied to a map with smooth coefficients. -/
theorem map_mem {T : M → (Fin a → 𝕜) →L[𝕜] (Fin b → 𝕜)}
    (hT : ContMDiff I 𝓘(ℝ, (Fin a → 𝕜) →L[𝕜] (Fin b → 𝕜)) ∞ T)
    {w : M → ExteriorAlgebra 𝕜 (Fin a → 𝕜)} (hw : w ∈ algebra 𝕜 I M a) :
    (fun x => ExteriorAlgebra.map (T x).toLinearMap (w x)) ∈ algebra 𝕜 I M b := by
  have key : ∀ z : ExteriorAlgebra 𝕜 (Fin a → 𝕜),
      (fun x => ExteriorAlgebra.map (T x).toLinearMap z) ∈ algebra 𝕜 I M b := fun z => by
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact (algebra 𝕜 I M b).algebraMap_mem r
    | ι v =>
      simp only [ExteriorAlgebra.map_apply_ι]
      exact ι_mem fun j => (((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin b => 𝕜) j).comp
        (ContinuousLinearMap.apply 𝕜 (Fin b → 𝕜) v)).restrictScalars ℝ).contMDiff.comp hT
    | mul u v hu hv =>
      simp only [map_mul]
      exact (algebra 𝕜 I M b).mul_mem hu hv
    | add u v hu hv =>
      simp only [map_add]
      exact (algebra 𝕜 I M b).add_mem hu hv
  have hsum : (fun x => ExteriorAlgebra.map (T x).toLinearMap (w x)) = fun x =>
      ∑ s, (productBasis 𝕜 a).repr (w x) s •
        ExteriorAlgebra.map (T x).toLinearMap (productBasis 𝕜 a s) := funext fun x => by
    conv_lhs => rw [← (productBasis 𝕜 a).sum_repr (w x)]
    simp only [map_sum, map_smul]
  rw [hsum]
  intro t
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  exact contMDiff_finsetSum fun s _ => mul_contMDiff (hw s) (key _ t)

/-- The exterior algebra of a line. -/
theorem exists_eq_algebraMap_add_ι (w : ExteriorAlgebra 𝕜 (Fin 1 → 𝕜)) :
    ∃ c v, w = algebraMap 𝕜 _ c + ExteriorAlgebra.ι 𝕜 v := by
  induction w using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨r, 0, by rw [map_zero, add_zero]⟩
  | ι v => exact ⟨0, v, by rw [map_zero, zero_add]⟩
  | mul u v hu hv =>
    obtain ⟨c, x, rfl⟩ := hu
    obtain ⟨d, y, rfl⟩ := hv
    refine ⟨c * d, c • y + d • x, ?_⟩
    have h : ExteriorAlgebra.ι 𝕜 x * ExteriorAlgebra.ι 𝕜 y = 0 := by
      have e : ∀ z : Fin 1 → 𝕜, z = z 0 • 1 := fun z => funext fun j => by
        rw [Subsingleton.elim j 0]; simp
      rw [e x, e y, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero, smul_zero]
    rw [add_mul, mul_add, mul_add, h, add_zero, ← map_mul, map_add, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def, ← Algebra.commutes d]
    abel
  | add u v hu hv =>
    obtain ⟨c, x, rfl⟩ := hu
    obtain ⟨d, y, rfl⟩ := hv
    exact ⟨c + d, x + y, by rw [map_add, map_add]; abel⟩

/-- The grade involution is the map of exterior algebras of the change of sign. -/
theorem involute_eq_map (w : ExteriorAlgebra 𝕜 (Fin a → 𝕜)) :
    CliffordAlgebra.involute w =
      ExteriorAlgebra.map (-ContinuousLinearMap.id 𝕜 (Fin a → 𝕜)).toLinearMap w := by
  have h : (CliffordAlgebra.involute : ExteriorAlgebra 𝕜 (Fin a → 𝕜) →ₐ[𝕜] _) =
      ExteriorAlgebra.map (-ContinuousLinearMap.id 𝕜 (Fin a → 𝕜)).toLinearMap :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
      refine (CliffordAlgebra.involute_ι v).trans ?_
      refine Eq.trans ?_ (ExteriorAlgebra.map_apply_ι _ v).symm
      exact (map_neg (ExteriorAlgebra.ι 𝕜) v).symm)
  exact DFunLike.congr_fun h w

/-- The grade involution preserves smooth coefficients. -/
theorem involute_mem {w : M → ExteriorAlgebra 𝕜 (Fin a → 𝕜)}
    (hw : w ∈ algebra 𝕜 I M a) :
    (fun x => CliffordAlgebra.involute (w x)) ∈ algebra 𝕜 I M a := by
  simp only [involute_eq_map]
  exact map_mem contMDiff_const hw

/-- A map on a union of open sets is smooth if it is so on each of them. -/
theorem contMDiff_of_cover {ι : Type*} {U : ι → Opens M} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : ↥(iSup U) → G}
    (hf : ∀ i, ContMDiff I 𝓘(ℝ, G) ∞ fun y : U i => f (Opens.inclusion (le_iSup U i) y)) :
    ContMDiff I 𝓘(ℝ, G) ∞ f := fun x => by
  classical
  let f' : M → G := fun x => if h : x ∈ iSup U then f ⟨x, h⟩ else 0
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
  have h1 : f = fun y : ↥(iSup U) => f' y := funext fun y => by simp only [f', dif_pos y.2]
  have h2 : (fun y : U i => f (Opens.inclusion (le_iSup U i) y)) = fun y : U i => f' y :=
    funext fun y => by
      have hy : y.1 ∈ iSup U := le_iSup U i y.2
      simp only [f', dif_pos hy]
  rw [h1]
  refine (contMDiffAt_subtype_iff (f := f')).2 ?_
  have h3 := hf i ⟨x.1, hi⟩
  rw [h2] at h3
  exact (contMDiffAt_subtype_iff (f := f') (x := (⟨x.1, hi⟩ : U i))).1 h3

/-- A map on a union of open sets has smooth coefficients if it does so on each of them. -/
theorem mem_of_cover {ι : Type*} {U : ι → Opens M}
    {w : ↥(iSup U) → ExteriorAlgebra 𝕜 (Fin a → 𝕜)}
    (hw : ∀ i, w ∘ Opens.inclusion (le_iSup U i) ∈ algebra 𝕜 I (U i) a) :
    w ∈ algebra 𝕜 I ↥(iSup U) a := fun s =>
  contMDiff_of_cover fun i => hw i s

end Published5.SmoothExterior
