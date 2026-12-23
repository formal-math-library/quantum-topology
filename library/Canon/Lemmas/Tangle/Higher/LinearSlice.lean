import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Bordism.Higher.PBordSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Open parts of affine subspaces as submanifolds

A set that, near a point, is an affine subspace given as a fibre of a surjective continuous linear
map `L` onto a space of dimension `c` has a local equation with values in `ℝ^c` at that point,
whose derivative has the same kernel as `L`.  Consequently the tangent space is the kernel of `L`,
and submersivity of a linear map on the set is a statement of linear algebra.  The slices of a
family of open boxes are open sets of this kind.
-/

open scoped ContDiff

namespace HigherTangle

open HigherBord

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- If, in an open set `U` containing `x`, the set `M` is the fibre over `y₀` of a surjective
continuous linear map `L` onto a space of dimension `c`, then `M` has a local equation with values
in `ℝ^c` at `x` whose derivative at `x` has the kernel of `L`. -/
theorem exists_isLocalEquation_of_linear {c : ℕ} (hc : Module.finrank ℝ G = c) (L : E →L[ℝ] G)
    (hL : Function.Surjective L) (y₀ : G) {M U : Set E} (hU : IsOpen U)
    (hM : M ∩ U = {z | L z = y₀} ∩ U) {x : E} (hx : x ∈ U) :
    ∃ F : E → Fin c → ℝ, IsLocalEquation M x F ∧ ∀ v, fderiv ℝ F x v = 0 ↔ L v = 0 := by
  have hfin : Module.finrank ℝ G = Module.finrank ℝ (Fin c → ℝ) := by simp [hc]
  let φ : G ≃L[ℝ] (Fin c → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  let A : E →L[ℝ] (Fin c → ℝ) := (φ : G →L[ℝ] (Fin c → ℝ)).comp L
  have hF : ∀ z, HasFDerivAt (fun z => A z - φ y₀) A z := fun z => A.hasFDerivAt.sub_const _
  have hd : fderiv ℝ (fun z => A z - φ y₀) x = A := (hF x).fderiv
  refine ⟨fun z => A z - φ y₀, ⟨A.contDiff.sub contDiff_const, ?_, U, hU, hx, ?_⟩, fun v => ?_⟩
  · rw [hd]
    exact φ.surjective.comp hL
  · rw [hM]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
      and_congr_left_iff]
    intro _
    change L z = y₀ ↔ φ (L z) - φ y₀ = 0
    rw [sub_eq_zero, φ.injective.eq_iff]
  · rw [hd]
    change φ (L v) = 0 ↔ L v = 0
    exact φ.map_eq_zero_iff

/-- A linear map `p` is submersive onto `T` on an open part of a fibre of a surjective linear map
`L`, at one of its points, as soon as it maps the vectors killed by `L` into `T` and every vector
of `T` is the image under `p` of such a vector. -/
theorem isSubmersiveOnAt_of_linear {c d : ℕ} (hc : Module.finrank ℝ G = c)
    (hcd : c + d = Module.finrank ℝ E) (L : E →L[ℝ] G) (hL : Function.Surjective L) (y₀ : G)
    {M U : Set E} (hU : IsOpen U) (hM : M ∩ U = {z | L z = y₀} ∩ U) {x : E} (hx : x ∈ U)
    {G' : Type*} [AddCommGroup G'] [Module ℝ G'] (p : E →ₗ[ℝ] G') (T : Submodule ℝ G')
    (hxM : x ∈ M) (hmaps : ∀ v : E, L v = 0 → p v ∈ T)
    (hT : ∀ w ∈ T, ∃ v : E, L v = 0 ∧ p v = w) : IsSubmersiveOnAt d M p T x := by
  obtain ⟨F, hF, hker⟩ := exists_isLocalEquation_of_linear hc L hL y₀ hU hM hx
  refine ⟨hxM, c, F, hcd, hF, fun v hv => hmaps v ((hker v).mp hv), fun w hw => ?_⟩
  obtain ⟨v, hv, hpv⟩ := hT w hw
  exact ⟨v, (hker v).mpr hv, hpv⟩

/-- The tangent space of an open part of a fibre of a surjective linear map `L` is the kernel
of `L`. -/
theorem tangentSpace_eq_ker_of_linear [CompleteSpace E] (L : E →L[ℝ] G)
    (hL : Function.Surjective L) (y₀ : G) {M U : Set E} (hU : IsOpen U)
    (hM : M ∩ U = {z | L z = y₀} ∩ U) {x : E} (hx : x ∈ U) (hxM : x ∈ M) :
    tangentSpace M x = LinearMap.ker (L : E →ₗ[ℝ] G) := by
  obtain ⟨F, hF, hker⟩ := exists_isLocalEquation_of_linear rfl L hL y₀ hU hM hx
  rw [tangentSpace_eq_ker hF hxM]
  ext v
  simpa using hker v

/-- The slice at a parameter `s` of a family of open boxes is an open subset of Euclidean
space. -/
theorem isOpen_setOf_mem_boxFamily (r : ℕ) {d l : ℕ} {k : Fin d → ℕ}
    (I : ∀ i : Fin d, IntSimplex (k i) l) (s : ExtSimplex l) :
    IsOpen {v : EuclideanSpace ℝ (Fin r ⊕ Fin d) | (fun j => v (Sum.inr j), s) ∈ boxFamily I} := by
  have h : {v : EuclideanSpace ℝ (Fin r ⊕ Fin d) | (fun j => v (Sum.inr j), s) ∈ boxFamily I} =
      ⋂ i : Fin d,
        {v | (I i).a 0 s < v (Sum.inr i) ∧ v (Sum.inr i) < (I i).b (Fin.last (k i)) s} := by
    ext v
    simp [boxFamily]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  have hc : Continuous fun v : EuclideanSpace ℝ (Fin r ⊕ Fin d) => v (Sum.inr i) := by fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

end HigherTangle
