import Canon.Lemmas.VonNeumann.TracialGNS
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compactness for towers of finite-dimensional bimodules in a tracial representation

Let `D` be the data of a tracial representation, with faithful trace. An operator `y` of the von
Neumann algebra of `D` is approximated, at the trace vector, by its orthogonal projections onto
an increasing sequence of finite-dimensional subspaces `V n` of the algebra. When each `V n` is a
bimodule over a set `S n` of the algebra and `y` commutes with the operators of `S n`, the
projection onto `V n` commutes with `S n` as well, because the trace vector is tracial. A
stability estimate, which bounds the distance from such an element of `V n` to a fixed
finite-dimensional subspace `F` by its distance to the commuting elements of a later `V (n + m₀)`,
then forces `y` to be the operator of an element of `F`. This is the abstract half of Ocneanu's
compactness argument.

## Main results

* `TracialData.vecLinear`: the map from the algebra to the Hilbert space, as a linear map.
* `TracialData.exists_mem_commuting_vec_eq_starProjection`: the projection of `y Ω` onto a
  finite-dimensional bimodule over `S` is the vector of an element commuting with `S`.
* `TracialData.exists_rep_eq_of_stability`: compactness from a stability estimate.
-/

open scoped InnerProductSpace ComplexConjugate ComplexOrder
open Filter Topology

universe u

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀}

/-- The map `a ↦ D.vec a` from the algebra to the Hilbert space, as a linear map. -/
noncomputable def vecLinear (D : TracialData H₀) : D.alg →ₗ[ℂ] D.Space where
  toFun := D.vec
  map_add' := D.vec_add
  map_smul' := D.vec_smul

/-- The linear map `vecLinear` is `vec`. -/
theorem vecLinear_apply (a : D.alg) : D.vecLinear a = D.vec a := rfl

/-- For a faithful trace the vector map is injective. -/
theorem vec_injective (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0) :
    Function.Injective D.vec := by
  intro a b hab
  have h : D.vec (a - b) = 0 := by rw [vec_sub, hab, sub_self]
  exact sub_eq_zero.1 (hfaith _ ((D.vec_eq_zero_iff _).1 h))

/-- Moving a left factor to the other side of the inner product: `⟪v, b ξ⟫ = ⟪b⋆ v, ξ⟫`. -/
theorem inner_vec_mul_left (v b ξ : D.alg) :
    ⟪D.vec v, D.vec (b * ξ)⟫_ℂ = ⟪D.vec (star b * v), D.vec ξ⟫_ℂ := by
  rw [inner_vec, inner_vec, star_mul, star_star, mul_assoc]

/-- Moving a right factor to the other side of the inner product, by the trace property:
`⟪v, ξ b⟫ = ⟪v b⋆, ξ⟫`. -/
theorem inner_vec_mul_right (v b ξ : D.alg) :
    ⟪D.vec v, D.vec (ξ * b)⟫_ℂ = ⟪D.vec (v * star b), D.vec ξ⟫_ℂ := by
  rw [inner_vec, inner_vec, star_mul, star_star, ← mul_assoc, D.tr_mul_comm, ← mul_assoc]

/-- For an operator `y` of the von Neumann algebra that commutes with the operator of `b`, the
vector `y Ω` has the same inner products with `b⋆ v` and with `v b⋆`: both are
`⟪v, y b Ω⟫`. -/
theorem inner_vec_star_mul_apply_Ω {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.vnAlg) {b : D.alg}
    (hb : D.rep b * y = y * D.rep b) (v : D.alg) :
    ⟪D.vec (star b * v), y D.Ω⟫_ℂ = ⟪D.vec (v * star b), y D.Ω⟫_ℂ := by
  have h1 : ⟪D.vec (star b * v), y D.Ω⟫_ℂ = ⟪D.vec v, y (D.vec b)⟫_ℂ := by
    rw [← rep_vec, rep_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, hb,
      mul_apply_eq_comp, rep_Ω]
  have h2 : ⟪D.vec (v * star b), y D.Ω⟫_ℂ = ⟪D.vec v, y (D.vec b)⟫_ℂ := by
    have h3 : D.vec (v * star b) = star (D.rep b * star (D.rep v)) D.Ω := by
      rw [star_mul, star_star, ← rep_star, mul_apply_eq_comp, rep_Ω, rep_vec]
    have h4 := D.isTrace_vnAlg.2.2.1 (D.rep b) (D.rep_mem_vnAlg b) (star (D.rep v) * y)
      (mul_mem (star_mem (D.rep_mem_vnAlg v)) hy)
    simp only at h4
    rw [h3, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      mul_apply_eq_comp]
    calc ⟪D.Ω, D.rep b (star (D.rep v) (y D.Ω))⟫_ℂ
        = ⟪D.Ω, (D.rep b * (star (D.rep v) * y)) D.Ω⟫_ℂ := rfl
      _ = ⟪D.Ω, (star (D.rep v) * y * D.rep b) D.Ω⟫_ℂ := h4
      _ = ⟪D.vec v, y (D.vec b)⟫_ℂ := by
          rw [mul_apply_eq_comp, mul_apply_eq_comp, rep_Ω,
            ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, rep_Ω]
  rw [h1, h2]

/-- **The projection onto a bimodule commutes with the acting set.** Let the trace be faithful,
`S` a set of the algebra closed under adjoints and `V` a finite-dimensional subspace of the
algebra with `S V ⊆ V` and `V S ⊆ V`. If the operator `y` of the von Neumann algebra commutes
with the operators of `S`, the orthogonal projection of `y Ω` onto the vectors of `V` is the
vector of an element `ξ` of `V` that commutes with `S`. -/
theorem exists_mem_commuting_vec_eq_starProjection
    (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0) (S : Set D.alg)
    (hSstar : ∀ b ∈ S, star b ∈ S) (V : Submodule ℂ D.alg) [FiniteDimensional ℂ V]
    (hSV : ∀ b ∈ S, ∀ v ∈ V, b * v ∈ V ∧ v * b ∈ V) {y : D.Space →L[ℂ] D.Space}
    (hy : y ∈ D.vnAlg) (hcomm : ∀ b ∈ S, D.rep b * y = y * D.rep b) :
    ∃ ξ ∈ V, (∀ b ∈ S, b * ξ = ξ * b) ∧
      D.vec ξ = (V.map D.vecLinear).starProjection (y D.Ω) := by
  have hmem := Submodule.starProjection_apply_mem (V.map D.vecLinear) (y D.Ω)
  obtain ⟨ξ, hξV, hξ⟩ := Submodule.mem_map.1 hmem
  rw [vecLinear_apply] at hξ
  have hproj : ∀ v ∈ V, ⟪D.vec v, D.vec ξ⟫_ℂ = ⟪D.vec v, y D.Ω⟫_ℂ := by
    intro v hv
    have h0 := Submodule.starProjection_inner_eq_zero (K := V.map D.vecLinear) (y D.Ω)
      (D.vec v) (Submodule.mem_map_of_mem hv)
    rw [← hξ] at h0
    have h1 : ⟪D.vec v, y D.Ω - D.vec ξ⟫_ℂ = 0 := inner_eq_zero_symm.1 h0
    rw [inner_sub_right, sub_eq_zero] at h1
    exact h1.symm
  refine ⟨ξ, hξV, fun b hb => ?_, hξ⟩
  have hbξ := (hSV b hb ξ hξV).1
  have hξb := (hSV b hb ξ hξV).2
  have hd : b * ξ - ξ * b ∈ V := V.sub_mem hbξ hξb
  have key : ∀ v ∈ V, ⟪D.vec v, D.vec (b * ξ - ξ * b)⟫_ℂ = 0 := by
    intro v hv
    rw [vec_sub, inner_sub_right, inner_vec_mul_left, inner_vec_mul_right,
      hproj _ (hSV _ (hSstar b hb) v hv).1, hproj _ (hSV _ (hSstar b hb) v hv).2,
      inner_vec_star_mul_apply_Ω hy (hcomm b hb), sub_self]
  have hzero : D.vec (b * ξ - ξ * b) = 0 := inner_self_eq_zero.1 (key _ hd)
  have h0 : b * ξ - ξ * b = 0 := hfaith _ ((D.vec_eq_zero_iff _).1 hzero)
  exact sub_eq_zero.1 h0

/-- The orthogonal projection onto a finite-dimensional subspace is at least as close as any
vector of the subspace. -/
theorem norm_sub_starProjection_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E) {w : E} (hw : w ∈ K) :
    ‖x - K.starProjection x‖ ≤ ‖x - w‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K)

/-- **Abstract compactness.** Let the trace of `D` be faithful. Let `S n` be sets of the algebra
closed under adjoints, `V n` an increasing sequence of finite-dimensional subspaces of the
algebra with `S n * V n ⊆ V n` and `V n * S n ⊆ V n`, and `F` a finite-dimensional subspace.
Suppose the stability estimate: an element `ξ` of `V n` commuting with `S n` is as close to `F`,
up to the constant `C`, as it is to any element of `V (n + m₀)` commuting with `S (n + m₀)`, the
distances being measured at the trace vector. Then every operator `y` of the von Neumann algebra
of `D` with `y Ω` in the closure of the vectors of the `V n` that commutes with the operators of
all the `S n` is the operator of an element of `F`.

The orthogonal projections `ξ n` of `y Ω` onto the `V n` commute with `S n` and converge to
`y Ω`; by stability they are at distance at most `C ‖ξ n - ξ (n + m₀)‖` from `F`, and `F` is
closed. -/
theorem exists_rep_eq_of_stability (hfaith : ∀ x : D.alg, D.tr (star x * x) = 0 → x = 0)
    (S : ℕ → Set D.alg) (hSstar : ∀ n, ∀ b ∈ S n, star b ∈ S n)
    (V : ℕ → Submodule ℂ D.alg) (hV : Monotone V) (hVfin : ∀ n, FiniteDimensional ℂ (V n))
    (hSV : ∀ n, ∀ b ∈ S n, ∀ v ∈ V n, b * v ∈ V n ∧ v * b ∈ V n)
    (F : Submodule ℂ D.alg) [FiniteDimensional ℂ F] {C : ℝ} {m₀ : ℕ}
    (hstab : ∀ n, ∀ ξ ∈ V n, (∀ b ∈ S n, b * ξ = ξ * b) →
      ∀ ζ ∈ V (n + m₀), (∀ b ∈ S (n + m₀), b * ζ = ζ * b) →
        ∃ φ ∈ F, ‖D.vec ξ - D.vec φ‖ ≤ C * ‖D.vec ξ - D.vec ζ‖)
    {y : D.Space →L[ℂ] D.Space} (hy : y ∈ D.vnAlg)
    (hyV : y D.Ω ∈ closure (D.vec '' ⋃ n, (V n : Set D.alg)))
    (hcomm : ∀ n, ∀ b ∈ S n, D.rep b * y = y * D.rep b) : ∃ φ ∈ F, y = D.rep φ := by
  -- the projections
  have hex : ∀ n, ∃ ξ ∈ V n, (∀ b ∈ S n, b * ξ = ξ * b) ∧
      D.vec ξ = ((V n).map D.vecLinear).starProjection (y D.Ω) := fun n =>
    haveI := hVfin n
    exists_mem_commuting_vec_eq_starProjection hfaith (S n) (hSstar n) (V n) (hSV n) hy (hcomm n)
  choose ξ hξV hξS hξ using hex
  -- they converge to `y Ω`
  have hlim : Tendsto (fun n => D.vec (ξ n)) atTop (𝓝 (y D.Ω)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨_, ⟨v, hv, rfl⟩, hvε⟩ := Metric.mem_closure_iff.1 hyV ε hε
    obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.1 hv
    refine ⟨n₀, fun n hn => ?_⟩
    have := hVfin n
    have hvn : D.vec v ∈ (V n).map D.vecLinear := Submodule.mem_map_of_mem (hV hn hn₀)
    have h1 := norm_sub_starProjection_le ((V n).map D.vecLinear) (y D.Ω) hvn
    rw [dist_comm, dist_eq_norm, hξ n]
    rw [dist_eq_norm] at hvε
    exact lt_of_le_of_lt h1 hvε
  -- the elements of `F` given by stability
  have hφ : ∀ n, ∃ φ ∈ F, ‖D.vec (ξ n) - D.vec φ‖ ≤ C * ‖D.vec (ξ n) - D.vec (ξ (n + m₀))‖ :=
    fun n => hstab n (ξ n) (hξV n) (hξS n) (ξ (n + m₀)) (hξV (n + m₀)) (hξS (n + m₀))
  choose φ hφF hφ using hφ
  have hshift : Tendsto (fun n => D.vec (ξ (n + m₀))) atTop (𝓝 (y D.Ω)) :=
    hlim.comp (tendsto_add_atTop_nat m₀)
  have hdiff : Tendsto (fun n => C * ‖D.vec (ξ n) - D.vec (ξ (n + m₀))‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => D.vec (ξ n) - D.vec (ξ (n + m₀))) atTop (𝓝 (y D.Ω - y D.Ω)) :=
      hlim.sub hshift
    rw [sub_self] at h1
    have h2 := (h1.norm).const_mul C
    rwa [norm_zero, mul_zero] at h2
  have hφ0 : Tendsto (fun n => D.vec (ξ n) - D.vec (φ n)) atTop (𝓝 0) :=
    squeeze_zero_norm hφ hdiff
  have hφlim : Tendsto (fun n => D.vec (φ n)) atTop (𝓝 (y D.Ω)) := by
    have h1 := hlim.sub hφ0
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    rw [sub_sub_cancel]
  -- `F` is closed
  have hclosed : IsClosed ((F.map D.vecLinear : Submodule ℂ D.Space) : Set D.Space) :=
    Submodule.closed_of_finiteDimensional _
  have hmemF : y D.Ω ∈ F.map D.vecLinear :=
    hclosed.mem_of_tendsto hφlim
      (Filter.Eventually.of_forall fun n => Submodule.mem_map_of_mem (hφF n))
  obtain ⟨φ₀, hφ₀F, hφ₀⟩ := Submodule.mem_map.1 hmemF
  refine ⟨φ₀, hφ₀F, D.eq_of_apply_Ω_eq hy (D.rep_mem_vnAlg φ₀) ?_⟩
  rw [rep_Ω, ← hφ₀, vecLinear_apply]

end TracialData
