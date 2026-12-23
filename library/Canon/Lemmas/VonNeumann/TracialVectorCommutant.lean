/-
Factors and relative commutants in the tracial data of a trace vector, from central vectors.
-/
import Canon.Lemmas.VonNeumann.TracialVectorData
import Canon.Subfactor.RelativeCommutant

/-!
# Central vectors in the tracial data of a trace vector

For a star-algebra `A` of bounded operators on a Hilbert space `K` with a trace vector `Ω`, the
Gelfand–Naimark–Segal space of `TracialData.ofVector A Ω` maps isometrically into `K`, the
vector of `a` going to `a Ω`.  Criteria for the von Neumann algebras of star-subalgebras of `A`
can therefore be checked on vectors of `K`: such an algebra is a factor when its central
vectors are multiples of `Ω`, and the relative commutant of two of them is the image of a
star-subalgebra `C` when the central vectors are of the form `c Ω` with `c` in `C`.

## Main results

* `TracialData.exists_linearIsometry_ofVector`: the isometry into `K`.
* `TracialData.isFactor_subAlg_ofVector`: the factor criterion on vectors of `K`.
* `TracialData.mem_relativeCommutant_subAlg_ofVector_iff`: the relative commutant.
-/

open scoped InnerProductSpace

universe u

namespace TracialData

variable {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (A : StarSubalgebra ℂ (K →L[ℂ] K)) (Ω : K) (hΩ : ‖Ω‖ = 1)
  (htr : ∀ a ∈ A, ∀ b ∈ A, ⟪Ω, (a * b) Ω⟫_ℂ = ⟪Ω, (b * a) Ω⟫_ℂ)

/-- The star-subalgebra of the algebra `A` of the elements that lie in `B`. -/
noncomputable def restrict (B : StarSubalgebra ℂ (K →L[ℂ] K)) : StarSubalgebra ℂ A :=
  B.comap A.subtype

/-- The vector of `a` in the Gelfand–Naimark–Segal space of a trace vector has the norm of
`a Ω`. -/
theorem norm_vec_ofVector (a : (ofVector A Ω hΩ htr).alg) :
    ‖(ofVector A Ω hΩ htr).vec a‖ = ‖(a : K →L[ℂ] K) Ω‖ := by
  have h := (ofVector A Ω hΩ htr).norm_vec_sq a
  have h1 : ((ofVector A Ω hΩ htr).tr (star a * a)).re = ‖(a : K →L[ℂ] K) Ω‖ ^ 2 := by
    show (⟪Ω, (star (a : K →L[ℂ] K) * (a : K →L[ℂ] K)) Ω⟫_ℂ).re = _
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- The Gelfand–Naimark–Segal space of a trace vector maps isometrically into the Hilbert
space, the vector of `a` going to `a Ω`, and the map intertwines the representation with the
action of the algebra. -/
theorem exists_linearIsometry_ofVector :
    ∃ W : (ofVector A Ω hΩ htr).Space →ₗᵢ[ℂ] K,
      (∀ a : (ofVector A Ω hΩ htr).alg, W ((ofVector A Ω hΩ htr).vec a) = (a : K →L[ℂ] K) Ω) ∧
      ∀ (a : (ofVector A Ω hΩ htr).alg) (ξ : (ofVector A Ω hΩ htr).Space),
        W ((ofVector A Ω hΩ htr).rep a ξ) = (a : K →L[ℂ] K) (W ξ) := by
  let f : (ofVector A Ω hΩ htr).Pre →ₗ[ℂ] K :=
    { toFun := fun x => ((ofVector A Ω hΩ htr).ofPre x : K →L[ℂ] K) Ω
      map_add' := fun x y => add_apply _ _ Ω
      map_smul' := fun c x => smul_apply _ c Ω }
  let e : (ofVector A Ω hΩ htr).Pre →ₗ[ℂ] (ofVector A Ω hΩ htr).Space :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := (ofVector A Ω hΩ htr).Pre)).toLinearMap
  have hdense : DenseRange e := (ofVector A Ω hΩ htr).denseRange_vec
  have hnorm : ∀ x : (ofVector A Ω hΩ htr).Pre, ‖f x‖ ≤ 1 * ‖e x‖ := fun x =>
    (one_mul ‖e x‖).symm ▸ (norm_vec_ofVector A Ω hΩ htr ((ofVector A Ω hΩ htr).ofPre x)).ge
  have hW : ∀ a : (ofVector A Ω hΩ htr).alg,
      f.extendOfNorm e ((ofVector A Ω hΩ htr).vec a) = (a : K →L[ℂ] K) Ω := fun a =>
    LinearMap.extendOfNorm_eq hdense ⟨1, hnorm⟩ ((ofVector A Ω hΩ htr).toPre a)
  have hiso : ∀ ξ : (ofVector A Ω hΩ htr).Space, ‖f.extendOfNorm e ξ‖ = ‖ξ‖ := fun ξ =>
    (ofVector A Ω hΩ htr).denseRange_vec.induction_on ξ
      (isClosed_eq (by fun_prop) continuous_norm)
      (fun a => by rw [hW, norm_vec_ofVector])
  refine ⟨⟨(f.extendOfNorm e).toLinearMap, hiso⟩, hW, fun a ξ => ?_⟩
  refine (ofVector A Ω hΩ htr).denseRange_vec.induction_on ξ
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun b => ?_)
  show f.extendOfNorm e ((ofVector A Ω hΩ htr).rep a ((ofVector A Ω hΩ htr).vec b))
    = (a : K →L[ℂ] K) (f.extendOfNorm e ((ofVector A Ω hΩ htr).vec b))
  rw [rep_vec, hW, hW]
  rfl

/-- An isometry of the Gelfand–Naimark–Segal space into the Hilbert space sending the vector of
`a` to `a Ω` sends a vector in the closure of the vectors of `B₁` that is central for `B₀` and
`B₁` to a vector in the closure of `B₁ Ω` that is central in the Hilbert space. -/
theorem central_map_ofVector {B₀ B₁ : StarSubalgebra ℂ (K →L[ℂ] K)} (hB₀ : B₀ ≤ A)
    (hB₁ : B₁ ≤ A) (W : (ofVector A Ω hΩ htr).Space →ₗᵢ[ℂ] K)
    (hW : ∀ a : (ofVector A Ω hΩ htr).alg,
      W ((ofVector A Ω hΩ htr).vec a) = (a : K →L[ℂ] K) Ω)
    {ζ : (ofVector A Ω hΩ htr).Space}
    (hζ : ζ ∈ closure ((ofVector A Ω hΩ htr).vec '' (restrict A B₁ : Set A)))
    (hc : ∀ a ∈ restrict A B₀, ∀ b ∈ restrict A B₁,
      ⟪ζ, (ofVector A Ω hΩ htr).vec (a * b)⟫_ℂ = ⟪ζ, (ofVector A Ω hΩ htr).vec (b * a)⟫_ℂ) :
    W ζ ∈ closure {η : K | ∃ b ∈ B₁, η = b Ω} ∧
      ∀ a ∈ B₀, ∀ b ∈ B₁, ⟪W ζ, (a * b) Ω⟫_ℂ = ⟪W ζ, (b * a) Ω⟫_ℂ := by
  constructor
  · refine closure_mono ?_ (image_closure_subset_closure_image W.continuous ⟨ζ, hζ, rfl⟩)
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, hW b⟩
  · intro a ha b hb
    have h1 : ∀ c : (ofVector A Ω hΩ htr).alg,
        ⟪W ζ, (c : K →L[ℂ] K) Ω⟫_ℂ = ⟪ζ, (ofVector A Ω hΩ htr).vec c⟫_ℂ := fun c => by
      rw [← hW, W.inner_map_map]
    exact (h1 ⟨a * b, mul_mem (hB₀ ha) (hB₁ hb)⟩).trans ((hc ⟨a, hB₀ ha⟩ ha ⟨b, hB₁ hb⟩ hb).trans
      (h1 ⟨b * a, mul_mem (hB₁ hb) (hB₀ ha)⟩).symm)

/-- For an operator `z` of the von Neumann algebra of tracial data whose adjoint commutes with
the operator of `a`, the vector `z Ω` has the same inner products with the vectors of `a b` and
of `b a`. -/
theorem inner_apply_Ω_vec_mul_comm {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
    [CompleteSpace H₀] {D : TracialData H₀} {z : D.Space →L[ℂ] D.Space} (hz : z ∈ D.vnAlg)
    {a b : D.alg} (hcomm : D.rep a * star z = star z * D.rep a) :
    ⟪z D.Ω, D.vec (a * b)⟫_ℂ = ⟪z D.Ω, D.vec (b * a)⟫_ℂ := by
  have hkey : ∀ c : D.alg, ⟪z D.Ω, D.vec c⟫_ℂ = ⟪D.Ω, (star z * D.rep c) D.Ω⟫_ℂ := by
    intro c
    rw [mul_apply_eq_comp, rep_Ω, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have h1 : ⟪D.Ω, (D.rep a * (star z * D.rep b)) D.Ω⟫_ℂ
      = ⟪D.Ω, (star z * D.rep b * D.rep a) D.Ω⟫_ℂ :=
    D.isTrace_vnAlg.mul_comm (D.rep_mem_vnAlg a) (mul_mem (star_mem hz) (D.rep_mem_vnAlg b))
  rw [hkey, hkey, rep_mul, rep_mul, ← mul_assoc, ← mul_assoc, ← hcomm, mul_assoc]
  exact h1

/-- **Factor criterion on vectors of the Hilbert space.** Let `B ≤ A`. If every vector `ζ` in
the closure of `B Ω` with `⟪ζ, a b Ω⟫ = ⟪ζ, b a Ω⟫` for `a`, `b` in `B` is a multiple of `Ω`,
then the von Neumann algebra of `B` in the Gelfand–Naimark–Segal representation is a factor. -/
theorem isFactor_subAlg_ofVector {B : StarSubalgebra ℂ (K →L[ℂ] K)} (hB : B ≤ A)
    (h : ∀ ζ : K, ζ ∈ closure {η : K | ∃ b ∈ B, η = b Ω} →
      (∀ a ∈ B, ∀ b ∈ B, ⟪ζ, (a * b) Ω⟫_ℂ = ⟪ζ, (b * a) Ω⟫_ℂ) → ∃ κ : ℂ, ζ = κ • Ω) :
    ((ofVector A Ω hΩ htr).subAlg (restrict A B)).IsFactorB := by
  obtain ⟨W, hW, -⟩ := exists_linearIsometry_ofVector A Ω hΩ htr
  refine isFactor_subAlg (D := ofVector A Ω hΩ htr) (restrict A B) (fun ζ hζ hcentral => ?_)
  obtain ⟨hmem, hc⟩ := central_map_ofVector A Ω hΩ htr hB hB W hW hζ hcentral
  obtain ⟨κ, hκ⟩ := h (W ζ) hmem hc
  refine ⟨κ, W.injective ?_⟩
  rw [hκ, map_smul, TracialData.Ω, hW]
  rfl

/-- **Relative commutants from central vectors.** Let `B₀`, `B₁` and `C ≤ B₁` be
star-subalgebras contained in `A` such that `C` commutes with `B₀` and every vector `ζ` in the
closure of `B₁ Ω` with `⟪ζ, a b Ω⟫ = ⟪ζ, b a Ω⟫` for `a` in `B₀` and `b` in `B₁` is of the form
`c Ω` with `c` in `C`. Then the relative commutant of the von Neumann algebra of `B₀` in that of
`B₁` is the image of `C` under the Gelfand–Naimark–Segal representation. -/
theorem mem_relativeCommutant_subAlg_ofVector_iff {B₀ B₁ C : StarSubalgebra ℂ (K →L[ℂ] K)}
    (hB₀ : B₀ ≤ A) (hB₁ : B₁ ≤ A) (hC : C ≤ B₁) (hcomm : ∀ c ∈ C, ∀ a ∈ B₀, c * a = a * c)
    (h : ∀ ζ : K, ζ ∈ closure {η : K | ∃ b ∈ B₁, η = b Ω} →
      (∀ a ∈ B₀, ∀ b ∈ B₁, ⟪ζ, (a * b) Ω⟫_ℂ = ⟪ζ, (b * a) Ω⟫_ℂ) → ∃ c ∈ C, ζ = c Ω)
    (z : (ofVector A Ω hΩ htr).Space →L[ℂ] (ofVector A Ω hΩ htr).Space) :
    z ∈ Subfactor.relativeCommutant
        ((ofVector A Ω hΩ htr).subAlg (restrict A B₀)).toStarSubalgebra
        ((ofVector A Ω hΩ htr).subAlg (restrict A B₁)).toStarSubalgebra ↔
      ∃ c : (ofVector A Ω hΩ htr).alg, (c : K →L[ℂ] K) ∈ C ∧ z = (ofVector A Ω hΩ htr).rep c := by
  obtain ⟨W, hW, -⟩ := exists_linearIsometry_ofVector A Ω hΩ htr
  constructor
  · intro hz
    obtain ⟨hz₀, hz₁⟩ := StarSubalgebra.mem_inf.mp hz
    have hz₁' : z ∈ (ofVector A Ω hΩ htr).subAlg (restrict A B₁) := hz₁
    have hzM : z ∈ (ofVector A Ω hΩ htr).vnAlg := subAlg_le_vnAlg _ hz₁'
    have hcentral : ∀ a ∈ restrict A B₀, ∀ b ∈ restrict A B₁,
        ⟪z (ofVector A Ω hΩ htr).Ω, (ofVector A Ω hΩ htr).vec (a * b)⟫_ℂ
          = ⟪z (ofVector A Ω hΩ htr).Ω, (ofVector A Ω hΩ htr).vec (b * a)⟫_ℂ := by
      intro a ha b _
      refine inner_apply_Ω_vec_mul_comm hzM ?_
      have h1 := ((StarSubalgebra.mem_centralizer_iff ℂ).mp hz₀ ((ofVector A Ω hΩ htr).rep a)
        (rep_mem_subAlg ha)).2
      have h2 := congrArg star h1
      rw [star_mul, star_mul, star_star] at h2
      exact h2.symm
    obtain ⟨hmem, hc⟩ := central_map_ofVector A Ω hΩ htr hB₀ hB₁ W hW
      (apply_Ω_mem_closure hz₁') hcentral
    obtain ⟨c, hcC, hc'⟩ := h (W (z (ofVector A Ω hΩ htr).Ω)) hmem hc
    refine ⟨⟨c, hB₁ (hC hcC)⟩, hcC, (ofVector A Ω hΩ htr).eq_of_apply_Ω_eq hzM
      ((ofVector A Ω hΩ htr).rep_mem_vnAlg _) (W.injective ?_)⟩
    rw [hc', rep_Ω, hW]
  · rintro ⟨c, hcC, rfl⟩
    have key : ∀ g ∈ (ofVector A Ω hΩ htr).subAlg (restrict A B₀),
        g * (ofVector A Ω hΩ htr).rep c = (ofVector A Ω hΩ htr).rep c * g := by
      intro g hg
      refine (VonNeumannAlgebra.mem_bicommutant_iff.mp hg ((ofVector A Ω hΩ htr).rep c)
        (fun x hx => ?_)).symm
      obtain ⟨a, ha, rfl⟩ := StarSubalgebra.mem_map.mp hx
      rw [repHom_apply, ← rep_mul, ← rep_mul]
      exact congrArg _ (Subtype.ext (hcomm c hcC a ha).symm)
    exact StarSubalgebra.mem_inf.mpr ⟨(StarSubalgebra.mem_centralizer_iff ℂ).mpr
      (fun g hg => ⟨key g hg, key (star g) (star_mem (show g ∈ _ from hg))⟩),
      rep_mem_subAlg (hC hcC)⟩

end TracialData
