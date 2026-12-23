/-
Isomorphisms of all bounded operators onto von Neumann algebras are normal.
-/
import Canon.Lemmas.VonNeumann.VectorSum
import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv

/-!
# Normality of isomorphisms of all bounded operators

Let `θ` be an injective star homomorphism of the bounded operators of a nonzero Hilbert space `H` whose
image is a von Neumann algebra. Then the space is a Hilbert sum of copies of `H` on which `θ` is
the diagonal action, so every vector functional composed with `θ` is the functional of a square
summable family of vectors. Every automorphism of all bounded operators is conjugation by a
unitary, unique up to a phase.

## Main results

* `StarAlgHom.exists_vecSum_eq_inner`: a vector functional composed with `θ`.
* `StarAlgEquiv.exists_unitary_apply_eq_conj`: automorphisms are inner.
* `Unitary.exists_circle_smul_eq_of_conj_eq`: the implementing unitary is unique up to a phase.
-/

open scoped InnerProductSpace
open InnerProductSpace

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

namespace StarAlgHom

variable (θ : (H →L[ℂ] H) →⋆ₐ[ℂ] (K →L[ℂ] K))

/-- The vectors killed by the images of all rank-one operators. -/
private def rankOneKernel : Submodule ℂ K where
  carrier := {v | ∀ h h' : H, θ (rankOne ℂ h h') v = 0}
  add_mem' ha hb h h' := by rw [map_add, ha h h', hb h h', add_zero]
  zero_mem' h h' := map_zero _
  smul_mem' c x hx h h' := by rw [map_smul, hx h h', smul_zero]

/-- An injective star homomorphism with a bicommutant as image kills no vector on all rank-one
operators. -/
private theorem rankOneKernel_eq_bot (hinj : Function.Injective θ) {h₀ : H}
    (h₀0 : θ (rankOne ℂ h₀ h₀) ≠ 0)
    (hθ : ∀ T, T ∈ Set.centralizer (Set.centralizer (Set.range θ)) → T ∈ Set.range θ) :
    rankOneKernel θ = ⊥ := by
  set W := rankOneKernel θ
  have hclosed : IsClosed (W : Set K) := by
    have : (W : Set K) = ⋂ (h : H) (h' : H), {v | θ (rankOne ℂ h h') v = 0} := by
      ext v
      simp [W, rankOneKernel]
    rw [this]
    exact isClosed_iInter fun h => isClosed_iInter fun h' =>
      isClosed_eq (θ (rankOne ℂ h h')).continuous continuous_const
  have : CompleteSpace W := hclosed.completeSpace_coe
  set P := W.starProjection
  have hcomm : ∀ S : Set (K →L[ℂ] K), (∀ a ∈ S, star a ∈ S) → (∀ a ∈ S, ∀ v ∈ W, a v ∈ W) →
      P ∈ Set.centralizer S := by
    intro S hS hW a ha
    have key : ∀ b ∈ S, b * P = P * b * P := fun b hb => ContinuousLinearMap.ext fun v =>
      ((Submodule.starProjection_eq_self_iff).mpr (hW b hb _
        (Submodule.starProjection_apply_mem _ v))).symm
    have hPs : star P = P := isSelfAdjoint_starProjection _
    have h1 := key a ha
    have h3 : P * a = P * a * P := by
      have := congrArg star (key (star a) (hS a ha))
      simpa [star_mul, hPs, mul_assoc] using this
    rw [h1, ← h3]
  have hPθ : P ∈ Set.centralizer (Set.range θ) := hcomm _
    (by rintro _ ⟨a, rfl⟩; exact ⟨star a, map_star θ a⟩) (by
      rintro _ ⟨a, rfl⟩ v hv h h'
      have : rankOne ℂ h h' * a = rankOne ℂ h (star a h') := by
        ext w
        simp [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [← mul_apply_eq_comp, ← map_mul, this]
      exact hv _ _)
  have hPc : P ∈ Set.centralizer (Set.centralizer (Set.range θ)) := by
    refine hcomm _ (fun a ha b hb => ?_) fun b hb v hv h h' => ?_
    · obtain ⟨c, rfl⟩ := hb
      have := congrArg star (ha _ ⟨star c, rfl⟩)
      simpa [star_mul, map_star] using this.symm
    · rw [← mul_apply_eq_comp, hb _ ⟨_, rfl⟩, mul_apply_eq_comp, hv h h', map_zero]
  obtain ⟨x, hx⟩ := hθ P hPc
  have hPp : P * θ (rankOne ℂ h₀ h₀) = 0 := by
    rw [← hPθ _ ⟨_, rfl⟩]
    ext v
    exact Submodule.starProjection_apply_mem W v h₀ h₀
  refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
  by_contra hv0
  -- then `x` is central, hence a nonzero scalar, against `P θ(p₀) = 0`
  have hsc : ∀ a, x * a = a * x := fun a => hinj (by rw [map_mul, map_mul, hx, hPθ _ ⟨a, rfl⟩])
  have hne : h₀ ≠ 0 := fun h => h₀0 (by simp [h])
  obtain ⟨c, hc⟩ : ∃ c : ℂ, x = c • 1 := by
    refine ⟨⟪h₀, x h₀⟫_ℂ / ⟪h₀, h₀⟫_ℂ, ContinuousLinearMap.ext fun h => ?_⟩
    have h1 := congrArg (fun T : H →L[ℂ] H => T h₀) (hsc (rankOne ℂ h h₀))
    simp only [mul_apply_eq_comp, rankOne_apply, map_smul] at h1
    have h2 : ⟪h₀, h₀⟫_ℂ ≠ 0 := fun h => hne (inner_self_eq_zero.1 h)
    rw [smul_apply, one_apply_eq_self, div_eq_inv_mul, ← smul_smul, ← h1, smul_smul,
      inv_mul_cancel₀ h2, one_smul]
  have hPv : P v = v := Submodule.starProjection_eq_self_iff.2 hv
  have hPc' : P = c • 1 := by rw [← hx, hc, map_smul, map_one]
  have hc0 : c ≠ 0 := by
    intro h
    rw [hPc', h, zero_smul] at hPv
    exact hv0 hPv.symm
  rw [hPc', smul_mul_assoc, one_mul] at hPp
  exact h₀0 ((smul_eq_zero.1 hPp).resolve_left hc0)

/-- **Normality.** A vector functional composed with an injective star homomorphism of all bounded
operators onto a von Neumann algebra is the functional of a square-summable family of vectors. -/
theorem exists_vecSum_eq_inner [Nontrivial K] (hinj : Function.Injective θ)
    (hθ : ∀ T, T ∈ Set.centralizer (Set.centralizer (Set.range θ)) → T ∈ Set.range θ) (Θ : K) :
    ∃ (κ : Type v) (ξ : lp (fun _ : κ => H) 2),
      ∀ a, VonNeumannAlgebra.vecSum ξ a = ⟪Θ, θ a Θ⟫_ℂ := by
  classical
  have hnt : Nontrivial H := by
    by_contra hH
    rw [not_nontrivial_iff_subsingleton] at hH
    have h01 : (0 : K →L[ℂ] K) = 1 := by
      rw [← map_zero θ, ← map_one θ]
      exact congrArg θ (Subsingleton.elim _ _)
    obtain ⟨k, hk⟩ := exists_ne (0 : K)
    exact hk (congrArg (fun T : K →L[ℂ] K => T k) h01).symm
  obtain ⟨h₁, hh₁⟩ := exists_ne (0 : H)
  set h₀ : H := ((‖h₁‖ : ℂ))⁻¹ • h₁ with hh₀
  have h₀n : ‖h₀‖ = 1 := norm_smul_inv_norm hh₁
  have hh00 : ⟪h₀, h₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₀n]; norm_num
  set E := θ (rankOne ℂ h₀ h₀) with hEdef
  have hmul : ∀ a b c d : H, θ (rankOne ℂ a b) * θ (rankOne ℂ c d) =
      ⟪b, c⟫_ℂ • θ (rankOne ℂ a d) := fun a b c d => by
    rw [← map_mul, ← map_smul]
    congr 1
    ext w
    simp [smul_smul, mul_comm]
  have hstar : ∀ a b : H, star (θ (rankOne ℂ a b)) = θ (rankOne ℂ b a) := fun a b => by
    rw [← map_star]
    congr 1
    exact (ContinuousLinearMap.star_eq_adjoint _).trans (InnerProductSpace.adjoint_rankOne a b)
  -- the range of `E`
  set F : Submodule ℂ K := LinearMap.eqLocus E.toLinearMap LinearMap.id with hF
  have hFmem : ∀ v, v ∈ F ↔ E v = v := fun v => Iff.rfl
  have : CompleteSpace F :=
    (isClosed_eq E.continuous continuous_id).completeSpace_coe
  obtain ⟨κ, b, -⟩ := exists_hilbertBasis ℂ F
  have hb : ∀ k, E (b k : K) = b k := fun k => (b k).2
  -- the isometries of `H` into `K`
  let Vl : κ → H →ₗ[ℂ] K := fun k =>
    { toFun := fun h => θ (rankOne ℂ h h₀) (b k : K)
      map_add' := fun x y => by rw [map_add]; simp
      map_smul' := fun c x => by simp }
  have hinner : ∀ (k l : κ) (h h' : H), ⟪Vl k h, Vl l h'⟫_ℂ =
      ⟪h, h'⟫_ℂ * ⟪(b k : F), b l⟫_ℂ := fun k l h h' => by
    show ⟪θ (rankOne ℂ h h₀) (b k : K), θ (rankOne ℂ h' h₀) (b l : K)⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hstar,
      ← mul_apply_eq_comp, hmul, smul_apply, ← hEdef, hb, inner_smul_right,
      Submodule.coe_inner]
  have hnorm : ∀ k h, ‖Vl k h‖ = ‖h‖ := fun k h => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ _ _ _ _ h, hinner,
      inner_self_eq_norm_sq_to_K (b k), b.orthonormal.1 k]
    simp
  let V : κ → H →ₗᵢ[ℂ] K := fun k => ⟨Vl k, hnorm k⟩
  have hVortho : OrthogonalFamily ℂ (fun _ : κ => H) V := fun k l hkl h h' => by
    show ⟪Vl k h, Vl l h'⟫_ℂ = 0
    rw [hinner, b.orthonormal.2 hkl, mul_zero]
  have h₀0 : E ≠ 0 := fun hE => by
    have h1 := congrArg (fun T : H →L[ℂ] H => T h₀) (hinj (hE.trans (map_zero θ).symm))
    simp at h1
    simp [h1] at h₀n
  have hdense : ⊤ ≤ (⨆ k, LinearMap.range (V k).toLinearMap).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.le_orthogonal_iff_le_orthogonal]
    intro v hv
    have hvW : v ∈ rankOneKernel θ := by
      intro h h'
      have hEv : θ (rankOne ℂ h₀ h') v = 0 := by
        set w := θ (rankOne ℂ h₀ h') v
        have hw : w ∈ F := by
          rw [hFmem, ← mul_apply_eq_comp, hmul, hh00, one_smul]
        have hz : b.repr ⟨w, hw⟩ = 0 := lp.ext (funext fun k => by
          rw [b.repr_apply_apply, Submodule.coe_inner]
          show ⟪(b k : K), θ (rankOne ℂ h₀ h') v⟫_ℂ = 0
          rw [← hstar, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
          exact (Submodule.mem_orthogonal _ _).1 hv _
            (Submodule.mem_iSup_of_mem k ⟨h', rfl⟩))
        exact congrArg Subtype.val ((map_eq_zero_iff _ b.repr.injective).1 hz)
      have h1 : θ (rankOne ℂ h h') = θ (rankOne ℂ h h₀) * θ (rankOne ℂ h₀ h') := by
        rw [hmul, hh00, one_smul]
      rw [h1, mul_apply_eq_comp, hEv, map_zero]
    rw [rankOneKernel_eq_bot θ hinj h₀0 hθ, Submodule.mem_bot] at hvW
    exact hvW ▸ Submodule.zero_mem _
  have hsum : IsHilbertSum ℂ (fun _ : κ => H) V := IsHilbertSum.mk hVortho hdense
  set U := hsum.linearIsometryEquiv.symm with hU
  refine ⟨κ, U.symm Θ, fun a => ?_⟩
  have hVa : ∀ k h, V k (a h) = θ a (V k h) := fun k h => by
    show θ (rankOne ℂ (a h) h₀) (b k : K) = θ a (θ (rankOne ℂ h h₀) (b k : K))
    rw [← mul_apply_eq_comp, ← map_mul]
    congr 2
    ext w
    simp
  have hint : ∀ w, U (VonNeumannAlgebra.ampApply w a) = θ a (U w) := by
    intro w
    have h1 : HasSum (fun k => lp.single 2 k (w k)) w := lp.hasSum_single (by simp) w
    have h2 : HasSum (fun k => lp.single 2 k (a (w k))) (VonNeumannAlgebra.ampApply w a) := by
      simpa using lp.hasSum_single (E := fun _ : κ => H) (p := 2) (by simp)
        (VonNeumannAlgebra.ampApply w a)
    refine (h2.map U U.continuous).unique ?_
    refine ((h1.map U U.continuous).map (θ a) (θ a).continuous).congr_fun fun k => ?_
    show U (lp.single 2 k (a (w k))) = θ a (U (lp.single 2 k (w k)))
    rw [hU, IsHilbertSum.linearIsometryEquiv_symm_apply_single,
      IsHilbertSum.linearIsometryEquiv_symm_apply_single, hVa]
  rw [VonNeumannAlgebra.vecSum, ← U.inner_map_map, hint, U.apply_symm_apply]

end StarAlgHom

namespace StarAlgEquiv

/-- Every automorphism of all bounded operators is conjugation by a unitary. -/
theorem exists_unitary_apply_eq_conj (f : (K →L[ℂ] K) ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ v : unitary (K →L[ℂ] K), ∀ x, f x = (v : K →L[ℂ] K) * x * star (v : K →L[ℂ] K) := by
  obtain ⟨U, rfl⟩ := StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv f
    (AddMonoidHomClass.isometry_of_norm f (StarAlgEquiv.norm_map f)).continuous
  refine ⟨Unitary.linearIsometryEquiv.symm U, fun x => ?_⟩
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.star_eq_adjoint,
    Unitary.coe_symm_linearIsometryEquiv_apply, LinearIsometryEquiv.adjoint_eq_symm]
  rfl

end StarAlgEquiv

namespace Unitary

/-- Two unitaries with the same conjugation differ by a phase. -/
theorem exists_circle_smul_eq_of_conj_eq {v v' : unitary (K →L[ℂ] K)}
    (h : ∀ x : K →L[ℂ] K, (v : K →L[ℂ] K) * x * star (v : K →L[ℂ] K) =
      (v' : K →L[ℂ] K) * x * star (v' : K →L[ℂ] K)) :
    ∃ z : Circle, (v' : K →L[ℂ] K) = (z : ℂ) • (v : K →L[ℂ] K) := by
  obtain ⟨α, hα⟩ := (conjStarAlgAut_ext_iff' (S := ℂ) v' v).1 (StarAlgEquiv.ext fun x => by
    simp only [conjStarAlgAut_apply]
    exact (h x).symm)
  exact ⟨⟨α.1, mem_sphere_zero_iff_norm.2 (CStarRing.norm_of_mem_unitary α.2)⟩,
    congrArg Subtype.val hα⟩

end Unitary
