/-
Two open orbits of a connected group in an affine subspace of a representation are equal.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.UnipotentPart
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Open orbits in an affine subspace

Let a subspace `s` of the Lie algebra of `G = Spec H` act on a representation and let the tangent
vectors `ξ v`, `ξ` in `s`, be all of a stable subspace `W`.  Then the orbit of `v` under the
connected subgroup that `s` generates contains a nonempty open subset of `v + W`.  As `v + W` is
irreducible, two points of it with this property are in one orbit.

## Main results

* `StatementNotions.exists_pointAct_eq`: the two orbits are equal.
-/

noncomputable section

open HopfAlgebra MvPolynomial SatakeCategory Submodule WithConv

universe u

namespace StatementNotions

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {s : Submodule k (PointDerivation k H)}
  {M : FDComod k H} {W : Submodule k M} {m : ℕ} {l : Fin m → Module.Dual k M}

/-- **An open orbit.** If the tangent vectors of the orbit of `u` take all values under the
coordinates `l`, the coordinates of the orbit contain a nonempty basic open set. -/
theorem exists_forall_eval_ne_zero (v : M) {u : M}
    (hu : ∀ z : Fin m → k, ∃ ξ ∈ s, ∀ i, l i (M.lieAction ξ u) = z i) :
    ∃ c : MvPolynomial (Fin m) k, c ≠ 0 ∧ ∀ z, eval z c ≠ 0 → ∃ g : WithConv (H →ₐ[k] k),
      (∀ a ∈ generatedIdeal s, g.ofConv a = 0) ∧ ∀ i, l i (pointAct M g u - v) = z i := by
  have := isHopfIdeal_generatedIdeal s
  have := connectedSpace_generatedIdeal s
  have := smooth_generatedIdeal s
  have : Algebra.FiniteType k (H ⧸ generatedIdeal s) :=
    .of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
  have := isDomain_of_connectedSpace k (H ⧸ generatedIdeal s)
  let φ : MvPolynomial (Fin m) k →ₐ[k] H ⧸ generatedIdeal s :=
    aeval fun i ↦ Ideal.Quotient.mkₐ k _ (M.coeffMap (l i) u - algebraMap k H (l i v))
  let e : H ⧸ generatedIdeal s →ₐ[k] k := Bialgebra.counitAlgHom k _
  have he (a : H) : e (Ideal.Quotient.mkₐ k _ a) = Coalgebra.counit (R := k) a := rfl
  obtain ⟨c, ⟨y, hy⟩, hc⟩ := OpenOrbit.exists_forall_eq_comp_of_ne_zero_of_derivation φ e
    fun d hd ↦ by
      obtain ⟨ξ, hξ, h1⟩ := hu fun i ↦ d (X i)
      let δ : H ⧸ generatedIdeal s →ₗ[k] k :=
        ((generatedIdeal s).restrictScalars k).liftQ (PointDerivation.toForm k H ξ)
          fun a ha ↦ toForm_eq_zero_of_mem_generatedIdeal s ha hξ
      have hδ (a : H) : δ (Ideal.Quotient.mkₐ k _ a) = PointDerivation.toForm k H ξ a := rfl
      have hδ' (b b') : δ (b * b') = e b * δ b' + e b' * δ b := by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
        obtain ⟨a', rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b'
        rw [← map_mul, hδ, hδ, hδ, he, he, PointDerivation.toForm_mul]
        ring
      have h2 (i) : δ (φ (X i)) = d (X i) := by
        rw [show φ (X i) = _ from aeval_X _ i, hδ, map_sub, Algebra.algebraMap_eq_smul_one,
          map_smul, PointDerivation.toForm_one, smul_zero, sub_zero, ← h1]
        exact (FDComod.apply_act M (l i) _ u).symm
      refine ⟨δ, hδ', fun p ↦ ?_⟩
      have hd1 : d 1 = 0 := by simpa using hd 1 1
      have hδ1 : δ 1 = 0 := by simpa using hδ' 1 1
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hδ1,
          Algebra.algebraMap_eq_smul_one, map_smul, hd1]
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p i hp => rw [map_mul, hδ', hd, hp, h2]
  refine ⟨c, fun h ↦ hy (by rw [h, map_zero]), fun z hz ↦ ?_⟩
  obtain ⟨h, hh⟩ := hc (aeval z) hz
  refine ⟨toConv (h.comp (Ideal.Quotient.mkₐ k _)), fun a ha ↦ ?_, fun i ↦ ?_⟩
  · exact (congrArg h (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans (map_zero h)
  · have h1 := DFunLike.congr_fun hh (X i)
    rw [aeval_X, AlgHom.comp_apply, show φ (X i) = _ from aeval_X _ i, map_sub, map_sub,
      AlgHom.commutes, AlgHom.commutes] at h1
    rw [map_sub, h1]
    exact congrArg (· - _) (FDComod.apply_act M (l i) _ u)

/-- **Two open orbits in an affine subspace are equal.** -/
theorem exists_pointAct_eq {v v' : M} (hs : ∀ ξ ∈ s, ∀ w ∈ W, M.lieAction ξ w ∈ W)
    (hsv : ∀ ξ ∈ s, M.lieAction ξ v ∈ W) (hv : ∀ w ∈ W, ∃ ξ ∈ s, M.lieAction ξ v = w)
    (hv' : ∀ w ∈ W, ∃ ξ ∈ s, M.lieAction ξ v' = w) (hvv' : v' - v ∈ W) :
    ∃ g : WithConv (H →ₐ[k] k), pointAct M g v = v' := by
  let b := Module.finBasis k W
  obtain ⟨π, hπ⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hπ' (w : W) : π w = w := LinearMap.congr_fun hπ w
  let l (i) : Module.Dual k M := b.coord i ∘ₗ π
  have hl (w : W) (i) : l i w = b.equivFun w i := congrArg (b.coord i) (hπ' w)
  have hsurj {u : M} (hu : ∀ w ∈ W, ∃ ξ ∈ s, M.lieAction ξ u = w) (z : Fin _ → k) :
      ∃ ξ ∈ s, ∀ i, l i (M.lieAction ξ u) = z i := by
    obtain ⟨ξ, hξ, h⟩ := hu _ (b.equivFun.symm z).2
    exact ⟨ξ, hξ, fun i ↦ by rw [h, hl, b.equivFun.apply_symm_apply]⟩
  obtain ⟨c, hc, h⟩ := exists_forall_eval_ne_zero v (hsurj hv)
  obtain ⟨c', hc', h'⟩ := exists_forall_eval_ne_zero v (hsurj hv')
  obtain ⟨z, hz⟩ : ∃ z, eval z (c * c') ≠ 0 := by
    by_contra! h0
    exact mul_ne_zero hc hc' (MvPolynomial.funext fun z ↦ (h0 z).trans (map_zero _).symm)
  rw [map_mul, mul_ne_zero_iff] at hz
  obtain ⟨g, hg, hgz⟩ := h z hz.1
  obtain ⟨g', hg', hgz'⟩ := h' z hz.2
  have hmem {g : WithConv (H →ₐ[k] k)} (hg : ∀ a ∈ generatedIdeal s, g.ofConv a = 0) {u : M}
      (hu : u - v ∈ W) : pointAct M g u - v ∈ W := by
    have h1 := FDComod.act_sub_smul_mem_of_generatedIdeal (M := M) (W := k ∙ v ⊔ W) le_sup_right
      (fun ξ hξ x hx ↦ ?_) g.ofConv.toLinearMap hg (v := u)
      (sub_add_cancel u v ▸ add_mem (mem_sup_right hu) (mem_sup_left (mem_span_singleton_self v)))
    · rw [AlgHom.toLinearMap_apply, map_one, one_smul] at h1
      exact sub_add_sub_cancel (pointAct M g u) u v ▸ add_mem h1 hu
    · obtain ⟨_, hy, w, hw, rfl⟩ := mem_sup.1 hx
      obtain ⟨r, rfl⟩ := mem_span_singleton.1 hy
      rw [map_add, map_smul]
      exact add_mem (W.smul_mem r (hsv ξ hξ)) (hs ξ hξ w hw)
  have heq : pointAct M g v - v = pointAct M g' v' - v := congrArg Subtype.val
    (a₁ := (⟨_, hmem hg (by simp)⟩ : W)) (a₂ := ⟨_, hmem hg' hvv'⟩)
    (b.equivFun.injective (_root_.funext fun i ↦ by rw [← hl, ← hl, hgz, hgz']))
  refine ⟨g'⁻¹ * g, ?_⟩
  rw [map_mul, Module.End.mul_apply, sub_left_injective heq, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

end StatementNotions
