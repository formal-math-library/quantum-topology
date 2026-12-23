/-
The pieces of the inverse of an injective map with boundedly many pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Lemmas.LowDimensionalTopology.Tower.Subdivision
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Inverses of maps with boundedly many pieces

A map with `K` pieces on a union of `l` convex sets, continuous on each of them and injective, is
affine on each of at most `l * 3 ^ (w * K ^ 2)` convex cells, `w` the dimension of the target.  An
affine map that is injective on a convex set has an affine left inverse there, so the inverse has
as many pieces.

## Main results

* `LowDimensionalTopology.Tower.exists_affine_leftInverse`: the left inverse on a convex set.
* `LowDimensionalTopology.Tower.HasPiecesOn.invFunOn`: **the pieces of the inverse**.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- An affine map injective on a convex set has an affine left inverse on it. -/
theorem exists_affine_leftInverse {Z : Set V} (hZ : Convex ℝ Z) (A : V →ᵃ[ℝ] W)
    (hA : InjOn A Z) : ∃ B : W →ᵃ[ℝ] V, ∀ x ∈ Z, B (A x) = x := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨AffineMap.const ℝ W 0, fun x hx => hx.elim⟩
  -- the differences of the points of a convex set, scaled, are a subspace
  let U : Submodule ℝ V :=
    { carrier := {w | ∃ r : ℝ, ∃ a ∈ Z, ∃ b ∈ Z, 0 ≤ r ∧ w = r • (a - b)}
      zero_mem' := ⟨0, z, hz, z, hz, le_rfl, (zero_smul ℝ _).symm⟩
      add_mem' := by
        rintro _ _ ⟨r, a, ha, b, hb, hr, rfl⟩ ⟨s, a', ha', b', hb', hs, rfl⟩
        rcases (add_nonneg hr hs).eq_or_lt with h0 | h0
        · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hr hs).1 h0.symm
          exact ⟨0, z, hz, z, hz, le_rfl, by simp⟩
        have hmix : ∀ {p q}, p ∈ Z → q ∈ Z → (r / (r + s)) • p + (s / (r + s)) • q ∈ Z :=
          fun hp hq => hZ hp hq (by positivity) (by positivity) (by field_simp)
        refine ⟨r + s, _, hmix ha ha', _, hmix hb hb', h0.le, ?_⟩
        simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']
        abel
      smul_mem' := by
        rintro c _ ⟨r, a, ha, b, hb, hr, rfl⟩
        rcases le_total 0 c with hc | hc
        · exact ⟨c * r, a, ha, b, hb, mul_nonneg hc hr, smul_smul _ _ _⟩
        · refine ⟨-c * r, b, hb, a, ha, mul_nonneg (neg_nonneg.2 hc) hr, ?_⟩
          rw [smul_smul, ← neg_sub a b, smul_neg, neg_mul, neg_smul, neg_neg] }
  have hker : LinearMap.ker (A.linear ∘ₗ U.subtype) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 ?_
    rintro ⟨w, r, a, ha, b, hb, hr, rfl⟩ h
    have h' : A.linear (r • (a - b)) = 0 := h
    rcases hr.eq_or_lt with rfl | hr
    · exact Subtype.ext (zero_smul ℝ _)
    · rw [map_smul, smul_eq_zero, or_iff_right hr.ne', ← vsub_eq_sub,
        AffineMap.linearMap_vsub, vsub_eq_sub, sub_eq_zero] at h'
      exact Subtype.ext (by simp [hA ha hb h'])
  obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  refine ⟨AffineMap.const ℝ W z + (U.subtype ∘ₗ G).toAffineMap.comp
    (AffineMap.id ℝ W - AffineMap.const ℝ W (A z)), fun x hx => ?_⟩
  have hmem : x - z ∈ U := ⟨1, x, hx, z, hz, zero_le_one, (one_smul ℝ _).symm⟩
  have hGx : G (A.linear (x - z)) = ⟨x - z, hmem⟩ := LinearMap.congr_fun hG ⟨x - z, hmem⟩
  have hAx : A x - A z = A.linear (x - z) := (A.linearMap_vsub x z).symm
  show z + (G (A x - A z) : V) = x
  rw [hAx, hGx]
  exact add_sub_cancel z x

/-- **The pieces of the inverse.**  A map with `K` pieces that is injective on a union of `l` convex
sets and continuous on each of them has an inverse with `l * 3 ^ (w * K ^ 2)` pieces on the image,
`w` the dimension of the target. -/
theorem HasPiecesOn.invFunOn [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Nonempty V]
    {l K : ℕ} {P : Fin l → Set V} {f : V → W} (hP : ∀ i, Convex ℝ (P i))
    (hf : HasPiecesOn K f (⋃ i, P i)) (hc : ∀ i, ContinuousOn f (P i))
    (hinj : InjOn f (⋃ i, P i)) :
    HasPiecesOn (l * 3 ^ (Module.finrank ℝ W * K ^ 2)) (Function.invFunOn f (⋃ i, P i))
      (f '' ⋃ i, P i) := by
  classical
  obtain ⟨ψ, hψ⟩ := hf.exists_functions
  let cell : Fin l × (Fin (Module.finrank ℝ W * K ^ 2) → SignType) → Set V :=
    fun p => {x ∈ P p.1 | signsAt ψ x = p.2}
  have hcell : ∀ p, ∃ B : W →ᵃ[ℝ] V, ∀ x ∈ cell p, B (f x) = x := by
    intro p
    rcases (cell p).eq_empty_or_nonempty with h | hne
    · exact ⟨AffineMap.const ℝ W 0, fun x hx => by simp [h] at hx⟩
    have hsub : cell p ⊆ ⋃ i, P i := fun x hx => mem_iUnion.2 ⟨_, hx.1⟩
    have hconv : Convex ℝ (cell p) := convex_iff_segment_subset.2 fun x hx y hy => by
      rw [segment_eq_image_lineMap]
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨(hP p.1).lineMap_mem hx.1 hy.1 hu, ?_⟩
      rcases hu.2.lt_or_eq with hu1 | rfl
      · rw [signsAt_lineMap (by rw [hx.2, hy.2]; exact IsSignFace.refl _) hu.1 hu1, hx.2]
      · rw [AffineMap.lineMap_apply_one, hy.2]
    obtain ⟨A, hA⟩ := hψ _ hsub hne hconv.isPreconnected ((hc p.1).mono (sep_subset _ _))
      fun q => by
        rcases SignType.trichotomy (p.2 q) with e | e | e
        · exact .inr (.inl fun x hx => sign_eq_neg_one_iff.1 ((congrFun hx.2 q).trans e))
        · exact .inr (.inr fun x hx => sign_eq_zero_iff.1 ((congrFun hx.2 q).trans e))
        · exact .inl fun x hx => sign_eq_one_iff.1 ((congrFun hx.2 q).trans e)
    obtain ⟨B, hB⟩ := exists_affine_leftInverse hconv A fun x hx y hy h =>
      hinj (hsub hx) (hsub hy) (by rw [hA hx, hA hy, h])
    exact ⟨B, fun x hx => by rw [hA hx, hB x hx]⟩
  choose B hB using hcell
  let e : Fin (l * 3 ^ (Module.finrank ℝ W * K ^ 2)) ≃
      Fin l × (Fin (Module.finrank ℝ W * K ^ 2) → SignType) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin]; rfl)).symm
  refine ⟨fun j => B (e j), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine ⟨e.symm (i, signsAt ψ x), ?_⟩
  simp only [e.apply_symm_apply]
  rw [hinj.leftInvOn_invFunOn hx, hB _ x ⟨hi, rfl⟩]

end LowDimensionalTopology.Tower
