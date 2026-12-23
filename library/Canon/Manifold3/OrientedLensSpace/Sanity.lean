/-
Tests for oriented lens spaces.
-/
import Canon.Manifold3.OrientedLensSpace
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Lemmas.Manifold3.LensSpace.Classification

/-!
# Tests for `Manifold3.IsOrientedLensSpace`

* the coordinates: values at three points, bijectivity and smoothness;
* examples: every `L(p, q)` with `q` coprime to `p ≥ 1` exists with an orientation, and the
  sphere is `L(1, q)`;
* the natural orientation: a projection onto `L(p, q)` carries the orientation of the sphere to
  an orientation which makes the target `L(p, q)`, and for `L(3, 1)` not to the other one;
* the mirror image of `L(p, q)` is `L(p, -q)`, and `q` matters modulo `p` only;
* invariance under orientation-preserving diffeomorphisms, and uniqueness up to these;
* no manifold is `L(0, q)`;
* the order of the fundamental group is `p`, so the sphere is no `L(p, q)` with `p ≥ 2`.
-/

namespace Manifold3.IsOrientedLensSpace.Sanity

open Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p : ℕ} {q q' : ℤ} {o : Manifold.Orientation I M}

/-- The real coordinates are those of the linear isometry of `ℂ²` with `ℝ⁴`. -/
theorem complexCoordinates_eq_coordSphere : complexCoordinates = coordSphere :=
  funext fun _ => Subtype.ext rfl

/-- The point `(1, 0)` has the coordinates `(1, 0, 0, 0)`. -/
theorem complexCoordinates_one_zero :
    (complexCoordinates (ComplexSphere.mk 1 0 (by simp)) : EuclideanSpace ℝ (Fin 4)) =
      !₂[1, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [complexCoordinates]

/-- The point `(i, 0)` has the coordinates `(0, 1, 0, 0)`. -/
theorem complexCoordinates_I_zero :
    (complexCoordinates (ComplexSphere.mk Complex.I 0 (by simp)) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 1, 0, 0] := by
  ext i; fin_cases i <;> simp [complexCoordinates]

/-- The point `(0, i)` has the coordinates `(0, 0, 0, 1)`. -/
theorem complexCoordinates_zero_I :
    (complexCoordinates (ComplexSphere.mk 0 Complex.I (by simp)) : EuclideanSpace ℝ (Fin 4)) =
      !₂[0, 0, 0, 1] := by
  ext i; fin_cases i <;> simp [complexCoordinates]

/-- The coordinates are a bijective local diffeomorphism. -/
theorem bijective_and_isLocalDiffeomorph_complexCoordinates :
    Function.Bijective complexCoordinates ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ complexCoordinates := by
  rw [complexCoordinates_eq_coordSphere]
  exact ⟨coordSphere.toEquiv.bijective, coordSphere.isLocalDiffeomorph⟩

/-- A projection, read in real coordinates, which carries the orientation of the sphere to `o`
makes the target the oriented lens space. -/
theorem of_projection {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (hp : 0 < p)
    (h : IsLensSpaceProjection I p q π)
    (ho : (Manifold.sphereOrientation 3).Preserves o (π ∘ coordSphere.symm)) :
    IsOrientedLensSpace p q o := by
  refine ⟨hp, π ∘ coordSphere.symm, ?_, ho⟩
  have e : (π ∘ coordSphere.symm) ∘ complexCoordinates = π := funext fun x => by
    rw [complexCoordinates_eq_coordSphere]
    exact congrArg π (coordSphere.toEquiv.symm_apply_apply x)
  rw [e]
  exact h

/-- Example. For `q` coprime to `p ≥ 1` the oriented lens space `L(p, q)` exists. -/
theorem exists_isOrientedLensSpace (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (o : Manifold.Orientation (𝓡 3) N),
      IsOrientedLensSpace p q o := by
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp q hpq
  have h : @IsLensSpaceProjection _ _ _ _ _ (𝓡 3) (LensSpace p q) _ cs hM p q
      (LensSpace.mk p q) := ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  exact ⟨LensSpace p q, inferInstance, cs, hM, o, of_projection hp h ho⟩

/-- Example. The standardly oriented sphere is `L(1, q)`. -/
theorem sphere_one (q : ℤ) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsOrientedLensSpace 1 q (Manifold.sphereOrientation 3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨one_pos, id, ⟨?_, ?_, fun x y => ⟨fun h => ?_, fun h => ?_⟩⟩,
    fun x => Manifold.Orientation.preservesAt_id _ x⟩
  · rw [Function.id_comp, complexCoordinates_eq_coordSphere]
    exact coordSphere.isLocalDiffeomorph
  · rw [Function.id_comp, complexCoordinates_eq_coordSphere]
    exact coordSphere.toEquiv.surjective
  · exact congrArg _ (bijective_and_isLocalDiffeomorph_complexCoordinates.1.1 h)
  · exact congrArg _ (LensSpace.mk_injective_of_exp_eq_one (by simp) q h)

/-- The natural orientation of `L(3, 1)` is not the opposite one: if a projection carries the
orientation of the sphere to `o`, then `(M, -o)` is not `L(3, 1)`. -/
theorem not_neg_of_projection_three {π : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (h : IsLensSpaceProjection I 3 1 π)
    (ho : (Manifold.sphereOrientation 3).Preserves o (π ∘ coordSphere.symm)) :
    ¬ IsOrientedLensSpace 3 1 (-o) := by
  rintro ⟨-, π₂, hπ₂, ho₂⟩
  rw [complexCoordinates_eq_coordSphere] at hπ₂
  have e : (π ∘ coordSphere.symm) ∘ coordSphere = π :=
    funext fun x => congrArg π (coordSphere.toEquiv.symm_apply_apply x)
  exact false_of_projections_three (π₀ := π ∘ coordSphere.symm) (by rw [e]; exact h) ho hπ₂ ho₂

/-- The mirror image of `L(p, q)` is `L(p, q')` for `q' ≡ -q` modulo `p`. -/
theorem mirror_image (h : IsOrientedLensSpace p q o) (hq : q' ≡ -q [ZMOD p]) :
    IsOrientedLensSpace p q' (-o) := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  rw [complexCoordinates_eq_coordSphere] at hπ
  obtain ⟨π', hπ', ho'⟩ := exists_projection_neg hπ ho hq
  exact ⟨hp, π', by rwa [complexCoordinates_eq_coordSphere], ho'⟩

/-- Only the class of `q` modulo `p` matters. -/
theorem congr_mod (h : IsOrientedLensSpace p q o) (hq : q ≡ q' [ZMOD p]) :
    IsOrientedLensSpace p q' o := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  exact ⟨hp, π, hπ.of_modEq hq, ho⟩

/-- An orientation-preserving diffeomorphism carries oriented lens spaces to oriented lens
spaces. -/
theorem of_diffeomorph {E' H' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type v} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hΦ : o.Preserves o' Φ) (h : IsOrientedLensSpace p q o) :
    IsOrientedLensSpace p q o' := by
  obtain ⟨hp, π, hπ, ho⟩ := h
  refine ⟨hp, Φ ∘ π, hπ.comp_diffeomorph Φ, fun x => (hΦ (π x)).comp (ho x)
    ((Φ.contMDiff _).mdifferentiableAt (by simp)) ?_⟩
  rw [complexCoordinates_eq_coordSphere] at hπ
  exact ((isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff x).mdifferentiableAt (by simp)

/-- The oriented lens space `L(p, q)` is determined up to orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph {E' H' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type v} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
    (h : IsOrientedLensSpace p q o) (h' : IsOrientedLensSpace p q o') :
    ∃ Φ : M ≃ₘ^∞⟮I, I'⟯ M', o.Preserves o' Φ := by
  obtain ⟨-, π, hπ, ho⟩ := h
  obtain ⟨-, π', hπ', ho'⟩ := h'
  obtain ⟨Φ, hΦ⟩ := hπ.exists_diffeomorph hπ'
  have e : Φ ∘ π = π' := funext fun y => by
    obtain ⟨x, rfl⟩ := bijective_and_isLocalDiffeomorph_complexCoordinates.1.2 y
    exact hΦ x
  refine ⟨Φ, fun m => ?_⟩
  obtain ⟨x, rfl⟩ := hπ.2.1 m
  rw [complexCoordinates_eq_coordSphere] at hπ
  exact (ho _).of_comp_right (e ▸ ho' _) ((Φ.contMDiff _).mdifferentiableAt (by simp))
    (((isLocalDiffeomorph_of_comp_coordSphere hπ).contMDiff _).mdifferentiableAt (by simp))

/-- The fundamental group has order `p`. -/
theorem card_fundamentalGroup (h : IsOrientedLensSpace p q o) (hp : 0 < p) (P : M) :
    Nat.card (FundamentalGroup M P) = p := by
  obtain ⟨-, π, hπ, -⟩ := h
  exact hπ.card_fundamentalGroup hp P

/-- A simply connected manifold is no lens space `L(p, q)` with `p ≥ 2`. -/
theorem not_simplyConnected [SimplyConnectedSpace M] (hp : 2 ≤ p) (P : M) :
    ¬ IsOrientedLensSpace p q o := fun h => by
  have h1 := card_fundamentalGroup h (by omega) P
  have : Subsingleton (FundamentalGroup M P) := inferInstance
  rw [Nat.card_of_subsingleton (1 : FundamentalGroup M P)] at h1
  omega

/-- No manifold is `L(0, q)`: the sphere, the quotient by the trivial action, is not, and the
`S² × S¹` of the literature is no quotient of the sphere. -/
theorem not_zero (q : ℤ) : ¬ IsOrientedLensSpace 0 q o := fun h => lt_irrefl 0 h.1

end Manifold3.IsOrientedLensSpace.Sanity
