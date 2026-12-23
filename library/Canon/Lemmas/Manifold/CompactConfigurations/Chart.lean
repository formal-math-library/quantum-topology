/-
Coordinates of configurations in the quadrant.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Coordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Coordinates of configurations in the quadrant

For a nested family of sets with fixed screens the configurations of `m` points of three-space have
`3 m` linear coordinates, among them their components along the fixed screens.  Near a point of the
stratum of the family these components are the coordinates that are zero on the boundary.

## Main definitions

* `Manifold.ScreenFamily.Chart`: such coordinates.

## Main results

* `Manifold.ScreenFamily.exists_chart`: they exist.
-/

open Set Module Jacobi.PointClusters
open scoped ContDiff

noncomputable section

namespace Manifold

variable {m : ℕ}

/-- Linear forms with a dual family of vectors are coordinates among others. -/
theorem exists_coordinates_of_dual {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [Finite ι] {ℓ : ι → V →L[ℝ] ℝ} {u : ι → V}
    (h : ∀ i, ℓ i (u i) = 1) (h0 : ∀ i j, i ≠ j → ℓ i (u j) = 0) {n : ℕ} (hn : finrank ℝ V = n) :
    ∃ (κ : ι → Fin n) (e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n)), ∀ v i, e v (κ i) = ℓ i v := by
  classical
  have hli : LinearIndependent ℝ fun i => (ℓ i : V →ₗ[ℝ] ℝ) := by
    have := Fintype.ofFinite ι
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h1 := LinearMap.congr_fun hg (u i)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      LinearMap.zero_apply, smul_eq_mul] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h0 j i hj, mul_zero])
      fun e => absurd (Finset.mem_univ i) e, h, mul_one] at h1
    exact h1
  let b := Basis.sumExtend hli
  have hfin := Module.Finite.finite_basis b
  have := Fintype.ofFinite (ι ⊕ Basis.sumExtendIndex hli)
  have hcard : Fintype.card (ι ⊕ Basis.sumExtendIndex hli) = n := by
    rw [← finrank_eq_card_basis b, Subspace.dual_finrank_eq, hn]
  let σ := Fintype.equivFinOfCardEq hcard
  let f : V →ₗ[ℝ] Fin n → ℝ := LinearMap.pi fun k => b (σ.symm k)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun v hv => ?_
    refine (forall_dual_apply_eq_zero_iff ℝ v).1 fun φ => ?_
    rw [← b.sum_repr φ, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 := congrFun hv (σ j)
    rw [LinearMap.smul_apply, show b j v = f v (σ j) by simp [f], h1, Pi.zero_apply, smul_zero]
  let e := (LinearEquiv.ofInjectiveOfFinrankEq f hf (by simp [hn])).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  refine ⟨fun i => σ (.inl i), e, fun v i => ?_⟩
  show f v (σ (.inl i)) = _
  simp only [f, b, Basis.sumExtend, LinearMap.pi_apply, Equiv.symm_apply_apply]
  simp
  rfl

namespace ScreenFamily

variable (F : ScreenFamily m)

/-- Coordinates of the configurations of `m` points in the quadrant, among them the components along
the screens of the family. -/
structure Chart where
  /-- The number of the coordinate given by the component along a screen. -/
  face : ↥F.sets → Fin (3 * m)
  /-- The configuration with given coordinates. -/
  toFun : EuclideanSpace ℝ (Fin (3 * m)) → StratumParameters F.sets
  /-- The coordinates of a configuration. -/
  invFun : StratumParameters F.sets → EuclideanSpace ℝ (Fin (3 * m))
  contDiff_toFun : ContDiff ℝ ∞ toFun
  contDiff_invFun : ContDiff ℝ ∞ invFun
  isCoordinates : ∀ z, F.IsCoordinates (toFun z)
  left_inv : ∀ z, invFun (toFun z) = z
  right_inv : ∀ q, F.IsCoordinates q → toFun (invFun q) = q
  scale_toFun : ∀ z S, (toFun z).2.2 S = z (face S)

/-- Every family has coordinates in the quadrant in which a given configuration is away from the
faces that do not belong to the family. -/
theorem exists_chart (q : StratumParameters F.sets) :
    ∃ χ : F.Chart, ∀ k ∉ range χ.face, 0 < χ.invFun q k := by
  classical
  obtain ⟨κ, e, he⟩ := exists_coordinates_of_dual (ℓ := F.scale) F.scale_screen
    (fun S T h => scale_eq_zero (F.isScreen T) h) (n := 3 * m)
    (by simp [finrank_pi_fintype, mul_comm])
  let s : EuclideanSpace ℝ (Fin (3 * m)) :=
    WithLp.toLp 2 fun k => if k ∈ range κ then 0 else 1 - e (F.encode q) k
  have hs : ∀ k, s k = if k ∈ range κ then 0 else 1 - e (F.encode q) k := fun k => rfl
  refine ⟨⟨κ, fun z => F.decode (e.symm (z - s)), fun q => e (F.encode q) + s,
    contDiff_decode.comp (e.symm.contDiff.comp (contDiff_id.sub contDiff_const)),
    (e.contDiff.comp contDiff_encode).add contDiff_const, fun z => F.isCoordinates_decode _,
    fun z => ?_, fun q hq => ?_, fun z S => ?_⟩, fun k hk => ?_⟩
  · rw [F.encode_decode, e.apply_symm_apply, sub_add_cancel]
  · rw [add_sub_cancel_right, e.symm_apply_apply, decode_encode hq]
  · show F.scale S (e.symm (z - s)) = z (κ S)
    rw [← he, e.apply_symm_apply, PiLp.sub_apply, hs, if_pos (mem_range_self S), sub_zero]
  · show 0 < (e (F.encode q) + s) k
    rw [PiLp.add_apply, hs, if_neg hk, add_sub_cancel]
    exact one_pos

end ScreenFamily

end Manifold

end
