/-
Half turns in the group of a flat three-manifold.
-/
import Canon.Lemmas.FurtherTheory.SpaceGroup
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Half turns in a torsion-free space group

Let `Γ` be a discrete group of isometries of three-space that acts freely, and let some element of
`Γ` have a half turn `A` as its rotation part.  The translations of `Γ` along the axis of `A` are
the multiples of one of them, by a vector `c`.  Every element with rotation part `A` is a screw
motion along the axis by an odd multiple of `c / 2`, as it would have a fixed point otherwise.

## Main results

* `Manifold3.FlatManifold.exists_axis`: an isometry of order two that preserves the orientation of
  three-space is a half turn.
* `Manifold3.FlatManifold.exists_step`: the vector `c`.
-/

open Module FurtherTheory
open scoped InnerProductSpace

namespace Manifold3.FlatManifold

/-- An isometry of order two of three-space with positive determinant is a half turn: it fixes the
points of an axis, and a vector and its image add up to a vector on the axis. -/
theorem exists_axis {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h2 : ∀ x, A (A x) = x) (h1 : A ≠ 1)
    (hd : 0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _)) :
    ∃ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 ∧ A u = u ∧ ∀ x, ∃ r : ℝ, x + A x = r • u := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker ((A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) - LinearMap.id)
  have hK : ∀ x, x ∈ K ↔ A x = x := fun x => by simp [K, sub_eq_zero]
  have hs : ∀ x, x + A x ∈ K := fun x => (hK _).2 (by rw [map_add, h2, add_comm])
  have hr : A = K.reflection := LinearIsometryEquiv.ext fun x => by
    rw [Submodule.reflection_apply, Submodule.eq_starProjection_of_mem_orthogonal
      (v := (2 : ℝ)⁻¹ • (x + A x)) (K.smul_mem _ (hs x))]
    · module
    · rw [show x - (2 : ℝ)⁻¹ • (x + A x) = (2 : ℝ)⁻¹ • (x - A x) by module]
      refine Submodule.smul_mem _ _ ((Submodule.mem_orthogonal K _).2 fun k hk => ?_)
      rw [inner_sub_right, ← A.inner_map_map k x, (hK k).1 hk, sub_self]
  have hd' : 0 < (-1 : ℝ) ^ finrank ℝ Kᗮ := by
    rw [← Submodule.det_reflection, ← hr]
    exact hd
  have hf := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hf
  have h0 : finrank ℝ Kᗮ ≠ 0 := fun h => h1 <| LinearIsometryEquiv.ext fun x => by
    have : K = ⊤ := Submodule.orthogonal_eq_bot_iff.1 (Submodule.finrank_eq_zero.1 h)
    exact (hK x).1 (this ▸ Submodule.mem_top)
  have h3 : finrank ℝ K = 1 := by
    have h4 : finrank ℝ Kᗮ ≤ 3 := by omega
    interval_cases finrank ℝ Kᗮ
    · exact absurd rfl h0
    · norm_num at hd'
    · omega
    · norm_num at hd'
  obtain ⟨u, hu, hu'⟩ := finrank_eq_one_iff'.1 h3
  refine ⟨u, fun h => hu (Subtype.ext h), (hK u).1 u.2, fun x => ?_⟩
  obtain ⟨r, hr⟩ := hu' ⟨_, hs x⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

variable {Γ : Subgroup (EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3))}

/-- The translations of a discrete group along a line are the multiples of one of them. -/
theorem exists_generator
    (hdisc : ∀ R : ℝ, {f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) |
      f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    ∃ c : ℝ, ∀ r : ℝ, IsometryEquiv.addRight (r • u) ∈ Γ ↔ ∃ m : ℤ, r = m * c := by
  let S : AddSubgroup ℝ := (translationVectors Γ).toAddSubgroup.comap
    (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 3)) u).toAddMonoidHom
  have hS : ∀ r, r ∈ S ↔ IsometryEquiv.addRight (r • u) ∈ Γ := fun r => Iff.rfl
  obtain h | ⟨c, hc⟩ := S.dense_or_cyclic
  · exfalso
    have hfin : {r : ℝ | r ∈ S ∧ |r| ≤ 1}.Finite := by
      refine Set.Finite.of_finite_image (f := fun r => IsometryEquiv.addRight (r • u))
        ((hdisc ‖u‖).subset ?_) fun r _ s _ h => ?_
      · rintro _ ⟨r, hr, rfl⟩
        refine ⟨hr.1, ?_⟩
        rw [dist_zero_right]
        simpa [norm_smul] using mul_le_of_le_one_left (norm_nonneg u) hr.2
      · have h0 := congrArg
          (fun f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) => f 0) h
        exact smul_left_injective ℝ hu (by simpa using h0)
    obtain ⟨r, ⟨hr, hr'⟩, hrS⟩ := h.inter_open_nonempty
      (Set.Ioo 0 1 \ {r : ℝ | r ∈ S ∧ |r| ≤ 1}) (isOpen_Ioo.sdiff hfin.isClosed)
      ((Set.Ioo_infinite zero_lt_one).sdiff hfin).nonempty
    exact hr' ⟨hrS, abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩⟩
  · refine ⟨c, fun r => (hS r).symm.trans ?_⟩
    rw [hc, AddSubgroup.mem_closure_singleton]
    exact exists_congr fun m => by rw [zsmul_eq_mul, eq_comm]

/-- **Screw motions of a torsion-free space group.**  Along the axis of a half turn `A` that occurs
as a rotation part there is a shortest translation, by a vector `c`.  The screw motions with
rotation part `A` advance by odd multiples of `c / 2`, and the component along the axis of every
translation is a multiple of `c`. -/
theorem exists_step
    (hdisc : ∀ R : ℝ, {f : EuclideanSpace ℝ (Fin 3) ≃ᵢ EuclideanSpace ℝ (Fin 3) |
      f ∈ Γ ∧ dist (f 0) 0 ≤ R}.Finite)
    (hfree : ∀ f ∈ Γ, ∀ x, f x = x → f = 1)
    {A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h2 : ∀ x, A (A x) = x) (h1 : A ≠ 1)
    (hd : 0 < LinearMap.det (A.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))
    (hA : ∃ f ∈ Γ, ∀ x, f x = A x + f 0) :
    ∃ c : EuclideanSpace ℝ (Fin 3), c ≠ 0 ∧ A c = c ∧ IsometryEquiv.addRight c ∈ Γ ∧
      (∀ x, ∃ r : ℝ, x + A x = r • c) ∧
      (∀ f ∈ Γ, (∀ x, f x = A x + f 0) → ∃ m : ℤ, f 0 + A (f 0) = (2 * m + 1 : ℝ) • c) ∧
      ∀ v, IsometryEquiv.addRight v ∈ Γ → ∃ m : ℤ, v + A v = (2 * m : ℝ) • c := by
  obtain ⟨u, hu, hAu, hAx⟩ := exists_axis h2 h1 hd
  obtain ⟨c, hc⟩ := exists_generator hdisc hu
  have hAc : A (c • u) = c • u := by rw [map_smul, hAu]
  have hmem : ∀ m : ℤ, IsometryEquiv.addRight ((m * c) • u) ∈ Γ := fun m => (hc _).2 ⟨m, rfl⟩
  have hodd : ∀ f ∈ Γ, (∀ x, f x = A x + f 0) →
      ∃ m : ℤ, f 0 + A (f 0) = (2 * m + 1 : ℝ) • c • u := by
    intro f hf hfA
    obtain ⟨r, hr⟩ := hAx (f 0)
    have hff : f * f = IsometryEquiv.addRight (r • u) := IsometryEquiv.ext fun x => by
      rw [IsometryEquiv.mul_apply, hfA, hfA x, map_add, h2, ← hr]
      show _ = x + (f 0 + A (f 0))
      abel
    obtain ⟨k, rfl⟩ := (hc r).1 (hff ▸ Γ.mul_mem hf hf)
    obtain ⟨m, rfl | rfl⟩ := k.even_or_odd'
    · exfalso
      have hg : IsometryEquiv.addRight ((((-m : ℤ) : ℝ) * c) • u) * f ∈ Γ := Γ.mul_mem (hmem _) hf
      have hgx : ∀ x, (IsometryEquiv.addRight ((((-m : ℤ) : ℝ) * c) • u) * f) x =
          A x + f 0 - (m : ℝ) • c • u := fun x => by
        rw [IsometryEquiv.mul_apply, hfA x]
        show A x + f 0 + (((-m : ℤ) : ℝ) * c) • u = _
        push_cast
        module
      have hAf : A (f 0) = (2 * m : ℝ) • c • u - f 0 := by
        rw [eq_sub_iff_add_eq', hr]
        push_cast
        module
      have hg1 := hfree _ hg ((2 : ℝ)⁻¹ • (f 0 - (m : ℝ) • c • u)) (by
        rw [hgx, map_smul, map_sub, hAf, map_smul, hAc]
        module)
      have h3 : ∀ x, x = A x + f 0 - (m : ℝ) • c • u := fun x => by
        rw [← hgx, hg1]
        rfl
      refine h1 (LinearIsometryEquiv.ext fun x => ?_)
      have h4 := h3 0
      rw [map_zero, zero_add] at h4
      have h5 := h3 x
      rw [add_sub_assoc, ← h4, add_zero] at h5
      exact h5.symm
    · refine ⟨m, ?_⟩
      rw [hr]
      push_cast
      module
  obtain ⟨f, hf, hfA⟩ := hA
  obtain ⟨k, hk⟩ := hodd f hf hfA
  have hc0 : c ≠ 0 := by
    rintro rfl
    -- the screw motion would have a fixed point
    have h3 := hfree f hf ((2 : ℝ)⁻¹ • f 0) (by
      rw [hfA, map_smul, eq_neg_of_add_eq_zero_right (hk.trans (by simp))]
      module)
    refine h1 (LinearIsometryEquiv.ext fun x => ?_)
    have h4 := hfA x
    rw [h3] at h4
    simpa using h4.symm
  refine ⟨c • u, smul_ne_zero hc0 hu, hAc, by simpa using hmem 1, fun x => ?_, hodd, fun v hv => ?_⟩
  · obtain ⟨r, hr⟩ := hAx x
    exact ⟨r / c, by rw [hr, smul_smul, div_mul_cancel₀ r hc0]⟩
  · obtain ⟨m, hm⟩ := hodd (IsometryEquiv.addRight v * f) (Γ.mul_mem hv hf) fun x => by
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, hfA x]
      exact add_assoc _ _ _
    refine ⟨m - k, ?_⟩
    have h3 : (IsometryEquiv.addRight v * f) 0 = f 0 + v := rfl
    rw [h3, map_add] at hm
    rw [show v + A v = f 0 + v + (A (f 0) + A v) - (f 0 + A (f 0)) by abel, hm, hk]
    push_cast
    module

end Manifold3.FlatManifold
