/-
The scaling of an open cone.
-/
import Canon.Lemmas.Topology.OpenCone

/-!
# The scaling of an open cone

The nonnegative reals act on the open cone `C(X)` by multiplication of the radius.

## Main definitions

* `Topology.OpenCone.scale r`: the map `C(X) → C(X)` multiplying the radius by `r`.
-/

open scoped NNReal

universe u

namespace Topology.OpenCone

variable {X : Type u}

/-- Multiplication of the radius by `r`; it fixes the cone point. -/
def scale (r : ℝ≥0) : OpenCone X → OpenCone X :=
  Quotient.map (Sum.map id fun p : ℝ≥0 × X => (r * p.1, p.2)) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨s, y⟩ <;> simp_all

@[simp]
theorem scale_apex (r : ℝ≥0) : scale r (apex : OpenCone X) = apex :=
  rfl

@[simp]
theorem scale_mk (r t : ℝ≥0) (x : X) : scale r (mk t x) = mk (r * t) x :=
  rfl

theorem scale_scale (r s : ℝ≥0) (c : OpenCone X) : scale r (scale s c) = scale (r * s) c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · rfl
  · simp [mul_assoc]

@[simp]
theorem scale_one (c : OpenCone X) : scale 1 c = c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · rfl
  · simp

@[simp]
theorem scale_zero (c : OpenCone X) : scale 0 c = apex := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · rfl
  · simp

@[simp]
theorem radius_scale (r : ℝ≥0) (c : OpenCone X) : radius (scale r c) = r * radius c := by
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · simp
  · simp

theorem scale_eq_apex_iff {r : ℝ≥0} (hr : r ≠ 0) {c : OpenCone X} :
    scale r c = apex ↔ c = apex := by
  rw [← radius_eq_zero_iff, ← radius_eq_zero_iff, radius_scale, mul_eq_zero]
  simp [hr]

variable [TopologicalSpace X]

/-- Over a compact space, points whose radius tends to `0` tend to the cone point. -/
theorem tendsto_nhds_apex [CompactSpace X] {α : Type*} {l : Filter α} {f : α → OpenCone X}
    (h : Filter.Tendsto (fun a => radius (f a)) l (nhds 0)) :
    Filter.Tendsto f l (nhds apex) := by
  refine (nhds_basis_opens apex).tendsto_right_iff.2 fun s ⟨hs, hso⟩ => ?_
  obtain ⟨u, v, hu, -, h0, hv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_iff.1 hso) (s := ({0} : Set ℝ≥0)) (t := (Set.univ : Set X)) <| by
      rintro ⟨t, x⟩ ⟨rfl, -⟩
      simpa using hs
  filter_upwards [h (hu.mem_nhds (h0 rfl))] with a ha
  rcases eq_apex_or_eq_mk (f a) with he | ⟨t, x, -, he⟩
  · exact he ▸ hs
  · rw [Set.mem_preimage, he, radius_mk] at ha
    rw [he]
    exact huv (Set.mk_mem_prod ha (hv (Set.mem_univ x)))

theorem continuous_scale (r : ℝ≥0) : Continuous (scale r : OpenCone X → OpenCone X) :=
  continuous_iff.2 <| continuous_mk.comp
    ((continuous_const.mul continuous_fst).prodMk continuous_snd)

end Topology.OpenCone
