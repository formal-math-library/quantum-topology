/-
Projections that intertwine a representation of `E^≥` with one of the whole algebra.
-/
import Canon.Lemmas.SkeinStructure.EllipticHall.Generation

/-!
# Projections of a representation of the half

Let `ρ` be a representation of `E^≥` on `M`, `Φ` one of the whole algebra on `V` and `ι : M → V`
linear.  If `ι` intertwines the two actions of `u_(1,0)` and, up to a constant, those of every
vertical generator, then it intertwines those of every `u_z` with `z.1 > 0`: the constants drop out
of the commutators of the empty triangles.

## Main results

* `SkeinStructure.intertwines_u`: the comparison.
-/

noncomputable section

namespace SkeinStructure

open EllipticHall EllipticHall.HallAlgebra

variable {K : Type*} [Field K] {q t : K} {M V : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup V] [Module K V]

/-- The elements of `E^≥` whose actions `ι` intertwines. -/
def intertwinedSubalgebra (ρ : nonnegative q t →ₐ[K] Module.End K M)
    (Φ : HallAlgebra q t →ₐ[K] Module.End K V) (ι : M →ₗ[K] V) :
    Subalgebra K (nonnegative q t) where
  carrier := {a | ∀ f, Φ a (ι f) = ι (ρ a f)}
  mul_mem' {a b} ha hb f := by
    rw [MulMemClass.coe_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  add_mem' {a b} ha hb f := by
    rw [AddMemClass.coe_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb,
      map_add]
  algebraMap_mem' c f := by simp [Module.algebraMap_end_apply]

/-- **Projections intertwine the generators off the vertical line.** -/
theorem intertwines_u (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    (ρ : nonnegative q t →ₐ[K] Module.End K M) (Φ : HallAlgebra q t →ₐ[K] Module.End K V)
    (ι : M →ₗ[K] V)
    (h10 : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ) = (1, 0) →
      ∀ f, Φ (u q t x) (ι f) = ι (ρ (nonnegativeU q t x hx) f))
    (h0 : ∀ (x : Index) (hx : 0 ≤ (x : ℤ × ℤ).1), (x : ℤ × ℤ).1 = 0 →
      ∃ e : K, ∀ f, Φ (u q t x) (ι f) = ι (ρ (nonnegativeU q t x hx) f) + e • ι f)
    (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (f : M) :
    Φ (u q t z) (ι f) = ι (ρ (nonnegativeU q t z hz.le) f) := by
  suffices h : ∀ z : Index, 0 ≤ (z : ℤ × ℤ).1 → ∀ hz' : 0 ≤ (z : ℤ × ℤ).1, ∃ e : K,
      (0 < (z : ℤ × ℤ).1 → e = 0) ∧
        ∀ f, Φ (u q t z) (ι f) = ι (ρ (nonnegativeU q t z hz') f) + e • ι f by
    obtain ⟨e, he, h⟩ := h z hz.le hz.le
    rw [h f, he hz, zero_smul, add_zero]
  clear hz f z
  have hroot := not_root_of_alpha_ne_zero q t hα
  intro z hz
  refine halfPlane_induction (P := fun z : Index => ∀ hz' : 0 ≤ (z : ℤ × ℤ).1, ∃ e : K,
      (0 < (z : ℤ × ℤ).1 → e = 0) ∧
        ∀ f, Φ (u q t z) (ι f) = ι (ρ (nonnegativeU q t z hz') f) + e • ι f) ?_ ?_ ?_ z hz
  · intro z h hz'
    obtain ⟨e, he⟩ := h0 z hz' h
    exact ⟨e, fun h' => absurd h h'.ne', he⟩
  · intro z h hz'
    exact ⟨0, fun _ => rfl, fun f => by rw [h10 z hz' h f, zero_smul, add_zero]⟩
  · intro x y z hx he hxy hx0 hy0 hxP hyP hl hz'
    have hpos : 0 < (z : ℤ × ℤ).1 := by
      refine hz'.lt_of_ne fun h => he.1 ?_
      have h1 := congrArg Prod.fst hxy
      rw [Prod.fst_add] at h1
      have hx1 : (x : ℤ × ℤ).1 = 0 := by omega
      have hy1 : (y : ℤ × ℤ).1 = 0 := by omega
      simp [EllipticHall.det, hx1, hy1]
    obtain ⟨ex, -, hxB⟩ := hxP hx0
    obtain ⟨ey, -, hyB⟩ := hyP hy0
    set ux := nonnegativeU q t x hx0 with hux
    set uy := nonnegativeU q t y hy0 with huy
    set S := (intertwinedSubalgebra ρ Φ ι).map (nonnegative q t).val with hS
    have hxv : ((ux : nonnegative q t) : HallAlgebra q t) = u q t x :=
      coe_nonnegativeU hroot x hx0
    have hyv : ((uy : nonnegative q t) : HallAlgebra q t) = u q t y :=
      coe_nonnegativeU hroot y hy0
    have hcomm : u q t y * u q t x - u q t x * u q t y ∈ S := by
      refine Subalgebra.mem_map.2 ⟨uy * ux - ux * uy, fun f => ?_, by simp [hxv, hyv]⟩
      simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, hxv, hyv, map_sub, map_mul,
        LinearMap.sub_apply, Module.End.mul_apply, hxB, hyB, map_add, map_smul]
      module
    rw [u_commutator q t (hα 1 one_pos) hx he hxy, smul_smul] at hcomm
    have hc : (Int.sign (EllipticHall.det (x : ℤ × ℤ) y) : K) * (alpha q t 1)⁻¹ ≠ 0 := by
      refine mul_ne_zero ?_ (inv_ne_zero (hα 1 one_pos))
      rcases lt_or_gt_of_ne he.1 with h | h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [Int.sign_eq_one_of_pos h]
    have htheta := S.smul_mem hcomm ((Int.sign (EllipticHall.det (x : ℤ × ℤ) y) : K) *
      (alpha q t 1)⁻¹)⁻¹
    erw [inv_smul_smul₀ hc] at htheta
    have hline : ∀ (r : ℕ) (hr : 0 < r), r < deg (z : ℤ × ℤ) →
        u q t (scale (primitiveIndex z) r hr) ∈ S := by
      intro r hr hrd
      have hd : (0 : ℤ) < (deg (z : ℤ × ℤ) : ℕ) := by exact_mod_cast deg_pos z.2
      have hzp : ((deg (z : ℤ × ℤ) : ℕ) : ℤ) * (primitivePart (z : ℤ × ℤ)).1 = (z : ℤ × ℤ).1 :=
        congrArg Prod.fst (deg_zsmul_primitivePart (z : ℤ × ℤ))
      have hp : 0 < (primitivePart (z : ℤ × ℤ)).1 := by
        rw [← hzp] at hpos
        exact (mul_pos_iff_of_pos_left hd).1 hpos
      have hw : 0 < (scale (primitiveIndex z) r hr : ℤ × ℤ).1 :=
        mul_pos (by exact_mod_cast hr) hp
      obtain ⟨e, he0, hB⟩ := hl r hr hrd hw.le
      exact Subalgebra.mem_map.2 ⟨nonnegativeU q t _ hw.le,
        fun f => ((congrArg (fun a => Φ a (ι f)) (coe_nonnegativeU hroot _ hw.le)).trans
          ((hB f).trans (by rw [he0 hw, zero_smul, add_zero]))),
        coe_nonnegativeU hroot _ hw.le⟩
    have hu := S.sub_mem htheta
      (map_theta_sub_mem q t (RingQuot.mkAlgHom K (IsHallRelation (hallTerm q t))) S z hline)
    erw [sub_sub_cancel] at hu
    have hmem := S.smul_mem hu (alpha q t (deg (z : ℤ × ℤ)))⁻¹
    erw [inv_smul_smul₀ (hα _ (deg_pos z.2))] at hmem
    obtain ⟨a, ha, hav⟩ := Subalgebra.mem_map.1 hmem
    obtain rfl : a = nonnegativeU q t z hz' :=
      Subtype.ext (hav.trans (coe_nonnegativeU hroot z hz').symm)
    exact ⟨0, fun _ => rfl, fun f => by
      rw [zero_smul, add_zero]
      exact (congrArg (fun a => Φ a (ι f)) (coe_nonnegativeU hroot z hz').symm).trans (ha f)⟩

end SkeinStructure
