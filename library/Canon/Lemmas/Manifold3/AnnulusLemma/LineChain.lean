/-
Chains between two lines of an incidence system modulo an infinite cyclic group.
-/
import Canon.Lemmas.TorusTheorem.Homology.Cycles

/-!
# Chains between two lines

Two chains of edges from a vertex to its translate by `h` are lines modulo the powers of `h`.
Where chains of vertices of total zero and cycles of edges bound, the difference of the two lines
bounds modulo the powers of `h`, while no non-zero multiple of one line does. A chain modulo a
subgroup is non-zero at the translates of a given cell by finitely many cosets only.

## Main results

* `TorusTheorem.Incidence.exists_dorb_eq_sub`: the chain between two lines.
* `TorusTheorem.Incidence.eq_zero_of_dorb_eq_smul`: a line does not bound.
* `TorusTheorem.Incidence.exists_finset_of_lift_ne`: the finitely many cosets.
-/

open Finsupp

namespace TorusTheorem

namespace Incidence

variable {G W : Type} [Group G] [MulAction G W] {C : Incidence G W} {h : G}
  {vP vR : C.Cell 0} {sP sR : C.Cell 1 →₀ ℚ}

/-- **The difference of two lines bounds** modulo the powers of the translation. -/
theorem exists_dorb_eq_sub
    (h₀ : ∀ f, linearCombination ℚ (fun _ : C.Cell 0 => (1 : ℚ)) f = 0 → ∃ u, C.d 0 u = f)
    (h₁ : ∀ f, C.d 0 f = 0 → ∃ u, C.d 1 u = f)
    (hP : C.d 0 sP = single (h • vP) 1 - single vP 1)
    (hR : C.d 0 sR = single (h • vR) 1 - single vR 1) :
    ∃ u : C.Orb (Subgroup.zpowers h) 2 →₀ ℚ, C.dorb (Subgroup.zpowers h) 1 u =
      push (C.cls _) sP - push (C.cls _) sR := by
  obtain ⟨δ, hδ⟩ := h₀ (single vR 1 - single vP 1) (by simp [linearCombination_single, map_sub])
  obtain ⟨u, hu⟩ := h₁ (sP + push (h • ·) δ - sR - δ) (by
    rw [map_sub, map_sub, map_add, d_smul, hP, hR, hδ, map_sub, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, mapDomain_single, mapDomain_single]
    abel)
  refine ⟨push (C.cls _) u, ?_⟩
  rw [← push_d, hu, map_sub, map_sub, map_add, push_cls_push_smul (Subgroup.mem_zpowers h)]
  abel

/-- **A line does not bound** modulo the powers of its translation. -/
theorem eq_zero_of_dorb_eq_smul (hord : ∀ n : ℤ, h ^ n = 1 → n = 0)
    (hP : C.d 0 sP = single (h • vP) 1 - single vP 1) {r : ℚ}
    {c : C.Orb (Subgroup.zpowers h) 2 →₀ ℚ}
    (hc : C.dorb (Subgroup.zpowers h) 1 c = r • push (C.cls _) sP) : r = 0 := by
  obtain ⟨c₀, rfl⟩ := push_cls_surjective c
  obtain ⟨w, hw⟩ := exists_delta_eq (C := C) (a := h) (f := C.d 1 c₀ - r • sP)
    (by rw [map_sub, map_smul, push_d, hc, sub_self])
  have hv : C.delta h (C.d 0 w) = C.delta h (r • single vP 1) := by
    rw [← d_delta, hw, map_sub, d_d, map_smul, hP, delta]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, Finsupp.lmapDomain_apply,
      mapDomain_single, smul_sub, zero_sub, neg_sub]
  have he : C.d 0 w = r • single vP 1 :=
    sub_eq_zero.1 (eq_zero_of_delta_eq_zero hord (by rw [map_sub, hv, sub_self]))
  simpa [he, linearCombination_single] using aug_d w

/-- **A chain modulo a subgroup meets the translates of a cell at finitely many cosets.** -/
theorem exists_finset_of_lift_ne {H : Subgroup G} {k : ℕ} (c : C.Orb H k →₀ ℚ) (x : C.Cell k) :
    ∃ F : Finset G, ∀ g, C.lift H c (g • x) ≠ 0 → ∃ f ∈ F, g * f⁻¹ ∈ H := by
  classical
  let pick : C.Orb H k → G := fun o =>
    if ho : ∃ g : G, C.cls H (g • x) = o then ho.choose else 1
  refine ⟨c.support.image pick, fun g hg => ⟨pick (C.cls H (g • x)),
    Finset.mem_image_of_mem pick (Finsupp.mem_support_iff.2 hg), ?_⟩⟩
  have hex : ∃ g' : G, C.cls H (g' • x) = C.cls H (g • x) := ⟨g, rfl⟩
  simp only [pick, dif_pos hex]
  obtain ⟨t, ht, he⟩ := cls_eq_iff.1 hex.choose_spec
  rw [smul_smul] at he
  have hfree : g⁻¹ * (t * hex.choose) = 1 := C.free k _ x (by
    show (g⁻¹ * (t * hex.choose)) • x = x
    rw [mul_smul, he, inv_smul_smul])
  generalize hex.choose = g' at hfree ⊢
  obtain rfl : g = t * g' := inv_mul_eq_one.1 hfree
  rwa [mul_inv_cancel_right]

end Incidence

end TorusTheorem
