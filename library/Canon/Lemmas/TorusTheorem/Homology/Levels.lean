/-
Potentials with jumps finite modulo a subgroup: their level sets and the cycles of cuts.
-/
import Canon.Lemmas.TorusTheorem.Homology.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Potentials and cuts

A potential whose jump is finite modulo a subgroup differs between two given nodes at translates
by finitely many cosets only, so its level sets are cuts, and it is constant off a finite set
modulo the subgroup when it is constant on the planes. A cut has a potential with such a jump, and
the jump is a cycle.

## Main results

* `TorusTheorem.Incidence.exists_finset_of_ne`: the finitely many cosets.
* `TorusTheorem.Incidence.isCut_level`: level sets are cuts.
* `TorusTheorem.Incidence.exists_dorb_eq_jump`: when the planes all have one value the jump bounds.
* `TorusTheorem.Incidence.exists_cycle_of_isCut`: the cycle of a cut.
-/

open Finsupp

namespace TorusTheorem

namespace Incidence

variable {G W : Type} [Group G] [MulAction G W] {C : Incidence G W}

/-- At an edge the boundary of a boundary of tetrahedra is zero, also when it is not finite. -/
theorem dhat_dhat (k : ℕ) (f : C.Cell (k + 2) → ℚ) : C.dhat k (C.dhat (k + 1) f) = 0 := by
  classical
  funext y
  set Q := (C.coface k y).biUnion fun t => C.coface (k + 1) t
  have hext : ∀ t ∈ C.coface k y, C.dhat (k + 1) f t * C.face k t y =
      ∑ q ∈ Q, f q * (C.face (k + 1) q t * C.face k t y) := by
    intro t ht
    rw [dhat, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun q _ => mul_assoc _ _ _).trans
      (Finset.sum_subset (fun q hq => Finset.mem_biUnion.2 ⟨t, ht, hq⟩) fun q _ hq => ?_)
    rw [C.mem_coface, not_not] at hq
    rw [hq, zero_mul, mul_zero]
  show ∑ t ∈ C.coface k y, C.dhat (k + 1) f t * C.face k t y = 0
  rw [Finset.sum_congr rfl hext, Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [← Finset.mul_sum]
  convert mul_zero (f q) using 2
  have h := congrArg (fun c : C.Cell k →₀ ℚ => c y) (C.face_face k q)
  simp only [linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at h
  refine Eq.trans ?_ h
  symm
  rw [← Finset.sum_filter_of_ne (p := fun t => t ∈ C.coface k y) fun t _ ht =>
    (C.mem_coface k y t).2 (right_ne_zero_of_mul ht)]
  refine Finset.sum_subset (fun t ht => (Finset.mem_filter.1 ht).2) fun t ht ht' => ?_
  rw [Finset.mem_filter, not_and'] at ht'
  rw [Finsupp.notMem_support_iff.1 (ht' ht), zero_mul]

variable (hC : C.IsGood) {H : Subgroup G} {n : C.Cell 3 → ℚ} {P : W → ℚ}

include hC

/-- A potential that differs between two tetrahedra of a triangle jumps there. -/
theorem jump_ne_zero_of_ne {t : C.Cell 2} {q q' : C.Cell 3} (hq : q ∈ C.coface 2 t)
    (hq' : q' ∈ C.coface 2 t) (hne : n q ≠ n q') : C.jump n P t ≠ 0 := by
  classical
  have hqq : q ≠ q' := fun e => hne (e ▸ rfl)
  obtain ⟨hrim, hall⟩ := hC.pair t q hq q' hq' hqq
  have hset : C.coface 2 t = {q, q'} := by
    ext x
    refine ⟨fun hx => by simpa using hall x hx, fun hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    exacts [hq, Finset.mem_singleton.1 hx ▸ hq']
  have hsum : C.weight q * C.face 2 q t + C.weight q' * C.face 2 q' t = 0 := by
    rw [← hrim, rim, dhat, hset, Finset.sum_pair hqq]
  simp only [jump, hrim, zero_mul, sub_zero, dhat, hset, Finset.sum_pair hqq]
  rw [show C.weight q * n q * C.face 2 q t + C.weight q' * n q' * C.face 2 q' t =
    (C.weight q * C.face 2 q t) * (n q - n q') by linear_combination n q' * hsum]
  exact mul_ne_zero (mul_ne_zero (hC.weight_ne_zero q) ((C.mem_coface 2 t q).1 hq))
    (sub_ne_zero.2 hne)

/-- A potential that differs between a tetrahedron and the plane of a triangle of it on the rim
jumps there. -/
theorem jump_ne_zero_of_ne_plane {t : C.Cell 2} {q : C.Cell 3} (hq : q ∈ C.coface 2 t)
    (hrim : C.rim t ≠ 0) (hne : n q ≠ P (C.plane t)) : C.jump n P t ≠ 0 := by
  have hset : C.coface 2 t = {q} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hq, fun x hx => by_contra fun h => hrim (hC.pair t x hx q hq h).1⟩
  simp only [jump, rim, dhat, hset, Finset.sum_singleton]
  rw [show C.weight q * n q * C.face 2 q t - C.weight q * C.face 2 q t * P (C.plane t) =
    (C.weight q * C.face 2 q t) * (n q - P (C.plane t)) by ring]
  exact mul_ne_zero (mul_ne_zero (hC.weight_ne_zero q) ((C.mem_coface 2 t q).1 hq))
    (sub_ne_zero.2 hne)

/-- **Two nodes differ at finitely many cosets only**: a potential whose jump lies in finitely
many orbits of a subgroup takes different values at translates of two given nodes only for
translations in finitely many cosets. -/
theorem exists_finset_of_ne (F : Finset (C.Cell 2))
    (hF : ∀ t, C.jump n P t ≠ 0 → ∃ h ∈ H, ∃ r ∈ F, h • r = t) (a b : C.Cell 3 ⊕ W) :
    ∃ F' : Finset G, ∀ g : G,
      Sum.elim (fun q => n (g • q)) (fun w => P (g • w)) a ≠
          Sum.elim (fun q => n (g • q)) (fun w => P (g • w)) b →
        ∃ f ∈ F', g * f⁻¹ ∈ H := by
  classical
  let v : G → C.Cell 3 ⊕ W → ℚ := fun g =>
    Sum.elim (fun q => n (g • q)) (fun w => P (g • w))
  let R : C.Cell 3 ⊕ W → C.Cell 3 ⊕ W → Prop := fun a b =>
    ∃ F' : Finset G, ∀ g, v g a ≠ v g b → ∃ f ∈ F', g * f⁻¹ ∈ H
  have refl : ∀ a, R a a := fun a => ⟨∅, fun g h => (h rfl).elim⟩
  have symm : ∀ {a b}, R a b → R b a := fun ⟨F', h⟩ => ⟨F', fun g e => h g (Ne.symm e)⟩
  have trans : ∀ {a b c}, R a b → R b c → R a c := fun {a b c} ⟨F', h⟩ ⟨F'', h'⟩ =>
    ⟨F' ∪ F'', fun g e => by
      by_cases hab : v g a = v g b
      · obtain ⟨f, hf, hfg⟩ := h' g (hab ▸ e)
        exact ⟨f, Finset.mem_union_right F' hf, hfg⟩
      · obtain ⟨f, hf, hfg⟩ := h g hab
        exact ⟨f, Finset.mem_union_left F'' hf, hfg⟩⟩
  have step : ∀ t : C.Cell 2, ∀ a b : C.Cell 3 ⊕ W,
      (∀ g, v g a ≠ v g b → C.jump n P (g • t) ≠ 0) → R a b := by
    intro t a b hab
    let pick : C.Cell 2 → G := fun r => if h : ∃ g : G, g • t = r then h.choose else 1
    refine ⟨F.image pick, fun g hg => ?_⟩
    obtain ⟨h, hh, r, hr, hrt⟩ := hF _ (hab g hg)
    have hex : ∃ g : G, g • t = r := ⟨h⁻¹ * g, by rw [mul_smul, inv_smul_eq_iff]; exact hrt.symm⟩
    refine ⟨pick r, Finset.mem_image_of_mem pick hr, ?_⟩
    have he : pick r • t = r := by simp only [pick, dif_pos hex]; exact hex.choose_spec
    have heq : g * (pick r)⁻¹ = h := by
      have := C.free 2 (h⁻¹ * (g * (pick r)⁻¹)) r (by
        show (h⁻¹ * (g * (pick r)⁻¹)) • r = r
        rw [mul_smul, mul_smul, inv_smul_eq_iff.2 he.symm, ← hrt, inv_smul_smul])
      exact (inv_mul_eq_one.1 this).symm
    rwa [heq]
  suffices hall : ∀ c, R a c from hall b
  obtain ⟨k, hk, hk'⟩ := hC.connected (fun q => if R a (Sum.inl q) then 1 else 0)
    (fun w => if R a (Sum.inr w) then 1 else 0) <| by
    funext t
    by_cases hne : (C.coface 2 t).Nonempty
    swap
    · simp [jump, rim, dhat, Finset.not_nonempty_iff_eq_empty.1 hne]
    obtain ⟨q₀, hq₀⟩ := hne
    have hq : ∀ q ∈ C.coface 2 t, R (Sum.inl q₀) (Sum.inl q) := fun q hq =>
      step t _ _ fun g hg =>
        jump_ne_zero_of_ne hC (smul_mem_coface.2 hq₀) (smul_mem_coface.2 hq) hg
    have hval : ∀ q ∈ C.coface 2 t, (if R a (Sum.inl q) then (1 : ℚ) else 0) =
        if R a (Sum.inl q₀) then 1 else 0 := fun q hq' =>
      if_congr ⟨fun h => trans h (symm (hq q hq')), fun h => trans h (hq q hq')⟩ rfl rfl
    by_cases hrim : C.rim t = 0
    · simp only [jump, hrim, zero_mul, sub_zero, dhat, Pi.zero_apply]
      rw [Finset.sum_congr rfl fun q hq' => by rw [hval q hq', mul_right_comm]]
      rw [← Finset.sum_mul]
      exact mul_eq_zero_of_left hrim _
    · have hp : R (Sum.inl q₀) (Sum.inr (C.plane t)) := by
        refine step t _ _ fun g hg => jump_ne_zero_of_ne_plane hC (smul_mem_coface.2 hq₀) ?_
          (by simpa [v, show C.plane (g • t) = g • C.plane t from C.plane_smul g t] using hg)
        rwa [rim_smul]
      simp only [jump, dhat, Pi.zero_apply]
      have hPval : (if R a (Sum.inr (C.plane t)) then (1 : ℚ) else 0) =
          if R a (Sum.inl q₀) then 1 else 0 :=
        if_congr ⟨fun h => trans h (symm hp), fun h => trans h hp⟩ rfl rfl
      rw [Finset.sum_congr rfl fun q hq' => by rw [hval q hq', mul_right_comm], ← Finset.sum_mul,
        hPval]
      exact sub_eq_zero.2 rfl
  have hk1 : k = 1 := by
    cases a with
    | inl q => rw [← hk q, if_pos (refl _)]
    | inr w => rw [← hk' w, if_pos (refl _)]
  subst hk1
  intro c
  cases c with
  | inl q => exact by_contra fun h => by simpa [h] using hk q
  | inr w => exact by_contra fun h => by simpa [h] using hk' w

/-- **Level sets are cuts.** -/
theorem isCut_level (F : Finset (C.Cell 2))
    (hF : ∀ t, C.jump n P t ≠ 0 → ∃ h ∈ H, ∃ r ∈ F, h • r = t)
    (hP : ∀ h ∈ H, ∀ w, P (h • w) = P w) (S : Set ℚ) : IsCut H {w | P w ∈ S} := by
  refine ⟨fun h hh w => by simp [hP h hh w], fun w w' => ?_⟩
  obtain ⟨F', hF'⟩ := exists_finset_of_ne hC F hF (.inr w) (.inr w')
  refine ⟨F', fun g hg => hF' g fun e => hg ?_⟩
  simp only [Sum.elim_inr] at e
  simp [e]

/-- **An invariant jump of a potential that is constant on the planes bounds.** -/
theorem exists_dorb_eq_jump {c : C.Orb H 2 →₀ ℚ} (hc : C.lift H c = C.jump n P) {k : ℚ}
    (hP : ∀ w, P w = k) (hn : ∀ h ∈ H, ∀ q, n (h • q) = n q) :
    ∃ u, C.dorb H 2 u = c := by
  classical
  obtain ⟨F₃, hF₃⟩ := hC.finite_orbits 3
  obtain ⟨w₀⟩ := hC.nonempty_plane
  have hF : ∀ t, C.jump n P t ≠ 0 →
      ∃ h ∈ H, ∃ r ∈ c.support.image Quotient.out, h • r = t := fun t ht => by
    rw [← hc] at ht
    obtain ⟨hh, hx⟩ := shift_spec (H := H) t
    exact ⟨_, hh, _, Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 ht), hx⟩
  choose F' hF' using fun r : C.Cell 3 =>
    exists_finset_of_ne hC _ hF (.inl r) (.inr w₀)
  obtain ⟨u, hu⟩ := exists_lift_eq (H := H) (z := fun q => C.weight q * (n q - k))
    (fun h hh q => by rw [hn h hh, show C.weight (h • q) = C.weight q from C.weight_smul h q])
    (F₃.biUnion fun r => (F' r).image (· • r)) fun q hq => by
      obtain ⟨g, r, hr, rfl⟩ := hF₃ q
      obtain ⟨f, hf, hgf⟩ := hF' r g (by
        simpa [hP] using fun e => hq (by simp [e]))
      exact ⟨g * f⁻¹, hgf, f • r, Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image_of_mem _ hf⟩,
        by rw [← mul_smul, inv_mul_cancel_right]⟩
  refine ⟨u, lift_injective ?_⟩
  rw [← dhat_lift, hu, hc]
  funext t
  simp only [jump, rim, dhat, hP, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- **The cycle of a cut**: a cut is the level set of an invariant potential whose jump is a cycle
of orbits. -/
theorem exists_cycle_of_isCut {Z : Set W} (hZ : IsCut H Z) :
    ∃ (n : C.Cell 3 → ℚ) (c : C.Orb H 2 →₀ ℚ),
      C.lift H c = C.jump n (Z.indicator 1) ∧ C.dorb H 1 c = 0 ∧
        ∀ h ∈ H, ∀ q, n (h • q) = n q := by
  classical
  obtain ⟨F₂, hF₂⟩ := hC.finite_orbits 2
  obtain ⟨w₀⟩ := hC.nonempty_plane
  let θ : C.Cell 3 → W := fun q => C.shift ⊤ q • w₀
  have hθ : ∀ (g : G) q, θ (g • q) = g • θ q := fun g q => by
    simp only [θ]
    rw [shift_smul (H := ⊤) (Subgroup.mem_top g), mul_smul]
  set P : W → ℚ := Z.indicator 1
  have hP : ∀ w w', (w ∈ Z ↔ w' ∈ Z) → P w = P w' := fun w w' h => by
    simp [P, Set.indicator_apply, h]
  have hPH : ∀ h ∈ H, ∀ w, P (h • w) = P w := fun h hh w => hP _ _ (hZ.smul_mem hh w)
  let n : C.Cell 3 → ℚ := fun q => P (θ q)
  have hn : ∀ h ∈ H, ∀ q, n (h • q) = n q := fun h hh q => by
    simp only [n, hθ, hPH h hh]
  let near : C.Cell 2 → Finset W := fun t => insert (C.plane t) ((C.coface 2 t).image θ)
  choose F' hF' using hZ.2
  obtain ⟨c, hc⟩ := exists_lift_eq (H := H) (z := C.jump n P)
    (fun h hh t => by
      rw [← inv_inv h, ← jump_smul]
      simp only [inv_inv, hn h hh, hPH h hh])
    (F₂.biUnion fun r => ((near r) ×ˢ (near r)).biUnion fun p => (F' p.1 p.2).image (· • r))
    fun t ht => by
      obtain ⟨g, r, hr, rfl⟩ := hF₂ t
      suffices hdiff : ∃ u ∈ near r, ∃ w ∈ near r, ¬(g • u ∈ Z ↔ g • w ∈ Z) by
        obtain ⟨u, hu, w, hw, hne⟩ := hdiff
        obtain ⟨f, hf, hgf⟩ := hF' u w g hne
        exact ⟨g * f⁻¹, hgf, f • r, Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_biUnion.2
          ⟨(u, w), Finset.mem_product.2 ⟨hu, hw⟩, Finset.mem_image_of_mem _ hf⟩⟩,
          by rw [← mul_smul, inv_mul_cancel_right]⟩
      by_contra! hall
      refine ht ?_
      have hv : ∀ q ∈ C.coface 2 (g • r), n q = P (C.plane (g • r)) := by
        intro q hq
        rw [← smul_inv_smul g q, smul_mem_coface] at hq
        rw [show C.plane (g • r) = g • C.plane r from C.plane_smul g r, ← smul_inv_smul g q]
        simp only [n]
        rw [hθ]
        exact hP _ _ (hall _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem θ hq)) _
          (Finset.mem_insert_self _ _))
      simp only [jump, rim, dhat]
      rw [Finset.sum_congr rfl fun q hq => by rw [hv q hq, mul_right_comm], ← Finset.sum_mul,
        sub_self]
  refine ⟨n, c, hc, lift_injective ?_, hn⟩
  rw [← dhat_lift, hc]
  funext e
  have h₁ := congrFun (dhat_dhat (C := C) 1 fun q => C.weight q * n q) e
  have h₂ := congrFun (hC.plane_cycle P) e
  simp only [dhat, Pi.zero_apply] at h₁ h₂
  simp only [dhat, jump, lift, Finsupp.coe_zero, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, sub_zero]

end Incidence

end TorusTheorem
