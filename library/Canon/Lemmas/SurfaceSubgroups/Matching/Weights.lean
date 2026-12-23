import Canon.Lemmas.SurfaceSubgroups.GluedPants.Basic
import Canon.Lemmas.SurfaceSubgroups.Matching.Rational

/-!
# From a real matching to glued pants

A real matching of weighted slots, invariant under turning the pants, gives an integral one with
the same support. Taking each slot as many times as it is matched, twice over, gives glued pants.

## Main results

* `SurfaceSubgroups.Matching.exists_rot_pair`: copies of slots with a rotation and a pairing
  from an integral matching.
* `SurfaceSubgroups.Matching.exists_gluedPants_of_matching`: glued pants from a real matching.
-/

open scoped MatrixGroups
open Finset

noncomputable section

namespace SurfaceSubgroups.Matching

variable {T : Type} [Fintype T]

/-- Copies of the slots, twice as many as their matches, with a rotation of order three over
`rot` and a pairing without fixed points over matched slots. -/
theorem exists_rot_pair (rot : Equiv.Perm T) (rot₃ : ∀ s, rot (rot (rot s)) = s)
    (N : T → T → ℕ) (hN : ∀ s t, N s t = N t s) (hrot : ∀ s, ∑ t, N (rot s) t = ∑ t, N s t) :
    ∃ (S : Type) (_ : Fintype S) (proj : S → T) (r p : Equiv.Perm S),
      (∀ x, r (r (r x)) = x) ∧ (∀ x, proj (r x) = rot (proj x)) ∧ (∀ x, p (p x) = x) ∧
      (∀ x, p x ≠ x) ∧ (∀ x, N (proj x) (proj (p x)) ≠ 0) ∧
      ∀ s, ∑ t, N s t ≠ 0 → ∃ x, proj x = s := by
  classical
  let D : T → ℕ := fun s => 2 * ∑ t, N s t
  have hD : ∀ s, D (rot s) = D s := fun s => congrArg (2 * ·) (hrot s)
  let Y := Σ s : T, Σ t : T, Fin (N s t) × Bool
  let X := Σ s : T, Fin (D s)
  have hcard : ∀ s, Fintype.card (Σ t : T, Fin (N s t) × Bool) = D s := fun s => by
    simp [D, ← sum_mul, mul_comm]
  let e : X ≃ Y :=
    Equiv.sigmaCongrRight fun s => (Fintype.equivFinOfCardEq (hcard s)).symm
  let sw : Y → Y := fun y => ⟨y.2.1, y.1, Fin.cast (hN y.1 y.2.1) y.2.2.1, !y.2.2.2⟩
  have hsw : ∀ y, sw (sw y) = y := fun y => by
    obtain ⟨s, t, i, b⟩ := y
    simp [sw]
  let rf : X → X := fun x => ⟨rot x.1, Fin.cast (hD x.1).symm x.2⟩
  have hext : ∀ {x y : X}, x.1 = y.1 → (x.2 : ℕ) = y.2 → x = y := by
    rintro ⟨s, i⟩ ⟨t, j⟩ h h'
    subst h
    exact congrArg _ (Fin.ext h')
  have hrf : ∀ x, rf (rf (rf x)) = x := fun x => hext (rot₃ x.1) rfl
  refine ⟨X, inferInstance, fun x => x.1, ⟨rf, fun x => rf (rf x), hrf, fun x => hrf x⟩,
    ⟨fun x => e.symm (sw (e x)), fun x => e.symm (sw (e x)), fun x => ?_, fun x => ?_⟩,
    hrf, fun x => rfl, fun x => ?_, fun x => ?_, fun x => ?_, fun s hs => ?_⟩
  · simp [hsw]
  · simp [hsw]
  · simp [hsw]
  · intro h
    have h' := congrArg e h
    simp only [Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h'
    have : (e x).2.2.2 = !(e x).2.2.2 := (congrArg (fun y : Y => y.2.2.2) h').symm
    simp at this
  · show N (e x).1 (e x).2.1 ≠ 0
    exact Nat.pos_iff_ne_zero.1 (e x).2.2.1.pos
  · exact ⟨⟨s, ⟨0, by simp only [D]; omega⟩⟩, rfl⟩

variable {Γ : Subgroup SL(2, ℂ)}

/-- Moving back across a cuff uses the same shear. -/
theorem pair_mem_symm (hneg : (-1 : SL(2, ℂ)) ∈ Γ) {g g' : SL(2, ℂ)} {σ : ℂ}
    (h : g' * (g * Hyperbolic.GoodPants.axisShift σ * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ) :
    g * (g' * Hyperbolic.GoodPants.axisShift σ * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ := by
  have hsq := axisShift_flip_sq σ
  rw [mul_assoc] at h ⊢
  generalize Hyperbolic.GoodPants.axisShift σ * Hyperbolic.GoodPants.flip = a at h hsq ⊢
  have ha' : a⁻¹ = -a := inv_eq_of_mul_eq_one_right (by rw [mul_neg, hsq, neg_neg])
  have key : g * (g' * a)⁻¹ = -1 * (g' * (g * a)⁻¹)⁻¹ := by
    rw [mul_inv_rev g' a, mul_inv_rev g' (g * a)⁻¹, inv_inv, ha']
    simp only [mul_assoc, neg_mul, mul_neg, one_mul]
  rw [key]
  exact mul_mem hneg (inv_mem h)

/-- A real matching of weighted slots with small shears gives glued pants that contain every slot
of nonzero weight. -/
theorem exists_gluedPants_of_matching (hneg : (-1 : SL(2, ℂ)) ∈ Γ) (rot : Equiv.Perm T)
    (rot₃ : ∀ s, rot (rot (rot s)) = s) (rot_ne : ∀ s, rot s ≠ s) (halfLength : T → ℂ)
    (frame : T → SL(2, ℂ))
    (cuff_mem : ∀ s, frame s * Hyperbolic.GoodPants.axisShift (2 * halfLength s) *
      (frame s)⁻¹ ∈ Γ)
    (rot_mem : ∀ s, frame (rot s) *
      (frame s *
        Hyperbolic.GoodPants.seamShift
          (seam (halfLength s) (halfLength (rot s)) (halfLength (rot (rot s)))) *
        Hyperbolic.GoodPants.flip * Hyperbolic.GoodPants.axisShift (halfLength (rot s)))⁻¹ ∈ Γ)
    {R ε : ℝ} (hlen : ∀ s, ‖halfLength s - R‖ ≤ ε) (weight : T → ℝ)
    (hwrot : ∀ s, weight (rot s) = weight s) (m : T → T → ℝ) (hm : ∀ s t, 0 ≤ m s t)
    (hrow : ∀ s, ∑ t, m s t = weight s) (hsymm : ∀ s t, m s t = m t s)
    (hcand : ∀ s t, m s t ≠ 0 → halfLength t = halfLength s ∧ ∃ σ : ℂ, ‖σ - 1‖ ≤ ε / R ∧
      frame t * (frame s * Hyperbolic.GoodPants.axisShift σ * Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ)
    {s₀ : T} (hs₀ : weight s₀ ≠ 0) :
    ∃ S : GluedPants Γ, S.IsGood R ε ∧
      ∃ x : S.Slot, S.frame x = frame s₀ ∧ S.halfLength x = halfLength s₀ := by
  classical
  let A : (T × T) ⊕ T → T × T → ℤ := Sum.elim
    (fun q i => (if i = q then 1 else 0) - (if i = (q.2, q.1) then 1 else 0))
    fun s i => (if i.1 = rot s then 1 else 0) - (if i.1 = s then 1 else 0)
  obtain ⟨M, hM0, hMA⟩ := exists_nat_solution A (fun i => m i.1 i.2) (fun i => hm _ _) (by
    rintro (⟨s, t⟩ | s)
    · simp [A, sub_mul, sum_sub_distrib, Fintype.sum_prod_type, Prod.ext_iff, ite_and, hsymm s t]
    · simp [A, sub_mul, sum_sub_distrib, Fintype.sum_prod_type, hrow, hwrot])
  have hMsymm : ∀ s t, M (s, t) = M (t, s) := fun s t => by
    have h := hMA (Sum.inl (s, t))
    simp [A, sub_mul, sum_sub_distrib] at h
    omega
  have hMrot : ∀ s, ∑ t, M (rot s, t) = ∑ t, M (s, t) := fun s => by
    have h := hMA (Sum.inr s)
    have hone : ∀ (u : T) (f : T → T → ℤ),
        ∑ x, ∑ y, (if x = u then f x y else 0) = ∑ y, f u y := fun u f => by
      rw [sum_comm]; simp
    simp [A, sub_mul, sum_sub_distrib, Fintype.sum_prod_type, hone, sub_eq_zero] at h
    exact_mod_cast h
  obtain ⟨S, _, proj, r, p, hr, hproj, hp, hpne, hpm, hsur⟩ :=
    exists_rot_pair rot rot₃ (fun s t => M (s, t)) hMsymm hMrot
  have hc : ∀ x, halfLength (proj (p x)) = halfLength (proj x) ∧ ∃ σ : ℂ, ‖σ - 1‖ ≤ ε / R ∧
      frame (proj (p x)) * (frame (proj x) * Hyperbolic.GoodPants.axisShift σ *
        Hyperbolic.GoodPants.flip)⁻¹ ∈ Γ :=
    fun x => hcand _ _ fun h => hpm x ((hM0 _).2 h)
  choose σ hσ hσmem using fun x => (hc x).2
  let num := Fintype.equivFin S
  let shear : S → ℂ := fun x => if num x ≤ num (p x) then σ x else σ (p x)
  have hshear : ∀ x, shear (p x) = shear x := fun x => by
    simp only [shear, hp]
    rcases lt_trichotomy (num x) (num (p x)) with h | h | h
    · simp [h.le, not_le.2 h]
    · exact absurd (num.injective h).symm (hpne x)
    · simp [h.le, not_le.2 h]
  refine ⟨{
    Slot := S
    rot := r
    pair := p
    rot_rot_rot := hr
    rot_ne := fun x h => rot_ne (proj x) (by rw [← hproj, h])
    pair_pair := hp
    pair_ne := hpne
    halfLength := fun x => halfLength (proj x)
    shear := shear
    halfLength_pair := fun x => (hc x).1
    shear_pair := hshear
    frame := fun x => frame (proj x)
    cuff_mem := fun x => cuff_mem (proj x)
    rot_mem := fun x => by simp only [hproj]; exact rot_mem (proj x)
    pair_mem := fun x => ?_ }, ⟨fun x => hlen _, fun x => ?_⟩, ?_⟩
  · simp only [shear]
    split_ifs
    · exact hσmem x
    · exact pair_mem_symm hneg (by simpa only [hp] using hσmem (p x))
  · simp only [shear]
    split_ifs <;> exact hσ _
  · obtain ⟨t, -, ht⟩ : ∃ t ∈ (univ : Finset T), m s₀ t ≠ 0 :=
      exists_ne_zero_of_sum_ne_zero ((hrow s₀).trans_ne hs₀)
    obtain ⟨x, hx⟩ := hsur s₀ fun h =>
      ht ((hM0 (s₀, t)).1 (sum_eq_zero_iff.1 h t (mem_univ t)))
    exact ⟨x, by simp [hx], by simp [hx]⟩

end SurfaceSubgroups.Matching
