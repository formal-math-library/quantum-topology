import Canon.Lemmas.Montesinos.Polygon.Discrete
import Canon.Lemmas.Montesinos.Polygon.Incircle

/-!
# Lines that bound a convex polygon

Let the cycle of `r ≥ 3` labels have a polygon, and let an isomorphism of its Coxeter group onto
the group of a plane mirror system send the generators to reflections.  Then, with suitable signs
of the normals, the lines of these reflections are the sides of a convex `r`-gon whose angles are
`k i π / α i`, all vertices being passed in one sense.

## Main results

* `PolygonPlane.IsConvexPolygon`
* `PolygonPlane.exists_convexPolygon`
-/

noncomputable section

open MirrorChamber Real

namespace PolygonPlane

/-- Equal reflections have equal or opposite normals. -/
theorem eq_or_eq_neg_of_reflect_eq {u v : Fin 3 → ℝ} (hu : form u u = 1) (hv : form v v = 1)
    (h : reflect form u = reflect form v) : u = v ∨ u = -v := by
  have h1 := LinearMap.congr_fun h u
  rw [reflect_self hu, reflect_apply] at h1
  have h2 : u = form v u • v := by
    have e : (2 : ℝ) • u = (2 : ℝ) • (form v u • v) := by
      linear_combination (norm := module) h1.symm
    exact smul_right_injective _ two_ne_zero e
  have h3 := hu
  rw [h2] at h3
  simp [hv] at h3
  rcases mul_self_eq_one_iff.1 h3 with h' | h'
  · exact Or.inl (by rw [h2, h', one_smul])
  · exact Or.inr (by rw [h2, h', neg_smul, one_smul])

variable {B' : Type*} {M' : CoxeterMatrix B'} {n : B' → Fin 3 → ℝ}

/-- A conjugate of a reflection is the reflection in the moved normal. -/
theorem rep_conj_simple (hn : IsMirrorSystem form M' n) (g : M'.Group) (k : B') :
    hn.rep (g * M'.simple k * g⁻¹) = reflect form (hn.rep g (n k)) := by
  refine LinearMap.ext fun y => ?_
  rw [map_mul, map_mul, hn.rep_simple, Module.End.mul_apply, Module.End.mul_apply, reflect_apply,
    reflect_apply, map_sub, map_smul, hn.pairing_rep_left, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply, inv_inv]

/-- Generators of an infinite bond have a product of infinite order. -/
theorem not_isOfFinOrder_of_eq_zero (hn : IsMirrorSystem form M' n)
    (hne : (chamber form n).Nonempty) {i j : B'} (h0 : M' i j = 0) :
    ¬IsOfFinOrder (M'.simple i * M'.simple j) := by
  intro hfin
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  have hc := hn.infinite i j h0
  have h1 : n i ≠ n j := fun e => by rw [e, hn.unit] at hc; linarith
  have h2 : n i ≠ -n j := fun e => by
    have := hx i
    rw [e, map_neg, LinearMap.neg_apply] at this
    linarith [hx j]
  have hrep : (reflect form (n i) * reflect form (n j)) ^ m = 1 := by
    rw [← hn.rep_simple, ← hn.rep_simple, ← map_mul, ← map_pow, hpow, map_one]
  obtain ⟨k, hk0, hkm, hk⟩ := exists_eq_neg_cos (hn.unit i) (hn.unit j) h1 h2 hm.ne' hrep
  have hlt : (k : ℝ) * π / m < π := by
    rw [div_lt_iff₀ (by exact_mod_cast hm), mul_comm π]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hkm) pi_pos
  have := cos_lt_cos_of_nonneg_of_le_pi (x := (k : ℝ) * π / m) (y := π) (by positivity) le_rfl hlt
  rw [cos_pi] at this
  have hk1 : cos (k * π / m) < 1 := by
    have h0' : 0 < (k : ℝ) * π / m := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      positivity
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hlt.le h0'
  linarith

variable {r : ℕ}

/-- The sides `m i` of a convex polygon with vertices `v i` on the lines of `m i` and `m (i + 1)`,
whose angle at `v i` is `k i π / α i`. -/
structure IsConvexPolygon (α : ZMod r → ℕ) (m v : ZMod r → Fin 3 → ℝ) (k : ZMod r → ℕ) :
    Prop where
  /-- The normals are unit vectors. -/
  unit : ∀ i, form (m i) (m i) = 1
  /-- The vertices are points of the plane. -/
  mem_future : ∀ i, v i ∈ future
  /-- A vertex is on the side before it. -/
  orth_left : ∀ i, form (m i) (v i) = 0
  /-- A vertex is on the side after it. -/
  orth_right : ∀ i, form (m (i + 1)) (v i) = 0
  /-- The other vertices are inside. -/
  pos : ∀ i j, j ≠ i → j + 1 ≠ i → 0 < form (m i) (v j)
  /-- The angles are proper. -/
  mem_Ioo : ∀ i, 1 ≤ k i ∧ k i < α i
  /-- The angles. -/
  angle : ∀ i, form (m i) (m (i + 1)) = -cos (k i * π / α i)
  /-- Other lines do not meet. -/
  far : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → form (m i) (m j) ≤ -1

/-- With all `k i = 1` the sides make a mirror system. -/
theorem IsConvexPolygon.isMirrorSystem (hr : 3 ≤ r) [NeZero r] {α : ZMod r → ℕ}
    (hα : ∀ i, 2 ≤ α i) {m v : ZMod r → Fin 3 → ℝ} {k : ZMod r → ℕ}
    (h : IsConvexPolygon α m v k) (hk : ∀ i, k i = 1) :
    IsMirrorSystem form (cycleCoxeter hr α hα) m := by
  have hadj : ∀ i, form (m i) (m (i + 1)) = -cos (π / α i) := fun i => by
    rw [h.angle, hk, Nat.cast_one, one_mul]
  refine ⟨form_comm, h.unit, fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [cycleCoxeter_apply] at hij ⊢
    split_ifs at hij ⊢ with h1 h2 h3
    · subst h1; simp [h.unit]
    · subst h2; exact hadj i
    · subst h3; rw [form_comm]; exact hadj j
    · exact absurd rfl hij
  · rw [cycleCoxeter_apply] at hij
    have hne : j ≠ i := fun e => by simp [e] at hij
    have hne1 : j ≠ i + 1 := fun e => by
      simp [hne, ← e] at hij
      linarith [hα i]
    have hne2 : i ≠ j + 1 := fun e => by
      simp [hne, hne1, ← e] at hij
      linarith [hα j]
    exact h.far i j hne hne1 hne2

/-- The vertices are passed in one sense. -/
theorem IsConvexPolygon.sense (hr : 3 ≤ r) [NeZero r] {α : ZMod r → ℕ}
    {m v : ZMod r → Fin 3 → ℝ} {k : ZMod r → ℕ} (h : IsConvexPolygon α m v k) :
    (∀ i, 0 < cross (m i) (m (i + 1)) 2) ∨ ∀ i, cross (m i) (m (i + 1)) 2 < 0 := by
  have : Fact (1 < r) := ⟨by omega⟩
  have hne : ∀ i, cross (m i) (m (i + 1)) ≠ 0 := fun i e => by
    have h' := form_cross_self (m i) (m (i + 1))
    rw [e, h.unit, h.unit, h.angle] at h'
    simp only [map_zero, mul_one, neg_sq] at h'
    have hlt : (k i : ℝ) * π / α i < π := by
      have hk : (k i : ℝ) < α i := by exact_mod_cast (h.mem_Ioo i).2
      rw [div_lt_iff₀ (lt_of_le_of_lt (Nat.cast_nonneg _) hk), mul_comm π]
      exact mul_lt_mul_of_pos_right hk pi_pos
    have h0 : 0 < (k i : ℝ) * π / α i := by
      have : (1 : ℝ) ≤ k i := by exact_mod_cast (h.mem_Ioo i).1
      have : (k i : ℝ) < α i := by exact_mod_cast (h.mem_Ioo i).2
      have : (0 : ℝ) < α i := by linarith
      positivity
    nlinarith [sin_pos_of_pos_of_lt_pi h0 hlt, sin_sq_add_cos_sq ((k i : ℝ) * π / α i)]
  have hv0 : ∀ i, v i ≠ 0 := fun i e => by
    have := (h.mem_future i).1; rw [e] at this; simp at this
  choose t ht using fun i => exists_smul_cross (hne i) (h.orth_left i) (h.orth_right i)
  have ht0 : ∀ i, t i ≠ 0 := fun i e => hv0 i (by rw [ht i, e, zero_smul])
  have hstep : ∀ i, 0 < t i * t (i + 1) := by
    intro i
    have h2 := add_two_ne_self hr i
    have a := h.pos (i + 1 + 1) i h2.symm (by simp)
    have b := h.pos i (i + 1) (add_one_ne_self i) h2
    rw [ht, map_smul, smul_eq_mul] at a b
    have e : form (m (i + 1 + 1)) (cross (m i) (m (i + 1))) =
        form (m i) (cross (m (i + 1)) (m (i + 1 + 1))) := by
      simp only [form_apply, cross, Matrix.cons_val]; ring
    rw [e] at a
    have hp := mul_pos a b
    by_contra hle
    nlinarith [mul_self_nonneg (form (m i) (cross (m (i + 1)) (m (i + 1 + 1))))]
  have hall : ∀ i, 0 < t 0 * t i := by
    intro i
    have key : ∀ j : ℕ, 0 < t 0 * t (j : ZMod r) := by
      intro j
      induction j with
      | zero => simpa using mul_self_pos.2 (ht0 0)
      | succ j ih =>
        push_cast
        by_contra hle
        nlinarith [mul_pos ih (hstep (j : ZMod r)), mul_self_nonneg (t (j : ZMod r))]
    simpa using key i.val
  have hz : ∀ i, 0 < t i * cross (m i) (m (i + 1)) 2 := fun i => by
    have := (h.mem_future i).2
    rwa [ht i, Pi.smul_apply, smul_eq_mul] at this
  rcases lt_or_gt_of_ne (ht0 0) with hs | hs
  · refine Or.inr fun i => ?_
    have hti : t i < 0 := neg_of_mul_pos_right (hall i) hs.le
    exact neg_of_mul_pos_right (hz i) hti.le
  · refine Or.inl fun i => ?_
    have hti : 0 < t i := pos_of_mul_pos_right (hall i) hs.le
    exact pos_of_mul_pos_right (hz i) hti.le

/-- A sum of future vectors is future. -/
theorem sum_mem_future {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {v : ι → Fin 3 → ℝ}
    (hv : ∀ i ∈ s, v i ∈ future) : ∑ i ∈ s, v i ∈ future :=
  Finset.sum_induction_nonempty v (· ∈ future)
    (fun a b ha hb => by simpa using add_mem_future ha hb zero_le_one zero_le_one (by norm_num))
    hs hv

/-- A point inside a convex polygon. -/
theorem IsConvexPolygon.exists_mem_chamber (hr : 3 ≤ r) [NeZero r] {α : ZMod r → ℕ}
    {m v : ZMod r → Fin 3 → ℝ} {k : ZMod r → ℕ} (h : IsConvexPolygon α m v k) :
    ∃ x, x ∈ chamber form m ∧ x ∈ future := by
  have : Fact (1 < r) := ⟨by omega⟩
  refine ⟨∑ j, v j, fun i => ?_, sum_mem_future Finset.univ_nonempty fun j _ => h.mem_future j⟩
  rw [map_sum]
  refine Finset.sum_pos' (fun j _ => ?_) ⟨i + 1, Finset.mem_univ _,
    h.pos i (i + 1) (add_one_ne_self i) (add_two_ne_self hr i)⟩
  by_cases h1 : j = i
  · subst h1; exact (h.orth_left j).ge
  by_cases h2 : j + 1 = i
  · subst h2; exact (h.orth_right j).ge
  · exact (h.pos i j h1 h2).le

/-- **The images of the sides bound a convex polygon.** -/
theorem exists_convexPolygon [Finite B'] (hr : 3 ≤ r) [NeZero r] {α : ZMod r → ℕ}
    (hα : ∀ i, 2 ≤ α i) (hA : 2 < ∑ i, (1 - 1 / (α i : ℝ))) (hn : IsMirrorSystem form M' n)
    (hne : (chamber form n).Nonempty) (hcommon : ∀ z, (∀ b, form (n b) z = 0) → z = 0)
    (φ : (cycleCoxeter hr α hα).Group ≃* M'.Group)
    (hrefl : ∀ i, ∃ g b, φ ((cycleCoxeter hr α hα).simple i) = g * M'.simple b * g⁻¹) :
    ∃ (m v : ZMod r → Fin 3 → ℝ) (k : ZMod r → ℕ), IsConvexPolygon α m v k ∧
      ∀ i, hn.rep (φ ((cycleCoxeter hr α hα).simple i)) = reflect form (m i) := by
  have : Fact (1 < r) := ⟨by omega⟩
  obtain ⟨n₀, hn₀, hx₀, -, -⟩ := exists_polygon hr α hα hA
  choose g b hgb using hrefl
  set u : ZMod r → Fin 3 → ℝ := fun i => hn.rep (g i) (n (b i)) with hu
  have huu : ∀ i, form (u i) (u i) = 1 := fun i => (hn.pairing_rep _ _ _).trans (hn.unit _)
  have hrep : ∀ i, hn.rep (φ ((cycleCoxeter hr α hα).simple i)) = reflect form (u i) := fun i => by
    rw [hgb, rep_conj_simple]
  have hdist : ∀ i j, i ≠ j → u i ≠ u j ∧ u i ≠ -u j := by
    intro i j hij
    have hsim : (cycleCoxeter hr α hα).simple i ≠ (cycleCoxeter hr α hα).simple j := fun e => by
      have e' := congrArg hn₀.rep e
      rw [hn₀.rep_simple, hn₀.rep_simple] at e'
      have hle : form (n₀ i) (n₀ j) < 1 ∧ n₀ i ≠ -n₀ j := by
        refine ⟨?_, fun e2 => ?_⟩
        · by_cases h0 : (cycleCoxeter hr α hα) i j = 0
          · linarith [hn₀.infinite i j h0]
          · rw [hn₀.finite i j h0]
            have h2 : (2 : ℝ) ≤ (cycleCoxeter hr α hα) i j := by
              have := (cycleCoxeter hr α hα).off_diagonal i j hij
              exact_mod_cast (by omega : 2 ≤ (cycleCoxeter hr α hα) i j)
            have : π / (cycleCoxeter hr α hα) i j ≤ π / 2 :=
              div_le_div_of_nonneg_left pi_pos.le two_pos h2
            have h0' : 0 ≤ π / ((cycleCoxeter hr α hα) i j : ℝ) := by positivity
            linarith [cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) this]
        · have a := hx₀ i
          rw [e2, map_neg, LinearMap.neg_apply] at a
          linarith [hx₀ j]
      rcases eq_or_eq_neg_of_reflect_eq (hn₀.unit i) (hn₀.unit j) e' with h | h
      · rw [h, hn₀.unit] at hle; exact lt_irrefl 1 hle.1
      · exact hle.2 h
    constructor <;> intro e <;> refine hsim (φ.injective (hn.rep_injective hne ?_)) <;>
      rw [hrep, hrep, e]
    exact LinearMap.ext fun y => by simp [reflect_apply]
  -- meeting and missing lines
  have hadj : ∀ i, form (u i) (u (i + 1)) ^ 2 < 1 := by
    intro i
    obtain ⟨h1, h2⟩ := hdist i (i + 1) (Ne.symm (add_one_ne_self i))
    have hp : (reflect form (u i) * reflect form (u (i + 1))) ^ α i = 1 := by
      have e := (cycleCoxeter hr α hα).toCoxeterSystem.simple_mul_simple_pow i (i + 1)
      rw [(cycleCoxeter hr α hα).toCoxeterSystem_simple] at e
      rw [← hrep, ← hrep, ← map_mul, ← map_mul, ← map_pow, ← map_pow]
      have hM : (cycleCoxeter hr α hα) i (i + 1) = α i := by
        rw [cycleCoxeter_apply, if_neg (add_one_ne_self i), if_pos rfl]
      rw [← hM, e, map_one, map_one]
    have hαi := hα i
    obtain ⟨k, hk0, hkα, hk⟩ := exists_eq_neg_cos (huu _) (huu _) h1 h2 (by omega) hp
    rw [hk, neg_sq]
    have hlt : (k : ℝ) * π / α i < π := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < α i)), mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hkα) pi_pos
    have h0 : 0 < (k : ℝ) * π / α i := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have : (0 : ℝ) < α i := by exact_mod_cast (by omega : 0 < α i)
      positivity
    nlinarith [sin_pos_of_pos_of_lt_pi h0 hlt, sin_sq_add_cos_sq ((k : ℝ) * π / α i)]
  have hmeet : ∀ i j, form (u i) (u j) ^ 2 < 1 → i ≠ j → j = i + 1 ∨ i = j + 1 := by
    intro i j hc hij
    by_contra hcon
    simp only [not_or] at hcon
    have h0 : (cycleCoxeter hr α hα) i j = 0 := by
      rw [cycleCoxeter_apply, if_neg (Ne.symm hij), if_neg hcon.1, if_neg hcon.2]
    refine not_isOfFinOrder_of_eq_zero hn₀ ⟨_, hx₀⟩ h0 ?_
    have hfin := isOfFinOrder_of_sq_lt_one hn hne (hrep i) (hrep j) (huu i) (huu j) hc
    rw [← map_mul] at hfin
    obtain ⟨N, hN, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, φ.injective (by rw [map_pow, hpow, map_one])⟩
  choose v hvf hvl hvr using fun i =>
    exists_future_orthogonal (huu i) (huu (i + 1)) (hadj i)
  -- no third line through a vertex
  have hoff : ∀ i j, j ≠ i → j + 1 ≠ i → form (u i) (v j) ≠ 0 := by
    intro i j h1 h2 hz
    obtain ⟨a1, a2⟩ := hdist j i h1
    obtain ⟨b1, b2⟩ := hdist (j + 1) i h2
    have c1 := sq_lt_one_of_orthogonal (huu j) (huu i) (hvf j) (hvl j) hz a1 a2
    have c2 := sq_lt_one_of_orthogonal (huu (j + 1)) (huu i) (hvf j) (hvr j) hz b1 b2
    have d1 : j = i + 1 := (hmeet j i c1 h1).resolve_left (Ne.symm h2)
    have d2 : i = j + 1 + 1 := (hmeet (j + 1) i c2 h2).resolve_right fun e =>
      h1 (add_right_cancel e)
    have h3 : (3 : ℕ) = r := by
      have h' : ((3 : ℕ) : ZMod r) = 0 := by
        rw [d1] at d2
        push_cast
        linear_combination -d2
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 r).1 h')
      omega
    have hall : ∀ l, form (u l) (v j) = 0 := by
      intro l
      have hl : l = j ∨ l = j + 1 ∨ l = j + 1 + 1 := by
        have hcast : l = j + (((l - j).val : ℕ) : ZMod r) := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]
        have hlt := (l - j).val_lt
        obtain e | e | e : (l - j).val = 0 ∨ (l - j).val = 1 ∨ (l - j).val = 2 := by omega
        all_goals rw [e] at hcast
        · exact Or.inl (by simpa using hcast)
        · exact Or.inr (Or.inl (by simpa using hcast))
        · refine Or.inr (Or.inr ?_)
          push_cast at hcast
          linear_combination hcast
      rcases hl with rfl | rfl | rfl
      exacts [hvl _, hvr _, d2 ▸ hz]
    have hfix : ∀ w : (cycleCoxeter hr α hα).Group, hn.rep (φ w) (v j) = v j := by
      intro w
      induction w using (cycleCoxeter hr α hα).toCoxeterSystem.simple_induction_left with
      | one => simp
      | mul_simple_left w l ih =>
        rw [(cycleCoxeter hr α hα).toCoxeterSystem_simple, map_mul, map_mul, Module.End.mul_apply,
          ih, hrep,
          reflect_apply, hall l]
        simp
    have hvz : v j = 0 := hcommon _ fun c => by
      have e := hfix (φ.symm (M'.simple c))
      rw [MulEquiv.apply_symm_apply, hn.rep_simple, reflect_apply, sub_eq_self] at e
      have := congrArg (form (n c)) e
      simpa [hn.unit] using this
    exact absurd (hvf j).1 (by simp [hvz])
  -- the sides
  have hside : ∀ i j, j ≠ i → j + 1 ≠ i →
      0 < form (u i) (v (i + 1)) * form (u i) (v j) := by
    intro i
    have step : ∀ l : ℕ, l + 3 ≤ r →
        0 < form (u i) (v (i + 1)) * form (u i) (v (i + 1 + (l : ZMod r))) := by
      have nz : ∀ l : ℕ, l + 3 ≤ r → i + 1 + (l : ZMod r) ≠ i ∧ i + 1 + (l : ZMod r) + 1 ≠ i := by
        intro l hl
        constructor <;> intro e
        · have h' : ((l + 1 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination e
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ r).1 h')
          omega
        · have h' : ((l + 2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination e
          have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ r).1 h')
          omega
      intro l
      induction l with
      | zero =>
        intro hl
        have := hoff i _ (nz 0 hl).1 (nz 0 hl).2
        simp only [Nat.cast_zero, add_zero] at this ⊢
        exact mul_self_pos.2 this
      | succ l ih =>
        intro hl
        have ih' := ih (by omega)
        obtain ⟨p1, p2⟩ := nz l (by omega)
        obtain ⟨q1, q2⟩ := nz (l + 1) hl
        set p := i + 1 + (l : ZMod r) with hp
        have hq : i + 1 + ((l + 1 : ℕ) : ZMod r) = p + 1 := by push_cast; rw [hp]; ring
        rw [hq] at q1 q2 ⊢
        set a := form (u i) (v p) with ha
        set c := form (u i) (v (p + 1)) with hc
        by_contra hle
        have hac : a * c ≤ 0 := by
          by_contra hac
          nlinarith [mul_pos ih' (not_le.1 hac), mul_self_nonneg a]
        have hsum : 0 < |c| + |a| :=
          add_pos_of_pos_of_nonneg (abs_pos.2 (hoff i _ q1 q2)) (abs_nonneg _)
        set z := |c| • v p + |a| • v (p + 1) with hz
        have hzf : z ∈ future :=
          add_mem_future (hvf _) (hvf _) (abs_nonneg _) (abs_nonneg _) hsum
        have hz1 : form (u i) z = 0 := by
          simp only [hz, map_add, map_smul, smul_eq_mul, ← ha, ← hc]
          rcases le_total 0 a with h' | h'
          · rw [abs_of_nonneg h']
            rcases le_total 0 c with h'' | h''
            · rw [abs_of_nonneg h'']; nlinarith
            · rw [abs_of_nonpos h'']; ring
          · rw [abs_of_nonpos h']
            rcases le_total 0 c with h'' | h''
            · rw [abs_of_nonneg h'']; ring
            · rw [abs_of_nonpos h'']; nlinarith
        have hz2 : form (u (p + 1)) z = 0 := by
          simp [hz, hvr, hvl]
        obtain ⟨e1, e2⟩ := hdist i (p + 1) (Ne.symm q1)
        rcases hmeet i (p + 1) (sq_lt_one_of_orthogonal (huu _) (huu _) hzf hz1 hz2 e1 e2)
          (Ne.symm q1) with h | h
        · exact p1 (add_right_cancel h)
        · exact q2 h.symm
    intro j h1 h2
    have hval : j = i + 1 + (((j - (i + 1)).val : ℕ) : ZMod r) := by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    have hlt := (j - (i + 1)).val_lt
    rw [hval]
    refine step _ ?_
    by_contra hlt2
    obtain e | e : (j - (i + 1)).val = r - 1 ∨ (j - (i + 1)).val = r - 2 := by omega
    all_goals rw [e, Nat.cast_sub (by omega), ZMod.natCast_self] at hval
    · exact h1 (by rw [hval]; push_cast; ring)
    · exact h2 (by rw [hval]; push_cast; ring)
  set ε : ZMod r → ℝ := fun i => if 0 < form (u i) (v (i + 1)) then 1 else -1 with hε
  have hε2 : ∀ i, ε i * ε i = 1 := fun i => by simp only [hε]; split_ifs <;> norm_num
  set m : ZMod r → Fin 3 → ℝ := fun i => ε i • u i with hm
  have hmu : ∀ i, form (m i) (m i) = 1 := fun i => by simp [hm, huu, hε2]
  have hmrep : ∀ i, hn.rep (φ ((cycleCoxeter hr α hα).simple i)) = reflect form (m i) := fun i => by
    rw [hrep]
    refine LinearMap.ext fun y => ?_
    simp only [reflect_apply, hm, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_smul]
    match_scalars <;> first | ring1 | linear_combination (2 * form (u i) y) * hε2 i
  have hpos : ∀ i j, j ≠ i → j + 1 ≠ i → 0 < form (m i) (v j) := fun i j h1 h2 => by
    have h := hside i j h1 h2
    simp only [hm, hε, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split_ifs with h'
    · rw [one_mul]; exact pos_of_mul_pos_right h h'.le
    · rw [neg_one_mul, neg_pos]; exact neg_of_mul_pos_right h (not_lt.1 h')
  have hne' : ∀ i j, i ≠ j → m i ≠ m j ∧ m i ≠ -m j := fun i j hij => by
    constructor <;> intro e
    · have h' := hn.rep_injective hne (a₁ := φ ((cycleCoxeter hr α hα).simple i))
        (a₂ := φ ((cycleCoxeter hr α hα).simple j))
        (by rw [hmrep, hmrep, e])
      obtain ⟨e1, -⟩ := hdist i j hij
      have h'' := congrArg hn.rep h'
      rw [hrep, hrep] at h''
      exact (eq_or_eq_neg_of_reflect_eq (huu i) (huu j) h'').elim e1 (hdist i j hij).2
    · have h' := hn.rep_injective hne (a₁ := φ ((cycleCoxeter hr α hα).simple i))
        (a₂ := φ ((cycleCoxeter hr α hα).simple j))
        (by rw [hmrep, hmrep, e]; exact LinearMap.ext fun y => by simp [reflect_apply])
      have h'' := congrArg hn.rep h'
      rw [hrep, hrep] at h''
      exact (eq_or_eq_neg_of_reflect_eq (huu i) (huu j) h'').elim (hdist i j hij).1
        (hdist i j hij).2
  have hk : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ k < α i ∧ form (m i) (m (i + 1)) = -cos (k * π / α i) := by
    intro i
    obtain ⟨h1, h2⟩ := hne' i (i + 1) (Ne.symm (add_one_ne_self i))
    refine exists_eq_neg_cos (hmu _) (hmu _) h1 h2 (by linarith [hα i] : α i ≠ 0) ?_
    have e := (cycleCoxeter hr α hα).toCoxeterSystem.simple_mul_simple_pow i (i + 1)
    rw [(cycleCoxeter hr α hα).toCoxeterSystem_simple] at e
    have hM : (cycleCoxeter hr α hα) i (i + 1) = α i := by
      rw [cycleCoxeter_apply, if_neg (add_one_ne_self i), if_pos rfl]
    rw [← hmrep, ← hmrep, ← map_mul, ← map_mul, ← map_pow, ← map_pow, ← hM, e, map_one, map_one]
  choose k hk0 hk1 hk2 using hk
  have hml : ∀ i, form (m i) (v i) = 0 := fun i => by simp [hm, hvl]
  have hmr : ∀ i, form (m (i + 1)) (v i) = 0 := fun i => by simp [hm, hvr]
  refine ⟨m, v, k, ⟨hmu, hvf, hml, hmr, hpos, fun i => ⟨hk0 i, hk1 i⟩, hk2,
    fun i j hji hj1 hj2 => ?_⟩, hmrep⟩
  have hc : 1 ≤ form (m i) (m j) ^ 2 := by
    by_contra hc
    have e : form (m i) (m j) ^ 2 = form (u i) (u j) ^ 2 := by
      simp only [hm, map_smul, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_pow, mul_pow, sq (ε i), sq (ε j), hε2, hε2]; ring
    exact (hmeet i j (e ▸ not_le.1 hc) (Ne.symm hji)).elim hj1 hj2
  by_contra hgt
  set c := form (m i) (m j) with hcdef
  have hcpos : 0 < c := by
    by_contra h'
    nlinarith
  set p := m j - c • m i with hp
  have hpp : form p p ≤ 0 := by
    simp only [hp, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hmu,
      form_comm (m j) (m i), ← hcdef]
    nlinarith
  have ha : 0 < form (m j) (v i) := hpos j i (Ne.symm hji) (Ne.symm hj1)
  have hb : 0 < form (m i) (v j) := hpos i j hji (Ne.symm hj2)
  have hpi : form p (v i) = form (m j) (v i) := by simp [hp, hml]
  have hpj : form p (v j) = -(c * form (m i) (v j)) := by simp [hp, hml]
  have hp0 : p ≠ 0 := fun e => by rw [e] at hpi; simp at hpi; linarith
  have := form_mul_form_pos hpp hp0 (hvf i) (hvf j)
  rw [hpi, hpj] at this
  nlinarith [mul_pos ha (mul_pos hcpos hb)]

end PolygonPlane

end
