import Canon.Lemmas.Coxeter.Deligne.RootSign
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Chambers of reflection representations

Unit normals `n i` in a space with a symmetric bilinear form make a mirror system for a Coxeter
matrix `M` if two of them have product `-cos (π / M i j)` when `M i j` is finite and at most `-1`
when it is infinite.  The reflections then represent the Coxeter group, and for a point `x` of
the chamber, on the positive side of every normal, the side of `w x` at the normal `s` is negative
exactly when `s` is a left descent of `w` (the lemma of Tits).

## Main results

* `MirrorChamber.IsMirrorSystem.isLiftable`
* `MirrorChamber.IsMirrorSystem.pairing_pos`, `MirrorChamber.IsMirrorSystem.pairing_neg`
* `MirrorChamber.IsMirrorSystem.eq_one_of_mem_chamber`
-/

noncomputable section

namespace MirrorChamber

open CoxeterMatrix (altWord)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (β : LinearMap.BilinForm ℝ V)

/-- The reflection in the hyperplane orthogonal to a unit vector. -/
def reflect (u : V) : Module.End ℝ V :=
  LinearMap.id - ((2 : ℝ) • β u).smulRight u

theorem reflect_apply (u x : V) : reflect β u x = x - (2 * β u x) • u := by
  simp [reflect]

variable {β}

/-- The reflection in a unit vector negates it. -/
theorem reflect_self {u : V} (hu : β u u = 1) : reflect β u u = -u := by
  rw [reflect_apply, hu, mul_one, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub]

/-- The reflection in a unit vector is an involution. -/
theorem reflect_reflect {u : V} (hu : β u u = 1) (x : V) : reflect β u (reflect β u x) = x := by
  rw [reflect_apply β u (reflect β u x), reflect_apply, map_sub, map_smul, hu, smul_eq_mul]
  module

/-- Reflections are self-adjoint. -/
theorem pairing_reflect (hsymm : ∀ x y, β x y = β y x) (u x y : V) :
    β x (reflect β u y) = β (reflect β u x) y := by
  simp only [reflect_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hsymm x u]
  ring

variable (β) {B : Type*} (M : CoxeterMatrix B) (n : B → V)

/-- Unit normals with the mutual products of the mirrors of a chamber of `M`. -/
structure IsMirrorSystem : Prop where
  /-- The form is symmetric. -/
  symm : ∀ x y, β x y = β y x
  /-- The normals are unit vectors. -/
  unit : ∀ i, β (n i) (n i) = 1
  /-- Normals of a finite bond. -/
  finite : ∀ i j, M i j ≠ 0 → β (n i) (n j) = -Real.cos (Real.pi / M i j)
  /-- Normals of an infinite bond. -/
  infinite : ∀ i j, M i j = 0 → β (n i) (n j) ≤ -1

variable {β M n}

/-- Every vector is a combination of two normals of a finite bond and a vector orthogonal to
both. -/
theorem exists_eq_add_orthogonal {u v : V} (hsymm : ∀ x y, β x y = β y x) (hu : β u u = 1)
    (hv : β v v = 1) (hc : β u v ^ 2 ≠ 1) (x : V) :
    ∃ (a b : ℝ) (y : V), x = a • u + b • v + y ∧ β u y = 0 ∧ β v y = 0 := by
  have hd : 1 - β u v ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hc)
  refine ⟨(β u x - β u v * β v x) / (1 - β u v ^ 2), (β v x - β u v * β u x) / (1 - β u v ^ 2),
    x - ((β u x - β u v * β v x) / (1 - β u v ^ 2)) • u -
      ((β v x - β u v * β u x) / (1 - β u v ^ 2)) • v, by abel, ?_, ?_⟩ <;>
    simp only [map_sub, map_smul, smul_eq_mul, hu, hv, hsymm v u] <;> field_simp <;> ring

/-- The sides met along a dihedral orbit. -/
theorem IsMirrorSystem.exists_coeffs (h : IsMirrorSystem β M n) (s t : B) (hst : s ≠ t) :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = 1 ∧
      (∀ k, b (k + 2) = -(2 * β (n s) (n t)) * b (k + 1) - b k) ∧
      ∀ k, M s t = 0 ∨ k ≤ M s t → 0 ≤ b k := by
  by_cases h0 : M s t = 0
  · set c := -(2 * β (n s) (n t))
    have hc : 2 ≤ c := by have := h.infinite s t h0; simp only [c]; linarith
    let p : ℕ → ℝ × ℝ := fun k => (fun q => (q.2, c * q.2 - q.1))^[k] (0, 1)
    have hp : ∀ k, p (k + 1) = ((p k).2, c * (p k).2 - (p k).1) := fun k =>
      Function.iterate_succ_apply' _ k _
    refine ⟨fun k => (p k).1, rfl, rfl, fun k => by simp [hp], ?_⟩
    have hmono : ∀ k, 0 ≤ (p k).1 ∧ (p k).1 ≤ (p k).2 := by
      intro k
      induction k with
      | zero => norm_num [p]
      | succ k ih => rw [hp]; exact ⟨ih.1.trans ih.2, by nlinarith⟩
    exact fun k _ => (hmono k).1
  · obtain ⟨b, hb0, hb1, hb, hbn⟩ := M.exists_dihedral_coeffs s t hst
    refine ⟨b, hb0, hb1, fun k => ?_, hbn⟩
    rw [hb, h.finite s t h0]
    simp [CoxeterMatrix.geometricCartanMatrix, h0]

/-- The reflections satisfy the relations of the Coxeter matrix. -/
theorem IsMirrorSystem.isLiftable (h : IsMirrorSystem β M n) :
    M.IsLiftable fun i => reflect β (n i) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    exact LinearMap.ext fun x => by simpa using reflect_reflect (h.unit i) x
  by_cases h0 : M i j = 0
  · rw [h0, pow_zero]
  classical
  -- the plane of the two normals, in the coordinates of the geometric representation
  set c := β (n i) (n j) with hc
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1 - 2 * c * (-p.2 - 2 * c * p.1), -p.2 - 2 * c * p.1)
  have hm : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
  have hcos : c = CoxeterSimple.coeff M i j := h.finite i j h0
  have hc1 : c ^ 2 ≠ 1 := by
    have hlt : Real.pi / M i j < Real.pi := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M i j))]
      nlinarith [Real.pi_pos, show (2 : ℝ) ≤ M i j by exact_mod_cast hm]
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < Real.pi / M i j by have := Real.pi_pos; positivity) hlt
    rw [hcos, CoxeterSimple.coeff, neg_sq]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / M i j), hs]
  -- one turn of the pair on a combination of the normals
  have stepV : ∀ a b : ℝ, (reflect β (n i) * reflect β (n j)) (a • n i + b • n j) =
      (T (a, b)).1 • n i + (T (a, b)).2 • n j := by
    intro a b
    simp only [Module.End.mul_apply, reflect_apply, map_add, map_sub, map_smul,
      h.unit, h.symm (n j) (n i), ← hc, T]
    module
  have stepF : ∀ a b : ℝ, (CoxeterSimple.refl M i * CoxeterSimple.refl M j)
      (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (T (a, b)).1 • Finsupp.single i 1 + (T (a, b)).2 • Finsupp.single j 1 := by
    intro a b
    simp only [LinearEquiv.mul_apply, CoxeterSimple.refl, Module.reflection_apply, map_add,
      map_sub, map_smul, CoxeterSimple.form_single, CoxeterSimple.coeff_self,
      CoxeterSimple.coeff_symm M j i, ← hcos, T]
    module
  have powV : ∀ (k : ℕ) (a b : ℝ), ((reflect β (n i) * reflect β (n j)) ^ k) (a • n i + b • n j) =
      (T^[k] (a, b)).1 • n i + (T^[k] (a, b)).2 • n j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [pow_succ', Module.End.mul_apply, ih, stepV, Function.iterate_succ_apply']
  have powF : ∀ (k : ℕ) (a b : ℝ), ((CoxeterSimple.refl M i * CoxeterSimple.refl M j) ^ k)
      (a • Finsupp.single i 1 + b • Finsupp.single j 1) =
      (T^[k] (a, b)).1 • Finsupp.single i 1 + (T^[k] (a, b)).2 • Finsupp.single j 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a b
      rw [pow_succ', LinearEquiv.mul_apply, ih, stepF, Function.iterate_succ_apply']
  have hT : ∀ a b : ℝ, T^[M i j] (a, b) = (a, b) := by
    intro a b
    have e := powF (M i j) a b
    rw [CoxeterSimple.refl_mul_refl_pow M i j hij] at e
    have e1 := congrArg (fun f => f i) e
    have e2 := congrArg (fun f => f j) e
    simp [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij)] at e1 e2
    exact Prod.ext e1.symm e2.symm
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, b, y, rfl, hy1, hy2⟩ :=
    exists_eq_add_orthogonal h.symm (h.unit i) (h.unit j) hc1 x
  have hfix : ∀ k : ℕ, ((reflect β (n i) * reflect β (n j)) ^ k) y = y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, reflect_apply β (n j) y, hy2]
      simp [reflect_apply, hy1, ih]
  rw [map_add, powV, hT, hfix, Module.End.one_apply]

/-- The reflection representation of the Coxeter group. -/
def IsMirrorSystem.rep (h : IsMirrorSystem β M n) : M.Group →* Module.End ℝ V :=
  M.toCoxeterSystem.lift ⟨fun i => reflect β (n i), h.isLiftable⟩

theorem IsMirrorSystem.rep_simple (h : IsMirrorSystem β M n) (i : B) :
    h.rep (M.simple i) = reflect β (n i) := by
  rw [← M.toCoxeterSystem_simple]
  exact M.toCoxeterSystem.lift_apply_simple h.isLiftable i

/-- The representation preserves the form. -/
theorem IsMirrorSystem.pairing_rep (h : IsMirrorSystem β M n) (w : M.Group) (x y : V) :
    β (h.rep w x) (h.rep w y) = β x y := by
  induction w using M.toCoxeterSystem.simple_induction_left generalizing x y with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, M.toCoxeterSystem_simple, h.rep_simple, Module.End.mul_apply,
      Module.End.mul_apply, pairing_reflect h.symm, reflect_reflect (h.unit i), ih]

/-- The inverse is the adjoint. -/
theorem IsMirrorSystem.pairing_rep_left (h : IsMirrorSystem β M n) (w : M.Group) (x y : V) :
    β x (h.rep w y) = β (h.rep w⁻¹ x) y := by
  rw [← h.pairing_rep w (h.rep w⁻¹ x) y, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Module.End.one_apply]

/-- The chamber: the points on the positive side of every normal. -/
def chamber (β : LinearMap.BilinForm ℝ V) (n : B → V) : Set V :=
  {x | ∀ i, 0 < β (n i) x}

/-- A dihedral prefix carries the side at `s` to a non-negative combination of the two sides. -/
theorem IsMirrorSystem.exists_side_altWord (h : IsMirrorSystem β M n) (s t : B) (hst : s ≠ t)
    (k : ℕ) (hk : M s t = 0 ∨ k < M s t) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ y,
      β (n s) (h.rep (M.toCoxeterSystem.wordProd (altWord t s k)) y) =
        a * β (n s) y + b * β (n t) y := by
  obtain ⟨c, hc0, hc1, hc, hcn⟩ := h.exists_coeffs s t hst
  have H : ∀ k j (s' t' : B), (s' = s ∧ t' = t ∨ s' = t ∧ t' = s) →
      (M s t = 0 ∨ j + 1 + k ≤ M s t) →
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ y,
        β (c (j + 1) • n s' + c j • n t')
            (h.rep (M.toCoxeterSystem.wordProd (altWord t' s' k)) y) =
          a * β (n s) y + b * β (n t) y := by
    intro k
    induction k with
    | zero =>
      intro j s' t' hp hj
      have h1 : 0 ≤ c (j + 1) := hcn _ (by omega)
      have h2 : 0 ≤ c j := hcn _ (by omega)
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, h1, h2, fun y => by simp [altWord]⟩
      · exact ⟨_, _, h2, h1, fun y => by simp [altWord, add_comm]⟩
    | succ k ih =>
      intro j s' t' hp hj
      obtain ⟨a, b, ha, hb, hab⟩ := ih (j + 1) t' s'
        (by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by omega)
      refine ⟨a, b, ha, hb, fun y => ?_⟩
      have hpair : β (n s') (n t') = β (n s) (n t) := by
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [rfl, h.symm _ _]
      rw [← hab y, altWord, CoxeterSystem.wordProd_cons, map_mul, M.toCoxeterSystem_simple,
        h.rep_simple, Module.End.mul_apply, pairing_reflect h.symm]
      congr 2
      simp only [reflect_apply, map_add, map_smul, h.unit, h.symm (n t') (n s'),
        hpair, hc]
      module
  obtain ⟨a, b, ha, hb, hab⟩ := H k 0 s t (Or.inl ⟨rfl, rfl⟩) (by omega)
  have hab' : ∀ y, β (n s) (h.rep (M.toCoxeterSystem.wordProd (altWord t s k)) y) =
      a * β (n s) y + b * β (n t) y := fun y => by simpa [hc0, hc1] using hab y
  refine ⟨a, b, ha, hb, ?_, hab'⟩
  by_contra hne
  simp only [not_or, not_not] at hne
  have := hab' (h.rep (M.toCoxeterSystem.wordProd (altWord t s k))⁻¹ (n s))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
    h.unit, hne.1, hne.2] at this
  norm_num at this

/-- **The lemma of Tits.**  Away from the left descents the moved chamber is on the positive
side. -/
theorem IsMirrorSystem.pairing_pos (h : IsMirrorSystem β M n) {x : V} (hx : x ∈ chamber β n)
    (w : M.Group) (s : B) (hs : ¬M.toCoxeterSystem.IsLeftDescent w s) :
    0 < β (n s) (h.rep w x) := by
  induction hlen : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w s with
  | _ N ih =>
    by_cases hw : w = 1
    · subst hw; simpa using hx s
    obtain ⟨t, ht⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hw
    have hst : s ≠ t := by rintro rfl; exact hs ht
    obtain ⟨k, w', hwk, hl, ht', hs'⟩ := M.exists_altWord_prefix w t s hs
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [altWord] at hwk
      exact ht' (hwk ▸ ht)
    have hkm : M s t = 0 ∨ k < M s t := by
      by_contra hc
      obtain ⟨hm0, hle⟩ := not_or.1 hc
      exact hs (M.isLeftDescent_of_altWord_prefix w w' s t k hm0 (not_lt.1 hle) hwk hl)
    obtain ⟨a, b, ha, hb, hne, hab⟩ := h.exists_side_altWord s t hst k hkm
    have p1 := ih _ (by omega) w' s hs' rfl
    have p2 := ih _ (by omega) w' t ht' rfl
    rw [hwk, map_mul, Module.End.mul_apply, hab]
    rcases hne with hne | hne
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hne)) p1)
        (mul_nonneg hb p2.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha p1.le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm hne)) p2)

/-- At a left descent the moved chamber is on the negative side. -/
theorem IsMirrorSystem.pairing_neg (h : IsMirrorSystem β M n) {x : V} (hx : x ∈ chamber β n)
    (w : M.Group) (s : B) (hs : M.toCoxeterSystem.IsLeftDescent w s) :
    β (n s) (h.rep w x) < 0 := by
  have h' := h.pairing_pos hx _ s (M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 hs)
  rw [map_mul, M.toCoxeterSystem_simple, h.rep_simple, Module.End.mul_apply,
    pairing_reflect h.symm, reflect_self (h.unit s), map_neg, LinearMap.neg_apply] at h'
  linarith

/-- No mirror meets a moved chamber. -/
theorem IsMirrorSystem.pairing_ne_zero (h : IsMirrorSystem β M n) {x : V} (hx : x ∈ chamber β n)
    (w : M.Group) (s : B) : β (n s) (h.rep w x) ≠ 0 := by
  by_cases hs : M.toCoxeterSystem.IsLeftDescent w s
  · exact (h.pairing_neg hx w s hs).ne
  · exact (h.pairing_pos hx w s hs).ne'

/-- Only the identity moves a point of the chamber into the chamber. -/
theorem IsMirrorSystem.eq_one_of_mem_chamber (h : IsMirrorSystem β M n) {x : V}
    (hx : x ∈ chamber β n) {w : M.Group} (hw : h.rep w x ∈ chamber β n) : w = 1 := by
  by_contra hne
  obtain ⟨t, ht⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hne
  exact absurd (hw t) (h.pairing_neg hx w t ht).not_gt

/-- The representation is faithful when the chamber is not empty. -/
theorem IsMirrorSystem.rep_injective (h : IsMirrorSystem β M n) (hne : (chamber β n).Nonempty) :
    Function.Injective h.rep := by
  obtain ⟨x, hx⟩ := hne
  refine fun w w' e => inv_mul_eq_one.1 (h.eq_one_of_mem_chamber hx ?_) 
  rw [map_mul, ← e, ← map_mul, inv_mul_cancel, map_one]
  simpa using hx

end MirrorChamber

end
