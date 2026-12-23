/-
Modular covers of `SL(2, ZMod (2 ^ n))`: the base of the induction and the inductive step.
-/
import Canon.Lemmas.ModularGroup.CentralCover

/-!
# Modular covers whose level is a power of two

Two steps of the proof that a finite modular cover with `s ^ 4 = 1` is injective, for levels that
are powers of two.

* `ModularGroup.IsModularCover.injective_of_level_two`: a modular cover of level two is injective.
* `ModularGroup.IsModularCover.exists_complement_two`: in a modular cover of level `2 ^ (k + 1)`
  with `1 ≤ k`, `s ^ 4 = 1` and kernel of exponent two, the elements `t ^ 2 ^ k`, its conjugate by
  `s`, and the conjugate of the latter by `t` generate a normal subgroup that meets the kernel
  trivially and maps onto the kernel of the reduction modulo `2 ^ k`.
-/

open Matrix MatrixGroups ModularGroup Matrix.SpecialLinearGroup

universe u

namespace ModularGroup

namespace LevelTwo

/-! ### Matrices -/

/-- Conjugating an upper unitriangular matrix by the class of `S` gives a lower unitriangular
matrix. -/
theorem coe_map_S_mul_mul_inv {R : Type*} [CommRing R] (u : SL(2, R)) (x : R)
    (hu : (u : Matrix (Fin 2) (Fin 2) R) = !![1, x; 0, 1]) :
    ((SpecialLinearGroup.map (Int.castRingHom R) S * u *
      (SpecialLinearGroup.map (Int.castRingHom R) S)⁻¹ : SL(2, R)) :
        Matrix (Fin 2) (Fin 2) R) = !![1, 0; -x, 1] := by
  rw [coe_mul, coe_mul, coe_inv, coe_map_SB, hu, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugating a lower unitriangular matrix by the class of `T`. -/
theorem coe_map_T_mul_mul_inv {R : Type*} [CommRing R] (v : SL(2, R)) (w : R)
    (hv : (v : Matrix (Fin 2) (Fin 2) R) = !![1, 0; w, 1]) :
    ((SpecialLinearGroup.map (Int.castRingHom R) T * v *
      (SpecialLinearGroup.map (Int.castRingHom R) T)⁻¹ : SL(2, R)) :
        Matrix (Fin 2) (Fin 2) R) = !![1 + w, -w; w, 1 - w] := by
  rw [coe_mul, coe_mul, coe_inv, coe_map_T, hv, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- The product of an upper unitriangular matrix, a lower unitriangular matrix and a conjugate of
a lower unitriangular matrix, when the products of the three parameters vanish. -/
theorem mul_mul_of_mul_eq_zero {R : Type*} [CommRing R] {a b w : R} (hab : a * b = 0)
    (haw : a * w = 0) (hbw : b * w = 0) :
    (!![1, a; 0, 1] * !![1, 0; b, 1] * !![1 + w, -w; w, 1 - w] : Matrix (Fin 2) (Fin 2) R) =
      !![1 + w, a - w; b + w, 1 - w] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 + w) * hab + haw
  · linear_combination (-w) * hab - haw
  · linear_combination hbw
  · linear_combination hbw

/-- A matrix of determinant one whose diagonal entries agree and whose other entries vanish
commutes with every matrix of determinant one. -/
theorem commute_of_coe_eq_diagonal {R : Type*} [CommRing R] {m : SL(2, R)} {u v : R}
    (hm : (m : Matrix (Fin 2) (Fin 2) R) = !![u, 0; 0, v]) (huv : u = v) (g : SL(2, R)) :
    m * g = g * m := by
  subst huv
  apply Subtype.ext
  rw [coe_mul, coe_mul, hm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- The class of `2 ^ (k + 1)` modulo `2 ^ (k + 1)` vanishes. -/
theorem two_pow_succ_eq_zero (k : ℕ) : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
  have h := ZMod.natCast_self (2 ^ (k + 1))
  push_cast at h
  exact h

/-- Twice the class of `2 ^ k` modulo `2 ^ (k + 1)` vanishes. -/
theorem two_mul_two_pow_eq_zero (k : ℕ) : 2 * (2 : ZMod (2 ^ (k + 1))) ^ k = 0 := by
  rw [← pow_succ']
  exact two_pow_succ_eq_zero k

/-- The square of the class of `2 ^ k` modulo `2 ^ (k + 1)` vanishes when `1 ≤ k`. -/
theorem two_pow_mul_two_pow_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    (2 : ZMod (2 ^ (k + 1))) ^ k * (2 : ZMod (2 ^ (k + 1))) ^ k = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := two_pow_succ_eq_zero (j + 1)
  have e : (2 : ZMod (2 ^ (j + 1 + 1))) ^ (j + 1) * (2 : ZMod (2 ^ (j + 1 + 1))) ^ (j + 1) =
      (2 : ZMod (2 ^ (j + 1 + 1))) ^ (j + 1 + 1) * 2 ^ j := by ring
  rw [e, h, zero_mul]

/-- The class of `2 ^ (j + 2)` times the class of `2 ^ (j + 1)` modulo `2 ^ (j + 3)` vanishes. -/
theorem two_pow_add_two_mul_two_pow_add_one_eq_zero (j : ℕ) :
    (2 : ZMod (2 ^ (j + 2 + 1))) ^ (j + 2) * (2 : ZMod (2 ^ (j + 2 + 1))) ^ (j + 1) = 0 := by
  have h := two_pow_succ_eq_zero (j + 2)
  have e : (2 : ZMod (2 ^ (j + 2 + 1))) ^ (j + 2) * (2 : ZMod (2 ^ (j + 2 + 1))) ^ (j + 1) =
      (2 : ZMod (2 ^ (j + 2 + 1))) ^ (j + 2 + 1) * 2 ^ j := by ring
  rw [e, h, zero_mul]

/-- The class of `2 ^ k` modulo `2 ^ k` vanishes. -/
theorem two_pow_self_eq_zero (k : ℕ) : (2 : ZMod (2 ^ k)) ^ k = 0 := by
  have h := ZMod.natCast_self (2 ^ k)
  push_cast at h
  exact h

/-- If a natural multiple of the class of `2 ^ k` modulo `2 ^ (k + 1)` vanishes, the multiplier is
even. -/
theorem even_of_two_pow_mul_eq_zero {k n : ℕ} (h : (2 : ZMod (2 ^ (k + 1))) ^ k * n = 0) :
    Even n := by
  have h' : ((2 ^ k * n : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff, pow_succ] at h'
  exact even_iff_two_dvd.mpr (Nat.dvd_of_mul_dvd_mul_left (pow_pos two_pos k) h')

/-- A class modulo `2 ^ (k + 1)` that vanishes modulo `2 ^ k` is a natural multiple of the class of
`2 ^ k`. -/
theorem exists_eq_two_pow_mul_of_castHom_eq_zero {k : ℕ} (x : ZMod (2 ^ (k + 1)))
    (hx : ZMod.castHom (pow_dvd_pow 2 k.le_succ) (ZMod (2 ^ k)) x = 0) :
    ∃ n : ℕ, x = (2 : ZMod (2 ^ (k + 1))) ^ k * n := by
  have : NeZero (2 ^ (k + 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hn]
  push_cast
  rfl

/-- A matrix over `ZMod (2 ^ (k + 1))` whose entries are those of the identity matrix up to
multiples of `2 ^ k` reduces to the identity modulo `2 ^ k`. -/
theorem levelMap_eq_one_of_forall_exists {k : ℕ} (m : SL(2, ZMod (2 ^ (k + 1))))
    (h : ∀ i j, ∃ r : ZMod (2 ^ (k + 1)),
      m i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) i j + 2 ^ k * r) :
    levelMap (pow_dvd_pow 2 k.le_succ) m = 1 := by
  apply Subtype.ext
  rw [levelMap, map_apply_coe, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  obtain ⟨r, hr⟩ := h i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, hr, map_add, map_mul, map_pow, map_ofNat,
    two_pow_self_eq_zero, zero_mul, add_zero, Matrix.one_apply, Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

/-- The entries of a matrix over `ZMod (2 ^ (k + 1))` that reduces to the identity modulo `2 ^ k`
are those of the identity matrix up to natural multiples of `2 ^ k`. -/
theorem exists_eq_add_two_pow_mul_of_levelMap_eq_one {k : ℕ} (m : SL(2, ZMod (2 ^ (k + 1))))
    (h : levelMap (pow_dvd_pow 2 k.le_succ) m = 1) (i j : Fin 2) :
    ∃ n : ℕ, m i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) i j + 2 ^ k * n := by
  have h1 : ZMod.castHom (pow_dvd_pow 2 k.le_succ) (ZMod (2 ^ k)) (m i j) =
      (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ k))) i j := by
    have h2 : ((levelMap (pow_dvd_pow 2 k.le_succ) m : SL(2, ZMod (2 ^ k))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ k))) = 1 := by
      rw [h, Matrix.SpecialLinearGroup.coe_one]
    rw [levelMap, map_apply_coe] at h2
    have h3 := congrFun (congrFun h2 i) j
    rwa [RingHom.mapMatrix_apply, Matrix.map_apply] at h3
  have h4 : ZMod.castHom (pow_dvd_pow 2 k.le_succ) (ZMod (2 ^ k))
      (m i j - (1 : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) i j) = 0 := by
    rw [map_sub, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rw [map_one, sub_self]
    · rw [map_zero, sub_self]
  obtain ⟨n, hn⟩ := exists_eq_two_pow_mul_of_castHom_eq_zero _ h4
  exact ⟨n, by linear_combination hn⟩

/-! ### Group theory -/

/-- If `x y x⁻¹ = κ y` where `κ` commutes with `y` and `κ ^ 2 = 1`, then `x` commutes with
`y ^ 2`. -/
theorem commute_sq_of_mul_mul_inv_eq {G : Type*} [Group G] {x y κ : G}
    (h : x * y * x⁻¹ = κ * y) (hκy : Commute κ y) (hκ : κ ^ 2 = 1) : Commute x (y ^ 2) := by
  have h2 : x * y ^ 2 * x⁻¹ = y ^ 2 := by
    rw [← conj_pow, h, hκy.mul_pow, hκ, one_mul]
  exact mul_inv_eq_iff_eq_mul.mp h2

/-- A subgroup generated by a set `B` is normal when the conjugates of the elements of `B` by the
members of a generating set of the group, and by their inverses, lie in the subgroup. -/
theorem normal_closure_of_conj_mem {G : Type*} [Group G] {A B : Set G}
    (hA : Subgroup.closure A = ⊤)
    (h : ∀ a ∈ A, ∀ b ∈ B,
      a * b * a⁻¹ ∈ Subgroup.closure B ∧ a⁻¹ * b * a ∈ Subgroup.closure B) :
    (Subgroup.closure B).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hA, Subgroup.closure_le]
  intro a ha
  have h1 : ∀ w ∈ Subgroup.closure B, a * w * a⁻¹ ∈ Subgroup.closure B := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem b hb => exact (h a ha b hb).1
    | one => simp
    | mul x y _ _ hx hy =>
      rw [show a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by group]
      exact mul_mem hx hy
    | inv x _ hx =>
      rw [show a * x⁻¹ * a⁻¹ = (a * x * a⁻¹)⁻¹ by group]
      exact inv_mem hx
  have h2 : ∀ w ∈ Subgroup.closure B, a⁻¹ * w * a ∈ Subgroup.closure B := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem b hb => exact (h a ha b hb).2
    | one => simp
    | mul x y _ _ hx hy =>
      rw [show a⁻¹ * (x * y) * a = (a⁻¹ * x * a) * (a⁻¹ * y * a) by group]
      exact mul_mem hx hy
    | inv x _ hx =>
      rw [show a⁻¹ * x⁻¹ * a = (a⁻¹ * x * a)⁻¹ by group]
      exact inv_mem hx
  rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
  intro w
  refine ⟨h1 w, fun hw => ?_⟩
  have h3 := h2 _ hw
  rwa [show a⁻¹ * (a * w * a⁻¹) * a = w by group] at h3

/-- Every element of the subgroup generated by three pairwise commuting elements `e`, `f`, `g`
whose squares are trivial is a product `e ^ x * f ^ y * g ^ z`. -/
theorem exists_eq_pow_mul_pow_mul_pow {G : Type*} [Group G] {e f g : G} (he : e ^ 2 = 1)
    (hf : f ^ 2 = 1) (hg : g ^ 2 = 1) (hef : Commute e f) (heg : Commute e g)
    (hfg : Commute f g) {w : G} (hw : w ∈ Subgroup.closure {e, f, g}) :
    ∃ x y z : ℕ, w = e ^ x * f ^ y * g ^ z := by
  have hmul : ∀ a : G, a = e ∨ a = f ∨ a = g → ∀ y : G,
      (∃ x y' z : ℕ, y = e ^ x * f ^ y' * g ^ z) →
        ∃ x y' z : ℕ, a * y = e ^ x * f ^ y' * g ^ z := by
    rintro a (rfl | rfl | rfl) _ ⟨x, y, z, rfl⟩
    · exact ⟨x + 1, y, z, by rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]⟩
    · refine ⟨x, y + 1, z, ?_⟩
      rw [pow_succ', ← mul_assoc, ← mul_assoc, ← mul_assoc, (hef.pow_left x).eq]
    · refine ⟨x, y, z + 1, ?_⟩
      have hc : Commute (e ^ x * f ^ y) a := (heg.pow_left x).mul_left (hfg.pow_left y)
      rw [pow_succ', ← mul_assoc (e ^ x * f ^ y), hc.eq, mul_assoc, mul_assoc, mul_assoc]
  have hinv : ∀ a : G, a = e ∨ a = f ∨ a = g → a⁻¹ = a := by
    rintro a (rfl | rfl | rfl)
    · exact inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact he)
    · exact inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hf)
    · exact inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hg)
  induction hw using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp⟩
  | mul_left a ha y _ ih => exact hmul a ha y ih
  | inv_mul_cancel a ha y _ ih =>
    rw [hinv a ha]
    exact hmul a ha y ih

/-- If all elements `x * κ * x⁻¹ * κ⁻¹` are central, then `x ↦ x * κ * x⁻¹ * κ⁻¹` is
multiplicative. -/
theorem mul_mul_inv_mul_inv_mul {G : Type*} [Group G] {κ : G}
    (h : ∀ x : G, x * κ * x⁻¹ * κ⁻¹ ∈ Subgroup.center G) (x y : G) :
    x * y * κ * (x * y)⁻¹ * κ⁻¹ = (x * κ * x⁻¹ * κ⁻¹) * (y * κ * y⁻¹ * κ⁻¹) := by
  have hy := Subgroup.mem_center_iff.mp (h y)
  calc x * y * κ * (x * y)⁻¹ * κ⁻¹
      = x * (y * κ * y⁻¹ * κ⁻¹) * (κ * x⁻¹ * κ⁻¹) := by group
    _ = (y * κ * y⁻¹ * κ⁻¹) * x * (κ * x⁻¹ * κ⁻¹) := by rw [hy x]
    _ = (y * κ * y⁻¹ * κ⁻¹) * (x * κ * x⁻¹ * κ⁻¹) := by group
    _ = (x * κ * x⁻¹ * κ⁻¹) * (y * κ * y⁻¹ * κ⁻¹) := (hy _).symm

/-- The subgroup generated by three elements that are permuted by conjugation by two generators
`s`, `t` of the group is normal: here `s` exchanges `e` and `f` and fixes `g`, and `t` fixes `e`
and exchanges `f` and `g`. -/
theorem normal_closure_triple {G : Type*} [Group G] {s t e f g : G}
    (hst : Subgroup.closure {s, t} = ⊤) (hse : s * e * s⁻¹ = f) (hsf : s * f * s⁻¹ = e)
    (hsg : s * g * s⁻¹ = g) (hte : t * e * t⁻¹ = e) (htf : t * f * t⁻¹ = g)
    (htg : t * g * t⁻¹ = f) : (Subgroup.closure {e, f, g}).Normal := by
  have he : e ∈ Subgroup.closure {e, f, g} := Subgroup.subset_closure (by simp)
  have hf : f ∈ Subgroup.closure {e, f, g} := Subgroup.subset_closure (by simp)
  have hg : g ∈ Subgroup.closure {e, f, g} := Subgroup.subset_closure (by simp)
  have hse' : s⁻¹ * e * s = f := by
    calc s⁻¹ * e * s = s⁻¹ * (s * f * s⁻¹) * s := by rw [hsf]
      _ = f := by group
  have hsf' : s⁻¹ * f * s = e := by
    calc s⁻¹ * f * s = s⁻¹ * (s * e * s⁻¹) * s := by rw [hse]
      _ = e := by group
  have hsg' : s⁻¹ * g * s = g := by
    calc s⁻¹ * g * s = s⁻¹ * (s * g * s⁻¹) * s := by rw [hsg]
      _ = g := by group
  have hte' : t⁻¹ * e * t = e := by
    calc t⁻¹ * e * t = t⁻¹ * (t * e * t⁻¹) * t := by rw [hte]
      _ = e := by group
  have htf' : t⁻¹ * f * t = g := by
    calc t⁻¹ * f * t = t⁻¹ * (t * g * t⁻¹) * t := by rw [htg]
      _ = g := by group
  have htg' : t⁻¹ * g * t = f := by
    calc t⁻¹ * g * t = t⁻¹ * (t * f * t⁻¹) * t := by rw [htf]
      _ = f := by group
  apply normal_closure_of_conj_mem hst
  intro a ha b hb
  rcases ha with ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb]
  · exact ⟨by rw [hse]; exact hf, by rw [hse']; exact hf⟩
  · exact ⟨by rw [hsf]; exact he, by rw [hsf']; exact he⟩
  · exact ⟨by rw [hsg]; exact hg, by rw [hsg']; exact hg⟩
  · exact ⟨by rw [hte]; exact he, by rw [hte']; exact he⟩
  · exact ⟨by rw [htf]; exact hg, by rw [htf']; exact hg⟩
  · exact ⟨by rw [htg]; exact hf, by rw [htg']; exact hf⟩

variable {E : Type u} [Group E] {s t : E}

/-! ### Level two -/

/-- In a modular cover of level two the generators `s` and `t` are involutions. -/
theorem s_sq_eq_one_of_level_two {π : E →* SL(2, ZMod 2)} (hc : IsModularCover 2 s t π) :
    s ^ 2 = 1 := by
  have ht : t * t = 1 := by rw [← pow_two]; exact hc.t_pow
  have hsi := hc.s_inv_eq
  have h1 : s⁻¹ * s⁻¹ = 1 := by
    have e1 : s⁻¹ * s⁻¹ = t * (s * t * s⁻¹) * t * (t * (s * t * s⁻¹) * t) := by rw [← hsi]
    have e2 : t * (s * t * s⁻¹) * t * (t * (s * t * s⁻¹) * t) =
        t * (s * t * s⁻¹) * (t * t) * (s * t * s⁻¹) * t := by group
    have e3 : t * (s * 1 * s⁻¹) * t = t * t := by group
    rw [e1, e2, ht]
    have e4 : t * (s * t * s⁻¹) * 1 * (s * t * s⁻¹) * t = t * (s * (t * t) * s⁻¹) * t := by group
    rw [e4, ht, e3, ht]
  have h2 : (s ^ 2)⁻¹ = 1 := by rw [pow_two, _root_.mul_inv_rev]; exact h1
  exact inv_eq_one.mp h2

/-! ### Relations between conjugates -/

section Words

variable {M : ℕ} {π : E →* SL(2, ZMod M)}

/-- Conjugating twice by `s` fixes every element, because `s ^ 2` is central. -/
theorem s_mul_s_mul_mul_inv_mul_inv (hc : IsModularCover M s t π) (e : E) :
    s * (s * e * s⁻¹) * s⁻¹ = e := by
  have h := hc.s_sq_comm e
  rw [pow_two] at h
  calc s * (s * e * s⁻¹) * s⁻¹ = (s * s * e) * s⁻¹ * s⁻¹ := by group
    _ = e := by rw [h]; group

/-- For `e` commuting with `t`, the conjugate by `s` of `t (s e s⁻¹) t⁻¹` is
`t⁻¹ (s e s⁻¹) t`. -/
theorem s_mul_conj_mul_inv (hc : IsModularCover M s t π) {e : E} (hte : Commute t e) :
    s * (t * (s * e * s⁻¹) * t⁻¹) * s⁻¹ = t⁻¹ * (s * e * s⁻¹) * t := by
  have h1 : t⁻¹ * e * t = e := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact hte.eq.symm
  calc s * (t * (s * e * s⁻¹) * t⁻¹) * s⁻¹
      = (s * t * s) * e * (s * t * s)⁻¹ := by group
    _ = (t⁻¹ * s * t⁻¹) * e * (t⁻¹ * s * t⁻¹)⁻¹ := by rw [hc.s_mul_t_mul_s]
    _ = t⁻¹ * s * (t⁻¹ * e * t) * s⁻¹ * t := by group
    _ = t⁻¹ * (s * e * s⁻¹) * t := by rw [h1]; group

/-- If `e` commutes with `t` and with `s e s⁻¹`, it commutes with `t (s e s⁻¹) t⁻¹`. -/
theorem commute_conj_t {e : E} (hte : Commute t e) (hef : Commute e (s * e * s⁻¹)) :
    Commute e (t * (s * e * s⁻¹) * t⁻¹) := by
  have h1 : t * e * t⁻¹ = e := by
    rw [mul_inv_eq_iff_eq_mul]; exact hte.eq
  have h2 : Commute (t * e * t⁻¹) (t * (s * e * s⁻¹) * t⁻¹) := (Commute.conj_iff t).mpr hef
  rwa [h1] at h2

/-- If `e` commutes with `t` and with `s e s⁻¹`, then `s e s⁻¹` commutes with
`t (s e s⁻¹) t⁻¹`. -/
theorem commute_conj_s_conj_t (hc : IsModularCover M s t π) {e : E} (hte : Commute t e)
    (hef : Commute e (s * e * s⁻¹)) :
    Commute (s * e * s⁻¹) (t * (s * e * s⁻¹) * t⁻¹) := by
  have h1 : t⁻¹ * e * t = e := by
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact hte.eq.symm
  have h2 : Commute (t⁻¹ * e * t⁻¹⁻¹) (t⁻¹ * (s * e * s⁻¹) * t⁻¹⁻¹) :=
    (Commute.conj_iff t⁻¹).mpr hef
  rw [inv_inv, h1, ← s_mul_conj_mul_inv hc hte] at h2
  have h3 : Commute (s * (s * e * s⁻¹) * s⁻¹) (s * (t * (s * e * s⁻¹) * t⁻¹) * s⁻¹) := by
    rw [s_mul_s_mul_mul_inv_mul_inv hc]; exact h2
  exact (Commute.conj_iff s).mp h3

/-- If `t ^ 2` commutes with `f`, then conjugation by `t` exchanges `f` and `t f t⁻¹`. -/
theorem t_mul_conj_mul_inv {f : E} (h : Commute (t ^ 2) f) : t * (t * f * t⁻¹) * t⁻¹ = f := by
  have h' := h.eq
  rw [pow_two] at h'
  calc t * (t * f * t⁻¹) * t⁻¹ = (t * t * f) * t⁻¹ * t⁻¹ := by group
    _ = f := by rw [h']; group

/-- If `t ^ 2` commutes with `f`, then `t⁻¹ f t = t f t⁻¹`. -/
theorem t_inv_mul_mul_eq {f : E} (h : Commute (t ^ 2) f) : t⁻¹ * f * t = t * f * t⁻¹ := by
  have h' := h.eq
  rw [pow_two] at h'
  calc t⁻¹ * f * t = t⁻¹ * (f * (t * t)) * t⁻¹ := by group
    _ = t⁻¹ * (t * t * f) * t⁻¹ := by rw [h']
    _ = t * f * t⁻¹ := by group

end Words

/-! ### The inductive step -/

section Images

variable {k : ℕ} {π : E →* SL(2, ZMod (2 ^ (k + 1)))}

/-- The image of a power of `t ^ 2 ^ j` is upper unitriangular. -/
theorem coe_map_t_two_pow_pow (hc : IsModularCover (2 ^ (k + 1)) s t π) (j x : ℕ) :
    ((π ((t ^ 2 ^ j) ^ x) : SL(2, ZMod (2 ^ (k + 1)))) :
      Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) =
      (!![1, 2 ^ j * x; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) := by
  rw [← pow_mul, map_pow, hc.map_t, coe_map_T_pow]
  push_cast
  rfl

/-- The image of a power of the conjugate of `t ^ 2 ^ j` by `s` is lower unitriangular. -/
theorem coe_map_conj_s_pow (hc : IsModularCover (2 ^ (k + 1)) s t π) (j x : ℕ) :
    ((π ((s * t ^ 2 ^ j * s⁻¹) ^ x) : SL(2, ZMod (2 ^ (k + 1)))) :
      Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) =
      (!![1, 0; -(2 ^ j * x), 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) := by
  rw [conj_pow, map_mul, map_mul, map_inv, hc.map_s]
  exact coe_map_S_mul_mul_inv _ _ (coe_map_t_two_pow_pow hc j x)

/-- The image of a power of the conjugate by `t` of the conjugate of `t ^ 2 ^ j` by `s`. -/
theorem coe_map_conj_t_conj_s_pow (hc : IsModularCover (2 ^ (k + 1)) s t π) (j x : ℕ) :
    ((π ((t * (s * t ^ 2 ^ j * s⁻¹) * t⁻¹) ^ x) : SL(2, ZMod (2 ^ (k + 1)))) :
      Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) =
      (!![1 + -(2 ^ j * x), - -(2 ^ j * x); -(2 ^ j * x), 1 - -(2 ^ j * x)] :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) := by
  rw [conj_pow, map_mul, map_mul, map_inv, hc.map_t]
  exact coe_map_T_mul_mul_inv _ _ (coe_map_conj_s_pow hc j x)

/-- The image of a product of powers of `t ^ 2 ^ k`, of its conjugate by `s`, and of the conjugate
of the latter by `t`, in a modular cover of level `2 ^ (k + 1)` with `1 ≤ k`. -/
theorem coe_map_mul_mul (hk : 1 ≤ k) (hc : IsModularCover (2 ^ (k + 1)) s t π) (x y z : ℕ) :
    ((π ((t ^ 2 ^ k) ^ x * (s * t ^ 2 ^ k * s⁻¹) ^ y * (t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹) ^ z) :
      SL(2, ZMod (2 ^ (k + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) =
      (!![1 - 2 ^ k * z, 2 ^ k * x + 2 ^ k * z; -(2 ^ k * y) - 2 ^ k * z, 1 + 2 ^ k * z] :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (k + 1)))) := by
  have hcc := two_pow_mul_two_pow_eq_zero hk
  rw [map_mul, map_mul, coe_mul, coe_mul, coe_map_t_two_pow_pow hc, coe_map_conj_s_pow hc,
    coe_map_conj_t_conj_s_pow hc, mul_mul_of_mul_eq_zero]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · linear_combination (-(x : ZMod (2 ^ (k + 1))) * y) * hcc
  · linear_combination (-(x : ZMod (2 ^ (k + 1))) * z) * hcc
  · linear_combination ((y : ZMod (2 ^ (k + 1))) * z) * hcc

/-- The square of `t ^ 2 ^ k` is trivial in a modular cover of level `2 ^ (k + 1)`. -/
theorem t_two_pow_sq (hc : IsModularCover (2 ^ (k + 1)) s t π) : (t ^ 2 ^ k) ^ 2 = 1 := by
  rw [← pow_mul, ← pow_succ]
  exact hc.t_pow

end Images

section LevelFour

variable {M : ℕ} {π : E →* SL(2, ZMod M)}

/-- In a modular cover with `t ^ 4 = 1` and `s ^ 4 = 1`, the element `t ^ 2` commutes with its
conjugate by `s`. -/
theorem commute_t_sq_conj_s_of_pow_four (hc : IsModularCover M s t π) (ht : t ^ 4 = 1)
    (hs : s ^ 4 = 1) : Commute (t ^ 2) (s * t ^ 2 * s⁻¹) := by
  have hA : s * t * s⁻¹ = t⁻¹ * s⁻¹ * t⁻¹ :=
    calc s * t * s⁻¹ = t⁻¹ * (t * (s * t * s⁻¹) * t) * t⁻¹ := by group
      _ = t⁻¹ * s⁻¹ * t⁻¹ := by rw [← hc.s_inv_eq]
  have htt : t * t * (t * t) = 1 := by
    rw [← ht]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hss : s * s * (s * s) = 1 := by
    rw [← hs]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have ht2 : (t * t)⁻¹ = t * t := inv_eq_of_mul_eq_one_left htt
  have hs2 : (s * s)⁻¹ = s * s := inv_eq_of_mul_eq_one_left hss
  have hcen : ∀ x : E, s * s * x = x * (s * s) := by
    intro x
    have h := hc.s_sq_comm x
    rwa [pow_two] at h
  have hff : s * (t * t) * s⁻¹ * (s * (t * t) * s⁻¹) = 1 := by
    calc s * (t * t) * s⁻¹ * (s * (t * t) * s⁻¹) = s * (t * t * (t * t)) * s⁻¹ := by group
      _ = 1 := by rw [htt]; group
  have hg : t * (s * (t * t) * s⁻¹) * t⁻¹ = s * (t * t) * s⁻¹ * (t * t) * (s * s) :=
    calc t * (s * (t * t) * s⁻¹) * t⁻¹
        = t * ((s * t * s⁻¹) * (s * t * s⁻¹)) * t⁻¹ := by group
      _ = t * ((t⁻¹ * s⁻¹ * t⁻¹) * (t⁻¹ * s⁻¹ * t⁻¹)) * t⁻¹ := by rw [hA]
      _ = s⁻¹ * (t * t)⁻¹ * s⁻¹ * (t * t)⁻¹ := by group
      _ = s⁻¹ * (t * t) * s⁻¹ * (t * t) := by rw [ht2]
      _ = s * ((s * s)⁻¹ * (t * t)) * s⁻¹ * (t * t) := by group
      _ = s * ((s * s) * (t * t)) * s⁻¹ * (t * t) := by rw [hs2]
      _ = s * ((t * t) * (s * s)) * s⁻¹ * (t * t) := by rw [hcen]
      _ = s * (t * t) * s⁻¹ * ((s * s) * (t * t)) := by group
      _ = s * (t * t) * s⁻¹ * ((t * t) * (s * s)) := by rw [hcen]
      _ = s * (t * t) * s⁻¹ * (t * t) * (s * s) := by group
  have hgg : t * (s * (t * t) * s⁻¹) * t⁻¹ * (t * (s * (t * t) * s⁻¹) * t⁻¹) = 1 := by
    calc t * (s * (t * t) * s⁻¹) * t⁻¹ * (t * (s * (t * t) * s⁻¹) * t⁻¹)
        = t * (s * (t * t) * s⁻¹ * (s * (t * t) * s⁻¹)) * t⁻¹ := by group
      _ = 1 := by rw [hff]; group
  rw [hg] at hgg
  have h1 : s * (t * t) * s⁻¹ * (t * t) * (s * (t * t) * s⁻¹ * (t * t)) = 1 := by
    calc s * (t * t) * s⁻¹ * (t * t) * (s * (t * t) * s⁻¹ * (t * t))
        = s * (t * t) * s⁻¹ * (t * t) * (s * (t * t) * s⁻¹ * (t * t)) * (s * s * (s * s)) := by
          rw [hss, mul_one]
      _ = s * (t * t) * s⁻¹ * (t * t) * ((s * (t * t) * s⁻¹ * (t * t)) * (s * s)) * (s * s) := by
          group
      _ = s * (t * t) * s⁻¹ * (t * t) * ((s * s) * (s * (t * t) * s⁻¹ * (t * t))) * (s * s) := by
          rw [hcen]
      _ = s * (t * t) * s⁻¹ * (t * t) * (s * s) * (s * (t * t) * s⁻¹ * (t * t) * (s * s)) := by
          group
      _ = 1 := hgg
  have hfinv : (s * (t * t) * s⁻¹)⁻¹ = s * (t * t) * s⁻¹ := inv_eq_of_mul_eq_one_left hff
  have h2 : t * t * (s * (t * t) * s⁻¹) = s * (t * t) * s⁻¹ * (t * t) :=
    calc t * t * (s * (t * t) * s⁻¹)
        = (s * (t * t) * s⁻¹)⁻¹ * (s * (t * t) * s⁻¹ * (t * t) * (s * (t * t) * s⁻¹ * (t * t))) *
            (t * t)⁻¹ := by group
      _ = s * (t * t) * s⁻¹ * (t * t) := by rw [h1, mul_one, hfinv, ht2]
  rw [pow_two]
  exact h2

end LevelFour

section Step

variable {k : ℕ} {π : E →* SL(2, ZMod (2 ^ (k + 1)))}

/-- In a modular cover of level `2 ^ (k + 1)` with `1 ≤ k`, `s ^ 4 = 1` and kernel of exponent
two, the element `t ^ 2 ^ k` commutes with its conjugate by `s`. -/
theorem commute_t_two_pow_conj_s (hk : 1 ≤ k) (hc : IsModularCover (2 ^ (k + 1)) s t π)
    (hs : s ^ 4 = 1) (hZ : ∀ z ∈ π.ker, z ^ 2 = 1) :
    Commute (t ^ 2 ^ k) (s * t ^ 2 ^ k * s⁻¹) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    have ht : t ^ 4 = 1 := by
      have h4 := hc.t_pow
      norm_num at h4
      exact h4
    have h2 := commute_t_sq_conj_s_of_pow_four hc ht hs
    rwa [pow_one]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have ha2 : (t ^ 2 ^ (j + 1)) ^ 2 = t ^ 2 ^ (j + 2) := by rw [← pow_mul, ← pow_succ]
    have hπa : ((π (t ^ 2 ^ (j + 1)) : SL(2, ZMod (2 ^ (j + 2 + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1, 2 ^ (j + 1); 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      have h1 := coe_map_t_two_pow_pow hc (j + 1) 1
      rw [pow_one] at h1
      simpa using h1
    have hπf : ((π (s * t ^ 2 ^ (j + 2) * s⁻¹) : SL(2, ZMod (2 ^ (j + 2 + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1, 0; -2 ^ (j + 2), 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      have h1 := coe_map_conj_s_pow hc (j + 2) 1
      rw [pow_one] at h1
      simpa using h1
    have hcd := two_pow_add_two_mul_two_pow_add_one_eq_zero j
    have hcomm : π (s * t ^ 2 ^ (j + 2) * s⁻¹) * π (t ^ 2 ^ (j + 1)) =
        π (t ^ 2 ^ (j + 1)) * π (s * t ^ 2 ^ (j + 2) * s⁻¹) := by
      apply Subtype.ext
      rw [coe_mul, coe_mul, hπa, hπf]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      all_goals linear_combination hcd
    have hκ : s * t ^ 2 ^ (j + 2) * s⁻¹ * t ^ 2 ^ (j + 1) * (s * t ^ 2 ^ (j + 2) * s⁻¹)⁻¹ *
        (t ^ 2 ^ (j + 1))⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hcomm]
      group
    have hκc := Subgroup.mem_center_iff.mp (hc.ker_le_center hκ)
    have h3 := commute_sq_of_mul_mul_inv_eq (x := s * t ^ 2 ^ (j + 2) * s⁻¹)
      (y := t ^ 2 ^ (j + 1)) (by group) (hκc (t ^ 2 ^ (j + 1))).symm (hZ _ hκ)
    rw [ha2] at h3
    exact h3.symm

/-- In a modular cover of level `2 ^ (k + 1)` with `1 ≤ k`, `s ^ 4 = 1` and kernel of exponent
two, the element `t ^ 2` commutes with the conjugate of `t ^ 2 ^ k` by `s`. -/
theorem commute_t_sq_conj_s (hk : 1 ≤ k) (hc : IsModularCover (2 ^ (k + 1)) s t π)
    (hs : s ^ 4 = 1) (hZ : ∀ z ∈ π.ker, z ^ 2 = 1) :
    Commute (t ^ 2) (s * t ^ 2 ^ k * s⁻¹) := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    have h2 := commute_t_two_pow_conj_s hk hc hs hZ
    rwa [pow_one] at h2
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    have hef0 := commute_t_two_pow_conj_s hk hc hs hZ
    have he20 : (t ^ 2 ^ (j + 2)) ^ 2 = 1 := t_two_pow_sq hc
    have hefg0 := coe_map_mul_mul hk hc 1 1 1
    have hb0 := coe_map_conj_s_pow hc (j + 1) 1
    have ha20 : (t ^ 2 ^ (j + 1)) ^ 2 = t ^ 2 ^ (j + 2) := by rw [← pow_mul, ← pow_succ]
    have hte0 : Commute t (t ^ 2 ^ (j + 2)) := (Commute.refl t).pow_right _
    have hat : t ^ 2 ^ (j + 1) = (t ^ 2) ^ 2 ^ j := by rw [← pow_mul, ← pow_succ']
    rw [pow_one, pow_one, pow_one] at hefg0
    rw [pow_one] at hb0
    generalize t ^ 2 ^ (j + 2) = e at hef0 he20 hefg0 ha20 hte0 ⊢
    generalize t ^ 2 ^ (j + 1) = a at hb0 ha20 hat
    have heg : Commute e (t * (s * e * s⁻¹) * t⁻¹) := commute_conj_t hte0 hef0
    have hfg : Commute (s * e * s⁻¹) (t * (s * e * s⁻¹) * t⁻¹) :=
      commute_conj_s_conj_t hc hte0 hef0
    have hf2 : (s * e * s⁻¹) ^ 2 = 1 := by rw [conj_pow, he20, mul_one, mul_inv_cancel]
    have hg2 : (t * (s * e * s⁻¹) * t⁻¹) ^ 2 = 1 := by
      rw [conj_pow, hf2, mul_one, mul_inv_cancel]
    have hb2 : (s * a * s⁻¹) ^ 2 = s * e * s⁻¹ := by rw [conj_pow, ha20]
    have h2c := two_mul_two_pow_eq_zero (j + 2)
    have hcd := two_pow_add_two_mul_two_pow_add_one_eq_zero j
    have hπt : ((π (t ^ 2) : SL(2, ZMod (2 ^ (j + 2 + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      rw [map_pow, hc.map_t, coe_map_T_pow]
      simp
    have hπb : ((π (s * a * s⁻¹) : SL(2, ZMod (2 ^ (j + 2 + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1, 0; -2 ^ (j + 1), 1] : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      simpa using hb0
    obtain ⟨κ, hκ⟩ : ∃ κ : E, κ = t ^ 2 * (s * a * s⁻¹) * (t ^ 2)⁻¹ * (s * a * s⁻¹)⁻¹ := ⟨_, rfl⟩
    have hπκ : ((π κ : SL(2, ZMod (2 ^ (j + 2 + 1)))) :
        Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1 - 2 ^ (j + 2), 0; 0, 1 + 2 ^ (j + 2)] :
          Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      rw [hκ, map_mul, map_mul, map_mul, map_inv, map_inv, coe_mul, coe_mul, coe_mul, coe_inv,
        coe_inv, hπt, hπb, adjugate_fin_two_of, adjugate_fin_two_of]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (2 : ZMod (2 ^ (j + 2 + 1))) * hcd
      · linear_combination h2c
      · linear_combination hcd
      · ring
    have hπefg : ((π (e * (s * e * s⁻¹) * (t * (s * e * s⁻¹) * t⁻¹)) :
        SL(2, ZMod (2 ^ (j + 2 + 1)))) : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) =
        (!![1 - 2 ^ (j + 2), 0; 0, 1 + 2 ^ (j + 2)] :
          Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (j + 2 + 1)))) := by
      rw [hefg0]
      ext i l
      fin_cases i <;> fin_cases l <;> simp
      · linear_combination h2c
      · linear_combination (-1 : ZMod (2 ^ (j + 2 + 1))) * h2c
    have hcent : ∀ m : SL(2, ZMod (2 ^ (j + 2 + 1))), π κ * m = m * π κ :=
      commute_of_coe_eq_diagonal hπκ (by linear_combination (-1 : ZMod (2 ^ (j + 2 + 1))) * h2c)
    have hker : ∀ x : E, x * κ * x⁻¹ * κ⁻¹ ∈ π.ker := by
      intro x
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, ← hcent (π x)]
      group
    have hcen : ∀ x : E, x * κ * x⁻¹ * κ⁻¹ ∈ Subgroup.center E :=
      fun x => hc.ker_le_center (hker x)
    let lam : E →* E := MonoidHom.mk' (fun x => x * κ * x⁻¹ * κ⁻¹) (mul_mul_inv_mul_inv_mul hcen)
    have hlt : lam (t ^ 2) = 1 := by
      rw [map_pow]
      exact hZ _ (hker t)
    have hla : lam a = 1 := by rw [hat, map_pow, hlt, one_pow]
    have hlb : lam (s * a * s⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hla, mul_one, mul_inv_cancel]
    have hκb : Commute κ (s * a * s⁻¹) := by
      have h1 : s * a * s⁻¹ * κ * (s * a * s⁻¹)⁻¹ * κ⁻¹ = 1 := hlb
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
      exact h1.symm
    have hκ2 : κ ^ 2 = 1 := by
      obtain ⟨z, hz, hκz⟩ : ∃ z ∈ π.ker,
          κ = z * (e * (s * e * s⁻¹) * (t * (s * e * s⁻¹) * t⁻¹)) := by
        refine ⟨κ * (e * (s * e * s⁻¹) * (t * (s * e * s⁻¹) * t⁻¹))⁻¹, ?_, by group⟩
        rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
        exact Subtype.ext (hπκ.trans hπefg.symm)
      have hzc : Commute z (e * (s * e * s⁻¹) * (t * (s * e * s⁻¹) * t⁻¹)) :=
        (Subgroup.mem_center_iff.mp (hc.ker_le_center hz) _).symm
      rw [hκz, hzc.mul_pow, hZ z hz, one_mul, (heg.mul_left hfg).mul_pow, hef0.mul_pow, he20, hf2,
        hg2, one_mul, one_mul]
    have h3 := commute_sq_of_mul_mul_inv_eq (x := t ^ 2) (y := s * a * s⁻¹) (κ := κ)
      (by rw [hκ]; group) hκb hκ2
    rwa [hb2] at h3

end Step

end LevelTwo

namespace IsModularCover

open LevelTwo

variable {E : Type u} [Group E] {s t : E}

/-! ### The two theorems -/

/-- A modular cover of level two is injective: the group has at most the six elements
`1`, `s`, `t`, `s t`, `t s`, `s t s`, and only the first of them is sent to the identity. -/
theorem injective_of_level_two {M : ℕ} (hM : M = 2) {π : E →* SL(2, ZMod M)}
    (hc : IsModularCover M s t π) : Function.Injective π := by
  subst hM
  have ht : t * t = 1 := by rw [← pow_two]; exact hc.t_pow
  have hs : s * s = 1 := by rw [← pow_two]; exact s_sq_eq_one_of_level_two hc
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
  have hsts : s * t * s = t * s * t := by
    have := hc.s_mul_t_mul_s
    rwa [hti] at this
  have hX : ∀ x : E, x = 1 ∨ x = s ∨ x = t ∨ x = s * t ∨ x = t * s ∨ x = s * t * s := by
    intro x
    have hx := hc.mem_closure x
    have hmul : ∀ a : E, a = s ∨ a = t → ∀ y : E,
        (y = 1 ∨ y = s ∨ y = t ∨ y = s * t ∨ y = t * s ∨ y = s * t * s) →
        (a * y = 1 ∨ a * y = s ∨ a * y = t ∨ a * y = s * t ∨ a * y = t * s ∨
          a * y = s * t * s) := by
      rintro a (rfl | rfl) y (rfl | rfl | rfl | rfl | rfl | rfl)
      · simp
      · simp [hs]
      · simp
      · right; right; left; rw [← mul_assoc, hs, one_mul]
      · right; right; right; right; right; rw [mul_assoc]
      · right; right; right; right; left
        rw [← mul_assoc, ← mul_assoc, hs, one_mul]
      · simp
      · simp
      · simp [ht]
      · right; right; right; right; right; rw [← mul_assoc, ← hsts]
      · right; left; rw [← mul_assoc, ht, one_mul]
      · right; right; right; left
        rw [hsts, ← mul_assoc, ← mul_assoc, ht, one_mul]
    induction hx using Subgroup.closure_induction_left with
    | one => exact Or.inl rfl
    | mul_left a ha y _ ih => exact hmul a ha y ih
    | inv_mul_cancel a ha y _ ih =>
      have ha' : a⁻¹ = a := by
        rcases ha with rfl | rfl
        · exact hsi
        · exact hti
      rw [ha']
      exact hmul a ha y ih
  have hS : ((π s : SL(2, ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![0, -1; 1, 0] := by
    rw [hc.map_s]; exact coe_map_SB _
  have hT : ((π t : SL(2, ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = !![1, 1; 0, 1] := by
    rw [hc.map_t]; exact coe_map_T _
  rw [injective_iff_map_eq_one]
  intro x hx
  have hx' : ((π x : SL(2, ZMod 2)) : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := by rw [hx]; rfl
  rcases hX x with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    rw [hS] at hx'
    have := congrFun (congrFun hx' 0) 0
    revert this; simp
  · exfalso
    rw [hT] at hx'
    have := congrFun (congrFun hx' 0) 1
    revert this; simp
  · exfalso
    rw [map_mul, coe_mul, hS, hT] at hx'
    have := congrFun (congrFun hx' 0) 0
    revert this; simp
  · exfalso
    rw [map_mul, coe_mul, hS, hT] at hx'
    have := congrFun (congrFun hx' 0) 1
    revert this; simp
  · exfalso
    rw [map_mul, map_mul, coe_mul, coe_mul, hS, hT] at hx'
    have := congrFun (congrFun hx' 1) 0
    revert this; simp

/-- In a modular cover of level `2 ^ (k + 1)` with `1 ≤ k`, `s ^ 4 = 1` and kernel of
exponent two, the subgroup generated by `t ^ 2 ^ k`, its conjugate by `s`, and the conjugate of
the latter by `t` is normal, meets the kernel trivially, and maps onto the kernel of the reduction
modulo `2 ^ k`. -/
theorem exists_complement_two {k : ℕ} (hk : 1 ≤ k) {π : E →* SL(2, ZMod (2 ^ (k + 1)))}
    (hc : IsModularCover (2 ^ (k + 1)) s t π) (hs : s ^ 4 = 1) (hZ : ∀ z ∈ π.ker, z ^ 2 = 1) :
    ∃ W : Subgroup E, W.Normal ∧ t ^ 2 ^ k ∈ W ∧ W ⊓ π.ker = ⊥ ∧
      W.map π = (levelMap (pow_dvd_pow 2 k.le_succ)).ker := by
  have he2 : (t ^ 2 ^ k) ^ 2 = 1 := t_two_pow_sq hc
  have hf2 : (s * t ^ 2 ^ k * s⁻¹) ^ 2 = 1 := by rw [conj_pow, he2, mul_one, mul_inv_cancel]
  have hg2 : (t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹) ^ 2 = 1 := by
    rw [conj_pow, hf2, mul_one, mul_inv_cancel]
  have hte : Commute t (t ^ 2 ^ k) := (Commute.refl t).pow_right _
  have hef := commute_t_two_pow_conj_s hk hc hs hZ
  have heg := commute_conj_t hte hef
  have hfg := commute_conj_s_conj_t hc hte hef
  have ht2f := commute_t_sq_conj_s hk hc hs hZ
  have hmat := coe_map_mul_mul hk hc
  have h2c := two_mul_two_pow_eq_zero k
  have hcc := two_pow_mul_two_pow_eq_zero hk
  have heW : t ^ 2 ^ k ∈ Subgroup.closure
      {t ^ 2 ^ k, s * t ^ 2 ^ k * s⁻¹, t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹} :=
    Subgroup.subset_closure (by simp)
  have hfW : s * t ^ 2 ^ k * s⁻¹ ∈ Subgroup.closure
      {t ^ 2 ^ k, s * t ^ 2 ^ k * s⁻¹, t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹} :=
    Subgroup.subset_closure (by simp)
  have hgW : t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹ ∈ Subgroup.closure
      {t ^ 2 ^ k, s * t ^ 2 ^ k * s⁻¹, t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹} :=
    Subgroup.subset_closure (by simp)
  refine ⟨Subgroup.closure {t ^ 2 ^ k, s * t ^ 2 ^ k * s⁻¹, t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹},
    ?_, heW, ?_, ?_⟩
  · exact normal_closure_triple hc.closure_eq_top rfl (s_mul_s_mul_mul_inv_mul_inv hc _)
      ((s_mul_conj_mul_inv hc hte).trans (t_inv_mul_mul_eq ht2f))
      (mul_inv_eq_iff_eq_mul.mpr hte.eq) rfl (t_mul_conj_mul_inv ht2f)
  · rw [eq_bot_iff]
    rintro w ⟨hwW, hwK⟩
    obtain ⟨x, y, z, rfl⟩ := exists_eq_pow_mul_pow_mul_pow he2 hf2 hg2 hef heg hfg hwW
    have hm := hmat x y z
    rw [MonoidHom.mem_ker.mp hwK, Matrix.SpecialLinearGroup.coe_one] at hm
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    have h10 := congrFun (congrFun hm 1) 0
    simp at h00 h01 h10
    have hz : Even z := even_of_two_pow_mul_eq_zero (by linear_combination h00)
    have hxz : Even (x + z) := even_of_two_pow_mul_eq_zero (n := x + z) (by
      push_cast
      linear_combination (-1 : ZMod (2 ^ (k + 1))) * h01)
    have hyz : Even (y + z) := even_of_two_pow_mul_eq_zero (n := y + z) (by
      push_cast
      linear_combination h10)
    have hx : Even x := (Nat.even_add.mp hxz).mpr hz
    have hy : Even y := (Nat.even_add.mp hyz).mpr hz
    obtain ⟨x', rfl⟩ := even_iff_two_dvd.mp hx
    obtain ⟨y', rfl⟩ := even_iff_two_dvd.mp hy
    obtain ⟨z', rfl⟩ := even_iff_two_dvd.mp hz
    rw [Subgroup.mem_bot, pow_mul, pow_mul, pow_mul, he2, hf2, hg2, one_pow, one_pow, one_pow,
      mul_one, mul_one]
  · apply le_antisymm
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      have hall : ∀ x y z : ℕ, π ((t ^ 2 ^ k) ^ x * (s * t ^ 2 ^ k * s⁻¹) ^ y *
          (t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹) ^ z) ∈
            (levelMap (pow_dvd_pow 2 k.le_succ)).ker := by
        intro x y z
        rw [MonoidHom.mem_ker]
        apply levelMap_eq_one_of_forall_exists
        intro i l
        rw [hmat x y z]
        fin_cases i <;> fin_cases l
        · exact ⟨-z, by simp; ring⟩
        · exact ⟨x + z, by simp; ring⟩
        · exact ⟨-y - z, by simp; ring⟩
        · exact ⟨z, by simp⟩
      rintro b (rfl | rfl | rfl)
      · simpa using hall 1 0 0
      · simpa using hall 0 1 0
      · simpa using hall 0 0 1
    · intro m hm
      rw [MonoidHom.mem_ker] at hm
      obtain ⟨α, hα⟩ := exists_eq_add_two_pow_mul_of_levelMap_eq_one m hm 0 0
      obtain ⟨β, hβ⟩ := exists_eq_add_two_pow_mul_of_levelMap_eq_one m hm 0 1
      obtain ⟨γ, hγ⟩ := exists_eq_add_two_pow_mul_of_levelMap_eq_one m hm 1 0
      obtain ⟨δ, hδ⟩ := exists_eq_add_two_pow_mul_of_levelMap_eq_one m hm 1 1
      rw [Matrix.one_apply_eq] at hα hδ
      rw [Matrix.one_apply_ne (by decide), zero_add] at hβ hγ
      have hdet : m 0 0 * m 1 1 - m 0 1 * m 1 0 = 1 := by
        have h1 := m.det_coe
        rwa [det_fin_two] at h1
      rw [hα, hβ, hγ, hδ] at hdet
      refine ⟨(t ^ 2 ^ k) ^ (β + α) * (s * t ^ 2 ^ k * s⁻¹) ^ (γ + α) *
        (t * (s * t ^ 2 ^ k * s⁻¹) * t⁻¹) ^ α,
        mul_mem (mul_mem (pow_mem heW _) (pow_mem hfW _)) (pow_mem hgW _), ?_⟩
      apply Subtype.ext
      rw [hmat]
      ext i l
      fin_cases i <;> fin_cases l <;> simp [hα, hβ, hγ, hδ]
      · linear_combination (-(α : ZMod (2 ^ (k + 1)))) * h2c
      · linear_combination (α : ZMod (2 ^ (k + 1))) * h2c
      · linear_combination (-(γ : ZMod (2 ^ (k + 1))) - α) * h2c
      · linear_combination (α : ZMod (2 ^ (k + 1))) * h2c - hdet +
          ((α : ZMod (2 ^ (k + 1))) * δ - β * γ) * hcc

end IsModularCover

end ModularGroup
