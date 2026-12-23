import Canon.Lemmas.RepresentationTheory.CellAction.Weights

/-!
# Parts of polynomials

The even and odd part at a letter are unique and respect degrees; reflections at letters with
vanishing pairings commute; setting the variable of a letter to zero gives an invariant
polynomial congruent modulo that variable.
-/

open MvPolynomial

namespace CellAction

namespace Weights

variable {k S : Type*} [Field k] [Fintype S] [DecidableEq S] (Ω : Weights k S)

theorem isHomogeneous_refl {f : MvPolynomial S k} {n : ℕ} (hf : f.IsHomogeneous n) (t : S) :
    (Ω.refl t f).IsHomogeneous n := by
  have := hf.aeval (fun a => X a - if a = t then Ω.root t else 0) (n := 1) fun a => by
    refine (isHomogeneous_X k a).sub ?_
    split_ifs
    exacts [Ω.isHomogeneous_root t, isHomogeneous_zero _ _ _]
  simpa [refl] using this

variable [NeZero (2 : k)]

omit [Fintype S] [DecidableEq S] in
theorem two_inv_mul : (C (2 : k)⁻¹ : MvPolynomial S k) * 2 = 1 := by
  rw [← map_ofNat (C (σ := S) (R := k)) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

/-- The two parts of a polynomial are determined by their invariance. -/
theorem parts_eq {t : S} {r a b : MvPolynomial S k} (hr : a + Ω.root t * b = r)
    (ha : Ω.refl t a = a) (hb : Ω.refl t b = b) : Ω.evenPart t r = a ∧ Ω.oddPart t r = b := by
  have h2 : Ω.refl t r = a - Ω.root t * b := by
    rw [← hr, map_add, map_mul, ha, hb, refl_root]
    ring
  have hodd : Ω.oddPart t r = b := by
    refine mul_left_cancel₀ (Ω.root_ne_zero t) ?_
    rw [oddPart, mul_left_comm, root_mul_demazure, h2, ← hr]
    linear_combination Ω.root t * b * two_inv_mul (k := k) (S := S)
  refine ⟨?_, hodd⟩
  have := Ω.evenPart_add_root_mul_oddPart t r
  rw [hodd] at this
  exact add_right_cancel (this.trans hr.symm)

theorem evenPart_mul (t : S) (p q : MvPolynomial S k) : Ω.evenPart t (p * q) =
    Ω.evenPart t p * Ω.evenPart t q + Ω.root t * Ω.root t * (Ω.oddPart t p * Ω.oddPart t q) ∧
    Ω.oddPart t (p * q) =
      Ω.evenPart t p * Ω.oddPart t q + Ω.oddPart t p * Ω.evenPart t q := by
  refine Ω.parts_eq ?_ ?_ ?_
  · conv_rhs => rw [← Ω.evenPart_add_root_mul_oddPart t p, ← Ω.evenPart_add_root_mul_oddPart t q]
    ring
  · simp only [map_add, map_mul, evenPart_invariant, oddPart_invariant, refl_root]
    ring
  · simp only [map_add, map_mul, evenPart_invariant, oddPart_invariant]

theorem parts_of_invariant {t : S} {r : MvPolynomial S k} (h : Ω.refl t r = r) :
    Ω.evenPart t r = r ∧ Ω.oddPart t r = 0 :=
  Ω.parts_eq (by rw [mul_zero, add_zero]) h (map_zero _)

omit [NeZero (2 : k)] in
theorem isHomogeneous_evenPart {f : MvPolynomial S k} {n : ℕ} (hf : f.IsHomogeneous n) (t : S) :
    (Ω.evenPart t f).IsHomogeneous n := by
  rw [evenPart]
  exact (hf.add (Ω.isHomogeneous_refl hf t)).C_mul _

theorem isHomogeneous_demazure {f : MvPolynomial S k} {n : ℕ} (hf : f.IsHomogeneous n) (t : S) :
    (Ω.demazure t f).IsHomogeneous (n - 1) := by
  set g := Ω.demazure t f with hg
  have h1 : (Ω.root t * g).IsHomogeneous n := by
    rw [hg, root_mul_demazure]; exact hf.sub (Ω.isHomogeneous_refl hf t)
  have hmul : ∀ i, homogeneousComponent (i + 1) (Ω.root t * g) =
      Ω.root t * homogeneousComponent i g := fun i => by
    conv_lhs => rw [← sum_homogeneousComponent g, Finset.mul_sum, map_sum]
    have hj : ∀ j, homogeneousComponent (i + 1) (Ω.root t * homogeneousComponent j g) =
        if i = j then Ω.root t * homogeneousComponent j g else 0 := fun j => by
      rw [homogeneousComponent_of_mem (n := j + 1)]
      · simp
      · rw [add_comm]
        exact (Ω.isHomogeneous_root t).mul (homogeneousComponent_isHomogeneous j g)
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_ite_eq]
    split_ifs with hi
    · rfl
    · rw [homogeneousComponent_eq_zero _ _ (by simpa using hi), mul_zero]
  have hzero : ∀ i, i ≠ n - 1 → homogeneousComponent i g = 0 := fun i hi => by
    refine mul_left_cancel₀ (Ω.root_ne_zero t) ?_
    rw [mul_zero, ← hmul, homogeneousComponent_of_mem h1, if_neg (by omega)]
  rw [← sum_homogeneousComponent g]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  by_cases hi : i = n - 1
  · exact hi ▸ homogeneousComponent_isHomogeneous i g
  · rw [hzero i hi]; exact isHomogeneous_zero _ _ _

theorem isHomogeneous_oddPart {f : MvPolynomial S k} {n : ℕ} (hf : f.IsHomogeneous n) (t : S) :
    (Ω.oddPart t f).IsHomogeneous (n - 1) :=
  (Ω.isHomogeneous_demazure hf t).C_mul _

omit [NeZero (2 : k)] in
/-- Reflections at letters with vanishing pairings commute. -/
theorem refl_comm {c t : S} (hct : Ω.entry c t = 0) (htc : Ω.entry t c = 0) (r : MvPolynomial S k) :
    Ω.refl c (Ω.refl t r) = Ω.refl t (Ω.refl c r) := by
  have hroot : ∀ a b, Ω.entry a b = 0 → a ≠ b → Ω.refl a (Ω.root b) = Ω.root b := by
    intro a b h hab
    rw [root, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = a
    · subst hx; simp [h]
    · rw [map_mul, refl_C, Ω.refl_X_of_ne hx]
  by_cases hct' : c = t
  · rw [hct']
  suffices h : (Ω.refl c).comp (Ω.refl t) = (Ω.refl t).comp (Ω.refl c) from DFunLike.congr_fun h r
  refine MvPolynomial.algHom_ext fun a => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply]
  by_cases ha : a = c
  · subst ha
    rw [Ω.refl_X_of_ne hct', refl_X_self, map_sub, Ω.refl_X_of_ne hct',
      hroot t a htc (Ne.symm hct')]
  · by_cases ha' : a = t
    · subst ha'
      rw [refl_X_self, map_sub, Ω.refl_X_of_ne ha, hroot c a hct hct', refl_X_self]
    · rw [Ω.refl_X_of_ne ha, Ω.refl_X_of_ne ha', Ω.refl_X_of_ne ha]

/-- The parts at `t` of a polynomial fixed at `c` are fixed at `c`, if the pairings vanish. -/
theorem refl_parts {c t : S} (hct : Ω.entry c t = 0) (htc : Ω.entry t c = 0)
    {r : MvPolynomial S k} (hr : Ω.refl c r = r) :
    Ω.refl c (Ω.evenPart t r) = Ω.evenPart t r ∧ Ω.refl c (Ω.oddPart t r) = Ω.oddPart t r := by
  by_cases h : c = t
  · subst h; exact ⟨Ω.evenPart_invariant c r, Ω.oddPart_invariant c r⟩
  have hroot : Ω.refl c (Ω.root t) = Ω.root t := by
    have h1 := Ω.refl_comm hct htc (X t)
    rw [refl_X_self, map_sub, Ω.refl_X_of_ne (Ne.symm h), refl_X_self] at h1
    exact sub_right_injective h1
  have he : Ω.refl c (Ω.evenPart t r) = Ω.evenPart t r := by
    rw [evenPart, map_mul, map_add, refl_C, Ω.refl_comm hct htc, hr]
  refine ⟨he, mul_left_cancel₀ (Ω.root_ne_zero t) ?_⟩
  have h2 := congrArg (Ω.refl c) (Ω.evenPart_add_root_mul_oddPart t r)
  rw [map_add, map_mul, he, hroot, hr] at h2
  exact add_left_cancel (h2.trans (Ω.evenPart_add_root_mul_oddPart t r).symm)

end Weights

variable {k S : Type*} [Field k] [Fintype S] [DecidableEq S]

/-- The substitution of zero for the variable of a letter. -/
noncomputable def killVar (k : Type*) [Field k] (c : S) :
    MvPolynomial S k →ₐ[k] MvPolynomial S k :=
  aeval fun a => if a = c then 0 else X a

omit [Fintype S] in
theorem X_dvd_sub_killVar (c : S) (r : MvPolynomial S k) : X c ∣ r - killVar k c r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [killVar]
  | add p q hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p a hp =>
    by_cases h : a = c
    · subst h; simp [killVar]
    · have : killVar k c (X a : MvPolynomial S k) = X a := by simp [killVar, h]
      rw [map_mul, this, ← sub_mul]
      exact hp.mul_right _

omit [Fintype S] in
theorem isHomogeneous_killVar {f : MvPolynomial S k} {n : ℕ} (hf : f.IsHomogeneous n) (c : S) :
    (killVar k c f).IsHomogeneous n := by
  have := hf.aeval (fun a => if a = c then (0 : MvPolynomial S k) else X a) (n := 1)
    fun a => by
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X k a]
  simpa [killVar] using this

theorem Weights.refl_killVar (Ω : Weights k S) (c : S) (r : MvPolynomial S k) :
    Ω.refl c (killVar k c r) = killVar k c r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp [killVar]
  | add p q hp hq => simp [hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, hp]
    by_cases h : a = c <;> simp [killVar, h, Ω.refl_X_of_ne]

end CellAction
