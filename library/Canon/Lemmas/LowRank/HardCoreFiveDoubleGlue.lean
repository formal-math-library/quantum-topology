import Canon.Lemmas.LowRank.HardCoreFiveDoubleShape
import Canon.Lemmas.LowRank.HardCoreFiveDoubleTwist
import Canon.Lemmas.LowRank.HardCoreFiveFour

/-!
# Modular data of rank five: a Galois permutation that is a double transposition

Let `N, S, d, θ` be modular data with Galois symmetry on five labels, and let a field
automorphism of `ℂ` have a Galois permutation that exchanges the unit with a label `x` and two
further labels `a`, `b` with each other.  The fifth label is then fixed by every Galois
permutation, because the Galois permutations commute, and one of three things happens:

* some Galois permutation carries the unit to `a` or `b`: the images of the unit under the
  Galois permutations are the four labels `one, x, a, b`;
* some Galois permutation is the transposition of the unit and `x`;
* every Galois permutation is trivial or the given one
  (`ModularData.IsCongruenceData.perm_eq_one_or_eq_of_double_transposition`).

The first case does not occur (`false_of_card_orbit_one_eq_four`), and in the third the
`S`-matrix has a normal form (`exists_normal_form_of_double_transposition`) that the relations
of the modular group exclude (`false_of_double_transposition_normal_form`).  Hence the Galois
permutations that move the unit are not all of the kind that exchanges the unit with its image
and moves a further label: `ModularData.IsCongruenceData.false_of_card_eq_five_of_forall_double`.
-/

namespace ModularData.IsCongruenceData

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- On five labels, four distinct labels leave exactly one further label. -/
private theorem exists_fifth (hcard : Fintype.card I = 5) {o x a b : I} (hx : x ≠ o)
    (ha1 : a ≠ o) (hax : a ≠ x) (hb1 : b ≠ o) (hbx : b ≠ x) (hab : a ≠ b) :
    ∃ z, z ≠ o ∧ z ≠ x ∧ z ≠ a ∧ z ≠ b ∧ ∀ y, y = o ∨ y = x ∨ y = a ∨ y = b ∨ y = z := by
  classical
  have hs : ({o, x, a, b} : Finset I).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hab
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hax.symm, hbx.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hx.symm, ha1.symm, hb1.symm⟩
  have hc : (({o, x, a, b} : Finset I)ᶜ).card = 1 := by
    rw [Finset.card_compl, hcard, hs]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc
  have hzmem : z ∈ ({o, x, a, b} : Finset I)ᶜ := by rw [hz]; exact Finset.mem_singleton_self z
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hzmem
  refine ⟨z, hzmem.1, hzmem.2.1, hzmem.2.2.1, hzmem.2.2.2, fun y => ?_⟩
  by_cases hy : y ∈ ({o, x, a, b} : Finset I)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    tauto
  · have : y ∈ ({o, x, a, b} : Finset I)ᶜ := Finset.mem_compl.mpr hy
    rw [hz, Finset.mem_singleton] at this
    tauto

open Classical in
/-- On five labels, if a Galois permutation exchanges the unit with a label `x` and two further
labels with each other, then every Galois permutation is trivial or equal to it, unless the unit
has four images under the Galois permutations or some Galois permutation is the transposition of
the unit and another label. -/
theorem perm_eq_one_or_eq_of_double_transposition (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5)
    (hfour : (Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y).card = 4 → False)
    (hswap : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      (∀ y, y ≠ one → y ≠ h.perm τ one → h.perm τ y = y) → False)
    {σ : ℂ ≃+* ℂ} {x a b : I} (hx : x ≠ one) (ha1 : a ≠ one) (hax : a ≠ x) (hb1 : b ≠ one)
    (hbx : b ≠ x) (hab : a ≠ b) (h1 : h.perm σ one = x) (h2 : h.perm σ x = one)
    (h3 : h.perm σ a = b) (h4 : h.perm σ b = a) (τ : ℂ ≃+* ℂ) :
    h.perm τ = 1 ∨ h.perm τ = h.perm σ := by
  obtain ⟨z, hz1, hzx, hza, hzb, hall⟩ := exists_fifth hcard hx ha1 hax hb1 hbx hab
  -- the fifth label is the only fixed point of the given permutation
  have hfix : ∀ y, h.perm σ y = y → y = z := fun y hy => by
    rcases hall y with rfl | rfl | rfl | rfl | rfl
    · exact absurd (h1.symm.trans hy) hx
    · exact absurd (h2.symm.trans hy) hx.symm
    · exact absurd (h3.symm.trans hy) hab.symm
    · exact absurd (h4.symm.trans hy) hab
    · rfl
  have hcomm : ∀ (τ : ℂ ≃+* ℂ) (y : I), h.perm σ (h.perm τ y) = h.perm τ (h.perm σ y) :=
    fun τ y => by
      have := congrArg (fun p : Equiv.Perm I => p y) (h.perm_comm σ τ)
      simpa using this
  have hσz : h.perm σ z = z := by
    rcases hall (h.perm σ z) with e | e | e | e | e
    · exact absurd ((h.perm σ).injective (e.trans h2.symm)) hzx
    · exact absurd ((h.perm σ).injective (e.trans h1.symm)) hz1
    · exact absurd ((h.perm σ).injective (e.trans h4.symm)) hzb
    · exact absurd ((h.perm σ).injective (e.trans h3.symm)) hza
    · exact e
  -- so it is fixed by every Galois permutation
  have hτz : ∀ τ : ℂ ≃+* ℂ, h.perm τ z = z := fun τ =>
    hfix _ (by rw [hcomm, hσz])
  have hτone : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ z := fun τ e =>
    hz1 ((h.perm τ).injective ((hτz τ).trans e.symm))
  by_cases hcase : ∃ τ : ℂ ≃+* ℂ, h.perm τ one = a ∨ h.perm τ one = b
  · -- the images of the unit are the four labels `one, x, a, b`
    refine (hfour ?_).elim
    have hset : (Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y)
        = ({z} : Finset I)ᶜ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_singleton]
      constructor
      · rintro ⟨τ, rfl⟩
        exact hτone τ
      · intro hy
        obtain ⟨τ, hτ⟩ := hcase
        have ha' : ∃ τ' : ℂ ≃+* ℂ, h.perm τ' one = a := by
          rcases hτ with e | e
          · exact ⟨τ, e⟩
          · exact ⟨σ * τ, by rw [map_mul, Equiv.Perm.mul_apply, e, h4]⟩
        have hb' : ∃ τ' : ℂ ≃+* ℂ, h.perm τ' one = b := by
          obtain ⟨τ', e⟩ := ha'
          exact ⟨σ * τ', by rw [map_mul, Equiv.Perm.mul_apply, e, h3]⟩
        rcases hall y with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by rw [map_one, Equiv.Perm.one_apply]⟩
        · exact ⟨σ, h1⟩
        · exact ha'
        · exact hb'
        · exact absurd rfl hy
    rw [hset, Finset.card_compl, hcard, Finset.card_singleton]
  · -- the given permutation moves the unit to `one` or to `x`, and `a` to `a` or to `b`
    have hτ1 : h.perm τ one = one ∨ h.perm τ one = x := by
      rcases hall (h.perm τ one) with e | e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ⟨τ, Or.inl e⟩ hcase
      · exact absurd ⟨τ, Or.inr e⟩ hcase
      · exact absurd e (hτone τ)
    have hτx : h.perm τ x = h.perm σ (h.perm τ one) := by rw [hcomm, h1]
    have hτa : h.perm τ a = a ∨ h.perm τ a = b := by
      rcases hall (h.perm τ a) with e | e | e | e | e
      · rcases hτ1 with e1 | e1
        · exact absurd ((h.perm τ).injective (e.trans e1.symm)) ha1
        · exact absurd ((h.perm τ).injective (e.trans (by rw [hτx, e1, h2]))) hax
      · rcases hτ1 with e1 | e1
        · exact absurd ((h.perm τ).injective (e.trans (by rw [hτx, e1, h1]))) hax
        · exact absurd ((h.perm τ).injective (e.trans e1.symm)) ha1
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ((h.perm τ).injective (e.trans (hτz τ).symm)) hza.symm
    have hτb : h.perm τ b = h.perm σ (h.perm τ a) := by rw [hcomm, h3]
    rcases hτ1 with e1 | e1 <;> rcases hτa with ea | ea
    · -- the identity
      left
      ext y
      rcases hall y with rfl | rfl | rfl | rfl | rfl
      · rw [e1, Equiv.Perm.one_apply]
      · rw [hτx, e1, h1, Equiv.Perm.one_apply]
      · rw [ea, Equiv.Perm.one_apply]
      · rw [hτb, ea, h3, Equiv.Perm.one_apply]
      · rw [hτz, Equiv.Perm.one_apply]
    · -- the composite with the given permutation is the transposition of `one` and `x`
      have hm : ∀ y, h.perm (σ * τ) y = h.perm σ (h.perm τ y) := fun y => by
        rw [map_mul, Equiv.Perm.mul_apply]
      refine (hswap (σ * τ) (by rw [hm, e1, h1]; exact hx) fun y hy1 hy2 => ?_).elim
      rw [hm, e1, h1] at hy2
      rw [hm]
      rcases hall y with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy1
      · exact absurd rfl hy2
      · rw [ea, h4]
      · rw [hτb, ea, h4, h3]
      · rw [hτz, hσz]
    · -- the transposition of `one` and `x`
      refine (hswap τ (by rw [e1]; exact hx) fun y hy1 hy2 => ?_).elim
      rw [e1] at hy2
      rcases hall y with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hy1
      · exact absurd rfl hy2
      · exact ea
      · rw [hτb, ea, h3]
      · exact hτz τ
    · -- the given permutation
      right
      ext y
      rcases hall y with rfl | rfl | rfl | rfl | rfl
      · rw [e1, h1]
      · rw [hτx, e1]
      · rw [ea, h3]
      · rw [hτb, ea]
      · rw [hτz, hσz]

open Classical in
/-- On five labels, a Galois permutation that exchanges the unit with a label and two further
labels with each other is impossible as soon as the three cases it leaves are: the unit has
four images under the Galois permutations; some Galois permutation is the transposition of the
unit and another label; every Galois permutation that moves the unit exchanges it with its
image and moves a further label. -/
theorem false_of_double_transposition_of_cases (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5)
    (hfour : (Finset.univ.filter fun y => ∃ τ : ℂ ≃+* ℂ, h.perm τ one = y).card = 4 → False)
    (hswap : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      (∀ y, y ≠ one → y ≠ h.perm τ one → h.perm τ y = y) → False)
    (hdouble : (∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      h.perm τ (h.perm τ one) = one ∧ ∃ y, y ≠ one ∧ y ≠ h.perm τ one ∧ h.perm τ y ≠ y) → False)
    {σ : ℂ ≃+* ℂ} {x a b : I} (hx : x ≠ one) (ha1 : a ≠ one) (hax : a ≠ x) (hb1 : b ≠ one)
    (hbx : b ≠ x) (hab : a ≠ b) (h1 : h.perm σ one = x) (h2 : h.perm σ x = one)
    (h3 : h.perm σ a = b) (h4 : h.perm σ b = a) : False := by
  refine hdouble fun τ hτ => ?_
  rcases h.perm_eq_one_or_eq_of_double_transposition hcard hfour hswap hx ha1 hax hb1 hbx hab
    h1 h2 h3 h4 τ with e | e
  · rw [e, Equiv.Perm.one_apply] at hτ
    exact absurd rfl hτ
  · rw [e, h1, h2]
    exact ⟨rfl, a, ha1, hax, by rw [h3]; exact hab.symm⟩

/-- On five labels, the Galois permutations that move the unit are not all of the following
kind: the permutation exchanges the unit with its image and moves a further label. -/
theorem false_of_card_eq_five_of_forall_double (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) {σ : ℂ ≃+* ℂ} (hσ : h.perm σ one ≠ one)
    (hall : ∀ τ : ℂ ≃+* ℂ, h.perm τ one ≠ one →
      h.perm τ (h.perm τ one) = one ∧ ∃ y, y ≠ one ∧ y ≠ h.perm τ one ∧ h.perm τ y ≠ y) :
    False := by
  obtain ⟨h2, a, ha1, hax, haσ⟩ := hall σ hσ
  obtain ⟨x, h1⟩ : ∃ x, h.perm σ one = x := ⟨_, rfl⟩
  rw [h1] at hσ h2 hax
  obtain ⟨b, h3⟩ : ∃ b, h.perm σ a = b := ⟨_, rfl⟩
  have hab : a ≠ b := fun e => haσ (h3.trans e.symm)
  have hb1 : b ≠ one := fun e => hax ((h.perm σ).injective (h3.trans (e.trans h2.symm)))
  have hbx : b ≠ x := fun e => ha1 ((h.perm σ).injective (h3.trans (e.trans h1.symm)))
  obtain ⟨z, hz1, hzx, hza, hzb, hmem⟩ := exists_fifth hcard hσ ha1 hax hb1 hbx hab
  -- the permutation is not the product of a transposition and a cycle of length three
  have h4 : h.perm σ b = a := by
    rcases hmem (h.perm σ b) with e | e | e | e | e
    · exact absurd ((h.perm σ).injective (e.trans h2.symm)) hbx
    · exact absurd ((h.perm σ).injective (e.trans h1.symm)) hb1
    · exact e
    · exact absurd ((h.perm σ).injective (e.trans h3.symm)) hab.symm
    · exfalso
      have h5 : h.perm σ z = a := by
        rcases hmem (h.perm σ z) with e' | e' | e' | e' | e'
        · exact absurd ((h.perm σ).injective (e'.trans h2.symm)) hzx
        · exact absurd ((h.perm σ).injective (e'.trans h1.symm)) hz1
        · exact e'
        · exact absurd ((h.perm σ).injective (e'.trans h3.symm)) hza
        · exact absurd ((h.perm σ).injective (e'.trans e.symm)) hzb
      have hp3 : ∀ y, h.perm (σ * σ * σ) y = h.perm σ (h.perm σ (h.perm σ y)) := fun y => by
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hτ1 : h.perm (σ * σ * σ) one = x := by rw [hp3, h1, h2, h1]
      obtain ⟨-, y, hy1, hyx, hy⟩ := hall (σ * σ * σ) (by rw [hτ1]; exact hσ)
      rw [hτ1] at hyx
      rcases hmem y with rfl | rfl | rfl | rfl | rfl
      · exact hy1 rfl
      · exact hyx rfl
      · exact hy (by rw [hp3, h3, e, h5])
      · exact hy (by rw [hp3, e, h5, h3])
      · exact hy (by rw [hp3, h5, h3, e])
  have h5 : h.perm σ z = z := by
    rcases hmem (h.perm σ z) with e | e | e | e | e
    · exact absurd ((h.perm σ).injective (e.trans h2.symm)) hzx
    · exact absurd ((h.perm σ).injective (e.trans h1.symm)) hz1
    · exact absurd ((h.perm σ).injective (e.trans h4.symm)) hzb
    · exact absurd ((h.perm σ).injective (e.trans h3.symm)) hza
    · exact e
  -- every Galois permutation is trivial or the given one
  have hcyc := h.perm_eq_one_or_eq_of_double_transposition hcard
    (h.false_of_card_orbit_one_eq_four hcard)
    (fun τ hτ hfix => by
      obtain ⟨-, y, hy1, hy2, hy⟩ := hall τ hτ
      exact hy (hfix y hy1 hy2))
    hσ ha1 hax hb1 hbx hab h1 h2 h3 h4
  -- all labels are self-dual
  have hsd : ∀ y, dual y = y := by
    rcases hcyc starRingAut with e | e
    · intro y
      have := congrArg (fun p : Equiv.Perm I => p y) (h.perm_starRingAut.symm.trans e)
      simpa using this
    · exfalso
      have := congrArg (fun p : Equiv.Perm I => p one) (h.perm_starRingAut.symm.trans e)
      simp only [Function.Involutive.coe_toPerm, h.dual_one, h1] at this
      exact hσ this.symm
  obtain ⟨k, l, ρ, ω, hk, hl, hxx, hxa, hxb, hxz, hbb, hbz, hρ, hω, hA, hP, hn, hB, hσx⟩ :=
    h.exists_normal_form_of_double_transposition hmem h1 h2 h3 h4 h5 hcyc
  exact h.false_of_double_transposition_normal_form hσ ha1 hax hb1 hbx hab hz1 hzx hza hzb hmem
    hsd hk hl hxx hxa hxb hxz hbb hbz hρ hω hA hP hn hB hσx

end ModularData.IsCongruenceData
