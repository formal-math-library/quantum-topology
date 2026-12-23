/-
Finitely many separating curves of genus one detect all classes of crossed homomorphisms.
-/
import Canon.Lemmas.Walker.Perturbation.FoxSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Crossed homomorphisms and separating curves

Let a surface group act on a field through a character `α ≠ 1`.  A crossed homomorphism that
vanishes on the curves `⁅a i, b i⁆` of finitely many systems of standard generators is a multiple
of `α - 1`.  The systems come from the given one by sliding one handle over another and by twists
along the curves `a i`.

## Main results

* `ComparisonTheorems.Walker.exists_standardGenerators_detecting`: the family of systems.
-/

open Function SU2Rep

namespace ComparisonTheorems.Walker

variable {Γ K : Type*} [Group Γ] [Field K] {g : ℕ} {a b : Fin g → Γ} {i j : Fin g} {α : Γ →* K}
  {z : Γ → K}

/-- The values of a character are not zero. -/
theorem character_ne_zero (α : Γ →* K) (γ : Γ) : α γ ≠ 0 := fun h => by
  simpa [h] using (map_mul α γ γ⁻¹).symm

section Crossed

variable (hz : ∀ γ δ, z (γ * δ) = z γ + α γ * z δ)
include hz

/-- A crossed homomorphism on inverses. -/
theorem crossed_inv (γ : Γ) : z γ⁻¹ = -(α γ)⁻¹ * z γ := by
  have h1 : z 1 = 0 := by simpa using hz 1 1
  have h := hz γ⁻¹ γ
  rw [inv_mul_cancel, h1, map_inv] at h
  linear_combination -h

/-- A crossed homomorphism on commutators. -/
theorem crossed_commutator (x y : Γ) :
    z (x * y * x⁻¹ * y⁻¹) = (1 - α y) * z x + (α x - 1) * z y := by
  have hx := character_ne_zero α x
  have hy := character_ne_zero α y
  simp only [hz, crossed_inv hz, map_mul, map_inv]
  field_simp
  ring

/-- A crossed homomorphism that vanishes on the curves that cut off the handles vanishes on the
products of these curves. -/
theorem crossed_commutatorProd_eq_zero (h : ∀ k, z (a k * b k * (a k)⁻¹ * (b k)⁻¹) = 0) (m : ℕ) :
    α (commutatorProd a b m) = 1 ∧ z (commutatorProd a b m) = 0 := by
  let N : Subgroup Γ :=
    { carrier := {γ | α γ = 1 ∧ z γ = 0}
      one_mem' := ⟨map_one α, by simpa using hz 1 1⟩
      mul_mem' := fun hx hy => ⟨by rw [map_mul, hx.1, hy.1, one_mul], by rw [hz, hx.2, hy.2]; simp⟩
      inv_mem' := fun hx =>
        ⟨by rw [map_inv, hx.1, inv_one], by rw [crossed_inv hz, hx.2]; simp⟩ }
  refine N.list_prod_mem fun γ hγ => ?_
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_of_mem_take hγ)
  refine ⟨?_, h k⟩
  have ha := character_ne_zero α (a k)
  have hb := character_ne_zero α (b k)
  simp only [map_mul, map_inv]
  field_simp

/-- It vanishes on the product of the curves between two handles. -/
theorem crossed_between (h : ∀ k, z (a k * b k * (a k)⁻¹ * (b k)⁻¹) = 0) (i j : Fin g) :
    α (between a b i j) = 1 ∧ z (between a b i j) = 0 := by
  have h1 := crossed_commutatorProd_eq_zero hz h (i + 1)
  have h2 := crossed_commutatorProd_eq_zero hz h j
  rw [between, map_mul, hz, map_inv, crossed_inv hz, h1.1, h1.2, h2.1, h2.2]
  simp

/-- If a crossed homomorphism vanishes on the curves that cut off the handles, its value on the
first handle of a slide is, up to a factor, the one on the commutator of `b i` and `b j`. -/
theorem crossed_slide (hij : i < j) (h : ∀ k, z (a k * b k * (a k)⁻¹ * (b k)⁻¹) = 0) :
    -α (b j) * z (slideA a b i j (joinWord a b i j) i * slideB b i (joinWord a b i j) i *
      (slideA a b i j (joinWord a b i j) i)⁻¹ * (slideB b i (joinWord a b i j) i)⁻¹) =
    (1 - α (b j)) * z (b i) + (α (b i) - 1) * z (b j) := by
  have hP := crossed_between hz h i j
  have hi := h i
  have hj := h j
  have h1 := character_ne_zero α (a i)
  have h2 := character_ne_zero α (b i)
  have h3 := character_ne_zero α (a j)
  have h4 := character_ne_zero α (b j)
  rw [crossed_commutator hz] at hi hj
  rw [slideA_fst hij, slideB_fst, crossed_commutator hz]
  simp only [joinWord, hz, crossed_inv hz, map_mul, map_inv, hP.1, hP.2, mul_inv_rev, inv_inv]
  linear_combination (norm := (field_simp; ring)) (α (b i) - 1) * hj - α (b j) * hi

/-- A crossed homomorphism that vanishes on the commutators of all pairs of generators is a multiple
of `α - 1`. -/
theorem exists_eq_mul_of_crossed (hab : IsStandardGenerators a b) (hα : α ≠ 1)
    (h : ∀ k l, (1 - α (Sum.elim a b l)) * z (Sum.elim a b k) +
      (α (Sum.elim a b k) - 1) * z (Sum.elim a b l) = 0) :
    ∃ c, ∀ γ, z γ = c * (α γ - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, α (Sum.elim a b k) ≠ 1 := by
    by_contra hk
    push Not at hk
    exact hα (MonoidHom.ext fun γ => by
      obtain ⟨w, rfl⟩ := hab.1 γ
      exact DFunLike.congr_fun (FreeGroup.ext_hom (α.comp (FreeGroup.lift (Sum.elim a b))) 1
        fun l => by simpa using hk l) w)
  have hk' := sub_ne_zero.2 hk
  let N : Subgroup Γ :=
    { carrier := {γ | z γ = z (Sum.elim a b k) / (α (Sum.elim a b k) - 1) * (α γ - 1)}
      one_mem' := by simpa using hz 1 1
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [hz, hx, hy, map_mul]
        ring
      inv_mem' := fun {x} hx => by
        have h0 := character_ne_zero α x
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [crossed_inv hz, hx, map_inv]
        field_simp
        ring }
  refine ⟨_, fun γ => FreeGroup.range_lift_le (s := N) ?_ (hab.1 γ)⟩
  rintro _ ⟨l, rfl⟩
  change z _ = _
  field_simp
  linear_combination h k l

end Crossed

/-- Twisting along some of the curves `a i` gives standard generators. -/
theorem isStandardGenerators_turns (hab : IsStandardGenerators a b) (S : Finset (Fin g)) :
    IsStandardGenerators a fun k => if k ∈ S then b k * a k else b k := by
  induction S using Finset.induction_on with
  | empty => simpa using hab
  | insert i S hi ih =>
    convert isStandardGenerators_turn ih i using 2 with k
    by_cases hk : k = i
    · rw [hk, update_self, if_pos (Finset.mem_insert_self i S), if_neg hi]
    · simp [Finset.mem_insert, hk]

/-- **Finitely many separating curves suffice.**  There are finitely many systems of standard
generators, with the same fundamental class as the given one, such that, for every character
`α ≠ 1`, a crossed homomorphism that vanishes on all the curves that cut off their handles is a
multiple of `α - 1`. -/
theorem exists_standardGenerators_detecting (K : Type*) [Field K] (hab : IsStandardGenerators a b) :
    ∃ (ι : Type) (_ : Fintype ι) (a' b' : ι → Fin g → Γ),
      (∀ s, IsStandardGenerators (a' s) (b' s)) ∧
      (∀ s (f : TwoCocycle Γ), foxSum (a' s) (b' s) f.toFun = foxSum a b f.toFun) ∧
      ∀ (α : Γ →* K) (z : Γ → K), α ≠ 1 →
        (∀ γ δ, z (γ * δ) = z γ + α γ * z δ) →
        (∀ s k, z (a' s k * b' s k * (a' s k)⁻¹ * (b' s k)⁻¹) = 0) →
        ∃ c, ∀ γ, z γ = c * (α γ - 1) := by
  let b₁ : Finset (Fin g) → Fin g → Γ := fun S k => if k ∈ S then b k * a k else b k
  let w : Finset (Fin g) × {p : Fin g × Fin g // p.1 < p.2} → Γ := fun s =>
    joinWord a (b₁ s.1) s.2.1.1 s.2.1.2
  refine ⟨Option (Finset (Fin g) × {p : Fin g × Fin g // p.1 < p.2}), inferInstance,
    fun s => s.elim a fun s => slideA a (b₁ s.1) s.2.1.1 s.2.1.2 (w s),
    fun s => s.elim b fun s => slideB (b₁ s.1) s.2.1.1 (w s), ?_, ?_, ?_⟩
  · rintro (_ | ⟨S, p⟩)
    · exact hab
    · exact isStandardGenerators_slide (isStandardGenerators_turns hab S) p.2
  · rintro (_ | ⟨S, p⟩) f
    · rfl
    · exact (foxSum_slide p.2 f).trans (foxSum_turns S f)
  · intro α z hα hz h
    have h0 : ∀ S k, z (a k * b₁ S k * (a k)⁻¹ * (b₁ S k)⁻¹) = 0 := fun S k => by
      have := h none k
      by_cases hk : k ∈ S <;> simp only [b₁, hk, if_true, if_false]
      · simpa [mul_assoc] using this
      · exact this
    have h1 : ∀ i j, i < j → ∀ S,
        (1 - α (b₁ S j)) * z (b₁ S i) + (α (b₁ S i) - 1) * z (b₁ S j) = 0 := fun i j hij S =>
      (crossed_slide hz hij (h0 S)).symm.trans
        ((congrArg _ (h (some (S, ⟨(i, j), hij⟩)) i)).trans (mul_zero _))
    have h2 : ∀ i j, i < j → ∀ k ∈ ({a i, b i} : Set Γ), ∀ l ∈ ({a j, b j} : Set Γ),
        (1 - α l) * z k + (α k - 1) * z l = 0 := fun i j hij => by
      have hi := character_ne_zero α (b i)
      have hj := character_ne_zero α (b j)
      have e0 := h1 i j hij ∅
      have e1 := h1 i j hij {i}
      have e2 := h1 i j hij {j}
      have e3 := h1 i j hij {i, j}
      simp only [b₁, Finset.notMem_empty, Finset.mem_singleton, Finset.mem_insert, hij.ne, hij.ne',
        if_true, if_false, true_or, or_true, hz, map_mul] at e0 e1 e2 e3
      have e1' : (1 - α (b j)) * z (a i) + (α (a i) - 1) * z (b j) = 0 :=
        mul_left_cancel₀ hi (by linear_combination e1 - e0)
      have e2' : (1 - α (a j)) * z (b i) + (α (b i) - 1) * z (a j) = 0 :=
        mul_left_cancel₀ hj (by linear_combination e2 - e0)
      have e3' : (1 - α (a j)) * z (a i) + (α (a i) - 1) * z (a j) = 0 :=
        mul_left_cancel₀ (mul_ne_zero hi hj) (by linear_combination e3 - e1 - e2 + e0)
      rintro _ (rfl | rfl) _ (rfl | rfl)
      exacts [e3', e1', e2', e0]
    have h3 : ∀ i, (1 - α (b i)) * z (a i) + (α (a i) - 1) * z (b i) = 0 := fun i =>
      (crossed_commutator hz _ _).symm.trans (h none i)
    refine exists_eq_mul_of_crossed hz hab hα fun k l => ?_
    have hm : ∀ k, Sum.elim a b k ∈ ({a (k.elim id id), b (k.elim id id)} : Set Γ) := by
      rintro (k | k) <;> simp
    rcases lt_trichotomy (k.elim id id) (l.elim id id) with hkl | hkl | hkl
    · exact h2 _ _ hkl _ (hm k) _ (hm l)
    · rcases k with k | k <;> rcases l with l | l <;> obtain rfl : k = l := hkl
      · simp only [Sum.elim_inl]; ring
      · exact h3 k
      · simp only [Sum.elim_inl, Sum.elim_inr]; linear_combination -h3 k
      · simp only [Sum.elim_inr]; ring
    · linear_combination -h2 _ _ hkl _ (hm l) _ (hm k)

end ComparisonTheorems.Walker
