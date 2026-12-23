import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.ThomInjective

/-!
# Maps of classes that raise the degree

A map between the classes of two sheaves in all degrees can raise the degree and the twist by fixed
numbers. If it is bijective, then it consists of isomorphisms of the groups of each degree.

## Main definitions

* `WebsterWilliamson.QuotientStack.Classes.Raises`: the map raises the twist and the degree.
* `WebsterWilliamson.QuotientStack.Classes.part`: the part of a map in one degree.

## Main results

* `WebsterWilliamson.QuotientStack.Classes.Raises.bijective_part`: the parts of a bijective map.
* `WebsterWilliamson.QuotientStack.Classes.Raises.eq_zero_of_lt`: the classes of low degree.
* `WebsterWilliamson.QuotientStack.ChernClasses.raises_eval`: products of Chern classes.
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S T U : QuotientStack k} {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
  {Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])}
  {R : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}

namespace Classes

/-- A map of classes raises the twist by `a` and the degree by `m`. -/
def Raises (f : Classes P →ₗ[ℤ_[ℓ]] Classes Q) (a : ℤ) (m : ℕ) : Prop :=
  ∀ (x : Classes P) (b' : ℤ) (n' : ℕ), (∀ b n, b + a = b' → n + m = n' → x b n = 0) →
    f x b' n' = 0

theorem Raises.comp {f : Classes P →ₗ[ℤ_[ℓ]] Classes Q} {g : Classes Q →ₗ[ℤ_[ℓ]] Classes R}
    {a a' : ℤ} {m m' : ℕ} (hg : Raises g a' m') (hf : Raises f a m) :
    Raises (g ∘ₗ f) (a + a') (m + m') := by
  intro x b'' n'' h
  refine hg (f x) b'' n'' fun b' n' hb' hn' ↦ hf x b' n' fun b n hb hn ↦ h b n ?_ ?_
  · rw [← hb', ← hb, add_assoc]
  · rw [← hn', ← hn, add_assoc]

theorem raises_comap {P Q : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (f : P ⟶ Q) :
    Raises (comap f) 0 0 := fun x b n h ↦ by
  rw [comap_apply, h b n (add_zero b) (add_zero n), Ext.comp_zero]

theorem raises_pull {φ : Map S T} (hφ : φ.IsSmooth)
    (Q : Sheaf (etaleTopology T F) (ModuleCat.{0} ℤ_[ℓ])) : Raises (pull @hφ Q) 0 0 :=
  fun x b n h ↦ by rw [pull_apply, h b n (add_zero b) (add_zero n), map_zero]

section Injective

variable {f : Classes P →ₗ[ℤ_[ℓ]] Classes Q} {g : Classes Q →ₗ[ℤ_[ℓ]] Classes R} {a : ℤ} {m : ℕ}

theorem Raises.eq_zero {x : Classes Q} {b : ℤ} {n : ℕ} (hg : Raises g 0 0)
    (hg' : Function.Injective g) (h : g x b n = 0) : x b n = 0 := by
  let y : Classes Q := Pi.single b (Pi.single n (x b n))
  have hy : y b n = x b n := by simp [y]
  have key : g y = 0 := by
    funext b' n'
    by_cases h' : b' = b ∧ n' = n
    · obtain ⟨rfl, rfl⟩ := h'
      have := hg (y - x) b' n' fun b'' n'' hb hn ↦ by
        obtain rfl : b'' = b' := by omega
        obtain rfl : n'' = n' := by omega
        exact sub_eq_zero.2 hy
      rw [map_sub] at this
      exact (sub_eq_zero.1 this).trans h
    · refine hg y b' n' fun b'' n'' hb hn ↦ ?_
      obtain rfl : b'' = b' := by omega
      obtain rfl : n'' = n' := by omega
      by_cases hb : b'' = b
      · subst hb
        have hn' : n'' ≠ n := fun h ↦ h' ⟨rfl, h⟩
        simp [y, hn']
      · simp [y, hb]
  rw [← hy, hg' (key.trans (map_zero g).symm)]
  rfl

/-- A map raises the degree, if its composite with an injective map that keeps the degree does. -/
theorem Raises.of_comp (hg : Raises g 0 0) (hg' : Function.Injective g) (h : Raises (g ∘ₗ f) a m) :
    Raises f a m := fun x b' n' hx ↦ hg.eq_zero hg' (h x b' n' hx)

end Injective

section Bijective

variable {f : Classes P →ₗ[ℤ_[ℓ]] Classes Q} {a : ℤ} {m : ℕ} (hf : Raises f a m) {b b' : ℤ}
  {n n' : ℕ} (hb : b + a = b') (hn : n + m = n')

/-- The part of a map of classes in one degree. -/
def part (f : Classes P →ₗ[ℤ_[ℓ]] Classes Q) (b : ℤ) (n : ℕ) (b' : ℤ) (n' : ℕ) :
    Ext P (constantSheaf F ℓ ∅ b) n →ₗ[ℤ_[ℓ]] Ext Q (constantSheaf F ℓ ∅ b') n' :=
  component b' n' ∘ₗ f ∘ₗ LinearMap.single ℤ_[ℓ] (fun b ↦ ∀ n, Ext P (constantSheaf F ℓ ∅ b) n) b ∘ₗ
    LinearMap.single ℤ_[ℓ] (fun n ↦ Ext P (constantSheaf F ℓ ∅ b) n) n

include hf hb hn in
theorem Raises.part_apply (x : Classes P) : part f b n b' n' (x b n) = f x b' n' := by
  have h := hf (x - Pi.single b (Pi.single n (x b n))) b' n' fun b'' n'' hb' hn' ↦ by
    obtain rfl : b'' = b := by omega
    obtain rfl : n'' = n := by omega
    simp
  rw [map_sub] at h
  exact (sub_eq_zero.1 h).symm

variable (hf' : Function.Bijective f)

include hf hb hn hf' in
theorem Raises.bijective_part : Function.Bijective (part f b n b' n') := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have key : f (Pi.single b (Pi.single n y)) = 0 := by
      funext b'' n''
      by_cases h : b'' = b' ∧ n'' = n'
      · obtain ⟨rfl, rfl⟩ := h
        exact hy
      · refine hf _ _ _ fun b₁ n₁ hb' hn' ↦ ?_
        by_cases hb₁ : b₁ = b
        · subst hb₁
          have hn₁ : n₁ ≠ n := fun h' ↦ h ⟨by omega, by omega⟩
          simp [hn₁]
        · simp [hb₁]
    have := congrFun (congrFun (hf'.1 (key.trans (map_zero f).symm)) b) n
    simpa using this
  · intro y
    obtain ⟨x, hx⟩ := hf'.2 (Pi.single b' (Pi.single n' y))
    refine ⟨x b n, (hf.part_apply hb hn x).trans ?_⟩
    rw [hx]
    simp

include hf hf' in
theorem Raises.eq_zero_of_lt (hn : n' < m) (y : Ext Q (constantSheaf F ℓ ∅ b') n') : y = 0 := by
  obtain ⟨x, hx⟩ := hf'.2 (Pi.single b' (Pi.single n' y))
  have h := hf x b' n' fun b n _ hn' ↦ by omega
  rw [hx] at h
  simpa using h

end Bijective

end Classes

section Chern

variable (c : ChernClasses.{w} k F ℓ) {ι : Type} (χ : ι → Character S)

theorem ChernClasses.raises_mul (χ : Character S) : Classes.Raises (c.mul χ (P := P)) 1 2 := by
  intro x b' n' h
  obtain hn | hn := lt_or_ge n' 2
  · exact c.mul_apply_of_lt χ hn x
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [c.mul_apply χ (Int.sub_add_cancel b' 1) rfl, h _ n (Int.sub_add_cancel b' 1) rfl,
      Ext.zero_comp]

theorem ChernClasses.raises_eval [IsAlgClosed F] (I : Finset ι) :
    Classes.Raises (c.eval χ (P := P) (∏ i ∈ I, X i)) I.card (2 * I.card) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, map_one]
    exact fun x b n h ↦ h b n (add_zero b) rfl
  | insert i I hi ih =>
    rw [Finset.prod_insert hi, map_mul, c.eval_X, Finset.card_insert_of_notMem hi]
    exact (c.raises_mul (χ i)).comp ih

end Chern

end WebsterWilliamson.QuotientStack
