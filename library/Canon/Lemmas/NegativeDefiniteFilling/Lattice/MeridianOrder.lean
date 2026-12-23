/-
The orders of the first homology around a meridian surgery of a knot.
-/
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Archimedean
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Orders after surgery on a knot and its meridian

The first homology `G` of the exterior of a knot in a rational homology sphere maps onto `ℤ` with
finite kernel `T`; a filling slope `a` gives a group of order `|T| * |π a|`.  A meridian `e` of
the knot adds a factor `ℤ`, in which surgery on `e` with framing `n` has the relation `(μ, n)`,
the meridian `μ` of the knot becomes `(μ, 0)` and its parallel `ν` becomes `(ν, 1)`.  So when the
two slopes of the knot give one order, the meridian alone and both surgeries give two other
orders as soon as `2 < |n|`.

## Main results

* `AddSubgroup.index_zmultiples_of_finite_ker`: the order after one filling.
* `AddSubgroup.exists_addMonoidHom_int`: the map onto the integers.
* `FloerAnalysis.index_meridian`, `FloerAnalysis.index_meridian_knot`: the orders after surgery on
  the meridian, and on both.
* `FloerAnalysis.index_meridian_ne`: the two orders differ from each other and from the first.
-/

open AddSubgroup

variable {G : Type*} [AddCommGroup G]

/-- A group over the integers with finite kernel, modulo a multiple cycle not in the kernel. -/
theorem AddSubgroup.index_zmultiples_of_finite_ker {π : G →+ ℤ} (hπ : Function.Surjective π)
    {a : G} (ha : π a ≠ 0) : (zmultiples a).index = Nat.card π.ker * (π a).natAbs := by
  have hsup : zmultiples a ⊔ π.ker = (zmultiples (π a)).comap π := by
    rw [← AddMonoidHom.map_zmultiples, comap_map_eq]
  have hinf : zmultiples a ⊓ π.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨k, rfl⟩, hk⟩
    have hk' : k * π a = 0 := by rw [← smul_eq_mul, ← map_zsmul]; exact hk
    simp [(mul_eq_zero.1 hk').resolve_right ha]
  rw [← relIndex_mul_index (le_sup_left : zmultiples a ≤ zmultiples a ⊔ π.ker), hsup,
    index_comap_of_surjective _ hπ, Int.index_zmultiples, ← hsup, relIndex_sup_left,
    ← inf_relIndex_right, hinf, relIndex_bot_left]

/-- An infinite group in which the multiples of `a` have finite index maps onto the integers with
finite kernel and `a` not in it. -/
theorem AddSubgroup.exists_addMonoidHom_int {a : G} [Infinite G] (ha : (zmultiples a).index ≠ 0) :
    ∃ π : G →+ ℤ, Function.Surjective π ∧ Finite π.ker ∧ π a ≠ 0 := by
  set m := (zmultiples a).index
  have hfin : FiniteIndex (zmultiples a) := ⟨ha⟩
  have hord : ∀ k : ℤ, k • a = 0 → k = 0 := fun k hk => by
    by_contra h0
    have : Finite (zmultiples a) :=
      (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, h0, hk⟩).finite_zmultiples.to_subtype
    exact not_finite_iff_infinite.2 ‹Infinite G› (Nat.finite_of_card_ne_zero (by
      rw [← card_mul_index (zmultiples a)]
      exact Nat.mul_ne_zero Nat.card_pos.ne' ha))
  have hm : ∀ g : G, ∃ k : ℤ, k • a = m • g := fun g =>
    mem_zmultiples_iff.1 (nsmul_index_mem _ g)
  choose f hf using hm
  have huniq : ∀ {i j : ℤ}, i • a = j • a → i = j := fun h =>
    sub_eq_zero.1 (hord _ (by rw [sub_smul, h, sub_self]))
  let F : G →+ ℤ := AddMonoidHom.mk' f fun x y => huniq (by rw [hf, add_smul, hf, hf, smul_add])
  have hFa : F a = m := huniq (show f a • a = (m : ℤ) • a by rw [hf, natCast_zsmul])
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic F.range
  have hd0 : d ≠ 0 := fun h => by
    have : F a ∈ AddSubgroup.closure {d} := hd ▸ ⟨a, rfl⟩
    rw [h, closure_singleton_zero, mem_bot, hFa] at this
    exact ha (by exact_mod_cast this)
  have hdvd : ∀ g, d ∣ F g := fun g => by
    have : F g ∈ AddSubgroup.closure {d} := hd ▸ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := mem_closure_singleton.1 this
    exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  refine ⟨AddMonoidHom.mk' (fun g => F g / d) fun x y => by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd x)], fun k => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ : k * d ∈ F.range := hd ▸ mem_closure_singleton.2 ⟨k, smul_eq_mul k d⟩
    exact ⟨g, show F g / d = k by rw [hg, Int.mul_ediv_cancel _ hd0]⟩
  · refine Finite.of_injective (fun g => (QuotientAddGroup.mk g.1 : G ⧸ zmultiples a)) ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hz : ∀ {g : G}, F g / d = 0 → F g = 0 := fun {g} h =>
      Int.eq_zero_of_ediv_eq_zero (hdvd g) h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • a = -x + y := (QuotientAddGroup.eq.1 h)
    have : k * F a = 0 := by
      rw [← smul_eq_mul, ← map_zsmul, hk, map_add, map_neg, hz hx, hz hy, neg_zero, add_zero]
    rw [(mul_eq_zero.1 this).resolve_right (by rw [hFa]; exact_mod_cast ha), zero_smul] at hk
    exact Subtype.ext (neg_add_eq_zero.1 hk.symm)
  · exact fun h => ha (by
      have := Int.eq_zero_of_ediv_eq_zero (hdvd a) h
      rw [hFa] at this
      exact_mod_cast this)

namespace FloerAnalysis

variable (μ ν : G) (n : ℤ)

/-- The meridian surgery alone adds a lens space. -/
theorem index_meridian :
    (zmultiples ((μ, 0) : G × ℤ) ⊔ zmultiples (μ, n)).index =
      (zmultiples μ).index * n.natAbs := by
  have : zmultiples ((μ, 0) : G × ℤ) ⊔ zmultiples (μ, n) =
      (zmultiples μ).prod (zmultiples n) := by
    refine le_antisymm (sup_le ?_ ?_) fun x hx => ?_
    · simp [zmultiples_le, mem_prod]
    · simp [zmultiples_le, mem_prod]
    · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := mem_prod.1 hx
      refine mem_sup.2 ⟨(i - j) • (μ, 0), ⟨_, rfl⟩, j • (μ, n), ⟨_, rfl⟩, ?_⟩
      ext <;> simp [← hi, ← hj, sub_smul]
  rw [this, index_prod, Int.index_zmultiples]

/-- Both surgeries are one filling of the knot exterior. -/
theorem index_meridian_knot :
    (zmultiples ((ν, 1) : G × ℤ) ⊔ zmultiples (μ, n)).index = (zmultiples (μ - n • ν)).index := by
  let f : G × ℤ →+ G := AddMonoidHom.fst G ℤ - (zmultiplesHom G ν).comp (AddMonoidHom.snd G ℤ)
  have hf : ∀ x : G × ℤ, f x = x.1 - x.2 • ν := fun x => rfl
  have : zmultiples ((ν, 1) : G × ℤ) ⊔ zmultiples (μ, n) = (zmultiples (μ - n • ν)).comap f := by
    refine le_antisymm (sup_le ?_ ?_) fun x hx => ?_
    · simp [zmultiples_le, hf]
    · simp [zmultiples_le, hf]
    · obtain ⟨j, hj⟩ : ∃ j : ℤ, j • (μ - n • ν) = x.1 - x.2 • ν := hx
      refine mem_sup.2 ⟨(x.2 - j * n) • (ν, 1), ⟨_, rfl⟩, j • (μ, n), ⟨_, rfl⟩, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst]
        linear_combination (norm := module) hj
      · simp
  rw [this, index_comap_of_surjective]
  exact fun g => ⟨(g, 0), by simp [hf]⟩

variable {μ ν n}

/-- **A meridian with a large framing separates equal orders**: with `m` the order at the two ends
of the knot, the meridian gives `|n| m` and both surgeries give `|± 1 + n| m` up to sign. -/
theorem index_meridian_ne [Infinite G] (hμ : (zmultiples μ).index ≠ 0)
    (h : (zmultiples ν).index = (zmultiples μ).index) (hn : 2 < n.natAbs) :
    (zmultiples μ).index < (zmultiples ((μ, 0) : G × ℤ) ⊔ zmultiples (μ, n)).index ∧
      (zmultiples ((ν, 1) : G × ℤ) ⊔ zmultiples (μ, n)).index ≠
        (zmultiples ((μ, 0) : G × ℤ) ⊔ zmultiples (μ, n)).index ∧
      (zmultiples μ).index < (zmultiples ((ν, 1) : G × ℤ) ⊔ zmultiples (μ, n)).index := by
  obtain ⟨π, hπ, hfin, hμ'⟩ := exists_addMonoidHom_int hμ
  have hν : π ν ≠ 0 := fun h0 => hμ <| by
    have hle : zmultiples ν ≤ π.ker := zmultiples_le.2 (AddMonoidHom.mem_ker.2 h0)
    have h1 : π.ker.index = 0 := by
      rw [index_ker, AddMonoidHom.range_eq_top.2 hπ, Nat.card_eq_zero]
      exact Or.inr (Infinite.of_injective (fun k : ℤ => (⟨k, mem_top k⟩ : (⊤ : AddSubgroup ℤ)))
        fun _ _ h => congrArg Subtype.val h)
    exact h ▸ Nat.eq_zero_of_zero_dvd (h1 ▸ index_dvd_of_le hle)
  have hT : 0 < Nat.card π.ker := Nat.card_pos
  rw [index_zmultiples_of_finite_ker hπ hν, index_zmultiples_of_finite_ker hπ hμ'] at h
  have e : (π ν).natAbs = (π μ).natAbs := Nat.eq_of_mul_eq_mul_left hT h
  have hp : 0 < (π μ).natAbs := Int.natAbs_pos.2 hμ'
  have hne : π (μ - n • ν) ≠ 0 ∧ ((π (μ - n • ν)).natAbs = (n.natAbs + 1) * (π μ).natAbs ∨
      (π (μ - n • ν)).natAbs + (π μ).natAbs = n.natAbs * (π μ).natAbs) := by
    rw [map_sub, map_zsmul, smul_eq_mul]
    rcases Int.natAbs_eq_natAbs_iff.1 e with e' | e' <;> rw [e']
    · rw [show π μ - n * π μ = (1 - n) * π μ by ring, Int.natAbs_mul]
      refine ⟨mul_ne_zero (by omega) hμ', ?_⟩
      rcases (show (1 - n).natAbs = n.natAbs + 1 ∨ (1 - n).natAbs + 1 = n.natAbs by omega) with h | h
      · exact .inl (by rw [h])
      · exact .inr (by rw [← h]; ring)
    · rw [show π μ - n * -π μ = (1 + n) * π μ by ring, Int.natAbs_mul]
      refine ⟨mul_ne_zero (by omega) hμ', ?_⟩
      rcases (show (1 + n).natAbs = n.natAbs + 1 ∨ (1 + n).natAbs + 1 = n.natAbs by omega) with h | h
      · exact .inl (by rw [h])
      · exact .inr (by rw [← h]; ring)
  rw [index_meridian, index_meridian_knot, index_zmultiples_of_finite_ker hπ hμ',
    index_zmultiples_of_finite_ker hπ hne.1, mul_assoc]
  have h2 : (π μ).natAbs < (π μ).natAbs * n.natAbs ∧
      (π μ).natAbs < (π (μ - n • ν)).natAbs ∧
      (π (μ - n • ν)).natAbs ≠ (π μ).natAbs * n.natAbs := by
    rcases hne.2 with h | h <;> refine ⟨by nlinarith, by nlinarith, fun h' => ?_⟩ <;> nlinarith
  exact ⟨Nat.mul_lt_mul_of_pos_left h2.1 hT,
    fun h' => h2.2.2 (Nat.eq_of_mul_eq_mul_left hT h'), Nat.mul_lt_mul_of_pos_left h2.2.1 hT⟩

end FloerAnalysis
