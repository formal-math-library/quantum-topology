/-
The complex of the functions on the finite subsets of a finite linear order.
-/
import Canon.Lemmas.StatementNotions.GenusOne.Coboundary
import Mathlib.LinearAlgebra.Pi

/-!
# The complex of a finite covering

For a monotone family `G` of submodules, indexed by the subsets of a finite linear order `κ`, the
complex of the functions with values in `G`, in its homogeneous parts. The subsets with `n - i`
elements have codegree `i`, where `n` is the number of elements of `κ`.

## Main definitions

* `StatementNotions.GenusOne.cochains`: the part of codegree `i`.
* `StatementNotions.GenusOne.cochainsMap`: the coboundary from codegree `i + 1` to codegree `i`.

## Main results

* `StatementNotions.GenusOne.IsExact.ker_cochainsMap`, `IsExact.range_cochainsMap_zero`: exactness in
  all codegrees.
-/

namespace StatementNotions.GenusOne

variable {R W : Type*} [Ring R] [AddCommGroup W] [Module R W] {κ : Type*} [Fintype κ]

/-- The functions on finite subsets with values in `G` that live in codegree `i`. -/
def cochains (G : Finset κ → Submodule R W) (i : ℕ) : Submodule R (Finset κ → W) :=
  Submodule.pi Set.univ fun t => if t.card + i = Fintype.card κ then G t else ⊥

/-- The part of a function on finite subsets in codegree `i`. -/
def part (i : ℕ) (c : Finset κ → W) (t : Finset κ) : W :=
  if t.card + i = Fintype.card κ then c t else 0

variable {G : Finset κ → Submodule R W}

theorem mem_cochains_iff {i : ℕ} {c : Finset κ → W} :
    c ∈ cochains G i ↔ (∀ t, c t ∈ G t) ∧ part i c = c := by
  refine ⟨fun hc => ?_, fun hc t _ => ?_⟩
  · have h : ∀ t, c t ∈ if t.card + i = Fintype.card κ then G t else ⊥ := fun t => hc t trivial
    refine ⟨fun t => ?_, funext fun t => ?_⟩ <;> have ht := h t
    · split_ifs at ht
      · exact ht
      · rw [(Submodule.mem_bot R).1 ht]
        exact zero_mem _
    · rw [part]
      split_ifs at ht ⊢
      · rfl
      · exact ((Submodule.mem_bot R).1 ht).symm
  · have ht := congrFun hc.2 t
    change c t ∈ if t.card + i = Fintype.card κ then G t else ⊥
    rw [part] at ht
    split_ifs at ht ⊢
    · exact hc.1 t
    · exact ht.symm

theorem part_mem {c : Finset κ → W} (hc : ∀ t, c t ∈ G t) (i : ℕ) : part i c ∈ cochains G i :=
  mem_cochains_iff.2 ⟨fun t => by
    rw [part]
    split_ifs
    exacts [hc t, zero_mem _], funext fun t => by
    rw [part, part]
    split_ifs <;> rfl⟩

theorem sum_part (c : Finset κ → W) : ∑ i ∈ Finset.range (Fintype.card κ + 1), part i c = c :=
  funext fun t => by
    have := t.card_le_univ
    rw [Finset.sum_apply, Finset.sum_eq_single (Fintype.card κ - t.card), part, if_pos (by omega)]
    · intro i _ hi
      rw [part, if_neg (by omega)]
    · intro h
      rw [Finset.mem_range] at h
      omega

variable [LinearOrder κ]

theorem coboundary_part (i : ℕ) (c : Finset κ → W) :
    coboundary (part (i + 1) c) = part i (coboundary c) := funext fun t => by
  have h : ∀ a ∈ t, ((t.erase a).card + (i + 1) = Fintype.card κ ↔ t.card + i = Fintype.card κ) :=
    fun a ha => by
      have := Finset.card_erase_add_one ha
      omega
  rw [part, coboundary, coboundary]
  split_ifs with ht
  · exact Finset.sum_congr rfl fun a ha => by rw [part, if_pos ((h a ha).2 ht)]
  · exact Finset.sum_eq_zero fun a ha => by
      rw [part, if_neg fun h' => ht ((h a ha).1 h'), smul_zero]

theorem coboundary_part_zero (c : Finset κ → W) : coboundary (part 0 c) = 0 := funext fun t =>
  Finset.sum_eq_zero fun a ha => by
    have h₁ := Finset.card_erase_add_one ha
    have h₂ := t.card_le_univ
    rw [part, if_neg (by omega), smul_zero]

/-- The coboundary in codegree `i + 1`. -/
def cochainsMap (hG : Monotone G) (i : ℕ) : cochains G (i + 1) →ₗ[R] cochains G i where
  toFun c := ⟨coboundary c.1, mem_cochains_iff.2 ⟨fun t => by
    have h := coboundary_mem (A := t) (s := ∅) hG (fun t _ => by
      rw [Finset.empty_union]
      exact (mem_cochains_iff.1 c.2).1 t) subset_rfl
    rwa [Finset.empty_union] at h, by
    rw [← coboundary_part, (mem_cochains_iff.1 c.2).2]⟩⟩
  map_add' _ _ := Subtype.ext (coboundary_add _ _)
  map_smul' _ _ := Subtype.ext (coboundary_smul _ _)

theorem IsExact.ker_cochainsMap (hG : Monotone G) (h : IsExact G) (i : ℕ) :
    LinearMap.ker (cochainsMap hG i) = LinearMap.range (cochainsMap hG (i + 1)) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · obtain ⟨b, hb, hbc⟩ := h c.1 (mem_cochains_iff.1 c.2).1 (congrArg Subtype.val hc)
    exact ⟨⟨part (i + 2) b, part_mem hb _⟩, Subtype.ext ((coboundary_part _ b).trans (by
      rw [hbc]
      exact (mem_cochains_iff.1 c.2).2))⟩
  · rintro _ ⟨c, rfl⟩
    exact Subtype.ext (coboundary_coboundary c.1)

theorem IsExact.range_cochainsMap_zero (hG : Monotone G) (h : IsExact G) :
    LinearMap.range (cochainsMap hG 0) = ⊤ := by
  refine eq_top_iff.2 fun c _ => ?_
  obtain ⟨b, hb, hbc⟩ := h c.1 (mem_cochains_iff.1 c.2).1 (by
    rw [← (mem_cochains_iff.1 c.2).2, coboundary_part_zero])
  exact ⟨⟨part 1 b, part_mem hb _⟩, Subtype.ext ((coboundary_part _ b).trans (by
    rw [hbc]
    exact (mem_cochains_iff.1 c.2).2))⟩

end StatementNotions.GenusOne
