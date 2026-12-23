import Canon.Lemmas.Garside.LeftCanonicalForm
import Canon.Lemmas.Garside.NormalForm

/-!
# Normal lists of positive elements are left-canonical forms

A list of positive elements is normal when every entry is the greatest common left divisor of `Δ`
and the product from it onwards. In a group with a Garside structure this is the left-canonical
form of the product, up to entries equal to `Δ`, which the left-canonical form counts in its power
of `Δ`.

## Main results

* `SharedLemmasB.GreedyForm.isNormal_iff`: normality is a condition on pairs of neighbours.
* `SharedLemmasB.GreedyForm.isLeftCanonicalForm_iff`: the comparison.
-/

namespace SharedLemmasB.GreedyForm

open Garside

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- Left divisibility in the monoid is the prefix relation of the group. -/
theorem dvd_iff {P : Submonoid G} {a b : P} : a ∣ b ↔ Prefix P (a : G) b := by
  refine ⟨fun ⟨c, hc⟩ => ?_, fun h => ⟨⟨_, h⟩, Subtype.ext ?_⟩⟩
  · rw [hc, Submonoid.coe_mul]
    exact prefix_mul_right _ c.2
  · simp

/-- The greatest common left divisor with `Δ` is the greatest simple prefix. -/
theorem isGcd_iff {P : Submonoid G} {d x δ : P} :
    Perm.IsGcd x δ d ↔ IsHead P (δ : G) x d := by
  refine ⟨fun h => ⟨⟨d.2, dvd_iff.1 h.2.1⟩, dvd_iff.1 h.1, fun s hs hx => ?_⟩,
    fun h => ⟨dvd_iff.2 h.2.1, dvd_iff.2 h.1.2, fun s hx hs => ?_⟩⟩
  · exact dvd_iff.1 (h.2.2 ⟨s, hs.1⟩ (dvd_iff.2 hx) (dvd_iff.2 hs.2))
  · exact dvd_iff.2 (h.2.2 s ⟨s.2, dvd_iff.1 hs⟩ (dvd_iff.1 hx))

/-- A list of positive elements is normal exactly when no entry is `1` and every entry is the
greatest simple prefix of its product with the next one. -/
theorem isNormal_iff {P : Submonoid G} {δ : P} (h : IsGarside P (δ : G) ℓ) (l : List P) :
    Perm.IsNormal δ l ↔ IsGreedy P (δ : G) (l.map (↑)) := by
  induction l with
  | nil => simp [Perm.IsNormal, isGreedy_nil]
  | cons x l ih =>
    have hp : ((x * l.prod : P) : G) = (((x :: l).map (↑) : List G)).prod := by
      simp
    rw [Perm.IsNormal, isGcd_iff, ih, hp]
    refine ⟨fun ⟨hx, hh, hl⟩ => ⟨fun A hA => ?_, ?_⟩, fun hl => ⟨?_, h.isHead_prod_of_isGreedy hl,
      hl.tail⟩⟩
    · rcases List.mem_cons.1 hA with rfl | hA
      · exact ⟨hh.1, by simpa using hx⟩
      · exact hl.1 A hA
    · cases l with
      | nil => exact List.IsChain.singleton _
      | cons y l =>
        refine List.isChain_cons_cons.2 ⟨⟨hh.1, prefix_mul_right _ y.2, fun s hs hsx => ?_⟩, hl.2⟩
        refine hh.2.2 s hs (hsx.trans ?_)
        simp only [List.map_cons, List.prod_cons, ← mul_assoc]
        exact prefix_mul_right _ (by simpa using (l.prod).2)
    · simpa using (hl.1 x List.mem_cons_self).2

/-- **Normal lists without the entry `Δ` are the left-canonical forms** of positive factors. -/
theorem isLeftCanonicalForm_iff (h : Summit.Hyp S Δ ℓ) (W : G) (u : ℤ)
    (l : List (Submonoid.closure S)) :
    IsLeftCanonicalForm S Δ W u (l.map (↑)) ↔
      Perm.IsNormal ⟨Δ, h.delta_mem⟩ l ∧ ⟨Δ, h.delta_mem⟩ ∉ l ∧ W = Δ ^ u * (l.prod : G) := by
  rw [h.isLeftCanonicalForm_iff, isNormal_iff (δ := ⟨Δ, h.delta_mem⟩) h.isGarside,
    Submonoid.coe_list_prod]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  refine ⟨fun hl hΔ => hl _ (List.mem_map_of_mem hΔ) rfl, fun hl A hA hΔ => hl ?_⟩
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hA
  rwa [show (⟨Δ, h.delta_mem⟩ : Submonoid.closure S) = A from Subtype.ext hΔ.symm]

/-- **A normal list is the left-canonical form of its product**, with the power of `Δ` written out
as its first entries. -/
theorem exists_isLeftCanonicalForm (h : Summit.Hyp S Δ ℓ) {L : List (Submonoid.closure S)}
    (hL : Perm.IsNormal ⟨Δ, h.delta_mem⟩ L) :
    ∃ (k : ℕ) (l : List (Submonoid.closure S)), L = List.replicate k ⟨Δ, h.delta_mem⟩ ++ l ∧
      IsLeftCanonicalForm S Δ L.prod k (l.map (↑)) := by
  induction L with
  | nil => exact ⟨0, [], rfl, (isLeftCanonicalForm_iff h _ _ _).2 (by simp [Perm.IsNormal])⟩
  | cons x L ih =>
    by_cases hx : ⟨Δ, h.delta_mem⟩ ∈ x :: L
    · have hg := (isNormal_iff (δ := ⟨Δ, h.delta_mem⟩) h.isGarside _).1 hL
      have hxΔ : (x : G) = Δ := h.isGarside.isHead_eq_delta (h.isGarside.isHead_prod_of_isGreedy hg)
        (by_contra fun hn => h.isGarside.ne_delta_of_not_delta_prefix hg.isSimple hn Δ
          (List.mem_map.2 ⟨_, hx, rfl⟩) rfl)
      obtain rfl : x = ⟨Δ, h.delta_mem⟩ := Subtype.ext hxΔ
      obtain ⟨k, l, rfl, hl⟩ := ih hL.2.2
      refine ⟨k + 1, l, rfl, (isLeftCanonicalForm_iff h _ _ _).2 ?_⟩
      obtain ⟨h₁, h₂, h₃⟩ := (isLeftCanonicalForm_iff h _ _ _).1 hl
      refine ⟨h₁, h₂, ?_⟩
      rw [List.prod_cons, Submonoid.coe_mul, h₃, ← mul_assoc, ← zpow_one_add, add_comm,
        Nat.cast_succ]
    · exact ⟨0, x :: L, rfl, (isLeftCanonicalForm_iff h _ _ _).2 ⟨hL, hx, by simp⟩⟩

end SharedLemmasB.GreedyForm
