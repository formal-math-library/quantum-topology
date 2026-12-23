/-
State sums of layered A2 webs.
-/
import Canon.Lemmas.Skein.Spider.A2.Paths
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-!
# State sums

Each end of a web carries one of three states. An arc joins opposite states, a vertex needs
three different states, and each layer has a weight. The sum of the weights gives a linear map
between formal sums of states. If the weights obey the zigzag and the turn, the map depends only
on the isotopy class.

## Main definitions

* `Skein.A2Layers.Weights`: weights of arcs and vertices.
* `Skein.A2Layers.amp`: the state sum of a list of layers.

## Main results

* `Skein.A2Layers.amp_shift`: the state sum beside further strands.
* `Skein.A2Layers.Iso.amp_eq`: isotopic lists have equal state sums.
* `Skein.A2Layers.letters_of_mem_support`: the state sum respects the words.
* `Skein.A2Layers.wsum_of_mem_support`: the state sum keeps the total weight.
-/

noncomputable section

namespace Skein.A2Layers

open Finsupp

/-- Weights of the states of arcs and vertices that are invariant under straightening and
turning. -/
structure Weights (R : Type*) [CommSemiring R] where
  /-- The weight of a lower arc with state `j` on its left end. -/
  cup : Bool → Fin 3 → R
  /-- The weight of an upper arc with state `j` on its left end. -/
  cap : Bool → Fin 3 → R
  /-- The weight of a vertex. -/
  vert : Bool → Fin 3 → Fin 3 → Fin 3 → R
  zig : ∀ x j, cup x j * cap (!x) j.rev = 1
  turn : ∀ x a b c, cup (!x) a.rev * vert x a b c * cap (!x) a.rev = vert x b c a
  vert_eq_zero : ∀ x a b c, a = b ∨ b = c ∨ a = c → vert x a b c = 0
  vert_isUnit : ∀ x a b c, a ≠ b → b ≠ c → a ≠ c → IsUnit (vert x a b c)

variable {R : Type*} [CommSemiring R] (W : Weights R)

/-- The weight of a lower arc is a unit. -/
theorem Weights.cup_isUnit (x : Bool) (j : Fin 3) : IsUnit (W.cup x j) :=
  IsUnit.of_mul_eq_one _ (W.zig x j)

/-- The weight of an upper arc is a unit. -/
theorem Weights.cap_isUnit (x : Bool) (j : Fin 3) : IsUnit (W.cap x j) := by
  refine IsUnit.of_mul_eq_one (W.cup (!x) j.rev) ?_
  simpa [mul_comm] using W.zig (!x) j.rev

/-- The total weight of some ends. -/
def wsum (π : List End) : ℤ × ℤ :=
  (π.map weight).sum

/-- The total weight of a concatenation. -/
@[simp] theorem wsum_append (a b : List End) : wsum (a ++ b) = wsum a + wsum b := by
  simp [wsum]

/-- The state sum of a piece on the states of its lower ends. -/
def loc : Kind → List End → List End →₀ R
  | .cup x, [] => ∑ j : Fin 3, single [(x, j), (!x, j.rev)] (W.cup x j)
  | .cap x, [(y, a), (z, b)] =>
      if y = x ∧ z = (!x) ∧ b = a.rev then single [] (W.cap x a) else 0
  | .vert x, [] =>
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, single [(x, a), (x, b), (x, c)] (W.vert x a b c)
  | _, _ => 0

/-- The state sum of one layer. -/
def stepAt (s : Layer) (σ : List End) : List End →₀ R :=
  if s.1 ≤ σ.length then
    (loc W s.2 ((σ.drop s.1).take s.2.dom.length)).mapDomain
      fun τ => σ.take s.1 ++ τ ++ σ.drop (s.1 + s.2.dom.length)
  else 0

/-- The state sum of a list of layers. -/
def amp : List Layer → (List End →₀ R) →ₗ[R] (List End →₀ R)
  | [] => LinearMap.id
  | s :: l => (amp l).comp (linearCombination R (stepAt W s))

/-- The empty list keeps the states. -/
@[simp] theorem amp_nil (f : List End →₀ R) : amp W [] f = f := rfl

/-- A state sum is read from its first layer. -/
theorem amp_cons_single (s : Layer) (l : List Layer) (σ : List End) (c : R) :
    amp W (s :: l) (single σ c) = c • amp W l (stepAt W s σ) := by
  simp [amp, linearCombination_single]

/-- The state sum of a concatenation. -/
theorem amp_append (a b : List Layer) (f : List End →₀ R) :
    amp W (a ++ b) f = amp W b (amp W a f) := by
  induction a generalizing f with
  | nil => rfl
  | cons s a ih => simp [amp, ih]

/-- A state sum is the sum over the states it starts from. -/
theorem amp_eq_sum (l : List Layer) (f : List End →₀ R) :
    amp W l f = f.sum fun σ c => c • amp W l (single σ 1) := by
  conv_lhs => rw [← f.sum_single]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

/-- A state of a state sum comes from a state it starts from. -/
theorem exists_of_mem_support_amp {l : List Layer} {f : List End →₀ R} {τ : List End}
    (h : τ ∈ (amp W l f).support) :
    ∃ σ ∈ f.support, τ ∈ (amp W l (single σ 1)).support := by
  classical
  rw [amp_eq_sum] at h
  obtain ⟨σ, hσ, hτ⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum h)
  exact ⟨σ, hσ, Finsupp.support_smul hτ⟩

/-- A layer on the part of the states at its position. -/
theorem stepAt_append (u : List End) {mid : List End} (v : List End) {k : Kind}
    (hk : mid.length = k.dom.length) :
    stepAt W (u.length, k) (u ++ mid ++ v) =
      (loc W k mid).mapDomain fun τ => u ++ τ ++ v := by
  simp [stepAt, ← hk]

/-- The states of a piece have its words. -/
theorem letters_of_mem_support_loc {k : Kind} {mid τ : List End}
    (h : τ ∈ (loc W k mid).support) :
    letters mid = k.dom ∧ letters τ = k.cod ∧ wsum τ = wsum mid := by
  classical
  cases k with
  | cup x =>
    obtain _ | ⟨e, mid⟩ := mid
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      obtain rfl := Finset.mem_singleton.1 (support_single_subset hj)
      refine ⟨rfl, rfl, ?_⟩
      cases x <;> fin_cases j <;> rfl
    · simp [loc] at h
  | cap x =>
    obtain _ | ⟨⟨y, a⟩, _ | ⟨⟨z, b⟩, _ | ⟨e, mid⟩⟩⟩ := mid
    iterate 2 simp [loc] at h
    · simp only [loc] at h
      split_ifs at h with hc
      · obtain rfl := Finset.mem_singleton.1 (support_single_subset h)
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, rfl, ?_⟩
        cases y <;> fin_cases a <;> rfl
      · simp at h
    · simp [loc] at h
  | vert x =>
    obtain _ | ⟨e, mid⟩ := mid
    · obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
      obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ha)
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hb)
      obtain rfl := Finset.mem_singleton.1 (support_single_subset hc)
      have hd : ¬ (a = b ∨ b = c ∨ a = c) := fun h0 => by
        simp [W.vert_eq_zero x a b c h0] at hc
      refine ⟨rfl, rfl, ?_⟩
      clear h ha hb hc
      cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> first | rfl | simp at hd
    · simp [loc] at h

/-- The states of a layer have its words and keep the total weight. -/
theorem act_of_mem_support_stepAt {s : Layer} {σ τ : List End}
    (h : τ ∈ (stepAt W s σ).support) :
    act (letters σ) s = some (letters τ) ∧ wsum τ = wsum σ := by
  classical
  unfold stepAt at h
  split_ifs at h with hs
  · obtain ⟨τ₀, hτ₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
    obtain ⟨h₁, h₂, h₃⟩ := letters_of_mem_support_loc W hτ₀
    have he : σ = σ.take s.1 ++ (σ.drop s.1).take s.2.dom.length ++
        σ.drop (s.1 + s.2.dom.length) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    refine ⟨?_, ?_⟩
    · have := act_append (letters (σ.take s.1)) (letters (σ.drop (s.1 + s.2.dom.length))) s.2
      have hl : letters σ = _ := congrArg letters he
      simp only [letters, List.map_append] at hl h₁ h₂ ⊢
      rw [hl, h₁, h₂]
      simpa [letters, min_eq_left hs] using this
    · have hl : wsum σ = _ := congrArg wsum he
      rw [hl]
      simp only [wsum_append, h₃]
  · simp at h

/-- The states of a state sum have its words. -/
theorem letters_of_mem_support {l : List Layer} {σ τ : List End}
    (h : τ ∈ (amp W l (single σ 1)).support) :
    exec (letters σ) l = some (letters τ) := by
  induction l generalizing σ with
  | nil => simp [Finset.mem_singleton.1 (support_single_subset h)]
  | cons s l ih =>
    rw [amp_cons_single, one_smul] at h
    obtain ⟨ρ, hρ, hτ⟩ := exists_of_mem_support_amp W h
    simp [exec_cons, (act_of_mem_support_stepAt W hρ).1, ih hτ]

/-- The states of a state sum keep the total weight. -/
theorem wsum_of_mem_support {l : List Layer} {σ τ : List End}
    (h : τ ∈ (amp W l (single σ 1)).support) : wsum τ = wsum σ := by
  induction l generalizing σ with
  | nil => rw [Finset.mem_singleton.1 (support_single_subset h)]
  | cons s l ih =>
    rw [amp_cons_single, one_smul] at h
    obtain ⟨ρ, hρ, hτ⟩ := exists_of_mem_support_amp W h
    exact (ih hτ).trans (act_of_mem_support_stepAt W hρ).2

/-- States whose letters are cut are cut. -/
theorem exists_of_letters_eq {σ : List End} {u m v : List Bool}
    (h : letters σ = u ++ m ++ v) :
    ∃ a b c, σ = a ++ b ++ c ∧ letters a = u ∧ letters b = m ∧ letters c = v := by
  obtain ⟨ab, c, rfl, hab, hc⟩ := List.map_eq_append_iff.1 h
  obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 hab
  exact ⟨a, b, c, rfl, ha, hb, hc⟩

/-- The state sum beside further strands. -/
theorem amp_shift {σ : List End} {l : List Layer} {t : List Bool}
    (h : exec (letters σ) l = some t) (u v : List End) :
    amp W (shift u.length l) (single (u ++ σ ++ v) 1) =
      (amp W l (single σ 1)).mapDomain fun τ => u ++ τ ++ v := by
  induction l generalizing σ with
  | nil => simp [shift, mapDomain_single]
  | cons s l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i, k⟩ := s
    obtain ⟨a', c', hi, hσ, rfl⟩ := exists_of_act hr
    obtain ⟨a, b, c, rfl, rfl, hb, rfl⟩ := exists_of_letters_eq hσ
    have hk : b.length = k.dom.length := by rw [← hb, List.length_map]
    have hi' : i = a.length := by rw [← hi, List.length_map]
    subst hi'
    have e₁ : u ++ (a ++ b ++ c) ++ v = (u ++ a) ++ b ++ (c ++ v) := by simp
    have e₂ : shift u.length ((a.length, k) :: l) =
        ((u ++ a).length, k) :: shift u.length l := by simp [shift]
    rw [e₁, e₂, amp_cons_single, one_smul, amp_cons_single, one_smul, stepAt_append W _ _ hk,
      stepAt_append W _ _ hk, amp_eq_sum W (shift _ _), amp_eq_sum W l,
      sum_mapDomain_index (by simp) (by simp [add_smul]),
      sum_mapDomain_index (by simp) (by simp [add_smul]), mapDomain_sum]
    refine Finsupp.sum_congr fun τ hτ => ?_
    rw [mapDomain_smul]
    have hl' : exec (letters (a ++ τ ++ c)) l = some t := by
      simpa [letters, (letters_of_mem_support_loc W hτ).2.1] using hl
    rw [← ih hl']
    simp

/-- The state sum of the pieces of an exchange. -/
theorem amp_pair (j k : Kind) {a b c d e : List End} (hb : b.length = j.dom.length)
    (hd : d.length = k.dom.length) :
    amp W [(a.length, j), (a.length + j.cod.length + c.length, k)]
        (single (a ++ b ++ c ++ d ++ e) 1) =
      amp W [(a.length + j.dom.length + c.length, k), (a.length, j)]
        (single (a ++ b ++ c ++ d ++ e) 1) := by
  have e₁ : a ++ b ++ c ++ d ++ e = a ++ b ++ (c ++ d ++ e) := by simp
  have e₂ : a.length + j.dom.length + c.length = (a ++ b ++ c).length := by simp [hb, Nat.add_assoc]
  rw [amp_cons_single, amp_cons_single, one_smul, one_smul]
  conv_lhs => rw [e₁, stepAt_append W _ _ hb, amp_eq_sum,
    sum_mapDomain_index (by simp) (by simp [add_smul])]
  conv_rhs => rw [e₂, stepAt_append W _ _ hd, amp_eq_sum,
    sum_mapDomain_index (by simp) (by simp [add_smul])]
  have l₁ : ∀ τ ∈ (loc W j b).support,
      amp W [(a.length + j.cod.length + c.length, k)] (single (a ++ τ ++ (c ++ d ++ e)) 1) =
        (loc W k d).sum fun ρ r => single (a ++ τ ++ c ++ ρ ++ e) r := by
    intro τ hτ
    have hl : τ.length = j.cod.length := by
      rw [← (letters_of_mem_support_loc W hτ).2.1, List.length_map]
    have e₃ : a.length + j.cod.length + c.length = (a ++ τ ++ c).length := by
      simp [hl, Nat.add_assoc]
    rw [amp_cons_single, one_smul, amp_nil, e₃,
      show a ++ τ ++ (c ++ d ++ e) = (a ++ τ ++ c) ++ d ++ e by simp, stepAt_append W _ _ hd]
    rfl
  have l₂ : ∀ ρ ∈ (loc W k d).support,
      amp W [(a.length, j)] (single (a ++ b ++ c ++ ρ ++ e) 1) =
        (loc W j b).sum fun τ r => single (a ++ τ ++ c ++ ρ ++ e) r := by
    intro ρ _
    rw [amp_cons_single, one_smul, amp_nil,
      show a ++ b ++ c ++ ρ ++ e = a ++ b ++ (c ++ ρ ++ e) by simp, stepAt_append W _ _ hb]
    simp [mapDomain, List.append_assoc]
  rw [Finsupp.sum_congr (g2 := fun τ r => r • (loc W k d).sum fun ρ r' =>
      single (a ++ τ ++ c ++ ρ ++ e) r') fun τ hτ => by rw [l₁ τ hτ],
    Finsupp.sum_congr (f := loc W k d) (g2 := fun ρ r => r • (loc W j b).sum fun τ r' =>
      single (a ++ τ ++ c ++ ρ ++ e) r') fun ρ hρ => by rw [l₂ ρ hρ]]
  simp only [Finsupp.smul_sum, smul_single, smul_eq_mul]
  rw [Finsupp.sum_comm]
  simp only [mul_comm]

/-- The two straightenings do nothing. -/
theorem amp_zig (x : Bool) (j : Fin 3) :
    amp W [(1, .cup (!x)), (0, .cap x)] (single [(x, j)] 1) = single [(x, j)] 1 ∧
      amp W [(0, .cup x), (1, .cap (!x))] (single [(x, j)] 1) = single [(x, j)] 1 := by
  have h₁ := W.zig (!x) j.rev
  have h₂ := W.zig x j
  cases x <;> fin_cases j <;>
    simp_all [amp_cons_single, stepAt, loc, Fin.sum_univ_three, Kind.dom, map_add, mapDomain_add,
      mapDomain_single, smul_single]

/-- A turned vertex has the state sum of the vertex. -/
theorem amp_turn (x : Bool) :
    amp W [(0, .cup (!x)), (1, .vert x), (0, .cap (!x))] (single [] 1) =
      amp W [(0, .vert x)] (single [] 1) := by
  have t₀ : ∀ b c, W.cup (!x) 2 * (W.vert x 0 b c * W.cap (!x) 2) = W.vert x b c 0 :=
    fun b c => by simpa [mul_assoc] using W.turn x 0 b c
  have t₁ : ∀ b c, W.cup (!x) 1 * (W.vert x 1 b c * W.cap (!x) 1) = W.vert x b c 1 :=
    fun b c => by simpa [mul_assoc] using W.turn x 1 b c
  have t₂ : ∀ b c, W.cup (!x) 0 * (W.vert x 2 b c * W.cap (!x) 0) = W.vert x b c 2 :=
    fun b c => by simpa [mul_assoc] using W.turn x 2 b c
  simp [amp_cons_single, stepAt, loc, Fin.sum_univ_three, Kind.dom, map_add, mapDomain_add,
    mapDomain_single, smul_single, t₀, t₁, t₂]
  abel

/-- An elementary isotopy keeps the state sum. -/
theorem Move.amp_eq {w : List Bool} {p q : List Layer} (h : Move w p q) {σ : List End}
    (hσ : letters σ = w) : amp W p (single σ 1) = amp W q (single σ 1) := by
  cases h with
  | exchange u m v j k =>
    obtain ⟨abcd, e, rfl, habcd, he⟩ := List.map_eq_append_iff.1 hσ
    obtain ⟨abc, d, rfl, habc, hd⟩ := List.map_eq_append_iff.1 habcd
    obtain ⟨ab, c, rfl, hab, hc⟩ := List.map_eq_append_iff.1 habc
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.1 hab
    subst ha hc
    simpa using amp_pair W j k (a := a) (c := c) (e := e)
      (by rw [← hb, List.length_map]) (by rw [← hd, List.length_map])
  | zigLeft u v x =>
    obtain ⟨a, b, c, rfl, rfl, hb, rfl⟩ := exists_of_letters_eq hσ
    obtain ⟨⟨y, j⟩, rfl⟩ : ∃ e, b = [e] := List.length_eq_one_iff.1 (by
      simpa using congrArg List.length hb)
    obtain rfl : y = x := by simpa using hb
    have := amp_shift W (σ := [(y, j)]) (l := [(1, .cup (!y)), (0, .cap y)]) (t := [y])
      (by cases y <;> rfl) a c
    simpa [A2Layers.shift, (amp_zig W y j).1, mapDomain_single] using this
  | zigRight u v x =>
    obtain ⟨a, b, c, rfl, rfl, hb, rfl⟩ := exists_of_letters_eq hσ
    obtain ⟨⟨y, j⟩, rfl⟩ : ∃ e, b = [e] := List.length_eq_one_iff.1 (by
      simpa using congrArg List.length hb)
    obtain rfl : y = x := by simpa using hb
    have := amp_shift W (σ := [(y, j)]) (l := [(0, .cup y), (1, .cap (!y))]) (t := [y])
      (by cases y <;> rfl) a c
    simpa [A2Layers.shift, (amp_zig W y j).2, mapDomain_single] using this
  | turn u v x =>
    obtain ⟨a, c, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hσ
    have h₁ := amp_shift W (σ := []) (l := [(0, .cup (!x)), (1, .vert x), (0, .cap (!x))])
      (t := [x, x, x]) (by cases x <;> rfl) a c
    have h₂ := amp_shift W (σ := []) (l := [(0, .vert x)]) (t := [x, x, x])
      (by cases x <;> rfl) a c
    rw [amp_turn W x, ← h₂] at h₁
    simpa [A2Layers.shift] using h₁

/-- Isotopic lists have equal state sums. -/
theorem Iso.amp_eq {w : List Bool} {p q : List Layer} (h : Iso w p q) {σ : List End}
    (hσ : letters σ = w) : amp W p (single σ 1) = amp W q (single σ 1) := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | move p s hp hm =>
    rw [amp_append, amp_append, amp_append, amp_append]
    congr 1
    rw [amp_eq_sum, amp_eq_sum W _ (amp W p (single σ 1))]
    refine Finsupp.sum_congr fun τ hτ => ?_
    have := letters_of_mem_support W hτ
    rw [hσ, hp] at this
    rw [hm.amp_eq W (Option.some.inj this).symm]

/-- The value of a loop. -/
def loopVal (x : Bool) : R :=
  ∑ j : Fin 3, W.cup x j * W.cap x j

/-- A loop beside straight strands multiplies by its value. -/
theorem amp_loop (x : Bool) (u v : List End) :
    amp W [(u.length, .cup x), (u.length, .cap x)] (single (u ++ v) 1) =
      loopVal W x • single (u ++ v) 1 := by
  have h₀ : amp W [(0, .cup x), (0, .cap x)] (single [] 1) = loopVal W x • single [] 1 := by
    cases x <;>
      simp [amp_cons_single, stepAt, loc, loopVal, Fin.sum_univ_three, Kind.dom, map_add,
        mapDomain_add, mapDomain_single, smul_single]
  have := amp_shift W (σ := []) (l := [(0, .cup x), (0, .cap x)]) (t := [])
    (by cases x <;> rfl) u v
  rw [h₀, mapDomain_smul, mapDomain_single] at this
  simpa [shift] using this

end Skein.A2Layers
