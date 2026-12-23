import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Classify
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard
import Canon.Other.Proofs.Lemmas.GroupTheory.BoundaryWords

/-!
# A boundary word is a product of commutators

The word of a single boundary circle of a surface cut open to a polygon has every signed letter
once and one vertex, so an isomorphism of free groups carries it to the standard product of
commutators.

## Main results

* `Canon.IsBoundarySystem.exists_mulEquiv_orientableWord`
-/

namespace Canon

open SurfaceWord

variable {α : Type*}

/-- Along a closed walk each letter starts where the one before it ends. -/
theorem SurfaceWord.IsWalk.tail_eq {V : Type*} {φ : α × Bool → V} {p q : V}
    {L : List (α × Bool)} (h : IsWalk φ p L q) (k : ℕ) (hk : k < L.length) :
    φ (L[k].1, !L[k].2) = if k = 0 then p else φ (L[k - 1]'(by omega)) := by
  induction L generalizing p k with
  | nil => simp at hk
  | cons l L ih =>
    cases k with
    | zero => exact h.1
    | succ k =>
      simp only [List.getElem_cons_succ, Nat.add_one_sub_one, Nat.succ_ne_zero, if_false]
      rw [ih h.2 k (by simpa using hk)]
      cases k <;> simp

/-- A nonempty walk ends where its last letter does. -/
theorem SurfaceWord.IsWalk.end_eq {V : Type*} {φ : α × Bool → V} {p q : V}
    {L : List (α × Bool)} (h : IsWalk φ p L q) (hL : L ≠ []) : φ (L.getLast hL) = q := by
  induction L generalizing p with
  | nil => exact absurd rfl hL
  | cons l L ih =>
    cases L with
    | nil => exact h.2
    | cons m L => rw [List.getLast_cons (by simp)]; exact ih h.2 (by simp)

namespace IsBoundarySystem

variable {w : List (α × Bool)}

/-- A boundary word has one vertex. -/
theorem oneVertex (h : IsBoundarySystem fun _ : Unit => w) : OneVertex fun _ : Unit => w := by
  intro φ hφ x y
  obtain ⟨p, hp⟩ := hφ ()
  have hw := h.ne_nil ()
  refine (Set.eq_univ_iff_forall.1 (h.eq_univ {l | φ l = φ x} ⟨x, rfl⟩ fun i k hk hS => ?_) y).symm
  simp only [Set.mem_ofPred_eq] at hS ⊢
  rw [← hS, hp.tail_eq k hk]
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [if_pos rfl]
    have e : (0 + w.length - 1) % w.length = w.length - 1 := by
      rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    simp only [e]
    rw [← List.getLast_eq_getElem hw]
    exact hp.end_eq hw
  · rw [if_neg (by omega)]
    have e : (k + w.length - 1) % w.length = k - 1 := by
      rw [show k + w.length - 1 = (k - 1) + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    simp only [e]

/-- In a boundary word every generator occurs twice. -/
theorem countP_eq_two [DecidableEq α] (h : IsBoundarySystem fun _ : Unit => w) (a : α) :
    w.countP (fun l => l.1 = a) = 2 := by
  have hnd : w.Nodup := List.nodup_iff_injective_get.2 fun i j hij => by
    have := h.bijective_letter.1 (a₁ := ⟨(), i⟩) (a₂ := ⟨(), j⟩) (by simpa using hij)
    simpa using this
  have hmem : ∀ l, l ∈ w := fun l => by
    obtain ⟨⟨i, k⟩, rfl⟩ := h.bijective_letter.2 l
    exact List.getElem_mem _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    show (w.filter fun l => l.1 = a).toFinset = {(a, true), (a, false)} from ?_]
  · simp
  ext ⟨b, s⟩
  cases s <;> simp [hmem]

/-- A boundary word is carried to the standard product of commutators by an isomorphism of free
groups. -/
theorem exists_mulEquiv_orientableWord (h : IsBoundarySystem fun _ : Unit => w) :
    ∃ (g : ℕ) (e : FreeGroup α ≃* FreeGroup (Fin g × Fin 2)),
      e (FreeGroup.mk w) = orientableWord g := by
  classical
  obtain ⟨S, C, ⟨e₀, he₀⟩, hcount, hboth⟩ := exists_related_standard h.countP_eq_two h.oneVertex
  obtain rfl := hboth fun a s => by
    obtain ⟨⟨i, k⟩, hk⟩ := h.bijective_letter.2 (a, s)
    rw [← hk]
    exact List.getElem_mem _
  simp only [squareWord, List.flatMap_nil, List.nil_append] at he₀ hcount
  have hnames : ∀ a, (C.flatMap fun p => [p.1, p.2]).count a = 1 := fun a => by
    have := hcount a
    rw [countP_commutatorWord] at this
    omega
  let f : Fin C.length × Fin 2 → α := fun p => ![C[p.1].1, C[p.1].2] p.2
  have hsurj : Function.Surjective f := fun a => by
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.1 (List.count_pos_iff.1 (by rw [hnames a]; norm_num))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨(⟨i, hi⟩, 0), rfl⟩
    · exact ⟨(⟨i, hi⟩, 1), rfl⟩
  have : Finite α := Finite.of_surjective f hsurj
  have hcard := (nonempty_mulEquiv_orientableWord (C := C)
    (List.nodup_iff_count_le_one.2 fun a => (hnames a).le)
    (fun a => List.count_pos_iff.1 (by rw [hnames a]; norm_num))).1
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_surjective_and_card f).2 ⟨hsurj, by simp [hcard, mul_comm]⟩
  refine ⟨C.length, e₀.trans (FreeGroup.freeGroupCongr (Equiv.ofBijective f hbij).symm), ?_⟩
  rw [MulEquiv.trans_apply, he₀]
  apply FreeGroup.map_injective (f := Equiv.ofBijective f hbij) (Equiv.injective _)
  rw [FreeGroup.freeGroupCongr_apply, FreeGroup.map.comp, Equiv.self_comp_symm, FreeGroup.map.id,
    mk_commutatorWord, orientableWord, map_list_prod]
  simp [List.map_ofFn, Function.comp_def, map_commutatorElement, f]
  congr 1
  apply List.ext_getElem <;> simp

end IsBoundarySystem

end Canon
