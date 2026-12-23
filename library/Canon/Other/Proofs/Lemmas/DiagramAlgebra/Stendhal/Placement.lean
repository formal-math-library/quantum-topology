import Canon.Other.Proofs.Lemmas.Algebra.NonUnitalLift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Spanning

/-!
# Placing Stendhal diagrams among vertical strands

A placement inserts the triples of `T̃^lam(ν)` in a larger triple at a fixed position, with a
finite family of contexts for the strands to the left and to the right. It gives a multiplicative
linear map of algebras that sends `1` to the sum of the idempotents of the triples so obtained.

## Main definitions

* `Canon.Stendhal.Placement`: the data of a placement.
* `Canon.Stendhal.Placement.hom`: the map of algebras.
-/

noncomputable section

namespace Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u}

section Insert

variable {m L : ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ} {k : Type v} [CommRing k]
  {D : CartanDatum I} (P : KLRParameters D k) {C : Type u} [Fintype C]
  (place : C → Triple ν m → Triple N L)

/-- The sum of the idempotents of the images of all triples under a family of maps of triples. -/
def insertUnit : StendhalAlgebra P Λ N :=
  ∑ c, ∑ w, e P Λ (place c w)

/-- The images of the generators under a family of maps of triples that move every position by
`offset`: an idempotent goes to the sum over the family, a dot or crossing to that of the moved
position. -/
def insertGen (offset : ℕ) : Gen ν m → StendhalAlgebra P Λ N
  | .e w => ∑ c, e P Λ (place c w)
  | .x a => if a < KLR.size ν + m then x P Λ N (offset + a) else 0
  | .tau a => if a + 1 < KLR.size ν + m then tau P Λ N (offset + a) else 0

end Insert

/-- A way to put triples with the red labels `lam` and black content `ν` among fixed strands to
get triples with red labels `Λ` and black content `N`. -/
structure Placement {m L : ℕ} (lam : Fin m → I → ℕ) (Λ : Fin L → I → ℕ) (ν N : I →₀ ℕ) where
  /-- The possible contexts. -/
  Context : Type u
  [finite : Fintype Context]
  /-- The strands to the left. -/
  pre : Context → List (Option I)
  /-- The strands to the right. -/
  post : Context → List (Option I)
  /-- The position of the first inserted strand. -/
  offset : ℕ
  length_pre : ∀ c, (pre c).length = offset
  /-- The enlarged triple. -/
  place : Context → Triple ν m → Triple N L
  val_place : ∀ c w, (place c w).1 = pre c ++ w.1 ++ post c
  place_inj : ∀ ⦃c c' w w'⦄, place c w = place c' w' → c = c' ∧ w = w'
  label : ∀ c (j : Fin m), redValue Λ (redCount (pre c) + j) = lam j

namespace Placement

variable {m L : ℕ} {lam : Fin m → I → ℕ} {Λ : Fin L → I → ℕ} {ν N : I →₀ ℕ}
  (π : Placement lam Λ ν N) {k : Type v} [CommRing k] {D : CartanDatum I}
  (P : KLRParameters D k)

instance : Fintype π.Context := π.finite

/-- A swap inside the inserted strands. -/
lemma place_swap (c : π.Context) (w : Triple ν m) {a : ℕ} (h : a + 1 < KLR.size ν + m) :
    (π.place c w).swap (π.offset + a) = π.place c (w.swap a) := by
  obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ h
  refine Triple.ext ?_
  rw [Triple.swap_val_append (l₁ := π.pre c ++ l₁) (l₂ := l₂ ++ π.post c) (p := p) (q := q)
    (by simp [π.val_place, hw]) (by simp [π.length_pre, ha]), π.val_place,
    Triple.swap_val_append hw ha]
  simp

/-- The label of a red strand among the inserted ones. -/
lemma exists_label (c : π.Context) (w : Triple ν m) {l₁ l₂ : List (Option I)} {p q : Option I}
    (hw : w.1 = l₁ ++ p :: q :: l₂) (hpq : p = none ∨ q = none) {j : Fin m}
    (hj : redCount l₁ = j) :
    ∃ j' : Fin L, redCount (π.pre c ++ l₁) = j' ∧ Λ j' = lam j := by
  obtain ⟨j', hj'⟩ : ∃ j' : Fin L, redCount (π.pre c ++ l₁) = j' := by
    rcases hpq with rfl | rfl
    · exact (π.place c w).exists_label (l₂ := q :: l₂ ++ π.post c) (by simp [π.val_place, hw])
    · rcases p with _ | i
      · exact (π.place c w).exists_label (l₂ := none :: l₂ ++ π.post c)
          (by simp [π.val_place, hw])
      · obtain ⟨j', h⟩ := (π.place c w).exists_label (l₁ := π.pre c ++ l₁ ++ [some i])
          (l₂ := l₂ ++ π.post c) (by simp [π.val_place, hw])
        exact ⟨j', by simpa [redCount] using h⟩
  refine ⟨j', hj', funext fun i => ?_⟩
  rw [← redValue_fin (lam := Λ) hj' i, redCount_append, hj, π.label]

/-- The image of one. -/
abbrev unit : StendhalAlgebra P Λ N :=
  insertUnit P π.place

/-- The sum of the enlargements of one triple. -/
def idem (w : Triple ν m) : StendhalAlgebra P Λ N :=
  ∑ c : π.Context, e P Λ (π.place c w)

lemma sum_e_place (w : Triple ν m) :
    ∑ c : π.Context, e P Λ (π.place c w) = π.idem P w := rfl

lemma idem_mul_idem (w z : Triple ν m) [DecidableEq (Triple ν m)] :
    π.idem P w * π.idem P z = if w = z then π.idem P w else 0 := by
  simp only [idem, Finset.sum_mul, Finset.mul_sum]
  split_ifs with h
  · subst h
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · exact StendhalAlgebra.e_mul_self P Λ _
    · exact fun c' _ hc => StendhalAlgebra.e_mul_of_ne P Λ fun he => hc (π.place_inj he).1
    · simp
  · exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ =>
      StendhalAlgebra.e_mul_of_ne P Λ fun he => h (π.place_inj he).2

lemma sum_idem : ∑ w : Triple ν m, π.idem P w = π.unit P := Finset.sum_comm

lemma idem_mul_unit (w : Triple ν m) : π.idem P w * π.unit P = π.idem P w := by
  classical
  rw [← sum_idem, Finset.mul_sum]
  simp [idem_mul_idem]

lemma unit_mul_idem (w : Triple ν m) : π.unit P * π.idem P w = π.idem P w := by
  classical
  rw [← sum_idem, Finset.sum_mul]
  simp [idem_mul_idem]

lemma unit_mul_unit : π.unit P * π.unit P = π.unit P := by
  conv_lhs => enter [1]; rw [← sum_idem]
  rw [Finset.sum_mul]
  simp only [idem_mul_unit]
  exact π.sum_idem P

lemma x_mul_idem (a : ℕ) (w : Triple ν m) :
    x P Λ N a * π.idem P w = π.idem P w * x P Λ N a := by
  simp only [idem, Finset.mul_sum, Finset.sum_mul, StendhalAlgebra.x_mul_e]

lemma tau_mul_idem {a : ℕ} (h : a + 1 < KLR.size ν + m) (w : Triple ν m) :
    tau P Λ N (π.offset + a) * π.idem P w = π.idem P (w.swap a) * tau P Λ N (π.offset + a) := by
  simp only [idem, Finset.mul_sum, Finset.sum_mul, StendhalAlgebra.tau_mul_e,
    π.place_swap _ _ h]

/-- The values on generators, before cutting down by the unit. -/
abbrev gen : Gen ν m → StendhalAlgebra P Λ N :=
  insertGen P π.place π.offset

lemma unit_commute_gen (g : Gen ν m) : Commute (π.unit P) (π.gen P g) := by
  match g with
  | .e w => exact (π.unit_mul_idem P w).trans (π.idem_mul_unit P w).symm
  | .x a =>
    simp only [gen, insertGen]
    split_ifs
    · rw [Commute, SemiconjBy, ← sum_idem]
      simp only [Finset.sum_mul, Finset.mul_sum, x_mul_idem]
    · exact Commute.zero_right _
  | .tau a =>
    simp only [gen, insertGen]
    split_ifs with h
    · rw [Commute, SemiconjBy, ← sum_idem]
      simp only [Finset.sum_mul, Finset.mul_sum, π.tau_mul_idem P h]
      exact (Fintype.sum_bijective (fun w : Triple ν m => w.swap a)
        (Function.Involutive.bijective fun w : Triple ν m => Triple.swap_swap w a) _ _
        fun w => rfl).symm
    · exact Commute.zero_right _

/-- The map on the free algebra, before cutting down by the unit. -/
def freeHom : FreeAlgebra k (Gen ν m) →ₐ[k] StendhalAlgebra P Λ N :=
  FreeAlgebra.lift k (π.gen P)

lemma unit_commute_freeHom (p : FreeAlgebra k (Gen ν m)) :
    Commute (π.unit P) (π.freeHom P p) := by
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 g => rw [freeHom, FreeAlgebra.lift_ι_apply]; exact π.unit_commute_gen P g
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

open scoped Classical in
/-- The placement respects the relations. -/
lemma freeHom_rel {p q : FreeAlgebra k (Gen ν m)} (h : Rel P lam ν p q) :
    π.freeHom P p * π.unit P = π.freeHom P q * π.unit P := by
  cases h with
  | e_mul_e w z =>
    simp only [freeHom, map_mul, apply_ite, map_zero, FreeAlgebra.lift_ι_apply, gen, insertGen,
        sum_e_place, idem_mul_idem]
  | sum_e =>
    simp only [freeHom, map_sum, map_one, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place,
        sum_idem, unit_mul_unit,
      one_mul]
  | x_out a h => simp [freeHom, gen, insertGen, h.not_gt]
  | tau_out a h => simp [freeHom, gen, insertGen, h.not_gt]
  | x_mul_e a w =>
    simp only [freeHom, map_mul, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place]
    split_ifs <;> simp [x_mul_idem]
  | tau_mul_e a w =>
    simp only [freeHom, map_mul, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place]
    split_ifs with ha
    · simp [π.tau_mul_idem P ha]
    · simp
  | x_red w l₁ l₂ hw =>
    have hl : l₁.length < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_zero, zero_mul, FreeAlgebra.lift_ι_apply, gen, insertGen,
        sum_e_place, if_pos hl]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum]
    exact Finset.sum_eq_zero fun c _ => StendhalAlgebra.x_red P Λ
      (l₁ := π.pre c ++ l₁) (l₂ := l₂ ++ π.post c) (by simp [π.val_place, hw])
      (by simp [π.length_pre])
  | tau_red w l₁ l₂ hw =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_zero, zero_mul, FreeAlgebra.lift_ι_apply, gen, insertGen,
        sum_e_place, if_pos hl]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum]
    exact Finset.sum_eq_zero fun c _ => StendhalAlgebra.tau_red P Λ
      (l₁ := π.pre c ++ l₁) (l₂ := l₂ ++ π.post c) (by simp [π.val_place, hw])
      (by simp [π.length_pre])
  | x_mul_x a b =>
    simp only [freeHom, map_mul, FreeAlgebra.lift_ι_apply, gen, insertGen]
    split_ifs <;> simp [StendhalAlgebra.x_mul_x P Λ (π.offset + a) (π.offset + b)]
  | tau_mul_tau a b hab =>
    simp only [freeHom, map_mul, FreeAlgebra.lift_ι_apply, gen, insertGen]
    split_ifs <;> simp [StendhalAlgebra.tau_mul_tau P Λ
      (show π.offset + a + 1 < π.offset + b by omega)]
  | tau_mul_x a b hb hb' =>
    simp only [freeHom, map_mul, FreeAlgebra.lift_ι_apply, gen, insertGen]
    split_ifs <;> simp [StendhalAlgebra.tau_mul_x P Λ (a := π.offset + a) (b := π.offset + b)
      (by omega) (by omega)]
  | tau_mul_x_left w l₁ l₂ p' q' hw =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_sub, map_zero, apply_ite, FreeAlgebra.lift_ι_apply, gen,
        insertGen, sum_e_place,
      if_pos hl, if_pos (Nat.lt_of_succ_lt hl), ← Nat.add_assoc]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum, Finset.sum_congr rfl fun c _ =>
      StendhalAlgebra.tau_mul_x_left P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
        (l₂ := l₂ ++ π.post c) (p := p') (q := q') (by simp [π.val_place, hw])
        (by simp [π.length_pre])]
    split_ifs <;> simp [sum_e_place, idem_mul_unit]
  | x_mul_tau_left w l₁ l₂ p' q' hw =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_sub, map_zero, apply_ite, FreeAlgebra.lift_ι_apply, gen,
        insertGen, sum_e_place,
      if_pos hl, if_pos (Nat.lt_of_succ_lt hl), ← Nat.add_assoc]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum, Finset.sum_congr rfl fun c _ =>
      StendhalAlgebra.x_mul_tau_left P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
        (l₂ := l₂ ++ π.post c) (p := p') (q := q') (by simp [π.val_place, hw])
        (by simp [π.length_pre])]
    split_ifs <;> simp [sum_e_place, idem_mul_unit]
  | tau_sq_black w l₁ l₂ i j hw =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, KLR.map_evalPair, FreeAlgebra.lift_ι_apply, gen, insertGen,
        sum_e_place,
      if_pos hl, if_pos (Nat.lt_of_succ_lt hl), ← Nat.add_assoc]
    simp only [idem, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun c _ =>
      StendhalAlgebra.tau_sq_black P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
        (l₂ := l₂ ++ π.post c) (i := i) (j := j) (by simp [π.val_place, hw])
        (by simp [π.length_pre])]
  | tau_sq_black_red w l₁ l₂ i j hw hj =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_pow, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place,
      if_pos hl, if_pos (Nat.lt_of_succ_lt hl)]
    simp only [idem, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun c _ => ?_)
    obtain ⟨j', hj', he⟩ := π.exists_label c w hw (.inr rfl) hj
    rw [StendhalAlgebra.tau_sq_black_red P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
      (l₂ := l₂ ++ π.post c) (i := i) (by simp [π.val_place, hw]) hj' (by simp [π.length_pre]), he]
  | tau_sq_red_black w l₁ l₂ i j hw hj =>
    have hl : l₁.length + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]; simp
    simp only [freeHom, map_mul, map_pow, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place,
      if_pos hl, ← Nat.add_assoc]
    simp only [idem, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun c _ => ?_)
    obtain ⟨j', hj', he⟩ := π.exists_label c w hw (.inl rfl) hj
    rw [StendhalAlgebra.tau_sq_red_black P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
      (l₂ := l₂ ++ π.post c) (i := i) (by simp [π.val_place, hw]) hj' (by simp [π.length_pre]), he]
  | braid_black w l₁ l₂ i j l hw =>
    have hl : l₁.length + 1 + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]
      simp only [List.length_append, List.length_cons]
      omega
    simp only [freeHom, map_mul, map_sub, map_zero, apply_ite, KLR.map_dividedDiff,
      FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place, if_pos hl, if_pos
          (Nat.lt_of_succ_lt hl),
      if_pos (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hl)), ← Nat.add_assoc]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum, Finset.sum_congr rfl fun c _ =>
      StendhalAlgebra.braid_black P Λ (a := π.offset + l₁.length) (l₁ := π.pre c ++ l₁)
        (l₂ := l₂ ++ π.post c) (i := i) (j := j) (l := l) (by simp [π.val_place, hw])
        (by simp [π.length_pre])]
    split_ifs <;> simp [← Finset.mul_sum, sum_e_place, mul_assoc, idem_mul_unit]
  | braid_red_middle w l₁ l₂ i l j hw hj =>
    have hl : l₁.length + 1 + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]
      simp only [List.length_append, List.length_cons]
      omega
    simp only [freeHom, map_mul, map_sub, map_zero, map_sum, map_pow, apply_ite,
      FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place, if_pos hl, if_pos
          (Nat.lt_of_succ_lt hl),
      if_pos (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hl)), ← Nat.add_assoc]
    have key : ∀ c, _ * e P Λ (π.place c w) = if i = l then
        (∑ d ∈ Finset.range (lam j i), x P Λ N (π.offset + l₁.length) ^ d *
          x P Λ N (π.offset + l₁.length + 2) ^ (lam j i - 1 - d)) * e P Λ (π.place c w) else 0 :=
      fun c => by
        obtain ⟨j', hj', he⟩ := π.exists_label c w (l₁ := l₁ ++ [some i]) (l₂ := l₂) (p := none)
          (q := some l) (by simp [hw]) (.inl rfl) (j := j) (by simpa [redCount] using hj)
        rw [← he]
        exact StendhalAlgebra.braid_red_middle P Λ (l₁ := π.pre c ++ l₁) (l₂ := l₂ ++ π.post c)
          (by simp [π.val_place, hw]) (by simpa [redCount] using hj') (by simp [π.length_pre])
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum, Finset.sum_congr rfl fun c _ => key c]
    split_ifs <;> simp [← Finset.mul_sum, sum_e_place, mul_assoc, idem_mul_unit]
  | braid_red_outer w l₁ l₂ p' q' r' hw h =>
    have hl : l₁.length + 1 + 1 < KLR.size ν + m := by
      rw [← w.length_eq, hw]
      simp only [List.length_append, List.length_cons]
      omega
    simp only [freeHom, map_mul, map_sub, map_zero, zero_mul, FreeAlgebra.lift_ι_apply, gen,
        insertGen, sum_e_place,
      if_pos hl, if_pos (Nat.lt_of_succ_lt hl), ← Nat.add_assoc]
    rw [mul_assoc, idem_mul_unit, idem, Finset.mul_sum]
    exact Finset.sum_eq_zero fun c _ => StendhalAlgebra.braid_red_outer P Λ
      (q := q') (l₁ := π.pre c ++ l₁) (l₂ := l₂ ++ π.post c) (by simp [π.val_place, hw]) h
      (by simp [π.length_pre])

/-- The map of algebras given by a placement. -/
def hom : StendhalAlgebra P lam ν →ₙₐ[k] StendhalAlgebra P Λ N :=
  RingQuot.liftNonUnital
    ((π.freeHom P).mulIdempotent (π.unit_mul_unit P) (π.unit_commute_freeHom P))
    fun _ _ h => π.freeHom_rel P h

lemma hom_mk (p : FreeAlgebra k (Gen ν m)) :
    π.hom P (StendhalAlgebra.mk P lam ν p) = π.freeHom P p * π.unit P :=
  RingQuot.liftNonUnital_mkAlgHom _ _ p

@[simp] lemma hom_one : π.hom P 1 = π.unit P := by
  rw [← map_one (StendhalAlgebra.mk P lam ν), hom_mk, map_one, one_mul]

@[simp] lemma hom_e (w : Triple ν m) : π.hom P (e P lam w) = π.idem P w := by
  rw [e, hom_mk, freeHom, FreeAlgebra.lift_ι_apply, gen, insertGen, sum_e_place, idem_mul_unit]

lemma hom_x {a : ℕ} (h : a < KLR.size ν + m) :
    π.hom P (x P lam ν a) = x P Λ N (π.offset + a) * π.unit P := by
  rw [x, hom_mk, freeHom, FreeAlgebra.lift_ι_apply, gen, insertGen, if_pos h]

lemma hom_tau {a : ℕ} (h : a + 1 < KLR.size ν + m) :
    π.hom P (tau P lam ν a) = tau P Λ N (π.offset + a) * π.unit P := by
  rw [tau, hom_mk, freeHom, FreeAlgebra.lift_ι_apply, gen, insertGen, if_pos h]

lemma dotDegree_place (c : π.Context) (w : Triple ν m) {a : ℕ} (h : a < KLR.size ν + m) :
    dotDegree D (π.place c w).1 (π.offset + a) = dotDegree D w.1 a := by
  have he : (π.place c w).1[π.offset + a]? = w.1[a]? := by
    rw [π.val_place, List.getElem?_append_left (by simp [π.length_pre]; omega),
      List.getElem?_append_right (by simp [π.length_pre]), π.length_pre, Nat.add_sub_cancel_left]
  simp only [dotDegree, he]

lemma crossingDegree_place (c : π.Context) (w : Triple ν m) {a : ℕ}
    (h : a + 1 < KLR.size ν + m) :
    crossingDegree D Λ (π.place c w).1 (π.offset + a) = crossingDegree D lam w.1 a := by
  obtain ⟨l₁, l₂, p, q, hw, ha⟩ := w.exists_split₂ h
  rw [show π.offset + a = (π.pre c ++ l₁).length by simp [π.length_pre, ha],
    show (π.place c w).1 = (π.pre c ++ l₁) ++ p :: q :: (l₂ ++ π.post c) by
      simp [π.val_place, hw], hw, ha]
  have get (A B : List (Option I)) : (A ++ p :: q :: B)[A.length]? = some p ∧
      (A ++ p :: q :: B)[A.length + 1]? = some q ∧ (A ++ p :: q :: B).take A.length = A := by
    simp
  simp only [crossingDegree, get]
  rcases p with _ | i <;> rcases q with _ | j
  · rfl
  · obtain ⟨r, hr⟩ := w.exists_label hw
    simp only [redCount_append, hr, π.label, redValue_fin rfl]
  · obtain ⟨r, hr⟩ := w.exists_label (l₁ := l₁ ++ [some i]) (l₂ := l₂) (by simp [hw])
    simp only [redCount_append, redCount_cons_some, redCount_nil, add_zero] at hr
    simp only [redCount_append, hr, π.label, redValue_fin rfl]
  · rfl

/-- Placements keep degrees. -/
lemma hom_mem_degreePiece {n : ℤ} {r : StendhalAlgebra P lam ν}
    (hr : r ∈ StendhalAlgebra.degreePiece P lam ν n) :
    π.hom P r ∈ StendhalAlgebra.degreePiece P Λ N n := by
  have hidem (w : Triple ν m) : π.idem P w ∈ StendhalAlgebra.degreePiece P Λ N 0 :=
    sum_mem fun c _ => Submodule.subset_span (HasDegree.e _)
  suffices h : StendhalAlgebra.degreePiece P lam ν n ≤
      (StendhalAlgebra.degreePiece P Λ N n).comap (π.hom P : _ →ₗ[k] _) from h hr
  refine Submodule.span_le.2 fun r hr => ?_
  show π.hom P r ∈ StendhalAlgebra.degreePiece P Λ N n
  clear * - hr hidem
  induction hr with
  | e w => rw [hom_e]; exact hidem w
  | x a w =>
    rcases lt_or_ge a (KLR.size ν + m) with h | h
    · rw [map_mul, π.hom_x P h, hom_e, mul_assoc, unit_mul_idem, idem, Finset.mul_sum]
      exact sum_mem fun c _ =>
        π.dotDegree_place c w h ▸ Submodule.subset_span (HasDegree.x _ _)
    · simp [StendhalAlgebra.x_out P lam h]
  | tau a w =>
    rcases lt_or_ge (a + 1) (KLR.size ν + m) with h | h
    · rw [map_mul, π.hom_tau P h, hom_e, mul_assoc, unit_mul_idem, idem, Finset.mul_sum]
      exact sum_mem fun c _ =>
        π.crossingDegree_place c w h ▸ Submodule.subset_span (HasDegree.tau _ _)
    · simp [StendhalAlgebra.tau_out P lam h]
  | mul _ _ ha hb => rw [map_mul]; exact SetLike.GradedMul.mul_mem ha hb

end Placement

end Canon.Stendhal

end
