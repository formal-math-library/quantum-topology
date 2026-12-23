/-
The word of a circle with returns about the spots, on the dividing circle.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.RisingRun

/-!
# A circle with returns about the spots

The pieces of a circle in the torus of a part are disjoint loops at the point of the dividing
circle: on that circle, of `2 * N` slots, each class has two opposite blocks and pairs their
slots in reverse order. Let the part of index two have two classes, so that a piece leads from
either half of the circle to the other and its sign is that of its half, and let the other part
have three, with the gaps `u`, `u + R` and `R`. If the word of signs and gaps is in the orbit of
the commutator, the two turns are the two outer loops of the class of gap `± 1`, so their
neighbours begin at adjacent slots. These lie in one class, which the flanks of a turn may not, or
the classes change there, and then each run of one sign has one gap and the exponents do not add
to zero.

## Main definitions

* `Manifold3.SeifertIsotopy.halfPartner`: the other end of a piece of the part of index two.
* `Manifold3.SeifertIsotopy.IsBlockLoop`: a loop of one class.

## Main results

* `Manifold3.SeifertIsotopy.false_of_returnWord`

This file contains lemmas and auxiliary definitions only.
-/

open List FreeGroup

namespace Manifold3.SeifertIsotopy

/-- The other end of the piece at the slot `x`, of two classes of `b` and `N - b` loops. -/
def halfPartner (N b x : ℕ) : ℕ :=
  if x < b then N + b - 1 - x else if x < N then 2 * N + b - 1 - x
  else if x < N + b then N + b - 1 - x else 2 * N + b - 1 - x

/-- The loops, with their direction, of the class of `m` loops whose block begins at `o`. -/
def IsBlockLoop (N o m x y : ℕ) : Prop :=
  ∃ i < m, (x = o + i ∨ x + 2 * N = o + i) ∧
    (y = o + N + m - 1 - i ∨ y + 2 * N = o + N + m - 1 - i ∨ y + 4 * N = o + N + m - 1 - i)

/-- The loops with their gaps of a part of three classes. -/
def IsPartLoop (N s : ℕ) (m₀ m₁ m₂ : ℕ) (g₀ g₁ g₂ : ℤ) (x y : ℕ) (g : ℤ) : Prop :=
  x < 2 * N ∧ y < 2 * N ∧
  (((IsBlockLoop N s m₀ x y ∧ g = g₀) ∨ (IsBlockLoop N (s + m₀) m₁ x y ∧ g = g₁) ∨
      (IsBlockLoop N (s + m₀ + m₁) m₂ x y ∧ g = g₂)) ∨
    ((IsBlockLoop N s m₀ y x ∧ g = -g₀) ∨ (IsBlockLoop N (s + m₀) m₁ y x ∧ g = -g₁) ∨
      (IsBlockLoop N (s + m₀ + m₁) m₂ y x ∧ g = -g₂)))

variable {N b s m₀ m₁ m₂ : ℕ} {g₀ g₁ g₂ g : ℤ} {x y : ℕ}

theorem halfPartner_spec (hb : b ≤ N) (hx : x < 2 * N) :
    halfPartner N b x < 2 * N ∧ (halfPartner N b x < N ↔ ¬x < N) ∧
      halfPartner N b (halfPartner N b x) = x := by
  simp only [halfPartner]
  split_ifs <;> omega

private theorem IsPartLoop.symm (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g) :
    IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ y x (-g) :=
  ⟨h.2.1, h.1, h.2.2.symm.imp
    (Or.imp (And.imp_right (by omega)) (Or.imp (And.imp_right (by omega))
      (And.imp_right (by omega))))
    (Or.imp (And.imp_right (by omega)) (Or.imp (And.imp_right (by omega))
      (And.imp_right (by omega))))⟩

/-- The classes may be counted from the second on, the first then with the other sign. -/
private theorem IsPartLoop.rotate (hN : m₀ + m₁ + m₂ = N) (hs : s < 2 * N) {s' : ℕ}
    (hs₂ : s' < 2 * N)
    (hs' : s' = s + m₀ ∨ s' + 2 * N = s + m₀) (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g) :
    IsPartLoop N s' m₁ m₂ m₀ g₁ g₂ (-g₀) x y g := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨hx, hy, ?_⟩
  unfold IsBlockLoop at h ⊢
  rcases h with (⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩) |
    (⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩)
  · exact .inr (.inr (.inr ⟨⟨m₀ - 1 - i, by omega, by omega, by omega⟩, by omega⟩))
  · exact .inl (.inl ⟨⟨i, hi, by omega, by omega⟩, e⟩)
  · exact .inl (.inr (.inl ⟨⟨i, hi, by omega, by omega⟩, e⟩))
  · exact .inl (.inr (.inr ⟨⟨m₀ - 1 - i, by omega, by omega, by omega⟩, by omega⟩))
  · exact .inr (.inl ⟨⟨i, hi, by omega, by omega⟩, e⟩)
  · exact .inr (.inr (.inl ⟨⟨i, hi, by omega, by omega⟩, e⟩))

/-- An entry of a cyclic list is first and second in a pair. -/
private theorem exists_mem_cyclicPairs {α : Type*} : ∀ {l : List α} {a : α}, a ∈ l →
    (∃ b, (a, b) ∈ l.cyclicPairs) ∧ ∃ b, (b, a) ∈ l.cyclicPairs := by
  intro l a ha
  obtain ⟨u, v, rfl⟩ := append_of_mem ha
  have h := cyclicPairs_perm_of_isRotated (isRotated_append (l := u) (l' := a :: v))
  constructor
  · obtain ⟨b, hb⟩ : ∃ b, (a, b) ∈ (a :: (v ++ u)).cyclicPairs := by
      cases hw : v ++ u <;> simp [cyclicPairs, succPairs]
    exact ⟨b, h.mem_iff.1 hb⟩
  · obtain ⟨b, hb⟩ : ∃ b, (b, a) ∈ (a :: (v ++ u)).cyclicPairs := by
      rcases eq_nil_or_concat' (v ++ u) with hw | ⟨w, b, hw⟩
      · exact ⟨a, by simp [hw, cyclicPairs, succPairs]⟩
      · refine ⟨b, ?_⟩
        rw [hw, cyclicPairs, show a :: (w ++ [b]) = (a :: w) ++ b :: [] from rfl, succPairs_append]
        simp [succPairs]
    exact ⟨b, h.mem_iff.1 hb⟩

/-- A pair with the entry before it and the one after. -/
private theorem exists_isRotated_quad {α : Type*} {l : List α} {a b : α} (hl : 4 ≤ l.length)
    (h : (a, b) ∈ l.cyclicPairs) : ∃ c d t, l.IsRotated (c :: a :: b :: d :: t) := by
  suffices ∃ t, l.IsRotated (a :: b :: t) by
    obtain ⟨t, ht⟩ := this
    have := ht.perm.length_eq
    rcases eq_nil_or_concat' t with rfl | ⟨t', c, rfl⟩
    · simp at this
      omega
    cases t' with
    | nil =>
      simp at this
      omega
    | cons d t' =>
      exact ⟨c, d, t', ht.trans (isRotated_append (l := a :: b :: d :: t') (l' := [c]))⟩
  cases l with
  | nil => simp at hl
  | cons e l =>
    have key : ∀ (w : List α) (r : α), (a, b) ∈ w.succPairs r →
        ∃ u v, w ++ [r] = u ++ a :: b :: v := by
      intro w r
      induction w with
      | nil => simp [succPairs]
      | cons c w ih =>
        intro h
        cases w with
        | nil =>
          obtain ⟨rfl, rfl⟩ : a = c ∧ b = r := by simpa [succPairs] using h
          exact ⟨[], [], rfl⟩
        | cons d w =>
          rw [succPairs, mem_cons, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩ | h
          · exact ⟨[], w ++ [r], rfl⟩
          · obtain ⟨u, v, e⟩ := ih h
            exact ⟨c :: u, v, by rw [cons_append, e, cons_append]⟩
    obtain ⟨u, v, e'⟩ := key _ _ h
    cases u with
    | nil =>
      rcases eq_nil_or_concat' v with rfl | ⟨v', z, rfl⟩
      · have := congrArg List.length e'
        simp only [length_append, length_cons, length_nil] at this hl
        omega
      refine ⟨v', ?_⟩
      rw [nil_append, show a :: b :: (v' ++ [z]) = (a :: b :: v') ++ [z] from rfl] at e'
      rw [(append_inj' e' rfl).1]
    | cons c u =>
      obtain ⟨rfl, e''⟩ := cons.injEq .. ▸ (show e :: (l ++ [e]) = c :: (u ++ a :: b :: v) from e')
      refine ⟨v ++ u, ?_⟩
      have hr : (e :: l).IsRotated (l ++ [e]) := isRotated_append (l := [e]) (l' := l)
      rw [e''] at hr
      exact hr.trans (isRotated_append (l := u) (l' := a :: b :: v))

/-- The signs change twice in a word of the orbit of the commutator. -/
private theorem countP_turns (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹))) :
    s.cyclicPairs.countP (fun q => q.1.1 != q.2.1) = 2 := by
  have block : ∀ (e : Bool) (r : Bool × ℤ), r.1 = !e → ∀ c : List (Bool × ℤ), c ≠ [] →
      (∀ p ∈ c, p.1 = e) → (c.succPairs r).countP (fun q => q.1.1 != q.2.1) = 1 := by
    intro e r hr c hc hce
    induction c with
    | nil => exact absurd rfl hc
    | cons p c ih => cases c with
      | nil =>
        have := hce p (by simp)
        cases e <;> simp [succPairs, this, hr]
      | cons p' c =>
        have h₁ := hce p (by simp)
        have h₂ := hce p' (by simp)
        rw [succPairs, countP_cons_of_neg (by simp [h₁, h₂]),
          ih (cons_ne_nil _ _) fun u hu => hce u (mem_cons_of_mem _ hu)]
  rcases exists_isRotated_of_isConj_commutator φ hm hs h with ⟨p, q, K, τ, -, -, hr⟩ | ⟨a, hr⟩
  · rw [← (cyclicPairs_perm_of_isRotated hr).countP_eq]
    obtain ⟨u, t, hu, hu1⟩ : ∃ (u : Bool × ℤ) (t : List (Bool × ℤ)),
        ((p ++ [τ]).map fun g => ((true : Bool), g)) = u :: t ∧ u.1 = true := by
      cases p <;> simp
    obtain ⟨v, w, hv, hv1⟩ : ∃ (v : Bool × ℤ) (w : List (Bool × ℤ)),
        ((q ++ [τ]).map fun g => (false, -g)) = v :: w ∧ v.1 = false := by
      cases q <;> simp
    rw [hu, cons_append, cyclicPairs, ← cons_append, ← hu, hv, succPairs_append, ← hv,
      countP_append, block true v hv1 _ (by simp) (by simp),
      block false u hu1 _ (by simp) (by simp)]
  · rw [← (cyclicPairs_perm_of_isRotated hr).countP_eq]
    rfl

/-- The pairs between equal signs in a block of one sign that goes into the other. -/
private theorem exists_of_mem_block {e : Bool} {f : ℤ → ℤ} {τ : ℤ} {r : Bool × ℤ}
    {x : (Bool × ℤ) × Bool × ℤ} : ∀ {l : List ℤ},
    x ∈ ((l ++ [τ]).map fun g => (e, f g)).succPairs r → r.1 = !e → x.1.1 = x.2.1 →
      ∃ g ∈ l, x.1 = (e, f g) ∧ l ≠ []
  | [], hx, hr, he => by
    obtain rfl : x = ((e, f τ), r) := by simpa [succPairs] using hx
    cases e <;> simp_all
  | a :: l, hx, hr, he => by
    obtain ⟨d, t, hd⟩ : ∃ d t, l ++ [τ] = d :: t := by cases l <;> simp
    rw [cons_append, hd, map_cons, map_cons, succPairs, mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨a, by simp, rfl, by simp⟩
    · obtain ⟨g, hg, h, -⟩ := exists_of_mem_block (l := l) (by rw [hd, map_cons]; exact hx) hr he
      exact ⟨g, mem_cons_of_mem _ hg, h, by simp⟩

/-- The exponent sum of one generator. -/
private def expSum (a c : ℤ) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  lift ![.ofAdd a, .ofAdd c]

private theorem expSum_syllableProd (a c : ℤ) (l : List (Bool × ℤ)) :
    Multiplicative.toAdd (expSum a c (syllableProd l)) =
      (l.map fun p => (bif p.1 then a else -a) + c * p.2).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨e, v⟩ := p
    simp only [syllableProd_cons, syllableVal, _root_.map_mul, toAdd_mul, ih, map_cons, sum_cons]
    cases e <;> simp [expSum, lift_mk, mul_comm c]

/-- The two blocks of a word of the orbit of the commutator, of one length as the exponents add
to zero. -/
private theorem exists_blocks (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹)))
    (hlen : 3 ≤ s.length) : ∃ (p q : List ℤ) (τ : ℤ), (τ = 1 ∨ τ = -1) ∧
      p.length = q.length ∧ p.sum = q.sum ∧
      s.IsRotated ((p ++ [τ]).map (fun g => (true, g)) ++
        (q ++ [τ]).map (fun g => (false, -g))) := by
  rcases exists_isRotated_of_isConj_commutator φ hm hs h with ⟨p, q, K, τ, hτ, -, hr⟩ | ⟨a, hr⟩
  swap
  · have := hr.perm.length_eq
    simp at this
    omega
  have hsum : ∀ a c : ℤ, (((p ++ [τ]).map fun g => a + c * g).sum +
      ((q ++ [τ]).map fun g => -a + c * -g).sum : ℤ) = 0 := by
    intro a c
    have h0 : expSum a c (syllableProd s) = 1 := by
      obtain ⟨d, hd⟩ := isConj_iff.1 ((expSum a c).map_isConj h)
      rw [mul_inv_cancel_comm] at hd
      rw [hd, ← MulEquiv.coe_toMonoidHom, ← MonoidHom.comp_apply]
      simp only [_root_.map_mul, _root_.map_inv]
      rw [mul_inv_cancel_comm, mul_inv_cancel]
    have := congrArg Multiplicative.toAdd h0
    rw [expSum_syllableProd, toAdd_one, ((hr.perm.map _).sum_eq)] at this
    simpa [Function.comp_def, add_assoc] using this
  have hneg : ∀ l : List ℤ, (l.map fun g => -g).sum = -l.sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [map_cons, sum_cons, ih, neg_add]
  have h1 := hsum 1 0
  have h2 := hsum 0 1
  simp [hneg] at h1 h2
  exact ⟨p, q, τ, hτ, by omega, by omega, hr⟩

/-- The signed gaps of a block have one value if each two that follow one another do. -/
private theorem eq_head_of_run {e : Bool} {f : ℤ → ℤ} (hf : Function.Injective f) {τ : ℤ}
    {s : List (Bool × ℤ)}
    (hloc : ∀ p q r t, s.IsRotated (p :: q :: r :: t) → p.1 = q.1 → q.1 = r.1 → p.2 = q.2) :
    ∀ (l : List ℤ) (pre post : List (Bool × ℤ)),
      s.IsRotated (pre ++ (l ++ [τ]).map (fun g => (e, f g)) ++ post) →
        ∀ a ∈ l, ∀ a' ∈ l.head?, a = a'
  | [], _, _, _ => by simp
  | [a], _, _, _ => by simp
  | a :: a₁ :: l, pre, post, hmem => by
    obtain ⟨d, t, hd⟩ : ∃ d t, l ++ [τ] = d :: t := by cases l <;> simp
    have hrot : s.IsRotated ((e, f a) :: (e, f a₁) :: (e, f d) ::
        (t.map (fun g => (e, f g)) ++ post ++ pre)) := by
      rw [append_assoc] at hmem
      refine (hmem.trans isRotated_append).trans ?_
      simp [hd]
      rfl
    have h01 : a = a₁ := hf (hloc _ _ _ _ hrot rfl rfl)
    intro x hx x' hx'
    obtain rfl : x' = a := by simpa [eq_comm] using hx'
    rcases mem_cons.1 hx with rfl | hx
    · rfl
    · rw [h01]
      exact eq_head_of_run hf hloc (a₁ :: l) (pre ++ [(e, f x')]) post (by simpa using hmem) x hx a₁
        (by simp)

/-- **Runs of one gap.** If in a word of the orbit of the commutator each two gaps between equal
signs that follow one another have one value, all those gaps have one signed value. -/
private theorem eq_of_locallyConstant (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹)))
    (hlen : 3 ≤ s.length)
    (hloc : ∀ p q r t, s.IsRotated (p :: q :: r :: t) → p.1 = q.1 → q.1 = r.1 → p.2 = q.2) :
    ∃ X, ∀ q ∈ s.cyclicPairs, q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = X := by
  obtain ⟨p, q, τ, hτ, hpq, hsum, hr⟩ := exists_blocks φ hm hs h hlen
  obtain ⟨X, hX⟩ : ∃ X, ∀ a ∈ p, a = X := by
    rcases p with _ | ⟨a, p⟩
    · exact ⟨0, by simp⟩
    · exact ⟨a, fun x hx => eq_head_of_run (e := true) Function.injective_id hloc (a :: p) []
        ((q ++ [τ]).map fun g => (false, -g)) (by simpa using hr) x hx a (by simp)⟩
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ a ∈ q, a = Y := by
    rcases q with _ | ⟨a, q⟩
    · exact ⟨0, by simp⟩
    · exact ⟨a, fun x hx => eq_head_of_run (e := false) neg_injective hloc (a :: q)
        ((p ++ [τ]).map fun g => (true, g)) [] (by simpa using hr) x hx a (by simp)⟩
  rw [eq_replicate_iff.2 ⟨rfl, hX⟩, eq_replicate_iff.2 ⟨rfl, hY⟩, sum_replicate, sum_replicate,
    ← hpq, nsmul_eq_mul, nsmul_eq_mul] at hsum
  obtain ⟨u, t, hu, hu1⟩ : ∃ (u : Bool × ℤ) (t : List (Bool × ℤ)),
      ((p ++ [τ]).map fun g => ((true : Bool), g)) = u :: t ∧ u.1 = true := by
    cases p <;> simp
  obtain ⟨v, w, hv, hv1⟩ : ∃ (v : Bool × ℤ) (w : List (Bool × ℤ)),
      ((q ++ [τ]).map fun g => (false, -g)) = v :: w ∧ v.1 = false := by
    cases q <;> simp
  refine ⟨X, fun x hx he => ?_⟩
  replace hx := (cyclicPairs_perm_of_isRotated hr).mem_iff.2 hx
  rw [hu, cons_append, cyclicPairs, ← cons_append, ← hu, hv, succPairs_append, ← hv,
    mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨g, hg, e, -⟩ := exists_of_mem_block (f := id) hx hv1 he
    rw [e]
    exact hX g hg
  · obtain ⟨g, hg, e, hne⟩ := exists_of_mem_block (f := Neg.neg) hx hu1 he
    have h0 : (p.length : ℤ) ≠ 0 := by
      have := length_pos_iff.2 hne
      omega
    rw [e]
    simp only [cond_false, neg_neg]
    rw [hY g hg]
    exact (mul_left_cancel₀ h0 (by simpa using hsum)).symm

/-- After a change of sign comes no gap `± 1`, where the gaps between equal signs are larger. -/
private theorem natAbs_ne_one_of_turn (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    {s : List (Bool × ℤ)} (hs : IsTight s)
    (h : IsConj (syllableProd s) (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹)))
    (hlen : 3 ≤ s.length)
    (hbig : ∀ q ∈ s.cyclicPairs, q.1.1 = q.2.1 → q.1.2.natAbs ≠ 1)
    {x : (Bool × ℤ) × Bool × ℤ} (hx : x ∈ s.cyclicPairs) (hxt : x.1.1 ≠ x.2.1) :
    x.2.2.natAbs ≠ 1 := by
  obtain ⟨p, q, τ, hτ, hpq, -, hr⟩ := exists_blocks φ hm hs h hlen
  have hperm := fun {z} => ((cyclicPairs_perm_of_isRotated hr).mem_iff (a := z))
  obtain ⟨a, p', rfl⟩ : ∃ a p', p = a :: p' := exists_cons_of_ne_nil fun e => by
    have := hr.perm.length_eq
    simp [length_eq_zero_iff.1 (hpq.symm.trans (by simp [e] : p.length = 0)), e] at this
    omega
  obtain ⟨a₂, q', rfl⟩ : ∃ a₂ q', q = a₂ :: q' := exists_cons_of_ne_nil fun e => by
    simp [e] at hpq
  obtain ⟨d, t, hd⟩ : ∃ d t, p' ++ [τ] = d :: t := by cases p' <;> simp
  obtain ⟨d₂, t₂, hd₂⟩ : ∃ d₂ t₂, q' ++ [τ] = d₂ :: t₂ := by cases q' <;> simp
  have split := fun z => hperm (z := z)
  rw [cons_append, cons_append, map_cons, map_cons, cons_append, cyclicPairs, ← cons_append,
    succPairs_append] at split
  have ha : a.natAbs ≠ 1 := by
    refine hbig ((true, a), (true, d)) ((split _).1 (mem_append_left _ ?_)) rfl
    simp [hd, succPairs]
  have ha₂ : (-a₂).natAbs ≠ 1 := by
    refine hbig ((false, -a₂), (false, -d₂)) ((split _).1 (mem_append_right _ ?_)) rfl
    simp [hd₂, succPairs]
  -- the last letter of a block turns into the first of the other
  have last : ∀ (e : Bool) (f : ℤ → ℤ) (r : Bool × ℤ) (l : List ℤ),
      x ∈ ((l ++ [τ]).map fun g => (e, f g)).succPairs r → x.2 = r := by
    intro e f r l
    induction l with
    | nil => intro hl; obtain rfl : x = ((e, f τ), r) := by simpa [succPairs] using hl
             rfl
    | cons c l ih =>
      intro hl
      obtain ⟨d', t', hd'⟩ : ∃ d' t', l ++ [τ] = d' :: t' := by cases l <;> simp
      rw [cons_append, hd', map_cons, map_cons, succPairs, mem_cons] at hl
      rcases hl with rfl | hl
      · exact absurd rfl hxt
      · exact ih (by rw [hd', map_cons]; exact hl)
  rcases mem_append.1 ((split x).2 hx) with hx' | hx'
  · rw [last true (fun g => g) _ (a :: p') (by simpa using hx')]
    exact ha₂
  · rw [last false (fun g => -g) _ (a₂ :: q') (by simpa using hx')]
    exact ha

/-- The syllable of a piece: the sign of the half of its first slot, and the gap after it. -/
private def syllable (N : ℕ) (p : ℕ × ℤ) : Bool × ℤ :=
  (decide (p.1 < N), p.2)

/-- The bound on the absolute gap at a slot, once the turning class has two loops about the
boundary of the halves. -/
private def slotGap (N m₁ : ℕ) (g₁ g₂ : ℤ) (x : ℕ) : ℕ :=
  let r := if x < N then x else x - N
  if r = 0 ∨ r + 1 = N then 1 else if r ≤ m₁ then g₁.natAbs else g₂.natAbs

/-- The slots of a block in either half. -/
private theorem IsBlockLoop.local_slot {o m O r : ℕ} (h : IsBlockLoop N o m x y)
    (ho : o = O ∨ o = O + N ∨ o = O + 2 * N) (hO : O < N) (hm : m ≤ N) (hr : r < N)
    (hx : x = r ∨ x = r + N ∨ y = r ∨ y = r + N) :
    O ≤ r ∧ r < O + m ∨ r + N < O + m := by
  obtain ⟨i, hi, h₁, h₂⟩ := h
  rcases ho with rfl | rfl | rfl <;> omega

private theorem IsPartLoop.natAbs_eq (hN : 2 + m₁ + m₂ = N) (hs : s + 1 = N ∨ s + 1 = 2 * N)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hg₀ : g₀.natAbs = 1)
    (h : IsPartLoop N s 2 m₁ m₂ g₀ g₁ g₂ x y g) :
    g.natAbs = slotGap N m₁ g₁ g₂ x ∧ g.natAbs = slotGap N m₁ g₁ g₂ y := by
  suffices key : ∀ {x y g}, IsPartLoop N s 2 m₁ m₂ g₀ g₁ g₂ x y g →
      g.natAbs = slotGap N m₁ g₁ g₂ x from
    ⟨key h, by rw [← Int.natAbs_neg]; exact key h.symm⟩
  intro x y g h
  obtain ⟨hx, -, h⟩ := h
  obtain ⟨r, hr, hxr⟩ : ∃ r < N, x = r ∨ x = r + N :=
    ⟨if x < N then x else x - N, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hG : slotGap N m₁ g₁ g₂ x =
      if r = 0 ∨ r + 1 = N then 1 else if r ≤ m₁ then g₁.natAbs else g₂.natAbs := by
    rw [slotGap, show (if x < N then x else x - N) = r by split_ifs <;> omega]
  rw [hG]
  rcases h with (⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨hl, rfl⟩) | (⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨hl, rfl⟩)
  all_goals try simp only [Int.natAbs_neg]
  · have := hl.local_slot (O := N - 1) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_pos (by omega), hg₀]
  · have := hl.local_slot (O := 1) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_neg (by omega), if_pos (by omega)]
  · have := hl.local_slot (O := 1 + m₁) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_neg (by omega), if_neg (by omega)]
  · have := hl.local_slot (O := N - 1) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_pos (by omega), hg₀]
  · have := hl.local_slot (O := 1) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_neg (by omega), if_pos (by omega)]
  · have := hl.local_slot (O := 1 + m₁) (r := r) (by omega) (by omega) (by omega) hr (by omega)
    rw [if_neg (by omega), if_neg (by omega)]

private theorem IsPartLoop.exists_block (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g)
    (hg : g.natAbs = 1) (hg₁ : g₁.natAbs ≠ 1) (hg₂ : g₂.natAbs ≠ 1) : 0 < m₀ := by
  obtain ⟨-, -, (⟨⟨i, hi, -⟩, e⟩ | ⟨-, e⟩ | ⟨-, e⟩) | (⟨⟨i, hi, -⟩, e⟩ | ⟨-, e⟩ | ⟨-, e⟩)⟩ := h <;>
    omega

private theorem IsPartLoop.eq_of_block (hN : m₀ + m₁ + m₂ = N) (hs : s < 2 * N) {i : ℕ}
    (hi : i < m₀) (hx : x = s + i ∨ x + 2 * N = s + i)
    (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g) :
    g = g₀ ∧ (y = s + N + m₀ - 1 - i ∨ y + 2 * N = s + N + m₀ - 1 - i ∨
      y + 4 * N = s + N + m₀ - 1 - i) := by
  obtain ⟨hx', hy, h⟩ := h
  unfold IsBlockLoop at h
  rcases h with (⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩) |
    (⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩) <;> omega

/-- A loop of either larger class has its gap. -/
private theorem IsPartLoop.natAbs_of_block (hN : m₀ + m₁ + m₂ = N) (hs : s < 2 * N) {i : ℕ}
    (h : IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g)
    (hx : x = s + m₀ + i ∨ x + 2 * N = s + m₀ + i) :
    (i < m₁ → g.natAbs = g₁.natAbs) ∧ (m₁ ≤ i → i < m₁ + m₂ → g.natAbs = g₂.natAbs) := by
  obtain ⟨hx', hy, h⟩ := h
  unfold IsBlockLoop at h
  rcases h with (⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩) |
    (⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩ | ⟨⟨j, hj, h₁, h₂⟩, e⟩) <;>
    constructor <;> intros <;> omega

/-- Two loops of a class have no slot in common. -/
private theorem slot_ne (hm : m₀ ≤ N) {i j : ℕ} (hij : i < j) (hj : j < m₀) {a c x' y' : ℕ}
    (hx : x = s + i ∨ x + 2 * N = s + i) (hx' : x' = s + j ∨ x' + 2 * N = s + j)
    (hy' : y' = s + N + m₀ - 1 - j ∨ y' + 2 * N = s + N + m₀ - 1 - j ∨
      y' + 4 * N = s + N + m₀ - 1 - j) (hx₂ : x' < 2 * N) (hy₂ : y' < 2 * N)
    (e : a = x ∧ c = y ∨ a = y ∧ c = x) (e' : a = x' ∧ c = y' ∨ a = y' ∧ c = x') : False := by
  have h₁ : x = x' ∨ x = y' := by rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  clear e e'
  rcases h₁ with rfl | rfl <;> omega

section Run

variable {w : List (ℕ × ℤ)} {K τ : ℤ}
  (hchord : ∀ q ∈ w.cyclicPairs,
    IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ (halfPartner N b q.1.1) q.2.1 q.1.2)
  (hb : b ≤ N)
  (hperm : (w.map fun p => if p.1 < N then p.1 else halfPartner N b p.1).Perm (range N))
  (hτ : τ = 1 ∨ τ = -1)
  (hgap : ∀ q ∈ (w.map (syllable N)).cyclicPairs,
    (q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = K ∨
        (bif q.1.1 then q.1.2 else -q.1.2) = K + 1) ∧
      (q.1.1 ≠ q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = τ))

include hchord in
private theorem fst_lt {p : ℕ × ℤ} (hp : p ∈ w) : p.1 < 2 * N := by
  obtain ⟨-, c, hc⟩ := exists_mem_cyclicPairs hp
  exact (hchord _ hc).2.1

include hchord hb in
private theorem sign_eq {q : (ℕ × ℤ) × ℕ × ℤ} (hq : q ∈ w.cyclicPairs) :
    (syllable N q.1).1 = !decide (halfPartner N b q.1.1 < N) := by
  have h := fst_lt hchord (mem_of_mem_cyclicPairs hq).1
  have h2 := (halfPartner_spec hb h).2.1
  by_cases hN : q.1.1 < N <;> simp_all [syllable]

include hgap in
private theorem gap_rule {q : (ℕ × ℤ) × ℕ × ℤ} (hq : q ∈ w.cyclicPairs) :
    ((syllable N q.1).1 = (syllable N q.2).1 →
        (bif (syllable N q.1).1 then q.1.2 else -q.1.2) = K ∨
          (bif (syllable N q.1).1 then q.1.2 else -q.1.2) = K + 1) ∧
      ((syllable N q.1).1 ≠ (syllable N q.2).1 →
        (bif (syllable N q.1).1 then q.1.2 else -q.1.2) = τ) :=
  hgap (Prod.map (syllable N) (syllable N) q) (by rw [cyclicPairs_map]; exact mem_map_of_mem hq)

include hgap hτ in
/-- The magnitudes allowed with and without a change of sign. -/
private theorem natAbs_rule {q : (ℕ × ℤ) × ℕ × ℤ} (hq : q ∈ w.cyclicPairs) :
    ((syllable N q.1).1 = (syllable N q.2).1 →
        q.1.2.natAbs = K.natAbs ∨ q.1.2.natAbs = (K + 1).natAbs) ∧
      ((syllable N q.1).1 ≠ (syllable N q.2).1 → q.1.2.natAbs = 1) := by
  obtain ⟨h₁, h₂⟩ := gap_rule hgap hq
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h₁ e
    revert this
    cases (syllable N q.1).1 <;> simp only [cond_true, cond_false] <;> omega
  · have := h₂ e
    revert this
    cases (syllable N q.1).1 <;> simp only [cond_true, cond_false] <;> omega

include hchord hb hperm in
/-- The chord at a slot, and where it is run. -/
private theorem exists_chord (hx : x < 2 * N) : ∃ (y : ℕ) (g : ℤ),
    IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g ∧ ∃ q ∈ w.cyclicPairs, q.1.2.natAbs = g.natAbs ∧
      (halfPartner N b q.1.1 = x ∧ q.2.1 = y ∨ halfPartner N b q.1.1 = y ∧ q.2.1 = x) ∧
      ((syllable N q.1).1 ≠ (syllable N q.2).1 ↔ (x < N ↔ y < N)) := by
  obtain ⟨p, hp, hpx⟩ : ∃ p ∈ w, p.1 = x ∨ halfPartner N b p.1 = x := by
    obtain ⟨h1, h2, h3⟩ := halfPartner_spec hb hx
    obtain ⟨p, hp, e⟩ := List.mem_map.1 (hperm.mem_iff.2 (List.mem_range.2
      (show (if x < N then x else halfPartner N b x) < N by split_ifs <;> omega)))
    refine ⟨p, hp, ?_⟩
    obtain ⟨p1, p2, p3⟩ := halfPartner_spec hb (fst_lt hchord hp)
    by_cases hpN : p.1 < N <;> by_cases hxN : x < N <;>
      simp only [hpN, hxN, if_true, if_false] at e
    · exact .inl e
    · exact .inr (by rw [e, h3])
    · exact .inr e
    · exact .inl (by rw [← p3, e, h3])
  have hsgn : ∀ q ∈ w.cyclicPairs, ((syllable N q.1).1 ≠ (syllable N q.2).1 ↔
      (halfPartner N b q.1.1 < N ↔ q.2.1 < N)) := fun q hq => by
    rw [sign_eq hchord hb hq]
    by_cases halfPartner N b q.1.1 < N <;> by_cases q.2.1 < N <;> simp_all [syllable]
  rcases hpx with hpx | hpx
  · obtain ⟨-, c, hc⟩ := exists_mem_cyclicPairs hp
    subst hpx
    exact ⟨_, _, (hchord _ hc).symm, _, hc, (Int.natAbs_neg _).symm, .inr ⟨rfl, rfl⟩,
      by rw [hsgn _ hc, iff_comm (a := p.1 < N)]⟩
  · obtain ⟨⟨c, hc⟩, -⟩ := exists_mem_cyclicPairs hp
    subst hpx
    exact ⟨_, _, hchord _ hc, _, hc, rfl, .inl ⟨rfl, rfl⟩, hsgn _ hc⟩

end Run

/-- The local number of a slot and that of the other end of its piece. -/
private theorem local_halfPartner {r : ℕ} (hb : b ≤ N) (hr : r < N) (hx : x = r ∨ x = r + N) :
    halfPartner N b x = (if r < b then b - 1 - r else N + b - 1 - r) ∨
      halfPartner N b x = (if r < b then b - 1 - r else N + b - 1 - r) + N := by
  simp only [halfPartner]
  rcases hx with rfl | rfl <;> split_ifs <;> omega

private theorem slotGap_eq {r : ℕ} (hr : r < N) (hx : x = r ∨ x = r + N) :
    slotGap N m₁ g₁ g₂ x =
      if r = 0 ∨ r + 1 = N then 1 else if r ≤ m₁ then g₁.natAbs else g₂.natAbs := by
  rw [slotGap, show (if x < N then x else x - N) = r by split_ifs <;> omega]

/-- Where the classes change with those of the halves, a piece stays in its class. -/
private theorem slotGap_halfPartner (hN : 2 + m₁ + m₂ = N) (hb : b = m₁ + 1) (hx : x < 2 * N)
    (h₀ : slotGap N m₁ g₁ g₂ x ≠ 1) (h₁ : slotGap N m₁ g₁ g₂ (halfPartner N b x) ≠ 1) :
    slotGap N m₁ g₁ g₂ (halfPartner N b x) = slotGap N m₁ g₁ g₂ x := by
  obtain ⟨r, hr, hxr⟩ : ∃ r < N, x = r ∨ x = r + N :=
    ⟨if x < N then x else x - N, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have l := local_halfPartner (b := b) (by omega) hr hxr
  rw [slotGap_eq hr hxr] at h₀ ⊢
  rw [slotGap_eq (by split_ifs <;> omega) l] at h₁ ⊢
  subst hb
  split_ifs at h₀ h₁ ⊢ <;> omega

/-- Two gaps of one sign and one size in the window are equal. -/
private theorem eq_of_window {e : Bool} {K u v : ℤ} (huv : u.natAbs = v.natAbs) (hv : v.natAbs ≠ 1)
    (hu : (bif e then u else -u) = K ∨ (bif e then u else -u) = K + 1)
    (hv' : (bif e then v else -v) = K ∨ (bif e then v else -v) = K + 1) : u = v := by
  cases e <;> simp only [cond_true, cond_false] at hu hv' <;> omega

/-- The slots beside the two ends of a turn are in one class, unless the classes change there. -/
private theorem slotGap_flank (hN : 2 + m₁ + m₂ = N) (hb : b ≤ N) (hg₁ : 2 ≤ g₁.natAbs)
    (hg₂ : 2 ≤ g₂.natAbs) {a c : ℕ} (ha : a < 2 * N) (hc : c < 2 * N)
    (ga : slotGap N m₁ g₁ g₂ a = 1) (gc : slotGap N m₁ g₁ g₂ c = 1)
    (pa : slotGap N m₁ g₁ g₂ (halfPartner N b a) ≠ 1)
    (pc : slotGap N m₁ g₁ g₂ (halfPartner N b c) ≠ 1) :
    slotGap N m₁ g₁ g₂ (halfPartner N b a) = slotGap N m₁ g₁ g₂ (halfPartner N b c) ∨
      b = m₁ + 1 := by
  have turn : ∀ {x}, x < 2 * N → slotGap N m₁ g₁ g₂ x = 1 →
      ∃ r, (r = 0 ∨ r + 1 = N) ∧ r < N ∧ (x = r ∨ x = r + N) := fun {x} hx h => by
    obtain ⟨r, hr, hxr⟩ : ∃ r < N, x = r ∨ x = r + N :=
      ⟨if x < N then x else x - N, by split_ifs <;> omega, by split_ifs <;> omega⟩
    rw [slotGap_eq hr hxr] at h
    split_ifs at h with h0 h1
    · exact ⟨r, h0, hr, hxr⟩
    · omega
    · omega
  obtain ⟨ra, ha0, hra, hax⟩ := turn ha ga
  obtain ⟨rc, hc0, hrc, hcx⟩ := turn hc gc
  have la := local_halfPartner hb hra hax
  have lc := local_halfPartner hb hrc hcx
  rw [slotGap_eq (by split_ifs <;> omega) la] at pa ⊢
  rw [slotGap_eq (by split_ifs <;> omega) lc] at pc ⊢
  split_ifs at pa pc ⊢ <;> omega

/-- The two sides of a turn, once the class of gap `± 1` is about the boundary of the halves. -/
private theorem false_of_two_turns (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    (hb : b ≤ N) (hN : 2 + m₁ + m₂ = N) (hs' : s + 1 = N ∨ s + 1 = 2 * N) (hg₁ : 2 ≤ g₁.natAbs)
    (hg₂ : 2 ≤ g₂.natAbs) (hne : g₁.natAbs ≠ g₂.natAbs) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {w : List (ℕ × ℤ)} (hlen : w.length = N)
    (hchord : ∀ q ∈ w.cyclicPairs,
      IsPartLoop N s 2 m₁ m₂ g₀ g₁ g₂ (halfPartner N b q.1.1) q.2.1 q.1.2)
    (hg₀ : g₀.natAbs = 1) (htight : IsTight (w.map (syllable N)))
    (h : IsConj (syllableProd (w.map (syllable N)))
      (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹))) {K τ : ℤ}
    (hgap : ∀ q ∈ (w.map (syllable N)).cyclicPairs,
      (q.1.1 = q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = K ∨
          (bif q.1.1 then q.1.2 else -q.1.2) = K + 1) ∧
        (q.1.1 ≠ q.2.1 → (bif q.1.1 then q.1.2 else -q.1.2) = τ))
    (hturn : ∀ q ∈ w.cyclicPairs,
      ((syllable N q.1).1 ≠ (syllable N q.2).1 ↔ q.1.2.natAbs = 1))
    {qB qC qt : (ℕ × ℤ) × ℕ × ℤ} (hqB : qB ∈ w.cyclicPairs) (hB : qB.1.2.natAbs = g₁.natAbs)
    (sB : (syllable N qB.1).1 = (syllable N qB.2).1) (hqC : qC ∈ w.cyclicPairs)
    (hC : qC.1.2.natAbs = g₂.natAbs) (sC : (syllable N qC.1).1 = (syllable N qC.2).1)
    (hqt : qt ∈ w.cyclicPairs) (hqtt : (syllable N qt.1).1 ≠ (syllable N qt.2).1) : False := by
  have hlen' : 3 ≤ (w.map (syllable N)).length := by
    rw [length_map]
    omega
  have hG : ∀ q ∈ w.cyclicPairs,
      q.1.2.natAbs = slotGap N m₁ g₁ g₂ (halfPartner N b q.1.1) ∧
        q.1.2.natAbs = slotGap N m₁ g₁ g₂ q.2.1 := fun q hq =>
    (hchord q hq).natAbs_eq hN hs' hm₁ hm₂ hg₀
  have hbig' : ∀ q ∈ (w.map (syllable N)).cyclicPairs, q.1.1 = q.2.1 → q.1.2.natAbs ≠ 1 := by
    intro q hq he
    rw [cyclicPairs_map, List.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    exact fun e => (hturn q hq).2 e he
  -- the two flanks of the turn
  obtain ⟨xt, yt⟩ := qt
  obtain ⟨v, v', t, hrot⟩ := exists_isRotated_quad (by omega) hqt
  have hp := fun {q} => ((cyclicPairs_perm_of_isRotated hrot).mem_iff (a := q))
  have hm₁' : (v, xt) ∈ w.cyclicPairs := hp.1 (by simp [cyclicPairs, succPairs])
  have hm₂' : (yt, v') ∈ w.cyclicPairs := hp.1 (by simp [cyclicPairs, succPairs])
  have hmap : ∀ {q}, q ∈ w.cyclicPairs →
      Prod.map (syllable N) (syllable N) q ∈ (w.map (syllable N)).cyclicPairs := fun hq => by
    rw [cyclicPairs_map]; exact mem_map_of_mem hq
  have hyt : yt.2.natAbs ≠ 1 :=
    natAbs_ne_one_of_turn φ hm htight h hlen' hbig' (hmap hqt) hqtt
  have hv : v.2.natAbs ≠ 1 := fun e => by
    refine natAbs_ne_one_of_turn φ hm htight h hlen' hbig' (hmap hm₁') ((hturn _ hm₁').2 e) ?_
    exact (hturn _ hqt).1 hqtt
  have ext_lt := fst_lt hchord (mem_of_mem_cyclicPairs hqt).1
  have eyt_lt := fst_lt hchord (mem_of_mem_cyclicPairs hqt).2
  obtain ⟨ax1, ax2, ax3⟩ := halfPartner_spec hb ext_lt
  have gv := (hG _ hm₁').2
  have gy := (hG _ hm₂').1
  have gt := hG _ hqt
  have ht1 : xt.2.natAbs = 1 := (hturn _ hqt).1 hqtt
  simp only at gv gy gt hv hyt
  have hflank : slotGap N m₁ g₁ g₂ xt.1 = slotGap N m₁ g₁ g₂ (halfPartner N b yt.1) ∨
      b = m₁ + 1 := by
    rw [← ax3] at gv ⊢
    exact slotGap_flank hN hb hg₁ hg₂ ax1 eyt_lt (gt.1.symm.trans ht1) (gt.2.symm.trans ht1)
      (gv ▸ hv) (gy ▸ hyt)
  rcases hflank with hflank | hb'
  · obtain ⟨r₁, -⟩ := gap_rule hgap hm₁'
    obtain ⟨r₂, -⟩ := gap_rule hgap hm₂'
    have s₁ : (syllable N v).1 = (syllable N xt).1 := not_not.1 fun e => hv ((hturn _ hm₁').1 e)
    have s₂ : (syllable N yt).1 = (syllable N v').1 := not_not.1 fun e => hyt ((hturn _ hm₂').1 e)
    have eq : (bif (syllable N v).1 then v.2 else -v.2) =
        bif (syllable N yt).1 then yt.2 else -yt.2 := by
      have h₁ := r₁ s₁
      have h₂ := r₂ s₂
      revert h₁ h₂
      cases (syllable N v).1 <;> cases (syllable N yt).1 <;> simp only [cond_true, cond_false] <;>
        intros <;> omega
    have hsy : (syllable N yt).1 = !(syllable N xt).1 := by
      revert hqtt
      cases (syllable N xt).1 <;> cases (syllable N yt).1 <;> simp
    refine false_of_equal_flanks_of_isConj_commutator φ hm htight h (e := (syllable N xt).1)
      (g₀ := v.2) (g₁ := xt.2) (g₂ := yt.2) (g₃ := v'.2) (rest := t.map (syllable N)) ?_ ?_ ?_
    · have := hrot.map (syllable N)
      rwa [map_cons, map_cons, map_cons, map_cons,
        show syllable N v = ((syllable N xt).1, v.2) from Prod.ext s₁ rfl,
        show syllable N xt = ((syllable N xt).1, xt.2) from rfl,
        show syllable N yt = (!(syllable N xt).1, yt.2) from Prod.ext hsy rfl,
        show syllable N v' = (!(syllable N xt).1, v'.2) from Prod.ext (by rw [← s₂, hsy]) rfl]
        at this
    · rw [s₁, hsy] at eq
      revert eq
      cases (syllable N xt).1 <;> simp <;> omega
    · rw [s₁] at eq
      by_cases hB' : v.2.natAbs = g₁.natAbs
      · refine ⟨_, hmap hqC, sC, fun hc => hne ?_⟩
        have := congrArg Int.natAbs hc
        rw [Bool.apply_cond Int.natAbs, Bool.apply_cond Int.natAbs, Int.natAbs_neg, Int.natAbs_neg,
          Bool.cond_self, Bool.cond_self] at this
        simp only [Prod.map_fst, syllable] at this
        omega
      · refine ⟨_, hmap hqB, sB, fun hc => hB' ?_⟩
        have := congrArg Int.natAbs hc
        rw [Bool.apply_cond Int.natAbs, Bool.apply_cond Int.natAbs, Int.natAbs_neg, Int.natAbs_neg,
          Bool.cond_self, Bool.cond_self] at this
        simp only [Prod.map_fst, syllable] at this
        omega
  · -- the classes change at the flanks: each run has one gap
    obtain ⟨X, hX⟩ := eq_of_locallyConstant φ hm htight h hlen' fun p q r t' hr e₁ e₂ => by
      obtain ⟨n', hn'⟩ := hr
      rw [← map_rotate] at hn'
      obtain ⟨p₀, t₀, e', rfl, ht₀⟩ := map_eq_cons_iff.1 hn'
      obtain ⟨q₀, t₁, rfl, rfl, ht₁⟩ := map_eq_cons_iff.1 ht₀
      obtain ⟨r₀, t₂, rfl, rfl, -⟩ := map_eq_cons_iff.1 ht₁
      have hrot' : w.IsRotated (p₀ :: q₀ :: r₀ :: t₂) := ⟨n', e'⟩
      have hp' := fun {z} => ((cyclicPairs_perm_of_isRotated hrot').mem_iff (a := z))
      have hpq : (p₀, q₀) ∈ w.cyclicPairs := hp'.1 (by simp [cyclicPairs, succPairs])
      have hqr : (q₀, r₀) ∈ w.cyclicPairs := hp'.1 (by simp [cyclicPairs, succPairs])
      have np : p₀.2.natAbs ≠ 1 := fun e => (hturn _ hpq).2 e e₁
      have nq : q₀.2.natAbs ≠ 1 := fun e => (hturn _ hqr).2 e e₂
      have gp := (hG _ hpq).2
      have gq := (hG _ hqr).1
      simp only at gp gq
      have hz := fst_lt hchord (mem_of_mem_cyclicPairs hqr).1
      simp only at hz
      have hmag : p₀.2.natAbs = q₀.2.natAbs := by
        rw [gp, gq, slotGap_halfPartner hN hb' hz (gp ▸ np) (gq ▸ nq)]
      exact eq_of_window hmag nq ((gap_rule hgap hpq).1 e₁) (e₁ ▸ (gap_rule hgap hqr).1 e₂)
    have hB' := congrArg Int.natAbs (hX _ (hmap hqB) sB)
    have hC' := congrArg Int.natAbs (hX _ (hmap hqC) sC)
    rw [Bool.apply_cond Int.natAbs, Int.natAbs_neg, Bool.cond_self] at hB' hC'
    simp only [Prod.map_fst, syllable] at hB' hC'
    omega


/-- The word, once the class of gap `± 1` is the first. -/
private theorem false_of_unit_first (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    (hb : b ≤ N) (hs : s < 2 * N) (hN : m₀ + m₁ + m₂ = N)
    (hm₁₂ : 0 < m₁ ∧ 0 < m₂ ∨
      3 ≤ m₀ ∧ (0 < m₁ ∧ 3 ≤ g₁.natAbs ∨ m₁ = 0 ∧ 0 < m₂ ∧ 3 ≤ g₂.natAbs))
    (hg₁ : 2 ≤ g₁.natAbs) (hg₂ : 2 ≤ g₂.natAbs)
    (hbig : 3 ≤ g₁.natAbs ∨ 3 ≤ g₂.natAbs) (hne : g₁.natAbs ≠ g₂.natAbs) {w : List (ℕ × ℤ)}
    (hperm : (w.map fun p => if p.1 < N then p.1 else halfPartner N b p.1).Perm (range N))
    (hchord : ∀ q ∈ w.cyclicPairs,
      IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ (halfPartner N b q.1.1) q.2.1 q.1.2)
    (hg₀ : g₀.natAbs = 1)
    (h : IsConj (syllableProd (w.map (syllable N)))
      (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹))) : False := by
  have hlen : w.length = N := by simpa using hperm.length_eq
  have hgs : ∀ {x y g}, IsPartLoop N s m₀ m₁ m₂ g₀ g₁ g₂ x y g →
      g.natAbs = 1 ∨ g.natAbs = g₁.natAbs ∨ g.natAbs = g₂.natAbs := fun {_ _ g} h => by
    obtain ⟨-, -, (⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩) | (⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩)⟩ := h <;> omega
  have htight : IsTight (w.map (syllable N)) := by
    intro q hq h0
    rw [cyclicPairs_map, List.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    have := hgs (hchord q hq)
    simp only [Prod.map_fst, syllable] at h0
    omega
  have hlen' : 3 ≤ (w.map (syllable N)).length := by
    rw [length_map, hlen]
    rcases Nat.lt_or_ge N 3 with hN3 | hN3
    · exfalso
      obtain ⟨hm₁, hm₂⟩ : 0 < m₁ ∧ 0 < m₂ := hm₁₂.resolve_right fun h3 => by omega
      clear hm₁₂ hbig hgs
      have h2 := countP_turns φ hm htight h
      rw [cyclicPairs_map, countP_map] at h2
      obtain ⟨q, hq, hqt⟩ := countP_pos_iff.1 (by rw [h2]; norm_num :
        0 < w.cyclicPairs.countP _)
      have hm₀ : m₀ = 0 := by omega
      obtain ⟨⟨a, ha⟩, -⟩ := exists_mem_cyclicPairs (mem_of_mem_cyclicPairs hq).1
      simp only [Function.comp_apply, bne_iff_ne, Prod.map_fst, Prod.map_snd] at hqt
      rw [sign_eq hchord hb hq] at hqt
      obtain ⟨hx, hy, hh⟩ := hchord q hq
      unfold IsBlockLoop at hh
      rcases hh with (⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩) |
        (⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩ | ⟨⟨i, hi, h₁, h₂⟩, e⟩) <;>
        simp [syllable] at hqt <;> omega
    · exact hN3
  obtain ⟨K, τ, hτ, hgap⟩ := exists_signedGap_of_isConj_commutator φ hm htight h hlen'
  -- the larger classes do not turn
  have hocc : ∀ i < m₁ + m₂, ∃ q ∈ w.cyclicPairs,
      q.1.2.natAbs = (if i < m₁ then g₁ else g₂).natAbs ∧
        (syllable N q.1).1 = (syllable N q.2).1 := by
    intro i hi
    set x := if s + m₀ + i < 2 * N then s + m₀ + i else s + m₀ + i - 2 * N with hx
    obtain ⟨y, g, hc, q, hq, hqg, -, -⟩ := exists_chord hchord hb hperm (x := x)
      (by rw [hx]; split_ifs <;> omega)
    obtain ⟨r₁, r₂⟩ := hc.natAbs_of_block hN hs (i := i) (by rw [hx]; split_ifs <;> omega)
    have hg : q.1.2.natAbs = (if i < m₁ then g₁ else g₂).natAbs := by
      split_ifs with hi₁
      · rw [hqg, r₁ hi₁]
      · rw [hqg, r₂ (by omega) hi]
    refine ⟨q, hq, hg, not_not.1 fun e => ?_⟩
    have := (natAbs_rule hτ hgap hq).2 e
    split_ifs at hg <;> omega
  have hK : K.natAbs ≠ 1 ∧ (K + 1).natAbs ≠ 1 := by
    obtain ⟨q, hq, hg, hsq⟩ := hocc 0 (by omega)
    have := (natAbs_rule hτ hgap hq).1 hsq
    rcases hm₁₂ with ⟨hm₁, hm₂⟩ | ⟨-, ⟨hm₁, h3⟩ | ⟨hm₁, -, h3⟩⟩
    · obtain ⟨q', hq', hg', hsq'⟩ := hocc m₁ (by omega)
      have := (natAbs_rule hτ hgap hq').1 hsq'
      rw [if_pos hm₁] at hg
      rw [if_neg (by omega)] at hg'
      omega
    · rw [if_pos hm₁] at hg
      omega
    · rw [if_neg (by omega)] at hg
      omega
  have hturn : ∀ q ∈ w.cyclicPairs,
      ((syllable N q.1).1 ≠ (syllable N q.2).1 ↔ q.1.2.natAbs = 1) := fun q hq =>
    ⟨(natAbs_rule hτ hgap hq).2, fun e e' => by
      have := (natAbs_rule hτ hgap hq).1 e'
      omega⟩
  -- the class of gap one has two loops, about the boundary of the halves
  have hA : ∀ i < m₀, ∃ q ∈ w.cyclicPairs, q.1.2.natAbs = 1 ∧ ∃ x y,
      (x = s + i ∨ x + 2 * N = s + i) ∧ (y = s + N + m₀ - 1 - i ∨
        y + 2 * N = s + N + m₀ - 1 - i ∨ y + 4 * N = s + N + m₀ - 1 - i) ∧
      x < 2 * N ∧ y < 2 * N ∧ (x < N ↔ y < N) ∧
      (halfPartner N b q.1.1 = x ∧ q.2.1 = y ∨ halfPartner N b q.1.1 = y ∧ q.2.1 = x) := by
    intro i hi
    set x := if s + i < 2 * N then s + i else s + i - 2 * N with hx
    have hx' : x = s + i ∨ x + 2 * N = s + i := by rw [hx]; split_ifs <;> omega
    obtain ⟨y, g, hc, q, hq, hqg, hends, hsg⟩ := exists_chord hchord hb hperm (x := x)
      (by rw [hx]; split_ifs <;> omega)
    obtain ⟨rfl, hy⟩ := hc.eq_of_block hN hs hi hx'
    have h1 : q.1.2.natAbs = 1 := hqg.trans hg₀
    exact ⟨q, hq, h1, x, y, hx', hy, hc.1, hc.2.1, hsg.1 ((hturn q hq).2 h1), hends⟩
  have h2 := countP_turns φ hm htight h
  rw [cyclicPairs_map, countP_map] at h2
  obtain ⟨qt, hqt, hqtt⟩ := countP_pos_iff.1 (by rw [h2]; norm_num : 0 < w.cyclicPairs.countP _)
  simp only [Function.comp_apply, bne_iff_ne, Prod.map_fst, Prod.map_snd] at hqtt
  obtain rfl : m₀ = 2 := by
    have hpos := (hchord qt hqt).exists_block ((hturn qt hqt).1 hqtt) (by omega) (by omega)
    rcases Nat.lt_or_ge m₀ 3 with h3 | h3
    · obtain ⟨q, hq, -, x, y, hx, hy, hx₂, hy₂, hxy, -⟩ := hA 0 hpos
      omega
    · exfalso
      obtain ⟨q₀, hq₀, a₀, x₀, y₀, hx₀, hy₀, b₀, c₀, -, e₀⟩ := hA 0 (by omega)
      obtain ⟨q₁, hq₁, a₁, x₁, y₁, hx₁, hy₁, b₁, c₁, -, e₁⟩ := hA 1 (by omega)
      obtain ⟨q₂, hq₂, a₂, x₂, y₂, hx₂, hy₂, b₂, c₂, -, e₂⟩ := hA 2 (by omega)
      have h3' : ({q₀, q₁, q₂} : Finset _).card = 3 := by
        refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩ <;> rintro rfl
        · exact slot_ne (by omega) (i := 0) (j := 1) (by omega) (by omega) hx₀ hx₁ hy₁ b₁ c₁ e₀ e₁
        · exact slot_ne (by omega) (i := 0) (j := 2) (by omega) (by omega) hx₀ hx₂ hy₂ b₂ c₂ e₀ e₂
        · exact slot_ne (by omega) (i := 1) (j := 2) (by omega) (by omega) hx₁ hx₂ hy₂ b₂ c₂ e₁ e₂
      have hsub : ({q₀, q₁, q₂} : Finset _) ⊆ (w.cyclicPairs.filter fun q =>
          (syllable N q.1).1 != (syllable N q.2).1).toFinset := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        simp only [List.mem_toFinset, List.mem_filter, bne_iff_ne]
        rcases hq with rfl | rfl | rfl
        exacts [⟨hq₀, (hturn _ hq₀).2 a₀⟩, ⟨hq₁, (hturn _ hq₁).2 a₁⟩, ⟨hq₂, (hturn _ hq₂).2 a₂⟩]
      have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
      rw [h3', ← countP_eq_length_filter] at this
      simp only [Function.comp_def, Prod.map_fst, Prod.map_snd] at h2
      omega
  obtain ⟨hm₁, hm₂⟩ : 0 < m₁ ∧ 0 < m₂ := hm₁₂.resolve_right fun h => by omega
  obtain ⟨qB, hqB, hB, sB⟩ := hocc 0 (by omega)
  obtain ⟨qC, hqC, hC, sC⟩ := hocc m₁ (by omega)
  rw [if_pos hm₁] at hB
  rw [if_neg (by omega)] at hC
  have hs' : s + 1 = N ∨ s + 1 = 2 * N := by
    obtain ⟨q, hq, -, x, y, hx, hy, hx₂, hy₂, hxy, -⟩ := hA 0 (by omega)
    omega
  exact false_of_two_turns φ hm hb hN hs' hg₁ hg₂ hne hm₁ hm₂ hlen hchord hg₀ htight h hgap hturn
    hqB hB sB hqC hC sC hqt hqtt

/-- **Returns about the spots.** A closed run of the pieces of two parts, of two classes in the
part of index two and of three with the gaps `u`, `u + R` and `R` in the other, the first two with
three loops or more, either perhaps empty, does not read a word of the orbit of the commutator. -/
theorem false_of_returnWord (φ : MulAut (FreeGroup (Fin 2))) {m : ℤ} (hm : m ≠ 0)
    (hb : b ≤ N) (hs : s < 2 * N) (hN : m₀ + m₁ + m₂ = N) (hm₀₁ : 3 ≤ m₀ + m₁)
    (hm₂ : 0 < m₂) {u R : ℤ} (hR : 3 ≤ |R|) (hu : ¬R ∣ u) {w : List (ℕ × ℤ)}
    (hperm : (w.map fun p => if p.1 < N then p.1 else halfPartner N b p.1).Perm (range N))
    (hchord : ∀ q ∈ w.cyclicPairs,
      IsPartLoop N s m₀ m₁ m₂ u (u + R) R (halfPartner N b q.1.1) q.2.1 q.1.2)
    (h : IsConj (syllableProd (w.map fun p => (decide (p.1 < N), p.2)))
      (φ (of 0 ^ m * of 1 * (of 0 ^ m)⁻¹ * (of 1)⁻¹))) : False := by
  rw [Int.abs_eq_natAbs] at hR
  replace hR : 3 ≤ R.natAbs := by omega
  have hu0 : u ≠ 0 ∧ u + R ≠ 0 := ⟨fun e => hu (e ▸ dvd_zero R), fun e => hu ⟨-1, by linarith⟩⟩
  have huR : u.natAbs ≠ R.natAbs ∧ (u + R).natAbs ≠ R.natAbs := by
    constructor <;> intro e <;> rcases Int.natAbs_eq_natAbs_iff.1 e with e | e <;> refine hu ?_
    exacts [⟨1, by linarith⟩, ⟨-1, by linarith⟩, ⟨0, by linarith⟩, ⟨-2, by linarith⟩]
  by_cases h₀ : u.natAbs = 1
  · exact false_of_unit_first φ hm hb hs hN (g₀ := u) (g₁ := u + R) (g₂ := R) (by omega) (by omega)
      (by omega) (.inr hR) (by omega) hperm hchord h₀ h
  by_cases h₁ : (u + R).natAbs = 1
  · refine false_of_unit_first φ hm hb (s := if s + m₀ < 2 * N then s + m₀ else s + m₀ - 2 * N)
      (m₀ := m₁) (m₁ := m₂) (m₂ := m₀) (by split_ifs <;> omega) (by omega)
      (g₀ := u + R) (g₁ := R) (g₂ := -u) (by omega) (by omega)
      (by omega) (.inl hR) (by omega) hperm (fun q hq => ?_) h₁ h
    refine (hchord q hq).rotate hN hs ?_ ?_ <;> split_ifs <;> omega
  -- no gap is one
  have hgs : ∀ q ∈ w.cyclicPairs, 2 ≤ q.1.2.natAbs := fun q hq => by
    obtain ⟨-, -, (⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩) | (⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩)⟩ := hchord q hq <;>
      omega
  change IsConj (syllableProd (w.map (syllable N))) _ at h
  have htight : IsTight (w.map (syllable N)) := by
    intro q hq h0
    rw [cyclicPairs_map, List.mem_map] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    have := hgs q hq
    simp only [Prod.map_fst, syllable] at h0
    omega
  have hlen : w.length = N := by simpa using hperm.length_eq
  obtain ⟨K, τ, hτ, hgap⟩ := exists_signedGap_of_isConj_commutator φ hm htight h
    (by rw [length_map]; omega)
  have h2 := countP_turns φ hm htight h
  rw [cyclicPairs_map, countP_map] at h2
  obtain ⟨q, hq, hqt⟩ := countP_pos_iff.1 (by rw [h2]; norm_num : 0 < w.cyclicPairs.countP _)
  simp only [Function.comp_apply, bne_iff_ne, Prod.map_fst, Prod.map_snd] at hqt
  have := (natAbs_rule hτ hgap hq).2 hqt
  have := hgs q hq
  omega

end Manifold3.SeifertIsotopy
