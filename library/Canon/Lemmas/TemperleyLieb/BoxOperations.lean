/-
The diagrams that insert a box into a row of points, join two neighbouring points, and reflect a
row in a vertical line.
-/
import Canon.Lemmas.TemperleyLieb.CapAt
import Canon.Lemmas.TemperleyLieb.Mirror
import Canon.Lemmas.TemperleyLieb.ProjectorWeight
import Canon.Lemmas.TemperleyLieb.SliceStack

/-!
# Insertions of boxes and nested caps

A box is a diagram `E` without bottom points.  `Diagram.insBox p m E` is the diagram from `m` to
`m + j` points which keeps the first `p` points, puts `E` after them and keeps the others.  Its
compatible colourings, those of the caps and those of their composites determine all diagrams
that arise when a planar tangle is read slice by slice.

* `isRel_insBox`, `isRel_capAt`, `isRel_mirror`: the relations;
* `insBox_cup_eq_cupAt`, `compose_insBox_cup_capAt`: the insertion of a cup, and the loop;
* `insBoxLin`: the insertion, linear in the box;
* `compose_insBoxLin_capAt`: a cap on an inserted box is a cap in the box;
* `exists_nestedCaps`: nested caps.
-/

namespace TemperleyLiebB


variable {k : Type*} [CommRing k] {m n j : ℕ}

/-- A colouring of the top points is compatible with a diagram without bottom points. -/
def Diagram.BoxCompat (E : Diagram 0 j) (Y : ℕ → Bool) : Prop :=
  Compat E.1 (Sum.elim (colRestr 0 Y) (colRestr j Y))

/-- A diagram without bottom points relates the colourings by the colours of its top points. -/
theorem isRel_box (E : Diagram 0 j) :
    IsRel (Finsupp.single E (1 : k)) (fun _ Y => E.BoxCompat Y) := by
  refine IsRel.congr (isRel_single E) fun X Y => ?_
  unfold Diagram.BoxCompat
  rw [colRestr_congr (a := 0) (X := X) (X' := Y) fun i hi => absurd hi (Nat.not_lt_zero i)]

/-- Compatibility with a box only depends on the colours of its points. -/
theorem Diagram.BoxCompat.congr (E : Diagram 0 j) {Y Y' : ℕ → Bool} (h : ∀ i < j, Y i = Y' i) :
    E.BoxCompat Y ↔ E.BoxCompat Y' :=
  (isRel_box (k := ℤ) E).iff_of_eqOn (X := Y) (X' := Y') (fun i hi => absurd hi (Nat.not_lt_zero i))
    h

/-- The box of the empty diagram is compatible with every colouring. -/
theorem boxCompat_id_zero (Y : ℕ → Bool) : (Diagram.id 0).BoxCompat Y := by
  rintro (i | i) <;> exact i.elim0

/-- The cup is compatible with a colouring when its two points have one colour. -/
theorem boxCompat_cup (Y : ℕ → Bool) : Diagram.cup.BoxCompat Y ↔ Y 0 = Y 1 := by
  exact compat_cupPartner_iff _ _

/-- The diagram from `m` to `m + j` points which keeps the first `p` points, puts the box `E`
after them and keeps the other points; `p ≤ m`. -/
def Diagram.insBox (p m : ℕ) (hp : p ≤ m) (E : Diagram 0 j) : Diagram m (m + j) :=
  ((Diagram.id p).tensor (E.tensor (Diagram.id (m - p)))).cast (by omega) (by omega)

/-- The colourings compatible with the insertion of a box. -/
theorem isRel_insBox (p m : ℕ) (hp : p ≤ m) (E : Diagram 0 j) :
    IsRel (Finsupp.single (E.insBox p m hp) (1 : k))
      (fun X Y => (∀ t < p, X t = Y t) ∧ E.BoxCompat (fun t => Y (p + t)) ∧
        ∀ t, p ≤ t → t < m → X t = Y (t + j)) := by
  have h := (isRel_id (k := k) p).tensor ((isRel_box (k := k) E).tensor (isRel_id (k := k) (m - p)))
  rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h
  refine (isRel_single_cast _ _ h).congr fun X Y => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h t ht htm => ?_, fun h t ht => ?_⟩
  · have := h (t - p) (by omega)
    dsimp only at this
    rwa [show p + (0 + (t - p)) = t by omega, show p + (j + (t - p)) = t + j by omega] at this
  · dsimp only
    rw [Nat.zero_add, h (p + t) (by omega) (by omega), show p + t + j = p + (j + t) by omega]

/-- The colourings compatible with a cap. -/
theorem isRel_capAt (p m : ℕ) (hp : p ≤ m) :
    IsRel (Finsupp.single (Diagram.capAt p hp : Diagram (m + 2) m) (1 : k))
      (fun X Y => X p = X (p + 1) ∧ (∀ t < p, X t = Y t) ∧
        ∀ t, p ≤ t → t < m → X (t + 2) = Y t) := by
  refine (isRel_single _).congr fun X Y => ?_
  refine (compat_capAtPartner_iff hp _ _).trans (and_congr Iff.rfl ?_)
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht htm => ?_⟩
    · have := h ⟨t, by omega⟩
      simpa only [colRestr, skipTwo_val, if_pos ht] using this
    · have := h ⟨t, htm⟩
      simpa only [colRestr, skipTwo_val, if_neg (Nat.not_lt.2 ht)] using this
  · intro h i
    simp only [colRestr, skipTwo_val]
    split_ifs with hi
    · exact h.1 i hi
    · exact h.2 i (Nat.not_lt.1 hi) i.isLt

/-- The colourings compatible with a cup. -/
theorem isRel_cupAt (p m : ℕ) (hp : p ≤ m) :
    IsRel (Finsupp.single (Diagram.cupAt p hp : Diagram m (m + 2)) (1 : k))
      (fun X Y => Y p = Y (p + 1) ∧ (∀ t < p, Y t = X t) ∧
        ∀ t, p ≤ t → t < m → Y (t + 2) = X t) := by
  refine (isRel_single _).congr fun X Y => ?_
  have key : ∀ {a b : ℕ} (f : Fin a ⊕ Fin b → Fin a ⊕ Fin b) (c : Fin b → Bool) (d : Fin a → Bool),
      Compat (flipPartner f) (Sum.elim c d) ↔ Compat f (Sum.elim d c) := by
    intro a b f c d
    have e : ∀ w : Fin a ⊕ Fin b, Sum.elim c d w.swap = Sum.elim d c w := by
      rintro (w | w) <;> rfl
    constructor
    · intro h w
      have := h w.swap
      rwa [flipPartner, Sum.swap_swap, e, e] at this
    · intro h w
      obtain ⟨w, rfl⟩ : ∃ w', Sum.swap w' = w := ⟨w.swap, Sum.swap_swap w⟩
      rw [flipPartner, Sum.swap_swap, e, e]
      exact h w
  refine (key _ _ _).trans ?_
  refine (compat_capAtPartner_iff hp _ _).trans (and_congr Iff.rfl ?_)
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht htm => ?_⟩
    · have := h ⟨t, by omega⟩
      simpa only [colRestr, skipTwo_val, if_pos ht] using this
    · have := h ⟨t, htm⟩
      simpa only [colRestr, skipTwo_val, if_neg (Nat.not_lt.2 ht)] using this
  · intro h i
    simp only [colRestr, skipTwo_val]
    split_ifs with hi
    · exact h.1 i hi
    · exact h.2 i (Nat.not_lt.1 hi) i.isLt

/-- The insertion of a cup is the cup at that place. -/
theorem insBox_cup_eq_cupAt (p m : ℕ) (hp : p ≤ m) :
    Diagram.cup.insBox p m hp = Diagram.cupAt p hp := by
  refine Finsupp.single_left_injective (one_ne_zero (α := ℤ))
    ((isRel_insBox p m hp Diagram.cup).ext (isRel_cupAt p m hp) fun X Y => ?_)
  rw [boxCompat_cup]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, fun t ht => (h1 t ht).symm, fun t ht htm => (h3 t ht htm).symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun t ht => (h2 t ht).symm, h1, fun t ht htm => (h3 t ht htm).symm⟩

/-- A cap on an inserted cup at the same place is a loop. -/
theorem compose_insBox_cup_capAt {K : Type*} [Field K] (δ : K) (p m : ℕ) (hp : p ≤ m) :
    compose δ (Finsupp.single (Diagram.cup.insBox p m hp) (1 : K))
        (Finsupp.single (Diagram.capAt p hp) 1) = Finsupp.single (Diagram.id m) δ := by
  rw [insBox_cup_eq_cupAt]
  exact compose_cupAt_capAt δ p hp

/-- A combination of diagrams with its numbers of points rewritten along equalities. -/
noncomputable def castLin {m n m' n' : ℕ} (hm : m = m') (hn : n = n') :
    (Diagram m n →₀ k) →ₗ[k] (Diagram m' n' →₀ k) :=
  Finsupp.lmapDomain k k (Diagram.cast hm hn)

/-- The combination of one diagram with its numbers of points rewritten. -/
theorem castLin_single {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (D : Diagram m n) (r : k) :
    castLin hm hn (Finsupp.single D r) = Finsupp.single (D.cast hm hn) r := by
  simp [castLin, Finsupp.lmapDomain_apply]

/-- Rewriting the numbers of points commutes with composition. -/
theorem compose_castLin (δ : k) {a b c a' b' c' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c')
    (x : Diagram a b →₀ k) (y : Diagram b c →₀ k) :
    compose δ (castLin ha hb x) (castLin hb hc y) = castLin ha hc (compose δ x y) := by
  subst ha hb hc
  have e : ∀ {u v : ℕ} (z : Diagram u v →₀ k), castLin rfl rfl z = z := fun z =>
    Finsupp.mapDomain_id
  rw [e, e, e]

/-- The insertion, linearly in the inserted box. -/
noncomputable def insBoxLin (p m : ℕ) (hp : p ≤ m) :
    (Diagram 0 j →₀ k) →ₗ[k] (Diagram m (m + j) →₀ k) :=
  Finsupp.lmapDomain k k (Diagram.insBox p m hp)

/-- The insertion of one box with a coefficient. -/
theorem insBoxLin_single (p m : ℕ) (hp : p ≤ m) (E : Diagram 0 j) (r : k) :
    insBoxLin p m hp (Finsupp.single E r) = Finsupp.single (E.insBox p m hp) r := by
  simp [insBoxLin, Finsupp.lmapDomain_apply]

/-- The insertion as a juxtaposition. -/
theorem insBoxLin_eq_castLin (p m : ℕ) (hp : p ≤ m) (x : Diagram 0 j →₀ k) :
    insBoxLin p m hp x = castLin (by omega) (by omega)
      (tensorLin (Finsupp.single (Diagram.id p) (1 : k))
        (tensorLin x (Finsupp.single (Diagram.id (m - p)) 1))) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single E r =>
    rw [insBoxLin_single, tensorLin_single_single, tensorLin_single_single, castLin_single,
      mul_one, one_mul]
    rfl

/-- The cap at a place as a juxtaposition. -/
theorem single_capAt_eq_castLin {p q m j : ℕ} (hp : p ≤ m) (hq : q ≤ j) :
    castLin (m' := m + j + 2) (n' := m + j) (by omega) (by omega)
        (tensorLin (Finsupp.single (Diagram.id p) (1 : k))
          (tensorLin (Finsupp.single (Diagram.capAt q hq) (1 : k))
            (Finsupp.single (Diagram.id (m - p)) 1))) =
      Finsupp.single (Diagram.capAt (p + q) (by omega : p + q ≤ m + j)) 1 := by
  have h := (isRel_id (k := k) p).tensor
    ((isRel_capAt (k := k) q j hq).tensor (isRel_id (k := k) (m - p)))
  rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one] at h ⊢
  rw [castLin_single]
  refine (isRel_single_cast _ _ h).ext (isRel_capAt _ _ _) fun X Y => ?_
  dsimp only
  constructor
  · rintro ⟨h1, ⟨h2, h3, h4⟩, h5⟩
    refine ⟨by simpa [Nat.add_assoc] using h2, fun t ht => ?_, fun t ht htm => ?_⟩
    · rcases lt_or_ge t p with g | g
      · exact h1 t g
      · have := h3 (t - p) (by omega)
        rwa [Nat.add_sub_cancel' g] at this
    · rcases lt_or_ge t (p + j) with g | g
      · have := h4 (t - p) (by omega) (by omega)
        rwa [show p + (t - p + 2) = t + 2 by omega, show p + (t - p) = t by omega] at this
      · have := h5 (t - (p + j)) (by omega)
        rwa [show p + (j + 2 + (t - (p + j))) = t + 2 by omega,
          show p + (j + (t - (p + j))) = t by omega] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun t ht => h2 t (by omega), ⟨by simpa [Nat.add_assoc] using h1, fun t ht => ?_,
      fun t ht htm => ?_⟩, fun t ht => ?_⟩
    · exact h2 (p + t) (by omega)
    · have := h3 (p + t) (by omega) (by omega)
      rwa [Nat.add_assoc] at this
    · have := h3 (p + (j + t)) (by omega) (by omega)
      rwa [show p + (j + t) + 2 = p + (j + 2 + t) by omega] at this

/-- A cap on an inserted box is a cap in the box. -/
theorem compose_insBoxLin_capAt (δ : k) {p q m j : ℕ} (hp : p ≤ m) (hq : q ≤ j)
    (x : Diagram 0 (j + 2) →₀ k) :
    compose δ (insBoxLin p m hp x)
        (Finsupp.single (Diagram.capAt (p + q) (by omega : p + q ≤ m + j)) 1) =
      insBoxLin p m hp (compose δ x (Finsupp.single (Diagram.capAt q hq) 1)) := by
  rw [insBoxLin_eq_castLin, insBoxLin_eq_castLin, ← single_capAt_eq_castLin hp hq]
  refine (compose_castLin δ (b' := m + j + 2) _ (by omega) _ _ _).trans ?_
  rw [compose_tensorLin, compose_tensorLin, compose_id_left, compose_id_left]

/-- Nested caps: the points `c + u` and `c + 2 * b - 1 - u` are joined for `u < b`. -/
theorem exists_nestedCaps (c : ℕ) : ∀ b n : ℕ, c ≤ n →
    ∃ C : Diagram (n + 2 * b) n, IsRel (Finsupp.single C (1 : k))
      (fun X Y => (∀ t < c, X t = Y t) ∧ (∀ u < b, X (c + u) = X (c + (2 * b - 1 - u))) ∧
        ∀ t, c ≤ t → t < n → X (t + 2 * b) = Y t) := by
  intro b
  induction b generalizing c with
  | zero =>
    intro n _
    refine ⟨Diagram.id n, (isRel_id n).congr fun X Y => ⟨fun h => ⟨fun t ht => h t (by omega),
      fun u hu => absurd hu (Nat.not_lt_zero u), fun t _ ht => h t ht⟩, fun h t ht => ?_⟩⟩
    rcases lt_or_ge t c with g | g
    · exact h.1 t g
    · exact h.2.2 t g ht
  | succ b ih =>
    intro n hn
    obtain ⟨C, hC⟩ := ih (c + 1) (n + 2) (by omega)
    let F : (ℕ → Bool) → (ℕ → Bool) → ℕ → Bool := fun X _ t =>
      if t < c + 1 then X t else X (t + 2 * b)
    have F1 : ∀ X Z t, t < c + 1 → F X Z t = X t := fun X Z t h => if_pos h
    have F2 : ∀ X Z t, c + 1 ≤ t → F X Z t = X (t + 2 * b) := fun X Z t h => if_neg (by omega)
    have h := IsRel.comp (1 : k) hC (isRel_capAt (k := k) c n hn) F (by
      rintro X Y Z ⟨h1, -, h3⟩ - i hi
      rcases lt_or_ge i (c + 1) with g | g
      · rw [F1 X Z i g, h1 i g]
      · rw [F2 X Z i g, h3 i g hi])
    rw [compose_single_single, one_pow, one_mul, one_mul] at h
    refine ⟨(C.comp (Diagram.capAt c hn)).cast (by omega) rfl,
      (isRel_single_cast _ _ h).congr fun X Z => ?_⟩
    -- the middle colours
    rw [F1 X Z c (by omega), F2 X Z (c + 1) le_rfl]
    constructor
    · rintro ⟨⟨-, h2, -⟩, h4, h5, h6⟩
      refine ⟨fun t ht => ?_, fun u hu => ?_, fun t ht htn => ?_⟩
      · rw [← h5 t ht, F1 X Z t (by omega)]
      · rcases u with _ | u
        · rw [show c + (2 * (b + 1) - 1 - 0) = c + 1 + 2 * b by omega]
          exact h4
        · rw [show c + (u + 1) = c + 1 + u by omega,
            show c + (2 * (b + 1) - 1 - (u + 1)) = c + 1 + (2 * b - 1 - u) by omega]
          exact h2 u (by omega)
      · rw [← h6 t ht htn, F2 X Z (t + 2) (by omega)]
        exact congrArg X (by omega)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun t ht => (F1 X Z t ht).symm, fun u hu => ?_,
        fun t ht _ => (F2 X Z t ht).symm⟩, ?_, fun t ht => ?_, fun t ht htn => ?_⟩
      · have := h2 (u + 1) (by omega)
        rwa [show c + (u + 1) = c + 1 + u by omega,
          show c + (2 * (b + 1) - 1 - (u + 1)) = c + 1 + (2 * b - 1 - u) by omega] at this
      · have := h2 0 (by omega)
        rwa [show c + (2 * (b + 1) - 1 - 0) = c + 1 + 2 * b by omega] at this
      · rw [F1 X Z t (by omega)]
        exact h1 t ht
      · rw [F2 X Z (t + 2) (by omega), ← h3 t ht htn]
        exact congrArg X (by omega)

/-- The left-right reflection of a diagram reverses the colourings. -/
theorem isRel_mirror {a b : ℕ} (D : Diagram a b) :
    IsRel (Finsupp.single (D.mirrorCast rfl rfl) (1 : k))
      (fun X Y => Compat D.1 (Sum.elim (colRestr a fun t => X (a - 1 - t))
        (colRestr b fun t => Y (b - 1 - t)))) := by
  refine (isRel_single _).congr fun X Y => ?_
  have h := colMatrix_mirrorCast Bool D.1 (colRestr a X) (colRestr b Y)
  have e1 : (fun i : Fin a => colRestr a X i.rev) = colRestr a (fun t => X (a - 1 - t)) := by
    funext i
    simp only [colRestr, Fin.val_rev]
    exact congrArg X (by omega)
  have e2 : (fun i : Fin b => colRestr b Y i.rev) = colRestr b (fun t => Y (b - 1 - t)) := by
    funext i
    simp only [colRestr, Fin.val_rev]
    exact congrArg Y (by omega)
  rw [e1, e2] at h
  unfold colMatrix wt at h
  constructor
  · intro hc
    by_contra hc'
    rw [if_pos (show Compat (TemperleyLiebB.mirrorCast rfl rfl D.1) _ from hc), if_neg hc'] at h
    exact absurd h (by decide)
  · intro hc
    by_contra hc'
    rw [if_neg (show ¬ Compat (TemperleyLiebB.mirrorCast rfl rfl D.1) _ from hc'), if_pos hc] at h
    exact absurd h (by decide)

end TemperleyLiebB
