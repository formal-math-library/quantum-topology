import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordIsotopy
import Canon.Lyubashenko.Proofs.Contraction.Relabel

/-!
# Diagrams with one label doubled

The strands with a marked label become two parallel strands, an upward one the strand `A` with the
strand `U` on its right.  The two ends of an arc of the doubled word are copies of the two ends
of an arc of the word.

## Main definitions

* `Lyubashenko.Contraction.doubleLine`, `Lyubashenko.Contraction.doubleWord`

## Main results

* `Lyubashenko.Contraction.fit_double`: a fitting line stays fitting when it is doubled.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe w w'

variable {κ : Type w} {κ' : Type w'} {δ : Type w} {δ' : Type w'} (A U : δ → κ)

/-- An marked strand becomes two parallel ones, in opposite order for a downward end. -/
def doubleEnd : TangleEnd (δ ⊕ κ) → List (TangleEnd κ)
  | (.inl x, true) => [(A x, true), (U x, true)]
  | (.inl x, false) => [(U x, false), (A x, false)]
  | (.inr c, d) => [(c, d)]

/-- A line with the marked ends doubled. -/
abbrev doubleLine (R : List (TangleEnd (δ ⊕ κ))) : List (TangleEnd κ) :=
  R.flatMap (doubleEnd A U)

theorem doubleEnd_flip (a : TangleEnd (δ ⊕ κ)) :
    doubleEnd A U a.flip = dualEnds (doubleEnd A U a) := by
  obtain ⟨x | c, _ | _⟩ := a <;> rfl

/-- A slice with the marked strands doubled. -/
def doubleSlice : Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)) → List (Slice κ (NoCoupon κ))
  | ⟨l, .crossing a b o, r⟩ => (braidWord o (doubleEnd A U a) (doubleEnd A U b)).map
      (Slice.whisker · (doubleLine A U l) (doubleLine A U r))
  | ⟨l, .cup a, r⟩ => (cupsWord (doubleEnd A U a)).map
      (Slice.whisker · (doubleLine A U l) (doubleLine A U r))
  | ⟨l, .cap a, r⟩ => (capsWord (doubleEnd A U a)).map
      (Slice.whisker · (doubleLine A U l) (doubleLine A U r))
  | ⟨_, .coupon box, _⟩ => nomatch box

/-- A word with the marked strands doubled. -/
def doubleWord (w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))) :
    List (Slice κ (NoCoupon κ)) :=
  w.flatMap (doubleSlice A U)

theorem doubleWord_cons (x : Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))
    (w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))) :
    doubleWord A U (x :: w) = doubleSlice A U x ++ doubleWord A U w :=
  rfl

theorem isPath_doubleWord : ∀ {w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))}
    {S T : List (TangleEnd (δ ⊕ κ))}, IsPath S w T →
      IsPath (doubleLine A U S) (doubleWord A U w) (doubleLine A U T)
  | [], _, _, h => by obtain rfl := h; rfl
  | ⟨l, x, r⟩ :: w, _, T, ⟨rfl, h⟩ => by
    refine IsPath.append ?_ (isPath_doubleWord h)
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      simpa [doubleSlice, Slice.src, Slice.tgt, Generator.src, Generator.tgt, doubleLine] using
        (isPath_braidWord (Coupon := NoCoupon κ) o (doubleEnd A U a) (doubleEnd A U b)).whisker
          (doubleLine A U l) (doubleLine A U r)
    | cup a =>
      simpa [doubleSlice, Slice.src, Slice.tgt, Generator.src, Generator.tgt, doubleLine,
        doubleEnd_flip] using (isPath_cupsWord (Coupon := NoCoupon κ) (doubleEnd A U a)).whisker
          (doubleLine A U l) (doubleLine A U r)
    | cap a =>
      simpa [doubleSlice, Slice.src, Slice.tgt, Generator.src, Generator.tgt, doubleLine,
        doubleEnd_flip] using (isPath_capsWord (Coupon := NoCoupon κ) (doubleEnd A U a)).whisker
          (doubleLine A U l) (doubleLine A U r)

theorem doubleEnd_map (g : κ → κ') (h : δ → δ') {A' U' : δ' → κ'} (hA : ∀ x, A' (h x) = g (A x))
    (hU : ∀ x, U' (h x) = g (U x)) (a : TangleEnd (δ ⊕ κ)) :
    doubleEnd A' U' (Prod.map (Sum.map h g) _root_.id a) =
      (doubleEnd A U a).map (Prod.map g _root_.id) := by
  obtain ⟨x | c, _ | _⟩ := a <;> simp [doubleEnd, hA, hU]

theorem doubleLine_map (g : κ → κ') (h : δ → δ') {A' U' : δ' → κ'} (hA : ∀ x, A' (h x) = g (A x))
    (hU : ∀ x, U' (h x) = g (U x)) (R : List (TangleEnd (δ ⊕ κ))) :
    doubleLine A' U' (R.map (Prod.map (Sum.map h g) _root_.id)) =
      (doubleLine A U R).map (Prod.map g _root_.id) := by
  simp [doubleLine, List.flatMap_map, List.map_flatMap, doubleEnd_map A U g h hA hU]

/-- The events of a doubled word see only where the doubled strands are. -/
theorem evs_doubleWord_map (g : κ → κ') (h : δ → δ') {A' U' : δ' → κ'}
    (hA : ∀ x, A' (h x) = g (A x)) (hU : ∀ x, U' (h x) = g (U x)) :
    ∀ w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ))),
      evs (doubleWord A' U'
        (w.map (Slice.colourStrands (Coupon := NoCoupon (δ' ⊕ κ')) (Sum.map h g)))) =
          evs (doubleWord A U w)
  | [] => rfl
  | ⟨l, x, r⟩ :: w => by
    rw [List.map_cons, doubleWord_cons, doubleWord_cons, evs_append, evs_append,
      evs_doubleWord_map g h hA hU w]
    refine congrArg (· ++ _) ?_
    cases x with
    | coupon box => exact nomatch box
    | crossing a b o =>
      simp only [Slice.colourStrands, Generator.colourStrands, doubleSlice, doubleEnd_map A U g h hA hU,
        doubleLine_map A U g h hA hU]
      obtain ⟨x | a, _ | _⟩ := a <;> obtain ⟨y | b, _ | _⟩ := b <;>
        simp [doubleEnd, evs, evOf, braidWord, passRight, Slice.whisker]
    | cup a =>
      simp only [Slice.colourStrands, Generator.colourStrands, doubleSlice, doubleEnd_map A U g h hA hU,
        doubleLine_map A U g h hA hU]
      obtain ⟨x | a, _ | _⟩ := a <;> simp [doubleEnd, evs, evOf, cupsWord, Slice.whisker]
    | cap a =>
      simp only [Slice.colourStrands, Generator.colourStrands, doubleSlice, doubleEnd_map A U g h hA hU,
        doubleLine_map A U g h hA hU]
      obtain ⟨x | a, _ | _⟩ := a <;> simp [doubleEnd, evs, evOf, capsWord, Slice.whisker]

/-- On the line of a doubled word with refined labels the ends of each arc still fit. -/
theorem fit_double {w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))}
    {S : List (TangleEnd (δ ⊕ κ))} (h : IsPath S w []) {π : κ' → κ} {ρ : δ' → δ}
    {A' U' : δ' → κ'} (hA : ∀ x, A (ρ x) = π (A' x)) (hU : ∀ x, U (ρ x) = π (U' x))
    {σ : κ → κ'} (hσ : ∀ x, π (σ x) = x) {τ : δ → δ'} (hτ : ∀ x, ρ (τ x) = x)
    {R : List (TangleEnd (δ' ⊕ κ'))} (hR : R.map (relabelEnd (Sum.map ρ π)) = S)
    (hf : Fit (mate (evs w)) R) :
    Fit (mate (evs (doubleWord A U w))) (doubleLine A' U' R) := by
  obtain ⟨w', hp, rfl⟩ := exists_relabel (Sum.map ρ π) (σ := Sum.map τ σ)
    (fun x => by cases x <;> simp [hσ, hτ]) h hR hf
  rw [evs_doubleWord_map A' U' π ρ hA hU w']
  exact fit_evs (isPath_doubleWord A' U' hp)

section Arc

variable {w : List (Slice (δ ⊕ κ) (NoCoupon (δ ⊕ κ)))} {l r : List (TangleEnd (δ ⊕ κ))}
  {a : TangleEnd (δ ⊕ κ)}

/-- A label with two flags: the copy of a doubled strand, and whether it is on the marked arc. -/
abbrev flagLabel (b : Bool) : δ ⊕ κ → (δ × Bool) ⊕ (κ × Bool × Bool) :=
  Sum.map (·, b) (·, true, b)

/-- The marked arc through an end: its own label keeps the flag, the others lose it. -/
theorem exists_fit_flags (h : IsPath (l ++ a :: a.flip :: r) w []) :
    ∃ (L R : List (TangleEnd ((δ × Bool) ⊕ (κ × Bool × Bool)))) (b : Bool),
      Fit (mate (evs (doubleWord A U w)))
        (doubleLine (fun x => (A x.1, true, x.2)) (fun x => (U x.1, false, x.2))
          (L ++ (flagLabel true a.1, a.2) :: (flagLabel b a.1, !a.2) :: R)) ∧
      L.length = l.length ∧
      L.map (relabelEnd (Sum.map Prod.fst Prod.fst)) = l ∧
      (b = true ↔ mate (evs w) l.length = l.length + 1) ∧
      (mate (evs w) l.length = l.length + 1 →
        ∀ e ∈ L ++ R, e.1 = flagLabel false (Sum.map Prod.fst Prod.fst e.1)) := by
  obtain ⟨x, d⟩ := a
  set i := l.length with hi
  set m := mate (evs w) with hm
  have hM := (valid_evs h).mate
  let f : TangleEnd (δ ⊕ κ) → ℕ → TangleEnd ((δ × Bool) ⊕ (κ × Bool × Bool)) := fun e n =>
    (flagLabel (decide (n = i ∨ n = m i)) e.1, e.2)
  let R₀ := (l ++ (x, d) :: (x, !d) :: r).mapIdx fun n e => f e n
  have hlen : R₀.length = (l ++ (x, d) :: (x, !d) :: r).length := List.length_mapIdx
  have hget : ∀ n, R₀[n]? = (l ++ (x, d) :: (x, !d) :: r)[n]?.map (f · n) := fun n =>
    List.getElem?_mapIdx
  have hS : R₀.map (relabelEnd (Sum.map Prod.fst Prod.fst)) = l ++ (x, d) :: (x, !d) :: r := by
    refine List.ext_getElem? fun n => ?_
    rw [List.getElem?_map, hget, Option.map_map]
    rcases (l ++ (x, d) :: (x, !d) :: r)[n]? with _ | ⟨_ | _, _⟩ <;> rfl
  have hfit : Fit m R₀ := by
    intro n hn
    rw [hlen] at hn
    have e : (l ++ (x, d) :: (x, !d) :: r)[m n]?.map Prod.fst =
        (l ++ (x, d) :: (x, !d) :: r)[n]?.map Prod.fst := fit_evs h n hn
    rw [hget, hget, Option.map_map, Option.map_map]
    rw [show (Prod.fst ∘ fun e => f e (m n)) =
        (flagLabel (decide (m n = i ∨ m n = m i))) ∘ Prod.fst from rfl,
      show (Prod.fst ∘ fun e => f e n) =
        (flagLabel (decide (n = i ∨ n = m i))) ∘ Prod.fst from rfl,
      ← Option.map_map, ← Option.map_map, e]
    have h₀ : (m n = i ∨ m n = m i) ↔ (n = i ∨ n = m i) := by
      have hn' : m (m n) = n := hM.inv n (by simpa using hn)
      have hi' : m (m i) = i := hM.inv i (by simp [hi])
      constructor
      · rintro (e | e)
        · exact Or.inr (by rw [← e]; exact hn'.symm)
        · exact Or.inl (by rw [← hn']; rw [e]; exact hi')
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl hi'
    simp [h₀]
  have hne : m i ≠ i := hM.ne (by simp [hi])
  refine ⟨R₀.take i, R₀.drop (i + 2), decide (m i = i + 1), ?_,
    by simp [hlen, hi], ?_, by simp, fun hc => ?_⟩
  · have e : R₀ = R₀.take i ++ (flagLabel true x, d) ::
        (flagLabel (decide (m i = i + 1)) x, !d) :: R₀.drop (i + 2) := by
      have h0 : R₀[i]? = some (flagLabel true x, d) := by
        rw [hget, hi, List.getElem?_append_right le_rfl]
        simp [f, hi]
      have h1 : R₀[i + 1]? = some (flagLabel (decide (m i = i + 1)) x, !d) := by
        rw [hget, hi, List.getElem?_append_right (by omega)]
        simp [f, hi, eq_comm]
      obtain ⟨a0, b0⟩ := List.getElem?_eq_some_iff.1 h0
      obtain ⟨a1, b1⟩ := List.getElem?_eq_some_iff.1 h1
      conv_lhs => rw [← List.take_append_drop i R₀, List.drop_eq_getElem_cons a0,
        List.drop_eq_getElem_cons a1, b0, b1]
    show Fit _ (doubleLine _ _ (R₀.take i ++ (flagLabel true x, d) ::
      (flagLabel (decide (m i = i + 1)) x, !d) :: R₀.drop (i + 2)))
    rw [← e]
    exact fit_double A U h (π := Prod.fst) (ρ := Prod.fst) (fun _ => rfl) (fun _ => rfl)
      (σ := (·, true, true)) (fun _ => rfl) (τ := (·, true)) (fun _ => rfl) hS hfit
  · rw [List.map_take, hS, hi, List.take_left]
  · intro e he
    have key : ∀ n, n ≠ i → n ≠ i + 1 → R₀[n]? = some e →
        e.1 = flagLabel false (Sum.map Prod.fst Prod.fst e.1) := by
      intro n h0 h1 hn
      rw [hget] at hn
      obtain ⟨e', -, rfl⟩ := Option.map_eq_some_iff.1 hn
      obtain ⟨_ | _, _⟩ := e' <;> simp [f, hc, h0, h1]
    rcases List.mem_append.1 he with he | he
    · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
      simp only [List.length_take] at hn
      exact key n (by omega) (by omega) (by simp [List.getElem_take])
    · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 he
      exact key (i + 2 + n) (by omega) (by omega) (by simp [List.getElem_drop])

theorem length_doubleLine_eq {δ'' κ'' : Type w} {A'' U'' : δ'' → κ''}
    {π : δ'' ⊕ κ'' → δ ⊕ κ} (hπ : ∀ e, (π e).isLeft = e.isLeft)
    {L : List (TangleEnd (δ'' ⊕ κ''))} (hL : L.map (relabelEnd π) = l) :
    (doubleLine A'' U'' L).length = (doubleLine A U l).length := by
  subst hL
  induction L with
  | nil => rfl
  | cons e L ih =>
    simp only [doubleLine, List.map_cons, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]
    refine congrArg (· + _) ?_
    obtain ⟨e, d⟩ := e
    show (doubleEnd A'' U'' (e, d)).length = (doubleEnd A U (π e, d)).length
    have := hπ e
    revert this
    generalize π e = q
    rcases e with x | c <;> rcases q with y | z <;> cases d <;> simp [doubleEnd]

/-- A minimum of a plain label closes an arc after doubling exactly if it does before. -/
theorem mate_doubleWord_eq_succ (h : IsPath (l ++ a :: a.flip :: r) w []) {c : κ}
    (ha : a.1 = .inr c) :
    mate (evs (doubleWord A U w)) (doubleLine A U l).length = (doubleLine A U l).length + 1 ↔
      mate (evs w) l.length = l.length + 1 := by
  obtain ⟨L, R, b, hfit, -, hL, hb, hothers⟩ := exists_fit_flags A U h
  obtain ⟨x, d⟩ := a
  obtain rfl : x = .inr c := ha
  have hV := (valid_evs (isPath_doubleWord A U h)).mate
  set m := mate (evs (doubleWord A U w))
  have hp : (doubleLine A U l).length <
      ((doubleLine A U (l ++ (Sum.inr c, d) :: TangleEnd.flip (Sum.inr c, d) :: r)).map
        Prod.snd).length := by
    simp [doubleLine, doubleEnd, TangleEnd.flip]
  have hne := hV.ne hp
  rw [← length_doubleLine_eq A U (π := Sum.map Prod.fst Prod.fst)
    (A'' := fun x : δ × Bool => (A x.1, true, x.2)) (U'' := fun x => (U x.1, false, x.2))
    (fun e => by cases e <;> rfl) hL] at hne ⊢
  set A' : δ × Bool → κ × Bool × Bool := fun x => (A x.1, true, x.2)
  set U' : δ × Bool → κ × Bool × Bool := fun x => (U x.1, false, x.2)
  set p := (doubleLine A' U' L).length with hp'
  have e := hfit p (by simp [doubleLine, doubleEnd, p])
  simp only [doubleLine, List.flatMap_append, List.flatMap_cons, doubleEnd, flagLabel,
    Sum.map_inr, List.singleton_append] at e
  rw [List.getElem?_append_right (le_refl p)] at e
  simp only [hp', doubleLine, Nat.sub_self, List.getElem?_cons_zero, Option.map_some] at e
  constructor
  · intro hc
    simp only [p, doubleLine] at hc
    rw [hc, List.getElem?_append_right (by omega)] at e
    simp only [Nat.add_sub_cancel_left, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at e
    exact hb.1 e
  · intro hc
    by_contra hcon
    obtain ⟨y, hy, hy'⟩ := Option.map_eq_some_iff.1 e
    have hothers' : ∀ z ∈ doubleLine A' U' L ++ doubleLine A' U' R, z.1.2.2 = false := by
      intro z hz
      rw [doubleLine, doubleLine, ← List.flatMap_append] at hz
      obtain ⟨⟨q, qd⟩, hq, hz⟩ := List.mem_flatMap.1 hz
      have := hothers hc _ hq
      rcases q with ⟨u, ub⟩ | ⟨u, u1, u2⟩ <;> cases qd <;>
        simp_all [doubleEnd, flagLabel, A', U'] <;> rcases hz with rfl | rfl <;> simp_all
    have hmem : y ∈ doubleLine A' U' L ++ doubleLine A' U' R := by
      rcases Nat.lt_or_ge (m p) p with hlt | hge
      · rw [List.getElem?_append_left hlt] at hy
        exact List.mem_append_left _ (List.mem_of_getElem? hy)
      · change m p ≠ p at hne
        change ¬ m p = p + 1 at hcon
        change p ≤ m p at hge
        obtain ⟨k, hk⟩ : ∃ k, m p = p + (k + 2) := ⟨m p - p - 2, by omega⟩
        rw [hk, List.getElem?_append_right (Nat.le_add_right p (k + 2)),
          Nat.add_sub_cancel_left] at hy
        exact List.mem_append_right _ (List.mem_of_getElem? hy)
    simpa [hy'] using hothers' y hmem

/-- A minimum of a marked strand that continues an arc gives two that continue arcs. -/
theorem mate_doubleWord_inl (h : IsPath (l ++ a :: a.flip :: r) w []) {x : δ}
    (ha : a.1 = .inl x) (hd : a.2 = true) (hc : mate (evs w) l.length ≠ l.length + 1) :
    mate (evs (doubleWord A U w)) ((doubleLine A U l).length + 1) ≠
        (doubleLine A U l).length + 2 ∧
      mate (.cup ((doubleLine A U l).length + 1) true :: evs (doubleWord A U w))
        (doubleLine A U l).length ≠ (doubleLine A U l).length + 1 := by
  obtain ⟨L, R, b, hfit, -, hL, hb, -⟩ := exists_fit_flags A U h
  obtain ⟨y, d⟩ := a
  obtain rfl : y = .inl x := ha
  obtain rfl : d = true := hd
  obtain rfl : b = false := by simpa using mt hb.1 hc
  rw [← length_doubleLine_eq A U (π := Sum.map Prod.fst Prod.fst)
    (A'' := fun x : δ × Bool => (A x.1, true, x.2)) (U'' := fun x => (U x.1, false, x.2))
    (fun e => by cases e <;> rfl) hL]
  set A' : δ × Bool → κ × Bool × Bool := fun x => (A x.1, true, x.2)
  set U' : δ × Bool → κ × Bool × Bool := fun x => (U x.1, false, x.2)
  set p := (doubleLine A' U' L).length
  set m := mate (evs (doubleWord A U w))
  have hget : ∀ k, (doubleLine A' U' (L ++ (flagLabel true (Sum.inl x : δ ⊕ κ), true) ::
      (flagLabel false (Sum.inl x : δ ⊕ κ), !true) :: R))[p + k]?.map Prod.fst =
      ([(A x, true, true), (U x, false, true), (U x, false, false), (A x, true, false)] ++
        (doubleLine A' U' R).map Prod.fst)[k]? := by
    intro k
    rw [← List.getElem?_map, doubleLine, List.flatMap_append, List.map_append,
      List.getElem?_append_right (by simp [p])]
    simp [doubleEnd, flagLabel, A', U', p]
  have e0 := hfit (p + 0) (by simp [doubleLine, doubleEnd, p])
  have e1 := hfit (p + 1) (by simp [doubleLine, doubleEnd, p])
  rw [hget] at e0 e1
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [show m (p + 1) = p + 2 from e, hget] at e1
    simp at e1
  · have n1 : m p ≠ p + 1 := fun e' => by
      rw [show m (p + 0) = p + 1 from e', hget] at e0; simp at e0
    have n2 : m p ≠ p + 2 := fun e' => by
      rw [show m (p + 0) = p + 2 from e', hget] at e0; simp at e0
    have hj : mate (.cup (p + 1) true :: evs (doubleWord A U w)) p = del2 (p + 1) (m p) := by
      have hp : ins2 (p + 1) p = p := by simp [ins2]
      rw [mate_cup, hp]
      simp only [m] at n1 n2
      simp [Contraction.jump, m, n1, n2]
    rw [hj] at e
    have n3 : m p = p + 3 := by unfold del2 at e; split_ifs at e <;> omega
    rw [show m (p + 0) = p + 3 from n3, hget] at e0
    simp at e0

end Arc

end Lyubashenko.Contraction
