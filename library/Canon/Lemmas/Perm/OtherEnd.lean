/-
The other end of a path made of two involutions.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation

/-!
# The other end of a path

Two involutions `e` and `σ` of a finite type join each point to at most two others, so their
orbits are paths and cycles.  When `P` is a set of stops, each fixed by `σ` and such that `σ`
preserves `P`, the path from a stop is followed by applying `e` and then `σ` until `e` lands in a
stop again.

* `PathEnd.walk`: one step along a path, `e` and then `σ`.
* `PathEnd.otherEnd`: the stop at which the path from a stop ends.
* `PathEnd.otherEnd_otherEnd`: following the path back gives the first stop.
* `PathEnd.eq_or_eq_otherEnd`: no other stop is joined to the two ends of a path.
* `PathEnd.colour_otherEnd`: a colouring that both involutions flip away from the stops differs at
  the two ends.
-/

namespace PathEnd

variable {α : Type*} (e σ : α → α) (P : α → Prop)

/-- One step along a path: `e` and then `σ`. -/
def walk (x : α) : α := σ (e x)

variable {e σ P}

/-- The path from the other end runs back along the same points. -/
theorem walk_back (he : Function.Involutive e) (hσ : Function.Involutive σ) (x : α) (n : ℕ) :
    ∀ j ≤ n, (walk e σ)^[j] (e ((walk e σ)^[n] x)) = e ((walk e σ)^[n - j] x) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
    rw [Function.iterate_succ_apply', ih (by omega), show n - (j + 1) = m by omega, hm,
      Function.iterate_succ_apply']
    simp only [walk, he _, hσ _]

variable [Fintype α]

/-- A path that begins at a stop comes to a stop: there is exactly one number of steps, less than
the number of points, after which `e` first lands in a stop. -/
theorem existsUnique_stop (he : Function.Involutive e) (hσ : Function.Involutive σ)
    (hfix : ∀ x, P x → σ x = x) {x : α} (hx : P x) :
    ∃! k : Fin (Fintype.card α), P (e ((walk e σ)^[k] x)) ∧
      ∀ j < k, ¬ P (e ((walk e σ)^[j] x)) := by
  classical
  have hinj : Function.Injective (walk e σ) := hσ.injective.comp he.injective
  have back : ∀ m, (walk e σ)^[m + 1] x = x → P (e ((walk e σ)^[m] x)) := fun m h => by
    rw [Function.iterate_succ_apply', walk] at h
    have h2 : σ (σ (e ((walk e σ)^[m] x))) = σ x := congrArg σ h
    rw [hσ, hfix x hx] at h2
    rw [h2]
    exact hx
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun k => (walk e σ)^[k] x
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (by omega)
  have hper : (walk e σ)^[b - a - 1 + 1] x = x := by
    rw [show b - a - 1 + 1 = b - a by omega]
    refine (hinj.iterate a) ?_
    rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]
    exact heq.symm
  have hex : ∃ k, P (e ((walk e σ)^[k] x)) := ⟨_, back _ hper⟩
  have hmin : ∀ j, j < Nat.find hex → ¬ P (e ((walk e σ)^[j] x)) := fun _ => Nat.find_min hex
  have hdist : ∀ m n, m < n → n ≤ Nat.find hex → (walk e σ)^[m] x ≠ (walk e σ)^[n] x := by
    intro m n hmn hn heq
    refine hmin (n - m - 1) (by omega) (back _ ((hinj.iterate m) ?_))
    rw [← Function.iterate_add_apply, show m + (n - m - 1 + 1) = n by omega]
    exact heq.symm
  have hlt : Nat.find hex < Fintype.card α := by
    have h := Fintype.card_le_of_injective
      (fun k : Fin (Nat.find hex + 1) => (walk e σ)^[k] x) fun m n h => by
      rcases lt_trichotomy (m : ℕ) n with hmn | hmn | hmn
      · exact absurd h (hdist _ _ hmn (by omega))
      · exact Fin.ext hmn
      · exact absurd h.symm (hdist _ _ hmn (by omega))
    simp only [Fintype.card_fin] at h
    omega
  refine ⟨⟨Nat.find hex, hlt⟩, ⟨Nat.find_spec hex, fun j hj => hmin j hj⟩, fun k hk => ?_⟩
  rcases lt_trichotomy (k : ℕ) (Nat.find hex) with h | h | h
  · exact absurd hk.1 (hmin _ h)
  · exact Fin.ext h
  · exact absurd (Nat.find_spec hex) (hk.2 ⟨Nat.find hex, hlt⟩ h)

variable [DecidablePred P]

/-- The number of steps, followed by one `e`, from a stop to the other end of its path. -/
def stopIndex (he : Function.Involutive e) (hσ : Function.Involutive σ)
    (hfix : ∀ x, P x → σ x = x) (x : {x // P x}) : Fin (Fintype.card α) :=
  Fintype.choose _ (existsUnique_stop he hσ hfix x.2)

/-- The number of steps is the least one after which `e` lands in a stop. -/
theorem stopIndex_spec (he : Function.Involutive e) (hσ : Function.Involutive σ)
    (hfix : ∀ x, P x → σ x = x) (x : {x // P x}) :
    P (e ((walk e σ)^[stopIndex he hσ hfix x] x)) ∧
      ∀ j < stopIndex he hσ hfix x, ¬ P (e ((walk e σ)^[j] x)) :=
  Fintype.choose_spec (fun k : Fin (Fintype.card α) => P (e ((walk e σ)^[k] x)) ∧
    ∀ j < k, ¬ P (e ((walk e σ)^[j] x))) (existsUnique_stop he hσ hfix x.2)

/-- The stop at which the path from a stop ends. -/
def otherEnd (he : Function.Involutive e) (hσ : Function.Involutive σ)
    (hfix : ∀ x, P x → σ x = x) (x : {x // P x}) : {x // P x} :=
  ⟨e ((walk e σ)^[stopIndex he hσ hfix x] x), (stopIndex_spec he hσ hfix x).1⟩

variable (he : Function.Involutive e) (hσ : Function.Involutive σ)
  (hfix : ∀ x, P x → σ x = x)
  (hP : ∀ x, P (σ x) ↔ P x)

include hP in
/-- Following the path back from the other end gives the first stop. -/
theorem otherEnd_otherEnd (x : {x // P x}) :
    otherEnd he hσ hfix (otherEnd he hσ hfix x) = x := by
  obtain ⟨hk, hmin⟩ := stopIndex_spec he hσ hfix x
  set k := stopIndex he hσ hfix x with hkdef
  have back := walk_back he hσ (x : α) k
  have hfind : stopIndex he hσ hfix (otherEnd he hσ hfix x) = k := by
    refine (existsUnique_stop he hσ hfix (otherEnd he hσ hfix x).2).unique
      (stopIndex_spec he hσ hfix _) ⟨?_, fun j hj => ?_⟩
    · show P (e ((walk e σ)^[k] (e ((walk e σ)^[k] x))))
      rw [back k le_rfl, Nat.sub_self, he]
      exact x.2
    · show ¬ P (e ((walk e σ)^[j] (e ((walk e σ)^[k] x))))
      obtain ⟨m, hm⟩ : ∃ m, (k : ℕ) - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [back j hj.le, he, hm, Function.iterate_succ_apply', walk, hP]
      exact hmin ⟨m, by omega⟩ (by show m < (k : ℕ); omega)
  refine Subtype.ext ?_
  show e ((walk e σ)^[stopIndex he hσ hfix (otherEnd he hσ hfix x)]
    (e ((walk e σ)^[k] x))) = x
  rw [hfind, back k le_rfl, Nat.sub_self, he]
  rfl

/-- A colouring that `e` flips everywhere and `σ` flips away from the stops takes different
values at the two ends of a path. -/
theorem colour_otherEnd (χ : α → Bool) (hχe : ∀ x, χ (e x) = !χ x)
    (hχσ : ∀ x, ¬ P x → χ (σ x) = !χ x) (x : {x // P x}) :
    χ (otherEnd he hσ hfix x) = !χ x := by
  obtain ⟨-, hmin⟩ := stopIndex_spec he hσ hfix x
  set k := stopIndex he hσ hfix x with hkdef
  have step : ∀ j ≤ (k : ℕ), χ ((walk e σ)^[j] (x : α)) = χ x := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', walk,
        hχσ _ (hmin ⟨j, by omega⟩ (by show j < (k : ℕ); omega)), hχe, ih (by omega), Bool.not_not]
  show χ (e ((walk e σ)^[k] (x : α))) = _
  rw [hχe, step k le_rfl]

omit [Fintype α] [DecidablePred P] in
/-- The points of a walk are joined to its first by single applications of the two involutions. -/
theorem eqvGen_iterate (x : α) (n : ℕ) :
    Relation.EqvGen (fun u v => e u = v ∨ σ u = v) x ((walk e σ)^[n] x) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans _ _ _ (.trans _ _ _ (.rel _ _ (.inl rfl)) (.rel _ _ (.inr rfl)))

/-- A stop is joined to the other end of its path. -/
theorem eqvGen_otherEnd (x : {x // P x}) :
    Relation.EqvGen (fun u v => e u = v ∨ σ u = v) (x : α) (otherEnd he hσ hfix x) :=
  .trans _ _ _ (eqvGen_iterate (x : α) _) (.rel _ _ (.inl rfl))

include hP in
/-- The only stops joined to a stop are itself and the other end of its path. -/
theorem eq_or_eq_otherEnd {x y : {x // P x}}
    (h : Relation.EqvGen (fun u v => e u = v ∨ σ u = v) (x : α) y) :
    y = x ∨ y = otherEnd he hσ hfix x := by
  obtain ⟨hk, hmin⟩ := stopIndex_spec he hσ hfix x
  set k := stopIndex he hσ hfix x with hkdef
  let S : α → Prop := fun u =>
    ∃ j ≤ (k : ℕ), u = (walk e σ)^[j] (x : α) ∨ u = e ((walk e σ)^[j] (x : α))
  have hSe : ∀ u, S u → S (e u) := fun u ⟨j, hj, hu⟩ => ⟨j, hj, by
    rcases hu with rfl | rfl
    · exact .inr rfl
    · exact .inl (he _)⟩
  have hSσ : ∀ u, S u → S (σ u) := by
    rintro u ⟨j, hj, rfl | rfl⟩
    · rcases j with _ | j
      · exact ⟨0, hj, .inl (by simp [hfix _ x.2])⟩
      · exact ⟨j, by omega, .inr (by rw [Function.iterate_succ_apply', walk, hσ])⟩
    · rcases hj.lt_or_eq with hj | rfl
      · exact ⟨j + 1, by omega, .inl (by rw [Function.iterate_succ_apply', walk])⟩
      · exact ⟨k, le_rfl, .inr (hfix _ hk)⟩
  have hS : ∀ u v, Relation.EqvGen (fun u v => e u = v ∨ σ u = v) u v → (S u ↔ S v) := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨hSe u, fun h => he u ▸ hSe _ h⟩
      · exact ⟨hSσ u, fun h => hσ u ▸ hSσ _ h⟩
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  obtain ⟨j, hj, hu⟩ := (hS _ _ h).1 ⟨0, Nat.zero_le _, .inl rfl⟩
  have hnot : ∀ i < (k : ℕ), ¬ P (e ((walk e σ)^[i] (x : α))) := fun i hi =>
    hmin ⟨i, by omega⟩ (by show i < (k : ℕ); omega)
  rcases hu with hu | hu
  · rcases j with _ | j
    · exact .inl (Subtype.ext hu)
    · refine absurd y.2 ?_
      rw [hu, Function.iterate_succ_apply', walk, hP]
      exact hnot j (by omega)
  · rcases hj.lt_or_eq with hj | rfl
    · exact absurd (hu ▸ y.2) (hnot j hj)
    · exact .inr (Subtype.ext hu)

end PathEnd
