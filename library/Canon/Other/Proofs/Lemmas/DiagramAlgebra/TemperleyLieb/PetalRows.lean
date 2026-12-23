import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing

/-!
# The points of a row of petals

A point of a row of petals is given by its petal, its side and its number in the bundle, in the
order of the row. A row of pairs of diagrams pairs such points bundle by bundle, and the nested
matching of the row joins the two sides of each petal.

## Main results

* `Canon.PlanarMatching.petalMatching_partner`
* `Canon.PlanarMatching.rowMap_petalNest`
-/

noncomputable section

open Function Sum

namespace Canon.PlanarMatching

/-- The point of a row of petals of given petal, side (`true` for the right one) and number. -/
def petalPlace : ∀ {g : ℕ} (a : Fin g → ℕ) (j : Fin g), Bool → Fin (a j) → Fin (petalSize a)
  | 0, _, j => j.elim0
  | _ + 1, a, j =>
    Fin.lastCases (motive := fun j => Bool → Fin (a j) → Fin (petalSize a))
      (fun s i => if s then Fin.natAdd _ i else Fin.castAdd _ (Fin.natAdd _ i))
      (fun j s i => Fin.castAdd _ (Fin.castAdd _ (petalPlace (fun j => a j.castSucc) j s i))) j

variable {g : ℕ}

theorem petalPlace_castSucc (a : Fin (g + 1) → ℕ) (j : Fin g) (s : Bool)
    (i : Fin (a j.castSucc)) :
    petalPlace a j.castSucc s i =
      Fin.castAdd _ (Fin.castAdd _ (petalPlace (fun j => a j.castSucc) j s i)) := by
  simp only [petalPlace]
  erw [Fin.lastCases_castSucc]

theorem petalPlace_last_false (a : Fin (g + 1) → ℕ) (i : Fin (a (Fin.last g))) :
    petalPlace a (Fin.last g) false i = Fin.castAdd _ (Fin.natAdd _ i) := by
  simp only [petalPlace]
  erw [Fin.lastCases_last]
  rfl

theorem petalPlace_last_true (a : Fin (g + 1) → ℕ) (i : Fin (a (Fin.last g))) :
    petalPlace a (Fin.last g) true i = Fin.natAdd _ i := by
  simp only [petalPlace]
  erw [Fin.lastCases_last]
  rfl

theorem val_petalPlace_castSucc (a : Fin (g + 1) → ℕ) (j : Fin g) (s : Bool)
    (i : Fin (a j.castSucc)) :
    (petalPlace a j.castSucc s i : ℕ) = petalPlace (fun j => a j.castSucc) j s i := by
  rw [petalPlace_castSucc]; rfl

theorem val_petalPlace_last_false (a : Fin (g + 1) → ℕ) (i : Fin (a (Fin.last g))) :
    (petalPlace a (Fin.last g) false i : ℕ) = petalSize (fun j => a j.castSucc) + i := by
  rw [petalPlace_last_false]; rfl

theorem val_petalPlace_last_true (a : Fin (g + 1) → ℕ) (i : Fin (a (Fin.last g))) :
    (petalPlace a (Fin.last g) true i : ℕ) =
      petalSize (fun j => a j.castSucc) + a (Fin.last g) + i := by
  rw [petalPlace_last_true]; rfl

/-- Every point of a row of petals lies in exactly one bundle. -/
theorem exists_petalPlace : ∀ {g : ℕ} (a : Fin g → ℕ) (r : Fin (petalSize a)),
    ∃ j s i, petalPlace a j s i = r
  | 0, _, r => r.elim0
  | g + 1, a, r => by
    induction r using Fin.addCases (m := petalSize (fun j => a j.castSucc) + a (Fin.last g)) with
    | left r =>
      induction r using Fin.addCases with
      | left r =>
        obtain ⟨j, s, i, rfl⟩ := exists_petalPlace (fun j => a j.castSucc) r
        exact ⟨j.castSucc, s, i, petalPlace_castSucc a j s i⟩
      | right i => exact ⟨Fin.last g, false, i, petalPlace_last_false a i⟩
    | right i => exact ⟨Fin.last g, true, i, petalPlace_last_true a i⟩

/-- The points of a row of petals are ordered by petal, side and number. -/
theorem petalPlace_lt : ∀ {g : ℕ} (a : Fin g → ℕ) {j j' : Fin g} {s s' : Bool} {i : Fin (a j)}
    {i' : Fin (a j')}, (j < j' ∨ j = j' ∧ (s < s' ∨ s = s' ∧ (i : ℕ) < i')) →
      petalPlace a j s i < petalPlace a j' s' i'
  | 0, _, j, _, _, _, _, _, _ => j.elim0
  | g + 1, a, j, j', s, s', i, i', h => by
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨rfl, h⟩ := h.resolve_left (Fin.le_last j').not_gt
      rw [Fin.lt_def]
      rcases s with _ | _ <;> rcases s' with _ | _ <;>
        simp [val_petalPlace_last_false, val_petalPlace_last_true, Bool.lt_iff] at h ⊢ <;> omega
    | cast j =>
      induction j' using Fin.lastCases with
      | last =>
        have := (petalPlace (fun j => a j.castSucc) j s i).isLt
        rw [Fin.lt_def]
        rcases s' with _ | _ <;>
          simp [val_petalPlace_last_false, val_petalPlace_last_true, val_petalPlace_castSucc] <;>
          omega
      | cast j' =>
        have := petalPlace_lt (fun j => a j.castSucc) (j := j) (j' := j') (s := s) (s' := s')
          (i := i) (i' := i') (by simpa using h)
        rw [Fin.lt_def] at this ⊢
        simpa [val_petalPlace_castSucc] using this

/-- The points of different petals, sides or numbers differ. -/
theorem petalPlace_injective (a : Fin g → ℕ) :
    Injective fun z : Σ j, Bool × Fin (a j) => petalPlace a z.1 z.2.1 z.2.2 := by
  rintro ⟨j, s, i⟩ ⟨j', s', i'⟩ h
  dsimp only at h
  rcases lt_trichotomy j j' with hj | rfl | hj
  · exact absurd h (petalPlace_lt a (.inl hj)).ne
  · rcases lt_trichotomy s s' with hs | rfl | hs
    · exact absurd h (petalPlace_lt a (.inr ⟨rfl, .inl hs⟩)).ne
    · rcases lt_trichotomy (i : ℕ) i' with hi | hi | hi
      · exact absurd h (petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).ne
      · rw [Fin.ext hi]
      · exact absurd h (petalPlace_lt a (.inr ⟨rfl, .inr ⟨rfl, hi⟩⟩)).ne'
    · exact absurd h (petalPlace_lt a (.inr ⟨rfl, .inl hs⟩)).ne'
  · exact absurd h (petalPlace_lt a (.inl hj)).ne'

/-- Equal points in one petal have the same side and number. -/
theorem petalPlace_inj (a : Fin g → ℕ) {j : Fin g} {s s' : Bool} {i i' : Fin (a j)}
    (h : petalPlace a j s i = petalPlace a j s' i') : s = s' ∧ i = i' := by
  simpa using petalPlace_injective a (a₁ := ⟨j, s, i⟩) (a₂ := ⟨j, s', i'⟩) h

/-- The petals, sides and numbers of the points of a row. -/
def petalEquiv (a : Fin g → ℕ) : (Σ j, Bool × Fin (a j)) ≃ Fin (petalSize a) :=
  Equiv.ofBijective _ ⟨petalPlace_injective a, fun r => by
    obtain ⟨j, s, i, h⟩ := exists_petalPlace a r
    exact ⟨⟨j, s, i⟩, h⟩⟩

@[simp] theorem petalEquiv_apply (a : Fin g → ℕ) (z : Σ j, Bool × Fin (a j)) :
    petalEquiv a z = petalPlace a z.1 z.2.1 z.2.2 := rfl

/-- A row of pairs of diagrams pairs the points of each bundle by its diagram. -/
theorem petalMatching_partner : ∀ {g : ℕ} {a b : Fin g → ℕ}
    (X : ∀ j, PlanarMatching (a j) (b j) × PlanarMatching (a j) (b j)) (j : Fin g) (s : Bool)
    (z : Fin (a j) ⊕ Fin (b j)),
    (petalMatching X).partner (z.map (petalPlace a j s) (petalPlace b j s)) =
      ((if s then (X j).2 else (X j).1).partner z).map (petalPlace a j s) (petalPlace b j s)
  | 0, _, _, _, j, _, _ => j.elim0
  | g + 1, a, b, X, j, s, z => by
    rw [petalMatching]
    induction j using Fin.lastCases with
    | last =>
      cases s
      · have hmap : ∀ z : Fin (a (Fin.last g)) ⊕ Fin (b (Fin.last g)),
            z.map (petalPlace a (Fin.last g) false) (petalPlace b (Fin.last g) false) =
              tensorEquiv _ _ (a (Fin.last g)) (b (Fin.last g))
                (inl (tensorEquiv (petalSize fun j => a j.castSucc)
                  (petalSize fun j => b j.castSucc) _ _ (inr z))) := by
          rintro (i | i) <;> simp [petalPlace_last_false, tensorEquiv] <;> rfl
        rw [hmap, hmap]
        refine (tensor_partner _ _ _).trans ?_
        rw [Sum.map_inl, tensor_partner, Sum.map_inr]
        rfl
      · have hmap : ∀ z : Fin (a (Fin.last g)) ⊕ Fin (b (Fin.last g)),
            z.map (petalPlace a (Fin.last g) true) (petalPlace b (Fin.last g) true) =
              tensorEquiv ((petalSize fun j => a j.castSucc) + a (Fin.last g))
                ((petalSize fun j => b j.castSucc) + b (Fin.last g)) _ _ (inr z) := by
          rintro (i | i) <;> simp [petalPlace_last_true, tensorEquiv] <;> rfl
        rw [hmap, hmap]
        refine (tensor_partner _ _ _).trans ?_
        rfl
    | cast j =>
      have hmap : ∀ z : Fin (a j.castSucc) ⊕ Fin (b j.castSucc),
          z.map (petalPlace a j.castSucc s) (petalPlace b j.castSucc s) =
            tensorEquiv _ _ (a (Fin.last g)) (b (Fin.last g))
              (inl (tensorEquiv _ _ (a (Fin.last g)) (b (Fin.last g))
                (inl (z.map (petalPlace (fun j => a j.castSucc) j s)
                  (petalPlace (fun j => b j.castSucc) j s))))) := by
        rintro (i | i) <;> simp [petalPlace_castSucc, tensorEquiv] <;> rfl
      rw [hmap, hmap]
      refine (tensor_partner _ _ _).trans ?_
      rw [Sum.map_inl, tensor_partner, Sum.map_inl,
        petalMatching_partner (fun j => X j.castSucc) j s z]

/-- The nested matching of a row of petals. -/
def petalNest : ∀ {g : ℕ} (a : Fin g → ℕ), PlanarMatching 0 (petalSize a)
  | 0, _ => PlanarMatching.id 0
  | g + 1, a =>
    ((petalNest fun j => a j.castSucc).tensor (nestedCup (a (Fin.last g)))).cast rfl
      (add_assoc _ _ _).symm

/-- The nested matching joins each strand of a petal to the opposite one on the other side. -/
theorem rowMap_petalNest : ∀ {g : ℕ} (a : Fin g → ℕ) (j : Fin g) (s : Bool) (i : Fin (a j)),
    rowMap (petalNest a) (petalPlace a j s i) = petalPlace a j (!s) i.rev
  | 0, _, j, _, _ => j.elim0
  | g + 1, a, j, s, i => by
    set m := a (Fin.last g) with hm
    set n := petalSize fun j => a j.castSucc with hn
    have h : ∀ r : Fin (n + (m + m)), rowMap (petalNest a) (Fin.cast (add_assoc n m m).symm r) =
        Fin.cast (add_assoc n m m).symm
          (rowMap ((petalNest fun j => a j.castSucc).tensor (nestedCup m)) r) := fun r => by
      apply Sum.inr_injective (α := Fin 0)
      rw [← partner_inr_eq]
      refine (cast_partner rfl (add_assoc n m m).symm _ (inr r)).trans ?_
      rw [partner_inr_eq]
      rfl
    have hl : ∀ r : Fin n, rowMap ((petalNest fun j => a j.castSucc).tensor (nestedCup m))
        (Fin.castAdd (m + m) r) =
          Fin.castAdd (m + m) (rowMap (petalNest fun j => a j.castSucc) r) := fun r => by
      apply Sum.inr_injective (α := Fin 0)
      rw [← partner_inr_eq]
      refine (tensor_partner _ _ (inl (inr r))).trans ?_
      rw [Sum.map_inl, partner_inr_eq]
      rfl
    have hr : ∀ r : Fin (m + m), rowMap ((petalNest fun j => a j.castSucc).tensor (nestedCup m))
        (Fin.natAdd n r) = Fin.natAdd n r.rev := fun r => by
      apply Sum.inr_injective (α := Fin 0)
      rw [← partner_inr_eq]
      exact tensor_partner _ _ (inr (inr r))
    induction j using Fin.lastCases with
    | last =>
      cases s
      · have e : petalPlace a (Fin.last g) false i =
            Fin.cast (add_assoc n m m).symm (Fin.natAdd n (Fin.castAdd m i)) :=
          Fin.ext (by simp [val_petalPlace_last_false, hn])
        refine ((congrArg _ e).trans (h _)).trans ?_
        rw [hr]
        refine Fin.ext ?_
        simp [val_petalPlace_last_true, hn, hm, Fin.val_rev]
        omega
      · have e : petalPlace a (Fin.last g) true i =
            Fin.cast (add_assoc n m m).symm (Fin.natAdd n (Fin.natAdd m i)) :=
          Fin.ext (by simp [val_petalPlace_last_true, hn, hm]; omega)
        refine ((congrArg _ e).trans (h _)).trans ?_
        rw [hr]
        refine Fin.ext ?_
        simp [val_petalPlace_last_false, hn, hm, Fin.val_rev]
        omega
    | cast j =>
      have e : petalPlace a j.castSucc s i = Fin.cast (add_assoc n m m).symm
          (Fin.castAdd (m + m) (petalPlace (fun j => a j.castSucc) j s i)) :=
        Fin.ext (by simp [val_petalPlace_castSucc])
      refine ((congrArg _ e).trans (h _)).trans ?_
      rw [hl, rowMap_petalNest]
      exact Fin.ext (by simp [val_petalPlace_castSucc])

end Canon.PlanarMatching

end
