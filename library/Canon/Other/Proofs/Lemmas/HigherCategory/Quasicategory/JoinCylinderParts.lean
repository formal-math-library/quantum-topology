import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.JoinCylinder

/-!
# Parts of the nerve of the cylinder

The chains in the upper levels, those avoiding level `0` and those missing a value of the chain.
Chains outside them pair by insertion.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.JoinCylinder

variable (J : Type) [SmallCategory J] (n : ℕ)

/-- A simplex of the nerve as a chain. -/
abbrev chainOf {C : Type} [SmallCategory C] {k : SimplexCategoryᵒᵖ} (x : (nerve C).obj k) :
    ComposableArrows C k.unop.len :=
  x

/-- The chains in the upper levels. -/
def topChains : (nerve (Cyl J n)).Subcomplex where
  obj _ := {x | ∀ l, isTop J n ((chainOf x).obj l)}
  map g _ hx l := hx (g.unop.toOrderHom l)

/-- The chains avoiding level `0`. -/
def lowChains : (nerve (Cyl J n)).Subcomplex where
  obj _ := {x | ∀ l a, (chainOf x).obj l ≠ Sum.inl (a, 0)}
  map g _ hx l := hx (g.unop.toOrderHom l)

/-- The chains missing a value of the chain. -/
def missChains : (nerve (Cyl J n)).Subcomplex where
  obj _ := {x | ∃ i, ∀ l, coord.obj ((chainOf x).obj l) ≠ i}
  map g _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩

/-- The chains missing a value of the chain outside level `0`. -/
def missLowChains : (nerve (Cyl J n)).Subcomplex where
  obj _ := {x | ∃ i, ∀ l, (∀ a, (chainOf x).obj l ≠ Sum.inl (a, 0)) →
    coord.obj ((chainOf x).obj l) ≠ i}
  map g _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩

/-- The parts on which the first stage is given. -/
def firstParts : Fin 3 → (nerve (Cyl J n)).Subcomplex
  | 0 => topChains J n
  | 1 => lowChains J n
  | 2 => missChains J n

/-- The parts on which the second stage is given. -/
def secondParts : Fin 3 → (nerve (Cyl J n)).Subcomplex
  | 0 => topChains J n
  | 1 => lowChains J n
  | 2 => missLowChains J n

variable {J n}

theorem not_isTop_of_bot {z : Cyl J n} (h : Bot z) : ¬ isTop J n z := by
  cases z <;> simp_all [Bot, isTop]

theorem bot_of_not_isTop {z : Cyl J n} (h : ¬ isTop J n z) : Bot z := by
  cases z <;> simp_all [Bot, isTop]

theorem ne_level₀_of_bot {z : Cyl J n} (h : Bot z) (a : J × Fin (n + 1)) :
    z ≠ Sum.inl (a, 0) := by
  rintro rfl
  simp [Bot] at h

theorem notMem_iSup {P : Fin 3 → (nerve (Cyl J n)).Subcomplex} {k : SimplexCategoryᵒᵖ}
    {x : (nerve (Cyl J n)).obj k} :
    x ∉ (⨆ i, P i : (nerve (Cyl J n)).Subcomplex).obj k ↔ ∀ i, x ∉ (P i).obj k := by
  simp

theorem exists_bot_level₀ {k : ℕ} {x : (nerve (Cyl J n)) _⦋k⦌}
    (h₁ : x ∉ (topChains J n).obj _) (h₂ : x ∉ (lowChains J n).obj _) :
    (∃ l, Bot (x.obj l)) ∧ ∃ l a, x.obj l = .inl (a, 0) := by
  obtain ⟨l, hl⟩ := not_forall.1 h₁
  obtain ⟨l', hl'⟩ := not_forall.1 h₂
  obtain ⟨a, ha⟩ := not_forall_not.1 hl'
  exact ⟨⟨l, bot_of_not_isTop hl⟩, l', a, ha⟩

section

variable {k : ℕ} {x : (nerve (Cyl J n)) _⦋k + 1⦌} {p l : Fin (k + 2)}

theorem omit_top (hl : Bot (x.obj l)) (hp : Mid (x.obj l) (x.obj p)) :
    (nerve (Cyl J n)).δ p x ∉ (topChains J n).obj _ := fun h ↦ by
  obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p l
  · obtain ⟨a, ha⟩ := hp
    rw [ha] at hl
    simp [Bot] at hl
  · exact not_isTop_of_bot hl (h l')

theorem omit_low (hp : Mid (x.obj l) (x.obj p))
    (hx : x ∉ (lowChains J n).obj _) :
    (nerve (Cyl J n)).δ p x ∉ (lowChains J n).obj _ := fun h ↦ hx fun j a hj ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨b, hb⟩ := hp
    exact absurd (congrArg Prod.snd (Sum.inl.inj (hj.symm.trans hb))) (by simp)
  · exact h j' a hj

theorem omit_coord (hl : Bot (x.obj l)) (hp : Mid (x.obj l) (x.obj p)) :
    coord.obj (x.obj p) = coord.obj (x.obj l) ∧ ∃ l', p.succAbove l' = l := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨(congrArg coord.obj ha).trans rfl, ?_⟩
  obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p l
  · rw [ha] at hl
    simp [Bot] at hl
  · exact ⟨l', rfl⟩

theorem omit_miss (hl : Bot (x.obj l)) (hp : Mid (x.obj l) (x.obj p))
    (hx : x ∉ (missChains J n).obj _) :
    (nerve (Cyl J n)).δ p x ∉ (missChains J n).obj _ := fun ⟨i, hi⟩ ↦ hx ⟨i, fun j ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨hc, l', rfl⟩ := omit_coord hl hp
    exact fun e ↦ hi l' (hc.symm.trans e)
  · exact hi j'⟩

theorem omit_missLow (hl : Bot (x.obj l)) (hp : Mid (x.obj l) (x.obj p))
    (hx : x ∉ (missLowChains J n).obj _) :
    (nerve (Cyl J n)).δ p x ∉ (missLowChains J n).obj _ := fun ⟨i, hi⟩ ↦ hx ⟨i, fun j hj ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨hc, l', rfl⟩ := omit_coord hl hp
    exact fun e ↦ hi l' (ne_level₀_of_bot hl) (hc.symm.trans e)
  · exact hi j' hj⟩

end

theorem firstParts_data :
    NerveInsertion.Data Bot Mid (⨆ i, firstParts J n i : (nerve (Cyl J n)).Subcomplex) :=
  data (fun _ _ hx ↦ exists_bot_level₀ (notMem_iSup.1 hx 0) (notMem_iSup.1 hx 1))
    fun _ _ _ _ hx hl hp ↦ notMem_iSup.2 fun i ↦ match i with
      | 0 => omit_top hl hp
      | 1 => omit_low hp (notMem_iSup.1 hx 1)
      | 2 => omit_miss hl hp (notMem_iSup.1 hx 2)

theorem secondParts_data :
    NerveInsertion.Data Bot Mid (⨆ i, secondParts J n i : (nerve (Cyl J n)).Subcomplex) :=
  data (fun _ _ hx ↦ exists_bot_level₀ (notMem_iSup.1 hx 0) (notMem_iSup.1 hx 1))
    fun _ _ _ _ hx hl hp ↦ notMem_iSup.2 fun i ↦ match i with
      | 0 => omit_top hl hp
      | 1 => omit_low hp (notMem_iSup.1 hx 1)
      | 2 => omit_missLow hl hp (notMem_iSup.1 hx 2)

/-- Level `1` moved to level `0`. -/
def lift₀ : Cyl J n ⥤ Cyl J n where
  obj
    | .inl a => .inl (a.1, 0)
    | .inr i => .inr i
  map {y z} f := match y, z, f with
    | .inl _, .inl _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
    | .inl _, .inr _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, homOfLE (Fin.zero_le _))
    | .inr _, .inl _, f => (Join.false_of_right_to_left f.hom.1).elim
    | .inr _, .inr _, f => InducedCategory.homMk (f.hom.1, f.hom.2.1, 𝟙 _)
  map_id := by rintro (a | i) <;> rfl
  map_comp := by
    rintro (a | i) (b | j) (c | l) f g
    all_goals first
      | rfl
      | exact (Join.false_of_right_to_left f.hom.1).elim
      | exact (Join.false_of_right_to_left g.hom.1).elim

/-- The join in the cylinder: left at level `0` and the first value, right at the bottom. -/
def ofJoin : Join J (Fin (n + 1)) ⥤ Cyl J n where
  obj
    | .left x => .inl ((x, 0), 0)
    | .right i => .inr i
  map {y z} f := match y, z, f with
    | .left _, .left _, f => topIncl.map ((f.down, 𝟙 _), 𝟙 _)
    | .left _, .right _, _ => InducedCategory.homMk
        (Join.edge _ _, homOfLE (Fin.zero_le _), homOfLE (Fin.zero_le _))
    | .right _, .left _, f => (Join.false_of_right_to_left f).elim
    | .right _, .right _, f => botIncl.map f.down
  map_id := by rintro (a | i) <;> rfl
  map_comp := by
    rintro (a | i) (b | j) (c | l) f g
    all_goals first
      | exact (Join.false_of_right_to_left f).elim
      | exact (Join.false_of_right_to_left g).elim
      | exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext rfl (hom₂_eq _ _))

end Canon.JoinCylinder
