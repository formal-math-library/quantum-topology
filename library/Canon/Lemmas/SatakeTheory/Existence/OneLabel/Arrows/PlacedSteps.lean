import Canon.Lemmas.SatakeTheory.Existence.JoinOperations

/-!
# Steps between places

A strictly increasing sequence of places has steps with one label from each place to the next.
Operators between such tuples of steps that respect the places form a category.

## Main definitions

* `SatakeTheory.PlacedSteps n`: the sequences, with `SatakeTheory.PlacedSteps.toOperad`.
-/

noncomputable section

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap)

namespace SatakeTheory

/-- An increasing sequence of places. -/
structure PlacedSteps (n : ℕ) : Type w where
  /-- The number of steps. -/
  size : ℕ
  /-- The places. -/
  place : Fin (size + 1) ↪o Fin (n + 1)

namespace PlacedSteps

variable {n : ℕ} (c d e : PlacedSteps.{w} n)

/-- An operator puts each step into the step around it, in their order. -/
structure IsPlaced (f : steps.{w} c.size ⟶ steps d.size) : Prop where
  index_iff (a : Fin c.size) (b : Fin d.size) : f.index a = some b ↔
    d.place b.castSucc ≤ c.place a.castSucc ∧ c.place a.succ ≤ d.place b.succ
  before_iff (b : Fin d.size) (j : Fin 1) (a a' : Fin c.size) :
    f.before b j a a' ↔ f.index a = some b ∧ f.index a' = some b ∧ a < a'
  mem_range (i : Fin (d.size + 1)) : d.place i ∈ Set.range c.place

variable {c d e}

theorem isPlaced_id : IsPlaced c c (𝟙 (steps c.size)) where
  index_iff (a b : Fin c.size) := by
    change some a = some b ↔ _
    rw [OrderEmbedding.le_iff_le, OrderEmbedding.le_iff_le, Fin.succ_le_succ_iff,
      Fin.castSucc_le_castSucc_iff, Option.some_inj]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  before_iff (b : Fin c.size) _ (a a' : Fin c.size) := by
    refine iff_of_false id fun ⟨h, h', hlt⟩ => ?_
    obtain rfl : a = b := Option.some_injective _ h
    obtain rfl : a' = a := Option.some_injective _ h'
    exact lt_irrefl _ hlt
  mem_range i := ⟨i, rfl⟩

/-- A step between places of a coarser sequence lies in one of its steps. -/
theorem exists_step (h : ∀ i, d.place i ∈ Set.range c.place) {a : Fin c.size}
    {i₀ i₁ : Fin (d.size + 1)} (h₀ : d.place i₀ ≤ c.place a.castSucc)
    (h₁ : c.place a.succ ≤ d.place i₁) : ∃ b : Fin d.size,
      d.place b.castSucc ≤ c.place a.castSucc ∧ c.place a.succ ≤ d.place b.succ := by
  obtain ⟨m, hm, hmax⟩ := ({i | d.place i ≤ c.place a.castSucc} : Set _).toFinite.exists_maximal
    ⟨i₀, h₀⟩
  have hlt : m < i₁ := d.place.lt_iff_lt.1 ((hm.trans_lt (c.place.lt_iff_lt.2
    a.castSucc_lt_succ)).trans_le h₁)
  obtain ⟨b, rfl⟩ := Fin.exists_castSucc_eq.2 (hlt.trans_le (Fin.le_last i₁)).ne
  refine ⟨b, hm, ?_⟩
  obtain ⟨j, hj⟩ := h b.succ
  have hb : ¬ d.place b.succ ≤ c.place a.castSucc := fun h' =>
    (hmax h' b.castSucc_lt_succ.le).not_gt b.castSucc_lt_succ
  rw [← hj, c.place.le_iff_le] at hb ⊢
  exact Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hb)

theorem IsPlaced.comp {f : steps.{w} c.size ⟶ steps d.size} (hf : IsPlaced c d f)
    {g : steps.{w} d.size ⟶ steps e.size} (hg : IsPlaced d e g) : IsPlaced c e (f ≫ g) := by
  have key (a : Fin c.size) (b : Fin e.size) (h : e.place b.castSucc ≤ c.place a.castSucc ∧
      c.place a.succ ≤ e.place b.succ) : ∃ x : Fin d.size, f.index a = some x ∧
        g.index x = some b := by
    obtain ⟨i₀, h₀⟩ := hg.mem_range b.castSucc
    obtain ⟨i₁, h₁⟩ := hg.mem_range b.succ
    obtain ⟨x, hx⟩ := exists_step hf.mem_range (h₀.trans_le h.1) (h.2.trans_eq h₁.symm)
    refine ⟨x, (hf.index_iff _ _).2 hx, (hg.index_iff _ _).2 ?_⟩
    rw [← h₀, ← h₁, d.place.le_iff_le, d.place.le_iff_le]
    have hlt := c.place.lt_iff_lt.2 a.castSucc_lt_succ
    exact ⟨Fin.le_castSucc_iff.2 (d.place.lt_iff_lt.1 ((h₀.trans_le h.1).trans_lt
      (hlt.trans_le hx.2))), Fin.castSucc_lt_iff_succ_le.1 (d.place.lt_iff_lt.1
        (hx.1.trans_lt (hlt.trans_le (h.2.trans_eq h₁.symm))))⟩
  have h₁ (a : Fin c.size) (b : Fin e.size) : (f ≫ g).index a = some b ↔
      e.place b.castSucc ≤ c.place a.castSucc ∧ c.place a.succ ≤ e.place b.succ := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, hb⟩ := exists_of_comp_eq_some (f := f.index) (g := g.index) h
      exact ⟨((hg.index_iff _ _).1 hb).1.trans ((hf.index_iff _ _).1 hx).1,
        ((hf.index_iff _ _).1 hx).2.trans ((hg.index_iff _ _).1 hb).2⟩
    · obtain ⟨x, hx, hb⟩ := key a b h
      exact comp_eq_some hx hb
  refine ⟨h₁, fun b j a a' => ⟨fun ⟨h, h', hlt⟩ => ?_, fun ⟨h, h', hlt⟩ => ?_⟩, fun i => ?_⟩
  · refine ⟨h.2.1, h'.2.1, ?_⟩
    obtain ⟨x, -, l, -, -, -, hlt⟩ | ⟨x, x', hx, hx', hlt⟩ := hlt
    · exact ((hf.before_iff _ _ _ _).1 hlt).2.2
    · have h₀ := ((hg.before_iff _ _ _ _).1 hlt).2.2
      exact Fin.castSucc_lt_castSucc_iff.1 (c.place.lt_iff_lt.1 ((c.place.lt_iff_lt.2
        a.castSucc_lt_succ).trans_le (((hf.index_iff _ _).1 hx).2.trans ((d.place.le_iff_le.2
          (Fin.succ_le_castSucc_iff.2 h₀)).trans ((hf.index_iff _ _).1 hx').1))))
  · obtain ⟨x, hx, hb⟩ := key a b ((h₁ _ _).1 h)
    obtain ⟨x', hx', hb'⟩ := key a' b ((h₁ _ _).1 h')
    refine ⟨(meets_comp_iff f g).2 ⟨rfl, x, hx, hb, j, trivial⟩,
      (meets_comp_iff f g).2 ⟨rfl, x', hx', hb', j, trivial⟩, ?_⟩
    obtain h₀ | rfl | h₀ := lt_trichotomy x x'
    · exact Or.inr ⟨x, x', hx, hx', (hg.before_iff _ _ _ _).2 ⟨hb, hb', h₀⟩⟩
    · exact Or.inl ⟨x, hb, j, hx, hx', trivial, (hf.before_iff _ _ _ _).2 ⟨hx, hx', hlt⟩⟩
    · refine absurd (((hf.index_iff _ _).1 hx').2.trans ((d.place.le_iff_le.2
          (Fin.succ_le_castSucc_iff.2 h₀)).trans ((hf.index_iff _ _).1 hx).1)) ?_
      rw [c.place.le_iff_le, Fin.succ_le_castSucc_iff]
      exact hlt.not_gt
  · obtain ⟨i', hi⟩ := hg.mem_range i
    exact hi ▸ hf.mem_range i'

instance : Category.{0} (PlacedSteps.{w} n) where
  Hom c d := {f : steps.{w} c.size ⟶ steps d.size // IsPlaced c d f}
  id c := ⟨𝟙 _, isPlaced_id⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (n) in
/-- The tuple of steps of a sequence of places. -/
def toOperad : PlacedSteps.{w} n ⥤ FactorisationOperad.{w} where
  obj c := steps c.size
  map f := f.1

end PlacedSteps

end SatakeTheory

end
