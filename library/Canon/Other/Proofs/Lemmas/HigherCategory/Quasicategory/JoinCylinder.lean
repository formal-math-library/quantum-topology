import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PrefixFill
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The cylinder between a product with a chain and the join with it

The category with two copies of the product of `J` and a chain, at levels `0` and `1`, followed by
the chain at level `2`. Maps given on suitable parts of its nerve extend into quasicategories;
this compares cocones under a diagram with maps out of joins.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.JoinCylinder

variable (J : Type) [SmallCategory J] (n : ℕ)

/-- The vertices: two copies of the product, then the chain. -/
abbrev Vertex : Type := (J × Fin (n + 1)) × Fin 2 ⊕ Fin (n + 1)

variable {J n}

/-- The position of a vertex: its part in `J`, its value in the chain and its level. -/
def position : Vertex J n → Join J (Fin 1) × Fin (n + 1) × Fin 3
  | .inl a => (Join.left a.1.1, a.1.2, a.2.castSucc)
  | .inr i => (Join.right 0, i, Fin.last 2)

variable (J n)

/-- The cylinder category. -/
abbrev Cyl : Type := InducedCategory _ (position (J := J) (n := n))

/-- The upper two levels. -/
def isTop : ObjectProperty (Cyl J n) := fun z ↦ z.isLeft

variable {J n}

/-- The upper levels as a product with an arrow. -/
def topFunctor : (isTop J n).FullSubcategory ⥤ (J × Fin (n + 1)) × Fin 2 where
  obj
    | ⟨.inl a, _⟩ => a
    | ⟨.inr _, h⟩ => absurd h (by simp [isTop])
  map {y z} f :=
    match y, z, f with
    | ⟨.inl _, _⟩, ⟨.inl _, _⟩, f =>
      ((f.hom.hom.1.down, f.hom.hom.2.1), homOfLE (Fin.castSucc_le_castSucc_iff.1
        (leOfHom f.hom.hom.2.2)))
    | ⟨.inr _, h⟩, _, _ => absurd h (by simp [isTop])
    | ⟨.inl _, _⟩, ⟨.inr _, h⟩, _ => absurd h (by simp [isTop])
  map_id := by
    rintro ⟨a | i, h⟩
    exacts [rfl, absurd h (by simp [isTop])]
  map_comp := by
    rintro ⟨a | i, ha⟩ ⟨b | j, hb⟩ ⟨c | k, hc⟩ f g
    exacts [rfl, absurd hc (by simp [isTop]), absurd hb (by simp [isTop]),
      absurd hb (by simp [isTop]), absurd ha (by simp [isTop]), absurd ha (by simp [isTop]),
      absurd ha (by simp [isTop]), absurd ha (by simp [isTop])]

/-- The product with an arrow as the upper levels. -/
def topIncl : (J × Fin (n + 1)) × Fin 2 ⥤ Cyl J n where
  obj := Sum.inl
  map f := InducedCategory.homMk ((Join.inclLeft J (Fin 1)).map f.1.1, f.1.2,
    homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f.2)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The bottom level. -/
def botIncl : Fin (n + 1) ⥤ Cyl J n where
  obj := Sum.inr
  map f := InducedCategory.homMk (𝟙 _, f, 𝟙 _)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The value in the chain. -/
def coord : Cyl J n ⥤ Fin (n + 1) :=
  inducedFunctor _ ⋙ CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.fst _ _

/-- Reading level `0` in the join as left and the others as right. -/
def splitMap : ∀ y z : Join J (Fin 1) × Fin (n + 1) × Fin 2, (y ⟶ z) →
    ((match y with | (.left x, _, 0) => Join.left x | (_, i, _) => Join.right i :
        Join J (Fin (n + 1))) ⟶
      match z with | (.left x, _, 0) => Join.left x | (_, i, _) => Join.right i)
  | (.left _, _, 0), (.left _, _, 0), f => (Join.inclLeft _ _).map f.1.down
  | (.left _, _, 0), (.left _, _, 1), _ => Join.edge _ _
  | (.left _, _, 0), (.right _, _, 0), _ => Join.edge _ _
  | (.left _, _, 0), (.right _, _, 1), _ => Join.edge _ _
  | (.left _, _, 1), (.left _, _, 0), f =>
    absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.2.2) (by decide)
  | (.left _, _, 1), (.left _, _, 1), f => (Join.inclRight _ _).map f.2.1
  | (.left _, _, 1), (.right _, _, 0), f =>
    absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.2.2) (by decide)
  | (.left _, _, 1), (.right _, _, 1), f => (Join.inclRight _ _).map f.2.1
  | (.right _, _, _), (.left _, _, _), f => (Join.false_of_right_to_left f.1).elim
  | (.right _, _, 0), (.right _, _, 0), f => (Join.inclRight _ _).map f.2.1
  | (.right _, _, 0), (.right _, _, 1), f => (Join.inclRight _ _).map f.2.1
  | (.right _, _, 1), (.right _, _, 0), f =>
    absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.2.2) (by decide)
  | (.right _, _, 1), (.right _, _, 1), f => (Join.inclRight _ _).map f.2.1

/-- Triples read in the join: left at level `0` with a part in `J`, else right. -/
def split : Join J (Fin 1) × Fin (n + 1) × Fin 2 ⥤ Join J (Fin (n + 1)) where
  obj y := match y with | (.left x, _, 0) => Join.left x | (_, i, _) => Join.right i
  map {y z} f := splitMap y z f
  map_id := by
    rintro ⟨x | x, i, e⟩ <;> fin_cases e <;> rfl
  map_comp := by
    rintro ⟨x | x, i, e⟩ ⟨y | y, j, e'⟩ ⟨z | z, l, e''⟩ f g <;>
      fin_cases e <;> fin_cases e' <;> fin_cases e'' <;>
      first
        | rfl
        | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f.2.2) (by decide)
        | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom g.2.2) (by decide)
        | exact (Join.false_of_right_to_left f.1).elim
        | exact (Join.false_of_right_to_left g.1).elim

/-- A monotone reading of the three levels as two. -/
def foldLevels (a : Fin 3 →o Fin 2) : Cyl J n ⥤ Join J (Fin (n + 1)) :=
  inducedFunctor _ ⋙ (𝟭 _).prod ((𝟭 _).prod a.monotone.functor) ⋙ split

/-- Level `0` is left. -/
def foldFirst : Cyl J n ⥤ Join J (Fin (n + 1)) :=
  foldLevels ⟨fun e ↦ if e = 0 then 0 else 1, by decide⟩

/-- Levels `0` and `1` are left. -/
def foldBoth : Cyl J n ⥤ Join J (Fin (n + 1)) :=
  foldLevels ⟨fun e ↦ if e = 2 then 1 else 0, by decide⟩

theorem foldFirst_level₀ (a : J × Fin (n + 1)) :
    foldFirst.obj (.inl (a, 0) : Cyl J n) = Join.left a.1 := rfl
theorem foldFirst_level₁ (a : J × Fin (n + 1)) :
    foldFirst.obj (.inl (a, 1) : Cyl J n) = Join.right a.2 := rfl
theorem foldBoth_top (a : (J × Fin (n + 1)) × Fin 2) :
    foldBoth.obj (.inl a : Cyl J n) = Join.left a.1.1 := by
  rcases a with ⟨a, e⟩
  fin_cases e <;> rfl
/-- The bottom vertices. -/
def Bot (z : Cyl J n) : Prop := z.isRight

/-- The level `1` at the value of `w`. -/
def Mid (w z : Cyl J n) : Prop := ∃ x, z = .inl ((x, coord.obj w), 1)

theorem hom₂_eq {a b : Fin (n + 1) × Fin 3} (f g : a ⟶ b) : f = g :=
  CategoryTheory.Prod.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

theorem exists_reflection {y w : Cyl J n} (hw : Bot w) (hy : ¬ Bot y) (f : y ⟶ w) :
    ∃ (L : Cyl J n) (η : y ⟶ L), NerveInsertion.IsReflection Mid w η := by
  rcases w with a | i
  · simp [Bot] at hw
  rcases y with ⟨⟨x, l⟩, e⟩ | l
  · refine ⟨.inl ((x, i), 1), InducedCategory.homMk (𝟙 _, f.hom.2.1,
      homOfLE (Fin.castSucc_le_castSucc_iff.2 (show e ≤ 1 from Fin.le_last e))), ⟨x, rfl⟩, ?_⟩
    rintro z (⟨x', rfl⟩ | rfl)
    · refine ⟨fun g g' h ↦ ?_, fun h ↦ ⟨InducedCategory.homMk (h.hom.1, 𝟙 _, 𝟙 _), ?_⟩⟩
      · exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          ((Category.id_comp _).symm.trans
            ((congrArg (fun t ↦ t.hom.1) h).trans (Category.id_comp _))) (hom₂_eq _ _))
      · exact InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext (Category.id_comp _)
          (hom₂_eq _ _))
    · refine ⟨fun g g' h ↦ InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
          (Subsingleton.elim (α := PUnit) _ _) (hom₂_eq _ _)), fun h ↦
        ⟨InducedCategory.homMk (Join.edge _ _, 𝟙 _, homOfLE (Fin.le_last _)),
          InducedCategory.hom_ext (CategoryTheory.Prod.hom_ext
            (Subsingleton.elim (α := PUnit) _ _) (hom₂_eq _ _))⟩⟩
  · exact absurd rfl hy

/-- Chains to be filled: they have a bottom vertex and one at level `0`. -/
theorem data {S : (nerve (Cyl J n)).Subcomplex}
    (h₀ : ∀ k (x : (nerve (Cyl J n)) _⦋k⦌), x ∉ S.obj _ →
      (∃ l, Bot (x.obj l)) ∧ ∃ l a, x.obj l = .inl (a, 0))
    (hS : ∀ k (x : (nerve (Cyl J n)) _⦋k + 1⦌) (p : Fin (k + 2)) (l : Fin (k + 2)),
      x ∉ S.obj _ → Bot (x.obj l) → Mid (x.obj l) (x.obj p) →
        (nerve (Cyl J n)).δ p x ∉ S.obj _) :
    NerveInsertion.Data Bot Mid S where
  bot_of_hom {y z} f h := by
    rcases y with a | i <;> rcases z with b | j
    exacts [h, rfl, (Join.false_of_right_to_left f.hom.1).elim, rfl]
  not_bot := by
    rintro w z ⟨x, rfl⟩
    simp [Bot]
  exists_reflection hw hy _ f := exists_reflection hw hy f
  exists_vertex k x hx := by
    classical
    obtain ⟨⟨l₀, hl₀⟩, l, a, hl⟩ := h₀ k x hx
    let s : Finset (Fin (k + 1)) := Finset.univ.filter fun l ↦ Bot (x.obj l)
    have hs : s.Nonempty := ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₀⟩⟩
    have hmin := (Finset.mem_filter.1 (s.min'_mem hs)).2
    refine ⟨s.min' hs, hmin, fun l' hl' h ↦
      not_le.2 hl' (s.min'_le l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), l, ?_, ?_⟩
    · by_contra hle
      have f := x.map (homOfLE (not_lt.1 hle))
      rw [show x.obj l = _ from hl] at f
      revert hmin f
      generalize x.obj (s.min' hs) = c
      rintro hmin f
      rcases c with b | j
      exacts [by simp [Bot] at hmin, (Join.false_of_right_to_left f.hom.1).elim]
    · rw [show x.obj l = _ from hl]
      rintro ⟨x', h⟩
      exact absurd (congrArg Prod.snd (Sum.inl.inj h)) (by simp)
  omit_notMem k x p b hx hp hT _ := hS k x _ b.succ hx hp.bot hT

end Canon.JoinCylinder
