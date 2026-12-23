import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveExtension
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Filling the missing chains of a join with a chain

In the nerve of the join of a category with a chain, the boundary consists of the chains which
miss a vertex of the chain. If the category is a product with a chain of positive length, a map
given on the boundary and on the chains whose left part misses a level below the top extends into
every quasicategory.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

variable (J : Type) [SmallCategory J]

/-- The chains in a join with a chain which miss one of its vertices. -/
def joinBoundary (m : ℕ) : (nerve (Join J (Fin (m + 1)))).Subcomplex where
  obj k := {x | ∃ i : Fin (m + 1), ∀ l : Fin (k.unop.len + 1),
    (show ComposableArrows (Join J (Fin (m + 1))) k.unop.len from x).obj l ≠ Join.right i}
  map g _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩

/-- The chains in a join of a product with a chain and a chain which miss a vertex of the second
chain, or a level of the first below its top. -/
def prefixBoundary (b m : ℕ) :
    (nerve (Join (J × Fin (b + 1)) (Fin (m + 1)))).Subcomplex where
  obj k := {x | (∃ i : Fin (m + 1), ∀ l : Fin (k.unop.len + 1),
      (show ComposableArrows (Join (J × Fin (b + 1)) (Fin (m + 1))) k.unop.len from x).obj l ≠
        Join.right i) ∨
    ∃ j : Fin b, ∀ (l : Fin (k.unop.len + 1)) (a : J × Fin (b + 1)),
      (show ComposableArrows (Join (J × Fin (b + 1)) (Fin (m + 1))) k.unop.len from x).obj l =
        Join.left a → a.2 ≠ j.castSucc}
  map g _ hx := hx.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩)
    fun ⟨j, hj⟩ ↦ Or.inr ⟨j, fun l ↦ hj (g.unop.toOrderHom l)⟩

namespace PrefixFill

variable {J} {b m : ℕ}

/-- The vertices of the chain on the right. -/
def Bot : Join (J × Fin (b + 1)) (Fin (m + 1)) → Prop
  | .left _ => False
  | .right _ => True

/-- The top level on the left. -/
def Top : Join (J × Fin (b + 1)) (Fin (m + 1)) → Prop
  | .left a => a.2 = Fin.last b
  | .right _ => False

theorem data (hb : 0 < b) :
    NerveInsertion.Data (Bot (J := J) (b := b) (m := m)) (fun _ z ↦ Top z)
      (prefixBoundary J b m) where
  bot_of_hom {y z} f h := by
    cases y <;> cases z
    exacts [h.elim, h.elim, (Join.false_of_right_to_left f).elim, trivial]
  not_bot {w z} h := by
    cases z
    exacts [id, h.elim]
  exists_reflection {y w} hw hy hT _ := by
    rcases y with ⟨a, i⟩ | i
    · rcases w with a' | w
      · exact hw.elim
      refine ⟨Join.left (a, Fin.last b),
        (Join.inclLeft _ _).map ((𝟙 a, homOfLE (Fin.le_last i)) : (a, i) ⟶ (a, Fin.last b)),
        rfl, fun z hz ↦ ?_⟩
      rcases z with ⟨a', i'⟩ | i'
      · obtain hz | hz := hz
        · obtain rfl : i' = Fin.last b := hz
          refine ⟨fun g g' h ↦ ?_, fun f ↦ ⟨(Join.inclLeft _ _).map
            ((f.down.1, 𝟙 _) : (a, Fin.last b) ⟶ (a', Fin.last b)), ?_⟩⟩
          · refine ULift.down_injective (CategoryTheory.Prod.hom_ext ?_ (Subsingleton.elim _ _))
            exact (Category.id_comp _).symm.trans
              ((congrArg (fun t ↦ t.down.1) h).trans (Category.id_comp _))
          · exact ULift.down_injective
              (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Subsingleton.elim _ _))
        · cases hz
      · exact ⟨fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _, fun _ ↦ ⟨Join.edge _ _, rfl⟩⟩
    · exact (hy trivial).elim
  exists_vertex k x hx := by
    classical
    rw [show x ∉ (prefixBoundary J b m).obj _ ↔ _ from not_or] at hx
    obtain ⟨h₁, h₂⟩ := hx
    push Not at h₁ h₂
    let s : Finset (Fin (k + 1)) := Finset.univ.filter fun l ↦ Bot (x.obj l)
    have hs : s.Nonempty :=
      (h₁ 0).imp fun l hl ↦ Finset.mem_filter.2
        ⟨Finset.mem_univ _, (congrArg Bot (show x.obj l = Join.right 0 from hl)).mpr trivial⟩
    have hmin := s.min'_mem hs
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hmin
    obtain ⟨l, a, hl, ha⟩ := h₂ ⟨0, hb⟩
    refine ⟨s.min' hs, hmin, fun l' hl' h ↦ not_le.2 hl' (s.min'_le l' (by simp [s, h])),
      l, ?_, ?_⟩
    · by_contra hle
      have f := x.map (homOfLE (not_lt.1 hle))
      rw [show x.obj l = _ from hl] at f
      revert hmin f
      generalize x.obj (s.min' hs) = c
      rintro hmin f
      cases c
      exacts [hmin, Join.false_of_right_to_left f]
    · rw [show x.obj l = _ from hl]
      intro h
      have := congrArg Fin.val (ha.symm.trans h)
      simp at this
      omega
  omit_notMem k x p c hx hp hT _ := by
    rintro (⟨i, hi⟩ | ⟨j, hj⟩) <;> refine hx ?_
    · refine Or.inl ⟨i, fun l hl ↦ ?_⟩
      obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc.succ l
      · rw [show x.obj p.castSucc.succ = _ from hl] at hT
        exact hT
      · exact hi l' hl
    · refine Or.inr ⟨j, fun l a hl ↦ ?_⟩
      obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc.succ l
      · rw [show x.obj p.castSucc.succ = _ from hl] at hT
        exact fun h ↦ (Fin.castSucc_lt_last j).ne (h.symm.trans hT)
      · exact hj l' a hl

end PrefixFill

/-- A map given on the boundary of a join of a product with a chain and on the chains missing
a level below the top extends into a quasicategory. -/
theorem exists_extension_prefixBoundary {b m : ℕ} (hb : 0 < b) {X : SSet.{u}}
    [SSet.Quasicategory X]
    (f : SSet.uliftFunctor.{u, 0}.obj (prefixBoundary J b m : SSet.{0}) ⟶ X) :
    ∃ g : SSet.uliftFunctor.{u, 0}.obj (nerve (Join (J × Fin (b + 1)) (Fin (m + 1)))) ⟶ X,
      SSet.uliftFunctor.{u, 0}.map (prefixBoundary J b m).ι ≫ g = f :=
  NerveExtension.exists_extension (PrefixFill.data hb) f

end Canon
