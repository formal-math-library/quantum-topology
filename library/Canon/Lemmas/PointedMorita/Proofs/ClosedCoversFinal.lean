import Canon.Lemmas.PointedMorita.ClosedCovers
import Canon.Lemmas.PointedMorita.LineCollapses
import Canon.Lemmas.PointedMorita.MovingPositions

/-!
# Covers by intervals that do not overlap

The closed intervals between the hyperplanes of a stratification cover the axes without overlaps and
repetitions.  These covers are homotopy final among all covers over a given multi-index `K`: the
maps from any cover over `K` to those with the multi-index `K` and without overlaps form an ordered
set with a weakly contractible nerve.

## Main definitions

* `FactorizationHomology.Stratification.toClosedCover`

## Main results

* `PointedMorita.isWeakEquivalence_nerve_closedCover`
-/

open CategoryTheory HigherCat Opposite Set FactorizationHomology Stratification

noncomputable section

namespace PointedMorita

/-- A monotone surjection `f` of the extended line carries the ends of an interval `(l, r)` outside
`(l', r')` if and only if `(l, r)` contains the preimage of `(l', r')`. -/
theorem preimage_Ioo_subset_iff {f : EReal →o EReal} (hf : Function.Surjective f)
    {l r l' r' : EReal} (h : l' < r') : f ⁻¹' Ioo l' r' ⊆ Ioo l r ↔ f l ≤ l' ∧ r' ≤ f r := by
  constructor
  · intro hl
    obtain ⟨y, hy⟩ := exists_between h
    obtain ⟨x, rfl⟩ := hf y
    constructor
    · by_contra! h'
      exact lt_irrefl l (hl ⟨h', (f.monotone (hl hy).1.le).trans_lt hy.2⟩).1
    · by_contra! h'
      exact lt_irrefl r (hl ⟨hy.1.trans_le (f.monotone (hl hy).2.le), h'⟩).2
  · exact fun ⟨h₁, h₂⟩ x hx => ⟨f.monotone.reflect_lt (h₁.trans_lt hx.1),
      f.monotone.reflect_lt (hx.2.trans_le h₂)⟩

variable {k : ℕ} {c : Fin k → ℝ}

/-- The ends of the closed intervals between given points. -/
theorem mem_between_iff (hc : StrictMono c) {y : ℝ} {j : Fin (k + 1)} :
    y ∈ between c j ↔ (y : EReal) ∈
      Ioo (Fin.cons (α := fun _ => EReal) ⊥ (fun i => (c i : EReal)) j)
        (Fin.snoc (α := fun _ => EReal) (fun i => (c i : EReal)) ⊤ j) := by
  constructor
  · intro h
    constructor
    · induction j using Fin.cases with
      | zero => exact EReal.bot_lt_coe y
      | succ i => exact EReal.coe_lt_coe_iff.2 ((h i).1 Fin.castSucc_lt_succ)
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact EReal.coe_lt_top y
      | cast i =>
        rw [Fin.snoc_castSucc]
        exact EReal.coe_lt_coe_iff.2 ((h i).2 le_rfl)
  · rintro ⟨h₁, h₂⟩ i
    constructor
    · intro hi
      induction j using Fin.cases with
      | zero => exact absurd hi (Fin.not_lt_zero _)
      | succ i' =>
        exact (hc.monotone (Fin.castSucc_lt_succ_iff.1 hi)).trans_lt (EReal.coe_lt_coe_iff.1 h₁)
    · intro hi
      induction j using Fin.lastCases with
      | last => exact absurd hi (Fin.castSucc_lt_last i).not_ge
      | cast i' =>
        rw [Fin.snoc_castSucc] at h₂
        exact (EReal.coe_lt_coe_iff.1 h₂).trans_le (hc.monotone (Fin.castSucc_le_castSucc_iff.1 hi))

theorem monotone_cons_bot (hc : StrictMono c) :
    Monotone (Fin.cons (α := fun _ => EReal) ⊥ fun i => (c i : EReal)) := fun i j h => by
  induction i using Fin.cases with
  | zero => exact bot_le
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd h (Fin.succ_pos i).not_ge
    | succ j => exact EReal.coe_le_coe_iff.2 (hc.monotone (Fin.succ_le_succ_iff.1 h))

theorem monotone_snoc_top (hc : StrictMono c) :
    Monotone (Fin.snoc (α := fun _ => EReal) (fun i => (c i : EReal)) ⊤) := fun i j h => by
  induction j using Fin.lastCases with
  | last => exact le_top.trans_eq (Fin.snoc_last (α := fun _ => EReal) _ _).symm
  | cast j =>
    induction i using Fin.lastCases with
    | last => exact absurd h (Fin.castSucc_lt_last j).not_ge
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact EReal.coe_le_coe_iff.2 (hc.monotone (Fin.castSucc_le_castSucc_iff.1 h))

theorem cons_bot_lt_snoc_top (hc : StrictMono c) (j : Fin (k + 1)) :
    (Fin.cons ⊥ (fun i => (c i : EReal)) : Fin (k + 1) → EReal) j <
      Fin.snoc (α := fun _ => EReal) (fun i => (c i : EReal)) ⊤ j := by
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    cases k with
    | zero => exact bot_lt_top
    | succ k => exact EReal.coe_lt_top (c (Fin.last k))
  | cast j =>
    rw [Fin.snoc_castSucc]
    cases k with
    | zero => exact j.elim0
    | succ k =>
      induction j using Fin.cases with
      | zero => exact EReal.bot_lt_coe _
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ]
        exact EReal.coe_lt_coe_iff.2 (hc Fin.castSucc_lt_succ)

end PointedMorita

namespace FactorizationHomology.Stratification

open PointedMorita

variable {n m : ℕ}

/-- The cover of the axes by the closed intervals between the hyperplanes of a stratification. -/
def toClosedCover : Stratification n m ⥤ ClosedCover n m where
  obj X :=
    { index := X.index
      left := fun d => Fin.cons ⊥ fun i => (X.cut d i : EReal)
      right := fun d => Fin.snoc (α := fun _ => EReal) (fun i => (X.cut d i : EReal)) ⊤
      monotone_left := fun d => monotone_cons_bot (X.strictMono_cut d)
      monotone_right := fun d => monotone_snoc_top (X.strictMono_cut d)
      left_lt_right := fun d => cons_bot_lt_snoc_top (X.strictMono_cut d)
      left_zero := fun d => rfl
      right_last := fun d => Fin.snoc_last _ _
      left_succ_le := fun d i => by
        rw [Fin.cons_succ, Fin.snoc_castSucc] }
  map {X Y} f :=
    have h d j := (preimage_Ioo_subset_iff (f.surjective d)
      (cons_bot_lt_snoc_top (Y.strictMono_cut d) j)).1 fun x h => by
        have e := EReal.coe_toReal (h.2.trans_le le_top).ne (bot_le.trans_lt h.1).ne'
        obtain ⟨x, rfl⟩ := exists_real (f.surjective d) e.symm
        rw [mem_preimage, ← e] at h
        exact (mem_between_iff (X.strictMono_cut d)).1
          (f.mem_region d x _ j e.symm ((mem_between_iff (Y.strictMono_cut d)).2 h))
    ⟨f.index, f.collapse, f.surjective, fun d j => (h d j).1, fun d j => (h d j).2⟩

end FactorizationHomology.Stratification

namespace PointedMorita

variable {n m : ℕ}

/-- The covers by the intervals between hyperplanes are homotopy final among all covers: the maps
over a multi-index `K` from a given cover to those which come from a stratification with the
multi-index `K` form a category with a weakly contractible nerve. -/
theorem isWeakEquivalence_nerve_closedCover (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ)
    (R : CostructuredArrow (ClosedCover.toIndex n m) K) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve (StructuredArrow R
      (Positions.over K ⋙ CostructuredArrow.pre toClosedCover (ClosedCover.toIndex n m) K)))) := by
  let Φ := Positions.over K ⋙ CostructuredArrow.pre toClosedCover (ClosedCover.toIndex n m) K
  let β : K.unop ⟶ R.left.index := R.hom.unop
  let V (d : Fin n) (j : Fin ((K.unop (Fin.castAdd m d.castSucc)).len + 1)) : ERealᵒᵈ × EReal :=
    (OrderDual.toDual (R.left.left d ((β _).toOrderHom j)), R.left.right d ((β _).toOrderHom j))
  have hV : HasContractibleNerve (∀ d, LineCollapse (V d)) :=
    .pi fun d => LineCollapse.hasContractibleNerve
      (fun j j' h => R.left.monotone_left d ((β _).toOrderHom.monotone h))
      (fun j j' h => R.left.monotone_right d ((β _).toOrderHom.monotone h))
      fun j => R.left.left_lt_right d _
  have hβ (a : StructuredArrow R Φ) : a.hom.left.index = β :=
    Quiver.Hom.op_inj ((Category.comp_id _).symm.trans (CostructuredArrow.w a.hom))
  let _ : SmallCategory (∀ d, LineCollapse (V d)) := Preorder.smallCategory _
  let G : StructuredArrow R Φ ⥤ ∀ d, LineCollapse (V d) :=
    { obj := fun a d =>
        { cut := a.right.cut d
          strictMono_cut := a.right.strictMono_cut d
          map := a.hom.left.collapse d
          surjective_map := a.hom.left.surjective d
          mem_Ioo := fun x y j h hy => by
            have := (preimage_Ioo_subset_iff (a.hom.left.surjective d)
              (cons_bot_lt_snoc_top (a.right.strictMono_cut d) j)).2
                ⟨a.hom.left.left_le d j, a.hom.left.le_right d j⟩
            rw [hβ a] at this
            exact this (h.symm ▸ (mem_between_iff (a.right.strictMono_cut d)).1 hy :) }
      map := fun {a b} f => homOfLE fun d => ⟨f.right.1.collapse d,
        congrArg (fun f : R ⟶ Φ.obj b.right => f.left.collapse d)
          (StructuredArrow.w f), fun x y j h hy => by
            have := f.right.1.mem_region d x y j h hy
            rwa [f.right.2] at this⟩ }
  have : G.Faithful := ⟨fun {a b f g} _ => StructuredArrow.hom_ext _ _ (Subtype.ext
    (Cover.stratification_hom_ext (f.right.2.trans g.right.2.symm) (funext fun d =>
      OrderHom.ext _ _ (funext fun x => by
        obtain ⟨x, rfl⟩ := a.hom.left.surjective d x
        exact congrArg (fun f : R ⟶ Φ.obj b.right => f.left.collapse d x)
          ((StructuredArrow.w f).trans (StructuredArrow.w g).symm)))))⟩
  have hext {R' : ClosedCover n m} {f g : R.left ⟶ R'} (h₁ : f.index = g.index)
      (h₂ : f.collapse = g.collapse) : f = g := by
    obtain ⟨_, _, _, _, _⟩ := f
    obtain ⟨_, _, _, _, _⟩ := g
    obtain rfl := h₁
    obtain rfl := h₂
    rfl
  have : G.Full := ⟨fun {a b} f => ⟨StructuredArrow.homMk ⟨⟨𝟙 _, fun d => (leOfHom f d).choose,
      fun d y => by
        obtain ⟨x, hx⟩ := b.hom.left.surjective d y
        exact ⟨_, (congrArg (fun f : EReal →o EReal => f x) (leOfHom f d).choose_spec.1).trans hx⟩,
      fun d x y j h hy => (leOfHom f d).choose_spec.2 x y j h hy⟩, rfl⟩
        (CostructuredArrow.hom_ext _ _ (hext
          ((Category.id_comp _).trans ((hβ a).trans (hβ b).symm))
            (funext fun d => (leOfHom f d).choose_spec.1))), Subsingleton.elim _ _⟩⟩
  have : G.EssSurj := ⟨fun f =>
    have h d j := (preimage_Ioo_subset_iff (f d).surjective_map
      (cons_bot_lt_snoc_top (f d).strictMono_cut j)).1 fun x h => by
        have e := EReal.coe_toReal (h.2.trans_le le_top).ne (bot_le.trans_lt h.1).ne'
        rw [mem_preimage, ← e] at h
        exact (f d).mem_Ioo x _ j e.symm ((mem_between_iff ((f d).strictMono_cut)).2 h)
    ⟨StructuredArrow.mk (Y := ⟨fun d => (f d).cut, fun d => (f d).strictMono_cut⟩)
      (CostructuredArrow.homMk ⟨β, fun d => (f d).map, fun d => (f d).surjective_map,
        fun d j => (h d j).1, fun d j => (h d j).2⟩ (Category.comp_id _)), ⟨Iso.refl _⟩⟩⟩
  have : G.IsEquivalence := { }
  exact FoundationalLemmas.Cofinal.isWeakEquivalence_nerve_of_equivalence G.asEquivalence hV

end PointedMorita
