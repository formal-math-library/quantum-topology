import Canon.InfinityCat.RegularBimodule
import Canon.Models.FoundationalLemmas.LeftModule.ActionModule
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Action.Opposite

/-!
# A monoid as a bimodule over itself

For a monoid `M` the pairs of `M × Mᵐᵒᵖ` act on `M` by multiplication from the two sides.  In the
sets with the cartesian product the left module of this action is `M` as a bimodule over itself.

## Main definitions and results

* `FoundationalLemmas.MonoidAction.pairs M`: the values of `M` at the doubles, as pairs and a marked
  element.
* `FoundationalLemmas.MonoidAction.isRegularBimodule_actionModule`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace FoundationalLemmas.MonoidAction

attribute [local instance] MulAction.prodOfSMulCommClass

variable {M : Type} [Monoid M]

/-- Products of pairs are products in order and in the opposite order. -/
theorem intervalProd_pairs (g : ℕ → M) {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N + 1) :
    intervalProd (fun i => (g i, MulOpposite.op (g (N - i)))) a b =
      (intervalProd g a b, MulOpposite.op (intervalProd g (N + 1 - b) (N + 1 - a))) := by
  induction b, hab using Nat.le_induction with
  | base => simp only [intervalProd_self]; rfl
  | succ b hab ih =>
    rw [← intervalProd_mul _ hab (Nat.le_succ b), ih (Nat.le_of_succ_le hb), intervalProd_succ_self,
      ← intervalProd_mul g hab (Nat.le_succ b), intervalProd_succ_self g b,
      ← intervalProd_mul g (a := N + 1 - (b + 1)) (b := N + 1 - b) (c := N + 1 - a) (by omega)
        (by omega),
      show N + 1 - b = N + 1 - (b + 1) + 1 by omega, intervalProd_succ_self,
      show N + 1 - (b + 1) = N - b by omega]
    rfl

/-- The pairing of the cells, in natural numbers. -/
theorem pairing_eq_some_iff (x : (DeltaN.{1} 1)ᵒᵖ)
    (i : Fin ((DeltaN.cut 1).obj (DeltaN.double.{1}.op.obj x)).card)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card) :
    DeltaN.pairing.{1}.app x i = some j ↔ min (i : ℕ) (2 * len x - i) = j := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (DeltaN.double.obj x.unop).shape).surjective i
  have h : DeltaN.pairing.{1}.app x (DeltaN.cellEquiv _ c) =
      some (DeltaN.cellEquiv (DeltaN.addMarked.obj x.unop).shape fun k =>
        DeltaN.pairCell (x.unop.shape k).len (c k)) :=
    congrArg (fun c : DeltaN.Cell (DeltaN.double.obj x.unop).shape =>
      some (DeltaN.cellEquiv (DeltaN.addMarked.obj x.unop).shape fun k =>
        DeltaN.pairCell (x.unop.shape k).len (c k))) ((DeltaN.cellEquiv _).symm_apply_apply c)
  refine (iff_of_eq (congrArg (· = some j) h)).trans (Option.some_inj.trans (Fin.ext_iff.trans ?_))
  refine (iff_of_eq (congrArg (· = (j : ℕ)) (DeltaN.cellEquiv_one _ _))).trans ?_
  rw [DeltaN.cellEquiv_one]
  rfl

/-- The values of the double of a morphism. -/
theorem vert_double {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y) {i : ℕ} (hi : i ≤ 2 * len y + 1) :
    vert (DeltaN.double.{1}.op.map f) i =
      if i ≤ len y then vert f i else 2 * len x + 1 - vert f (2 * len y + 1 - i) :=
  (vert_eq (DeltaN.double.{1}.op.map f) ⟨i, Nat.lt_succ_of_le hi⟩).trans
    (DeltaN.doubleMap_val (f.unop 0) ⟨i, Nat.lt_succ_of_le hi⟩)

/-- A cell of the double. -/
abbrev doubleCell (x : (DeltaN.{1} 1)ᵒᵖ) (i : ℕ) (hi : i < 2 * len x + 1) :
    Fin ((DeltaN.cut 1).obj (DeltaN.double.{1}.op.obj x)).card :=
  cell _ i hi

/-- The cell is paired with the smaller one of itself and its mirror image. -/
theorem pairing_doubleCell {x : (DeltaN.{1} 1)ᵒᵖ} {i : ℕ} (hi : i < 2 * len x + 1)
    {j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card}
    (h : min i (2 * len x - i) = j) : DeltaN.pairing.{1}.app x (doubleCell x i hi) = some j :=
  (pairing_eq_some_iff x _ j).2 h

/-- The pairs of mirrored elements, with the middle one. -/
def pairsMap (x : (DeltaN.{1} 1)ᵒᵖ)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card)
    (a : ∀ i, DeltaN.pairing.{1}.app x i = some j → M) : Slot (M × Mᵐᵒᵖ) M (len x) j :=
  (fun h => (a (doubleCell x j (by omega)) (pairing_doubleCell _ (by omega)),
      MulOpposite.op (a (doubleCell x (2 * len x - j) (by omega))
        (pairing_doubleCell _ (by omega)))),
    fun h => a (doubleCell x (len x) (by omega)) (pairing_doubleCell _ (by omega)))

/-- A family of elements continued by one. -/
def continued {n : ℕ} {p : Fin n → Prop} (a : ∀ i, p i → M) (i : ℕ) : M :=
  open Classical in if h : ∃ hi : i < n, p ⟨i, hi⟩ then a ⟨i, h.fst⟩ h.snd else 1

/-- The continued family at an element of the family. -/
theorem continued_eq {n : ℕ} {p : Fin n → Prop} (a : ∀ i, p i → M) (i : Fin n) (hi : p i) :
    continued a i = a i hi :=
  dif_pos (c := ∃ h : (i : ℕ) < n, p ⟨i, h⟩) ⟨i.2, hi⟩

section Naturality

variable {x y : (DeltaN.{1} 1)ᵒᵖ} (f : x ⟶ y)
  {j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj y)).card}
  (a : ∀ i, (DeltaN.pairing.{1}.app x ≫ (DeltaN.cut 1).map (marked f)) i = some j → M)

/-- The members whose pairs go to a given one. -/
theorem pairing_comp_eq_some_iff (i : Fin ((DeltaN.cut 1).obj (DeltaN.double.{1}.op.obj x)).card) :
    (DeltaN.pairing.{1}.app x ≫ (DeltaN.cut 1).map (marked f)) i = some j ↔
      vert (marked f) j ≤ min (i : ℕ) (2 * len x - i) ∧
        min (i : ℕ) (2 * len x - i) < vert (marked f) (j + 1) := by
  have hi : (i : ℕ) < 2 * len x + 1 := cell_lt i
  let l : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card :=
    cell _ (min (i : ℕ) (2 * len x - i)) (by rw [len_addMarked]; omega)
  change (DeltaN.pairing.{1}.app x i).bind ((DeltaN.cut 1).map (marked f)) = some j ↔ _
  rw [(pairing_eq_some_iff x i l).2 rfl]
  exact cut_map_eq_some_iff' (marked f) l j

/-- The products over the double of a morphism. -/
theorem pairs_left {c : Fin ((DeltaN.cut 1).obj (DeltaN.double.{1}.op.obj y)).card}
    (hc : DeltaN.pairing.{1}.app y c = some j)
    (b : ∀ i, (DeltaN.cut 1).map (DeltaN.double.{1}.op.map f) i = some c → M)
    (hb : ∀ i hi h, b i hi = a i h) :
    intervalProd (factor M (DeltaN.double.{1}.op.map f) c b)
        (vert (DeltaN.double.{1}.op.map f) c) (vert (DeltaN.double.{1}.op.map f) (c + 1)) =
      intervalProd (continued a) (vert (DeltaN.double.{1}.op.map f) c)
        (vert (DeltaN.double.{1}.op.map f) (c + 1)) := by
  refine intervalProd_congr fun i h₁ h₂ => ?_
  have hi : i < len (DeltaN.double.{1}.op.obj x) := h₂.trans_le (vert_le _ _)
  have hic : (DeltaN.cut 1).map (DeltaN.double.{1}.op.map f) (cell _ i hi) = some c :=
    (cut_map_eq_some_iff' _ _ c).2 ⟨h₁, h₂⟩
  have h : (DeltaN.pairing.{1}.app x ≫ (DeltaN.cut 1).map (marked f)) (cell _ i hi) = some j :=
    (congrFun (DeltaN.pairing.{1}.naturality f) (cell _ i hi)).symm.trans
      ((congrArg (·.bind (DeltaN.pairing.{1}.app y)) hic).trans hc)
  exact (factor_eq _ c b (cell _ i hi) hic).trans
    ((hb _ hic h).trans (continued_eq a (cell _ i hi) h).symm)

/-- The factors of the pairs. -/
theorem pairs_right {i : ℕ} (hi : i < len x)
    (h : (DeltaN.cut 1).map (marked f) (cell _ i (Nat.lt_succ_of_lt hi)) = some j)
    (b : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot (M × Mᵐᵒᵖ) M (len x) i)
    (hb : ∀ i hi, b i hi = pairsMap x i fun c hc => a c (by
      change (DeltaN.pairing.{1}.app x c).bind _ = _
      rw [hc]
      exact hi)) :
    slotFactor f j b i =
      (continued a i, MulOpposite.op (continued a (2 * len x - i))) := by
  refine (slotFactor_eq f j b (cell _ i (Nat.lt_succ_of_lt hi)) hi h).trans ?_
  rw [hb]
  exact (Prod.ext (continued_eq a (doubleCell x i _) _)
    (congrArg MulOpposite.op (continued_eq a (doubleCell x (2 * len x - i) _) _))).symm

end Naturality

variable (M) in
/-- The values of a monoid at the doubles, as pairs and a marked element. -/
def pairs : DeltaN.double.{1}.op ⋙ monoidFam M ⟶ actionFam (M × Mᵐᵒᵖ) M where
  app x := ⟨DeltaN.pairing.{1}.app x, pairsMap x⟩
  naturality {x y} f := TypeProd.hom_ext (DeltaN.pairing.{1}.naturality f) fun j a => by
    let a' : ∀ i, (DeltaN.pairing.{1}.app x ≫ (DeltaN.cut 1).map (marked f)) i = some j → M :=
      fun i hi => a i ((congrFun (DeltaN.pairing.{1}.naturality f) i).trans hi)
    let b : ∀ i, (DeltaN.cut 1).map (marked f) i = some j → Slot (M × Mᵐᵒᵖ) M (len x) i :=
      fun i hi => pairsMap x i fun c hc => a' c (by
        change (DeltaN.pairing.{1}.app x c).bind _ = _
        rw [hc]
        exact hi)
    have hv := vert_le f
    refine Prod.ext (funext fun hj => ?_) (funext fun hj => ?_)
    · have h₁ := pairs_left f a' (c := doubleCell y j (by omega))
        (pairing_doubleCell _ (by omega)) (fun i hi => a i (by
          change ((DeltaN.cut 1).map _ i).bind _ = _
          rw [hi]
          exact pairing_doubleCell _ (by omega))) fun _ _ _ => rfl
      have h₂ := pairs_left f a' (c := doubleCell y (2 * len y - j) (by omega))
        (pairing_doubleCell _ (by omega)) (fun i hi => a i (by
          change ((DeltaN.cut 1).map _ i).bind _ = _
          rw [hi]
          exact pairing_doubleCell _ (by omega))) fun _ _ _ => rfl
      refine (congrArg₂ (fun u v : M => (u, MulOpposite.op v)) h₁ h₂).trans ?_
      change (intervalProd (continued a') (vert _ j) (vert _ (j + 1)),
        MulOpposite.op (intervalProd (continued a') (vert _ (2 * len y - j))
          (vert _ (2 * len y - j + 1)))) =
            intervalProd (slotFactor f j b) (vert f j) (vert f (j + 1))
      rw [vert_double f (i := j) (by omega), if_pos (by omega),
        vert_double f (i := j + 1) (by omega), if_pos (by omega),
        vert_double f (i := 2 * len y - j) (by omega), if_neg (by omega),
        vert_double f (i := 2 * len y - j + 1) (by omega), if_neg (by omega),
        show 2 * len y + 1 - (2 * len y - j) = j + 1 by omega,
        show 2 * len y + 1 - (2 * len y - j + 1) = j by omega]
      have hm : vert f j ≤ vert f (j + 1) := monotone_vert f (Nat.le_succ j)
      have := hv (j + 1)
      refine (intervalProd_pairs (continued a') hm (by omega)).symm.trans
        (intervalProd_congr fun i h₁ h₂ => ?_)
      have hi : i < len x := h₂.trans_le (hv _)
      refine (pairs_right f a' hi ?_ b fun _ _ => rfl).symm
      refine (cut_map_eq_some_iff' _ _ j).2 ?_
      change vert (marked f) j ≤ i ∧ i < vert (marked f) (j + 1)
      rw [vert_marked f hj.le, vert_marked f hj]
      exact ⟨h₁, h₂⟩
    · have h₁ := pairs_left f a' (c := doubleCell y (len y) (by omega))
        (pairing_doubleCell _ (by omega)) (fun i hi => a i (by
          change ((DeltaN.cut 1).map _ i).bind _ = _
          rw [hi]
          exact pairing_doubleCell _ (by omega))) fun _ _ _ => rfl
      refine h₁.trans ?_
      have hm := hv (len y)
      have hmk : (DeltaN.cut 1).map (marked f) (markedCell x) = some j :=
        (cut_marked_markedCell f).trans (congrArg some (Fin.ext (hj.symm : len y = (j : ℕ))))
      have h₂ : intervalProd (slotFactor f j b) (vert f (len y)) (len x) =
          (intervalProd (continued a') (vert f (len y)) (len x), MulOpposite.op
            (intervalProd (continued a') (len x + 1) (2 * len x + 1 - vert f (len y)))) := by
        rw [show len x + 1 = 2 * len x + 1 - len x by omega]
        refine (intervalProd_congr fun i h₁ h₂ => ?_).trans
          (intervalProd_pairs (N := 2 * len x) (continued a') hm (by omega))
        refine pairs_right f a' h₂ ?_ b fun _ _ => rfl
        refine (cut_map_eq_some_iff' _ _ j).2 ?_
        change vert (marked f) j ≤ i ∧ i < vert (marked f) (j + 1)
        rw [hj, vert_marked f le_rfl, vert_marked_last]
        exact ⟨h₁, Nat.lt_succ_of_lt h₂⟩
      change intervalProd (continued a') (vert _ (len y)) (vert _ (len y + 1)) =
        intervalProd (slotFactor f j b) (vert f (len y)) (len x) • (b (markedCell x) hmk).2 rfl
      rw [h₂, vert_double f (i := len y) (by omega), if_pos le_rfl,
        vert_double f (i := len y + 1) (by omega), if_neg (by omega),
        show 2 * len y + 1 - (len y + 1) = len y by omega]
      have h₃ : (b (markedCell x) hmk).2 rfl = continued a' (len x) :=
        (continued_eq a' (doubleCell x (len x) (by omega))
          ((congrArg (·.bind ((DeltaN.cut 1).map (marked f))) (pairing_doubleCell
            (j := markedCell x) _ (show min (len x) (2 * len x - len x) = len x by omega))).trans
              hmk)).symm
      rw [h₃]
      change _ = intervalProd (continued a') (vert f (len y)) (len x) * (continued a' (len x) *
        intervalProd (continued a') (len x + 1) (2 * len x + 1 - vert f (len y)))
      rw [← intervalProd_succ_self (continued a') (len x),
        intervalProd_mul _ (Nat.le_succ _) (by omega), intervalProd_mul _ hm (by omega)]

omit [Monoid M] in
/-- A family of elements is the same as its pairs and its middle element. -/
theorem bijective_pairsMap (x : (DeltaN.{1} 1)ᵒᵖ)
    (j : Fin ((DeltaN.cut 1).obj (DeltaN.addMarked.{1}.op.obj x)).card) :
    Function.Bijective (pairsMap (M := M) x j) := by
  refine ⟨fun a a' h => funext fun i => funext fun hi => ?_, fun s => ?_⟩
  · have hi' := (pairing_eq_some_iff x i j).1 hi
    have hlt : (i : ℕ) < 2 * len x + 1 := cell_lt i
    have key : ∀ (l : ℕ) (hl : l < 2 * len x + 1) (e : (i : ℕ) = l)
        (h : DeltaN.pairing.{1}.app x (doubleCell x l hl) = some j),
        a (doubleCell x l hl) h = a' (doubleCell x l hl) h → a i hi = a' i hi := by
      rintro _ _ rfl _ h
      exact h
    rcases lt_trichotomy (i : ℕ) (len x) with h' | h' | h'
    · exact key j (by omega) (by omega) (pairing_doubleCell _ (by omega))
        (congrArg Prod.fst (congrFun (congrArg Prod.fst h) (by omega)))
    · exact key (len x) (by omega) h' (pairing_doubleCell _ (by omega))
        (congrFun (congrArg Prod.snd h) (by omega))
    · exact key (2 * len x - j) (by omega) (by omega) (pairing_doubleCell _ (by omega))
        (congrArg (fun t : M × Mᵐᵒᵖ => t.2.unop) (congrFun (congrArg Prod.fst h) (by omega)))
  · have hs : ∀ i, DeltaN.pairing.{1}.app x i = some j → min (i : ℕ) (2 * len x - i) = j :=
      fun i => (pairing_eq_some_iff x i j).1
    refine ⟨fun i hi => if h : (i : ℕ) = len x then s.2 (by have := hs i hi; omega) else
      if h' : (i : ℕ) < len x then (s.1 (by have := hs i hi; omega)).1 else
        (s.1 (by have := hs i hi; have : (i : ℕ) < 2 * len x + 1 := cell_lt i; omega)).2.unop, ?_⟩
    refine Prod.ext (funext fun hj => Prod.ext ?_ (MulOpposite.unop_injective ?_))
      (funext fun hj => dif_pos (c := len x = len x) rfl)
    · exact (dif_neg (c := (j : ℕ) = len x) hj.ne).trans (dif_pos (c := (j : ℕ) < len x) hj)
    · exact (dif_neg (c := 2 * len x - (j : ℕ) = len x) (by omega)).trans
        (dif_neg (c := 2 * len x - (j : ℕ) < len x) (by omega))

attribute [local instance] TypeProd.isSymmetricMonoidal_proj isDeltaMonoidal_prodTypes

variable (M) in
/-- **A monoid as a bimodule over itself** is the left module of the action of the pairs. -/
theorem isRegularBimodule_actionModule :
    IsRegularBimodule TypeProd.proj ⟨monoidAlg M, isDeltaAlg_monoidAlg M⟩
      ⟨actionModule (M × Mᵐᵒᵖ) M, (actionModule_toOperad (M × Mᵐᵒᵖ) M).symm ▸
        isLeftModuleObject_actionModule (M × Mᵐᵒᵖ) M⟩ := by
  refine ⟨nerveHomotopy (pairs M), ?_, ?_, ?_, fun x => ?_⟩
  · exact nerveHomotopy_comp_nerveMap_eq_whiskerRight (pairs M) TypeProd.index
  · exact (ι₀_nerveHomotopy _).trans
      (congrArg (nerveMap DeltaN.double.{1}.op ≫ ·) (monoidAlg_fst M)).symm
  · exact (ι₁_nerveHomotopy _).trans
      ((Category.assoc _ _ _).symm.trans (actionModule_source_fst (M × Mᵐᵒᵖ) M)).symm
  · obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact Eq.mpr (congrArg (IsCoCartesianEdge TypeProd.proj)
      (component_nerveHomotopy (pairs M) x))
        (TypeProd.isCoCartesianEdge_of_bijective _ (bijective_pairsMap x))

end FoundationalLemmas.MonoidAction
