import Canon.HigherCat.AlgGamma
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.Bar
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.GammaFinPointed
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges
import Canon.Lemmas.FurtherNotions.LittleCubes.InertSmash

/-!
# Partitions of the cells of a shape

An interval divided into two parts divides the cells of a shape, and the Segal morphisms of `Γ`
divide the members of a tuple.

## Main results

* `Supplements.isInertPartition_intervalPart`
* `Supplements.isInertPartition_segalMorphism`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat InfinityCat
open FurtherNotions.SingleCube (isInert_smash)

namespace Supplements

variable {n : ℕ}

/-- The map of cells of a map of `Γ` and a map of shapes. -/
abbrev cellsMap {k k' : SegalGamma} (f : k ⟶ k') {I I' : Fin n → SimplexCategory} (g : I' ⟶ I) :
    FinPtd.smash.obj (FinPtd.ofGamma.{u}.obj k, (DeltaN.cut.{u} n).obj (op (DeltaN.of I))) ⟶
      FinPtd.smash.obj (FinPtd.ofGamma.obj k', (DeltaN.cut n).obj (op (DeltaN.of I'))) :=
  FinPtd.smash.map (Prod.mkHom (FinPtd.ofGamma.map f)
    ((DeltaN.cut n).map ((DeltaN.lift.{u} n).map g).op))

/-- A family of pointed maps is an *inert partition* if each of them forgets points and every point
is kept by exactly one of them. -/
structure IsInertPartition {r : ℕ} {a : FinPtd.{u}} {b : Fin r → FinPtd.{u}}
    (α : ∀ i, a ⟶ b i) : Prop where
  isInert : ∀ i, FinPtd.IsInert (α i)
  existsUnique : ∀ j : Fin a.card, ∃! i, α i j ≠ none

/-- The two parts of an interval. -/
def intervalPart (p q : ℕ) (i : Fin 2) : ⦋![p, q] i⦌ ⟶ ⦋p + q⦌ :=
  match i with
  | 0 => SimplexCategory.subinterval 0 p (by omega)
  | 1 => SimplexCategory.subinterval p q le_rfl

/-- A smash product of maps keeps a point if and only if the two maps keep its coordinates. -/
theorem smash_map_ne_none_iff {a b : FinPtd.{u} × FinPtd.{u}} (f : a ⟶ b) (x : Fin a.1.card)
    (y : Fin a.2.card) :
    FinPtd.smash.map f (finProdFinEquiv (x, y)) ≠ none ↔ f.1 x ≠ none ∧ f.2 y ≠ none := by
  change ((f.1 (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1).bind fun x' =>
    (f.2 (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2).map
      fun y' => finProdFinEquiv (x', y')) ≠ none ↔ _
  rw [Equiv.symm_apply_apply]
  cases f.1 x <;> cases f.2 y <;> simp

/-- A map of shapes keeps a cell if and only if, in every direction, the image of the source reaches
from below the cell to above it. -/
theorem cut_map_ne_none_iff {X Y : DeltaN.{u} n} (f : X ⟶ Y) (c : DeltaN.Cell Y.shape) :
    (DeltaN.cut n).map f.op (DeltaN.cellEquiv Y.shape c) ≠ none ↔
      ∀ k, ((f k).toOrderHom 0 : ℕ) ≤ c k ∧ (c k : ℕ) < (f k).toOrderHom (Fin.last _) := by
  change (DeltaN.cutCell f ((DeltaN.cellEquiv Y.shape).symm (DeltaN.cellEquiv Y.shape c))).map
    (DeltaN.cellEquiv X.shape) ≠ none ↔ _
  rw [Equiv.symm_apply_apply, Ne, Option.map_eq_none_iff, DeltaN.cutCell]
  split_ifs with h
  · refine iff_of_true not_false fun k => ?_
    have hk := h k
    rw [Ne, cutIndex_eq_zero_iff, Fin.le_def, Fin.lt_def, Fin.val_succ] at hk
    omega
  · refine iff_of_false (fun h' => h' rfl) fun h' => h fun k => ?_
    have hk := h' k
    rw [Ne, cutIndex_eq_zero_iff, Fin.le_def, Fin.lt_def, Fin.val_succ]
    omega

/-- The parts of an interval move the vertices of a shape in one direction only. -/
theorem sliceFunctor_map_intervalPart_val (d : Fin n) (K : Fin n → SimplexCategory) (p q : ℕ)
    (i : Fin 2) (k : Fin n) (v : Fin (((sliceFunctor d K).obj ⦋![p, q] i⦌ k).len + 1)) :
    ((((sliceFunctor d K).map (intervalPart p q i)) k).toOrderHom v : ℕ) =
      v + if k = d then ![0, p] i else 0 := by
  fin_cases i
  · refine (sliceFunctor_map_front_val d K p q k v).trans ?_
    split_ifs <;> rfl
  · exact sliceFunctor_map_back_val d K p q k v

/-- The parts of an interval are inert. -/
theorem isInert_intervalPart (d : Fin n) (K : Fin n → SimplexCategory) (p q : ℕ) (i : Fin 2) :
    DeltaN.IsInert ((DeltaN.lift.{u} n).map ((sliceFunctor d K).map (intervalPart p q i))) :=
  fun j v => (sliceFunctor_map_intervalPart_val d K p q i j v).trans ((add_comm _ _).trans
    (congrArg (· + (v : ℕ))
      ((sliceFunctor_map_intervalPart_val d K p q i j 0).trans (zero_add _)).symm))

/-- The parts of an interval divide the cells of a shape. -/
theorem isInertPartition_intervalPart (k : SegalGamma) (d : Fin n) (K : Fin n → SimplexCategory)
    (p q : ℕ) : IsInertPartition fun i =>
      cellsMap.{u} (𝟙 k) ((sliceFunctor d K).map (intervalPart p q i)) := by
  have hval := sliceFunctor_map_intervalPart_val d K p q
  refine ⟨fun i => isInert_smash _ ?_ ?_, fun z => ?_⟩
  · exact (congrArg FinPtd.IsInert (FinPtd.ofGamma.{u}.map_id k)).mpr (FinPtd.isInert_id _)
  · exact DeltaN.existsUnique_cut_map_eq_some_of_isInert (isInert_intervalPart d K p q i)
  · obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv ((sliceFunctor d K).obj ⦋p + q⦌)).surjective y
    have key : ∀ i : Fin 2, cellsMap.{u} (𝟙 k) ((sliceFunctor d K).map (intervalPart p q i))
        (finProdFinEquiv (x, DeltaN.cellEquiv ((sliceFunctor d K).obj ⦋p + q⦌) c)) ≠ none ↔
          (i = 0 ↔ (c d : ℕ) < p) := fun i => by
      refine (smash_map_ne_none_iff _ x _).trans ((and_iff_right ?_).trans
        ((cut_map_ne_none_iff _ c).trans ?_))
      · exact (congrFun (FinPtd.ofGamma.{u}.map_id k) x).trans_ne (Option.some_ne_none x)
      have hc : ∀ j, (c j : ℕ) < if j = d then p + q else (K j).len := fun j =>
        (c j).2.trans_eq (sliceFunctor_len d K _ j)
      have hl : ∀ j, ((((sliceFunctor d K).map (intervalPart p q i)) j).toOrderHom
          (Fin.last _) : ℕ) = (if j = d then ![p, q] i else (K j).len) +
            if j = d then ![0, p] i else 0 := fun j =>
        (hval i j (Fin.last _)).trans (congrArg (· + _) (sliceFunctor_len d K _ j))
      have h₀ : ∀ j, ((((sliceFunctor d K).map (intervalPart p q i)) j).toOrderHom 0 : ℕ) =
          if j = d then ![0, p] i else 0 := fun j => (hval i j 0).trans (zero_add _)
      refine Iff.trans (forall_congr' fun j => and_congr (iff_of_eq (congrArg (· ≤ _) (h₀ j)))
        (iff_of_eq (congrArg (_ < ·) (hl j)))) ?_
      constructor
      · intro h
        have hd := h d
        rw [if_pos rfl, if_pos rfl] at hd
        fin_cases i <;> simp at hd ⊢ <;> omega
      · intro h j
        have hj := hc j
        by_cases hjd : j = d
        · subst hjd
          rw [if_pos rfl] at hj
          rw [if_pos rfl, if_pos rfl]
          fin_cases i <;> simp at h ⊢ <;> omega
        · rw [if_neg hjd] at hj
          rw [if_neg hjd, if_neg hjd]
          exact ⟨Nat.zero_le _, hj⟩
    simp only [key]
    by_cases h : (c d : ℕ) < p
    · exact ⟨0, iff_of_true rfl h, fun i hi => hi.2 h⟩
    · exact ⟨1, iff_of_false (by decide) h, fun i hi => by
        fin_cases i
        · exact absurd (hi.1 rfl) h
        · rfl⟩

/-- The Segal morphisms divide the members of a tuple. -/
theorem isInertPartition_segalMorphism (m : ℕ) (I : Fin n → SimplexCategory) :
    IsInertPartition fun β : Fin m => cellsMap.{u} (SegalGamma.segalMorphism m β) (𝟙 I) := by
  have h₁ := fun β => FinPtd.ofGamma_map_segalMorphism.{u} m β
  have h₂ : (DeltaN.cut.{u} n).map ((DeltaN.lift n).map (𝟙 I)).op = 𝟙 _ :=
    (DeltaN.cut n).map_id _
  have hρ : ∀ β x : Fin m, FinPtd.rho.{u} m β x ≠ none ↔ β = x := fun β x => by
    change (if x = β then some (0 : Fin 1) else none) ≠ none ↔ _
    split_ifs with h
    · exact iff_of_true (Option.some_ne_none _) h.symm
    · exact iff_of_false (fun h' => h' rfl) (Ne.symm h)
  refine ⟨fun β => isInert_smash _ ?_ ?_, fun z => ?_⟩
  · refine (congrArg FinPtd.IsInert (h₁ β)).mpr fun j => ⟨β, ?_, fun y hy => ?_⟩
    · exact (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    · by_contra hne
      exact nomatch hy.symm.trans (if_neg hne)
  · exact (congrArg FinPtd.IsInert h₂).mpr (FinPtd.isInert_id _)
  · obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective z
    have key : ∀ β : Fin m, cellsMap.{u} (SegalGamma.segalMorphism m β) (𝟙 I)
        (finProdFinEquiv (x, y)) ≠ none ↔ β = x := fun β => by
      refine (smash_map_ne_none_iff _ x y).trans ((and_iff_left ?_).trans ?_)
      · exact (congrFun h₂ y).trans_ne (Option.some_ne_none y)
      · exact (iff_of_eq (congrArg (· ≠ none) (congrFun (h₁ β) x))).trans (hρ β x)
    simp only [key]
    exact ⟨x, rfl, fun _ h => h⟩

end Supplements
