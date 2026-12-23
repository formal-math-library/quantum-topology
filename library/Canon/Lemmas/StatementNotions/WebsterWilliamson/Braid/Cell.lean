import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Braid.Tail
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClassHomotopy
import Canon.Lemmas.StatementNotions.WebsterWilliamson.HomotopyInvariance
import Mathlib.Topology.LocalAtTarget

/-!
# The two pieces of the space of a braid word

Where the matrix of the first letter is triangular, the space of a braid word is that of the word
without this letter. The complement is contracted, over the space of the word without this letter,
to the section where the letter exchanges its two strands.
-/

open CategoryTheory TopologicalSpace unitInterval
open TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson Soergel

universe w

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

/-- The coordinates with the second entry of the row of the first letter multiplied. -/
def Coordinates.squeeze (s : ℝ) (x : Coordinates (l :: w)) (hx : (x.1 0).1.1 ≠ 0) :
    Coordinates (l :: w) :=
  .cons l ⟨((x.1 0).1.1, s * (x.1 0).1.2), fun h ↦ hx (congrArg Prod.fst h)⟩ x.tail

theorem Coordinates.smul_squeeze (t : torus (l :: w)) (s : ℝ) (x : Coordinates (l :: w))
    (hx : (x.1 0).1.1 ≠ 0) (hx' : ((t • x).1 0).1.1 ≠ 0) :
    t • x.squeeze s hx = (t • x).squeeze s hx' := by
  refine (Coordinates.cons_tail _).symm.trans (congrArg₂ _ (Subtype.ext (Prod.ext rfl ?_)) rfl)
  change _ * (s * (x.1 0).1.2) / _ = s * (_ * (x.1 0).1.2 / _)
  ring

namespace OpenBraid

variable (l w) in
/-- The points where the matrix of the first letter is triangular. -/
abbrev firstWall : Closeds (OpenBraid (l :: w)) := wall (w := l :: w) (0 : Fin (w.length + 1))

variable (l w) in
/-- The points where the matrix of the first letter is not triangular. -/
abbrev cell : Opens (OpenBraid (l :: w)) := (firstWall l w).compl

theorem mk_mem_cell_iff {x : Coordinates (l :: w)} : mk x ∈ cell l w ↔ (x.1 0).1.1 ≠ 0 := Iff.rfl

theorem exists_contract : ∃ f : C(cell l w × I, cell l w), ∀ s x (hx : (x.1 0).1.1 ≠ 0),
    (f (⟨mk x, mk_mem_cell_iff.2 hx⟩, s)).1 = mk (x.squeeze (1 - s) hx) := by
  let q := (cell l w : Set (OpenBraid (l :: w))).restrictPreimage mk
  have hq : IsOpenQuotientMap (Prod.map q (id : I → I)) :=
    (isOpenQuotientMap_mk.restrictPreimage _).prodMap IsOpenQuotientMap.id
  let g : C(mk ⁻¹' (cell l w : Set (OpenBraid (l :: w))) × I, cell l w) :=
    { toFun := fun z ↦ ⟨mk (z.1.1.squeeze (1 - z.2) z.1.2), mk_mem_cell_iff.2 z.1.2⟩
      continuous_toFun := by
        have h₀ : Continuous fun z : mk ⁻¹' (cell l w : Set (OpenBraid (l :: w))) × I ↦
            (z.1.1.1 0).1 := (Coordinates.continuous_row (w := l :: w)
              (0 : Fin (w.length + 1))).comp (continuous_subtype_val.comp continuous_fst)
        refine Continuous.subtype_mk (mk.continuous.comp (Coordinates.continuous_cons.comp
          (.prodMk (.subtype_mk ?_ _) (Coordinates.continuous_tail.comp
            (continuous_subtype_val.comp continuous_fst))))) _
        have h₁ := h₀.fst
        have h₂ := h₀.snd
        fun_prop }
  have hg : Function.FactorsThrough g (Prod.map q (id : I → I)) := fun ⟨x, s⟩ ⟨x', s'⟩ h ↦ by
    obtain ⟨hx, rfl⟩ := Prod.mk.inj h
    obtain ⟨t, ht⟩ := mk_eq_mk_iff.1
      (congrArg (fun y : cell l w ↦ y.1) (show q x = q x' from hx) :)
    refine Subtype.ext (mk_eq_mk_iff.2 ⟨t, ?_⟩)
    obtain ⟨x', hx'⟩ := x'
    obtain rfl : t • x.1 = x' := ht
    exact Coordinates.smul_squeeze t _ _ _ _
  refine ⟨hq.isQuotientMap.lift (f := ⟨_, hq.continuous⟩) g hg, fun s x hx ↦ ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun
    (hq.isQuotientMap.lift_comp (f := ⟨_, hq.continuous⟩) g hg) (⟨x, hx⟩, s))

/-- The contraction of the points where the matrix of the first letter is not triangular. -/
def contract : C(cell l w × I, cell l w) := exists_contract.choose

theorem contract_mk (s : I) {x : Coordinates (l :: w)} (hx : (x.1 0).1.1 ≠ 0) :
    (contract (⟨mk x, mk_mem_cell_iff.2 hx⟩, s)).1 = mk (x.squeeze (1 - s) hx) :=
  exists_contract.choose_spec s x hx

theorem tail_contract (y : cell l w × I) : tail (contract y).1 = tail y.1.1 := by
  obtain ⟨⟨y, hy⟩, s⟩ := y
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  exact (congrArg tail (contract_mk s hy)).trans rfl

theorem contract_zero (y : cell l w) : contract (y, 0) = y := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  refine Subtype.ext ((contract_mk 0 hy).trans (congrArg mk ?_))
  refine Eq.trans (b := Coordinates.cons l (x.1 0) x.tail) ?_ x.cons_tail
  exact congrArg (Coordinates.cons l · x.tail) (Subtype.ext (Prod.ext rfl (by simp)))

theorem contract_one (y : cell l w) : (contract (y, 1)).1 = swap (tail y.1) := by
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective y
  refine (contract_mk 1 hy).trans (Eq.symm (mk_cons_eq_mk_cons_iff.2 ⟨Units.mk0 _ hy, ?_⟩))
  exact Prod.ext (mul_one _).symm (by simp)

theorem swap_mem_cell (x : OpenBraid w) : swap x ∈ cell l w := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective x
  exact mk_mem_cell_iff.2 one_ne_zero

theorem double_mem_firstWall (x : OpenBraid w) : double x ∈ firstWall l w := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective x
  rfl

variable (R : Type) [Ring R]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} R) X)]

/-- Over the space of the word without its first letter, the points where the matrix of this letter
is not triangular have the cohomology of a point. -/
theorem isIso_unit_cell : IsIso (directImageAdjunction R
    ((cell l w).inclusion' ≫ TopCat.ofHom tail : _ ⟶ TopCat.of (OpenBraid w))).unit := by
  have : T2Space ((Opens.toTopCat (TopCat.of (OpenBraid (l :: w)))).obj (cell l w)) :=
    inferInstanceAs (T2Space (cell l w))
  exact isIso_unit_of_fibreHomotopy
    (s := TopCat.ofHom ⟨fun x ↦ ⟨swap x, swap_mem_cell x⟩, by fun_prop⟩)
    (ConcreteCategory.hom_ext _ _ tail_swap) (TopCat.ofHom contract)
    (ConcreteCategory.hom_ext _ _ contract_zero)
    (ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (contract_one y))
    (ConcreteCategory.hom_ext _ _ tail_contract)

/-- The points where the matrix of the first letter is triangular have the complexes of the word
without this letter. -/
theorem isIso_unit_firstWall : IsIso (directImageAdjunction R
    (closedIncl (X := TopCat.of (OpenBraid (l :: w))) (firstWall l w) ≫
      TopCat.ofHom tail)).unit :=
  isIso_unit_of_fibreHomotopy
    (s := TopCat.ofHom ⟨fun x ↦ ⟨double x, double_mem_firstWall x⟩, by fun_prop⟩)
    (ConcreteCategory.hom_ext _ _ tail_double) (cylinderProj _) rfl
    (ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext (double_tail y.2).symm) rfl

end OpenBraid

end WebsterWilliamson
