/-
The layers at objects of the rows, with short kernel checks.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.LayerInstance
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelModels.BubbleBasics

/-!
# The layers at objects of the rows

A layer acts on a row that fits by the transform of its kernel. At objects this is said by
equalities, whose two sides the kernel meets as they stand, so that it does not unfold the
transforms. The models made by caps from the base objects are bounded coherent, and shifts and
twists keep them.

## Main definitions

* `KernelCalculus.KhovanovStudies.KernelModels.rowIso`,
  `KernelCalculus.KhovanovStudies.KernelModels.rowShiftTwist`

## Main results

* `KernelCalculus.KhovanovStudies.KernelModels.rowTransform_obj_eq`,
  `KernelCalculus.KhovanovStudies.KernelModels.pairUp_obj_eq`
* `KernelCalculus.KhovanovStudies.KernelModels.isBoundedCoherent_of_isModel`
* `KernelCalculus.KhovanovStudies.KernelModels.isModel_shiftTwist`
* `KernelCalculus.KhovanovStudies.KernelModels.layerStepFunctor_additive`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry KernelCalculus.AlgebraicGeometry GradedRingDiagram
  Diagram

open Diagram.FlatWord (FlatFunctors)

open Diagram.FlatWord.FlatFunctors (IsDegenerate)

open CautisKamnitzer KernelCalculus.CautisKamnitzer

open ZeroObject

namespace KernelCalculus.KhovanovStudies.KernelModels

open KernelCalculus

universe v v' u

/-- Functors that keep the base objects and commute with the maxima at models keep the models. -/
theorem isModel_map_of_commutes {R : Type*} [CommRing R] {C : ℕ → Type u}
    [∀ n, Category.{v} (C n)] {F : FlatFunctors.{_, v, v'} R C} {Base : C 0 → Prop}
    (G : ∀ n, C n ⥤ C n) (hbase : ∀ X, Base X → Base ((G 0).obj X))
    (hup : ∀ n i (X : C n), FlatFunctors.IsModel F Base n X → i ≤ n →
      Nonempty ((G (n + 2)).obj ((F.pairUp i n).obj X) ≅ (F.pairUp i n).obj ((G n).obj X)))
    {n : ℕ} {X : C n} (h : FlatFunctors.IsModel F Base n X) :
    FlatFunctors.IsModel F Base n ((G n).obj X) := by
  induction h with
  | base hX hY => exact .base (hbase _ hX) (hY.map (G 0).mapIso)
  | @pairUp n i X Y hX hi hY ih =>
    obtain ⟨e⟩ := hY
    exact .pairUp ih hi ((hup n i X hX hi).map fun g => (G (n + 2)).mapIso e ≪≫ g)

variable (w : Fin 2 → ℤ) {N : ℕ}

section Objects

attribute [local instance] wordOrder

/-- Shifts and twists keep bounded coherent objects. -/
theorem isBoundedCoherent_shiftTwist {a : ℕ} {ha : a ≤ N}
    {X : DerivedCategory (chartDiagram ha 2 w).Modules} (hX : isBoundedCoherent _ X) (s t : ℤ) :
    isBoundedCoherent _ (((chartDiagram ha 2 w).shiftTwist s t).obj X) :=
  isBoundedCoherent_derivedTwist (isBoundedCoherent_shift hX s) t

/-- The transform of a cap keeps shifts and twists. -/
theorem nonempty_capTransform_shiftTwist {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1))
    (s t : ℤ) (X : DerivedCategory (chartDiagram hn 2 w).Modules) :
    Nonempty ((capTransform w hn hn₂ i).obj (((chartDiagram hn 2 w).shiftTwist s t).obj X) ≅
      ((chartDiagram hn₂ 2 w).shiftTwist s t).obj ((capTransform w hn hn₂ i).obj X)) :=
  ⟨(kernelTransformShiftTwistIso w (capKernel w hn hn₂ i) s t).app X⟩

end Objects

theorem guardedFunctor_additive {A B : Type*} [Category* A] [Category* B] [HasZeroObject B]
    [Preadditive A] [Preadditive B] {p : Prop} [Decidable p] (F : p → A ⥤ B)
    (hF : ∀ h, (F h).Additive) : (guardedFunctor p F).Additive := by
  unfold guardedFunctor
  split
  · exact hF _
  · exact ⟨fun {_ _ _ _} => (isZero_zero B).eq_of_src _ _⟩

instance rowTransform_additive (n m : ℕ) (K : ∀ (hn : n ≤ N) (hm : m ≤ N),
    DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules) :
    (rowTransform w N n m K).Additive where
  map_add {X Y f g} := funext fun h' => by
    have := guardedFunctor_additive
      (fun h : n < N => rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)) fun h => by
        have : (rowEval w N n h).Additive := ⟨fun {_ _ _ _} => rfl⟩
        exact inferInstanceAs (_ ⋙ _).Additive
    exact (guardedFunctor (n < N)
      fun h : n < N => rowEval w N n h ⋙ kernelTransform w (K h.le h'.down.le)).map_add

/-- The functors of the layers are additive. -/
instance layerStepFunctor_additive (s : LayerStep) (n : ℕ) :
    (layerStepFunctor w N s n).Additive :=
  rowTransform_additive w _ _ _

/-- The rows that do not fit are degenerate. -/
theorem isDegenerate_rowCategory {n : ℕ} (h : N ≤ n) : IsDegenerate (RowCategory w N) n :=
  fun _ _ => ⟨Pi.isoMk fun h' => absurd h'.down (not_lt.2 h)⟩

/-- An isomorphism of the objects of a row that fits. -/
def rowIso {n : ℕ} (h : n < N) {X Y : RowCategory w N n} (e : X ⟨h⟩ ≅ Y ⟨h⟩) : X ≅ Y :=
  Pi.isoMk fun _ => e

theorem layerKernel_cap {n i : ℕ} (hi : i ≤ n) (hn : n ≤ N) (hn₂ : n + 2 ≤ N) :
    Eq (α := DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hn₂ 2 w)).Modules)
      (layerKernel w N (.inl (false, i)) n hn hn₂) (capKernel w hn hn₂ ⟨i, Nat.lt_succ_of_le hi⟩) :=
  dif_pos (Nat.lt_succ_of_le hi)

theorem layerKernel_cup {n i : ℕ} (hi : i ≤ n) (hn₂ : n + 2 ≤ N) (hn : n ≤ N) :
    Eq (α := DerivedCategory ((chartDiagram hn₂ 2 w).prod (chartDiagram hn 2 w)).Modules)
      (layerKernel w N (.inl (true, i)) (n + 2) hn₂ hn)
      (cupKernel w hn₂ hn ⟨i, Nat.lt_succ_of_le hi⟩) :=
  dif_pos (Nat.lt_succ_of_le hi)

theorem layerKernel_resolution {n i : ℕ} (t e : Bool) (hi : i ≤ n) (hn₂ : n + 2 ≤ N) :
    layerKernel w N (.inr ((t, e), i)) (n + 2) hn₂ hn₂ =
      resolutionKernel w hn₂ t e ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dif_pos (Nat.lt_succ_of_le hi)

/-- A transform between rows at an object of a row that fits. -/
theorem rowTransform_obj_eq {n m : ℕ} (K : ∀ (hn : n ≤ N) (hm : m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hm 2 w)).Modules)
    (hn : n < N) (hm : m < N)
    {K' : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    (hK : K hn.le hm.le = K') (X : RowCategory w N n) :
    (rowTransform w N n m K).obj X ⟨hm⟩ =
      (kernelTransform w (ha := hn.le) (hb := hm.le) K').obj (X ⟨hn⟩) := by
  subst hK
  exact congrArg (fun G : RowCategory w N n ⥤ rowModules w N m ⟨hm⟩ => G.obj X) (dif_pos hn)

/-- The same at functors equal to the two. -/
theorem rows_obj_eq_of_eq {n m : ℕ} {S S' : RowCategory w N n ⥤ RowCategory w N m} (h : S = S')
    {hn : n < N} {hm : m < N} {T T' : DerivedCategory (chartDiagram hn.le 2 w).Modules ⥤
      DerivedCategory (chartDiagram hm.le 2 w).Modules} (h' : T' = T) (X : RowCategory w N n)
    (e : S'.obj X ⟨hm⟩ = T'.obj (X ⟨hn⟩)) : S.obj X ⟨hm⟩ = T.obj (X ⟨hn⟩) := by
  subst h h'
  exact e

theorem capTransform_eq {n : ℕ} (hn : n ≤ N) (hn₂ : n + 2 ≤ N) (i : Fin (n + 1)) :
    kernelTransform w (ha := hn) (hb := hn₂) (capKernel w hn hn₂ i) = capTransform w hn hn₂ i :=
  rfl

theorem cupTransform_eq {n : ℕ} (hn₂ : n + 2 ≤ N) (hn : n ≤ N) (i : Fin (n + 1)) :
    kernelTransform w (ha := hn₂) (hb := hn) (cupKernel w hn₂ hn i) = cupTransform w hn₂ hn i :=
  rfl

variable (hN : 0 < N)

theorem flat_pairUp_eq (i n : ℕ) : (layerFunctors w hN).flat.pairUp i n =
    rowTransform w N n (n + 2) (layerKernel w N (.inl (false, i)) n) :=
  rfl

theorem flat_pairDown_eq (i n : ℕ) : (layerFunctors w hN).flat.pairDown i n =
    rowTransform w N (n + 2) n (layerKernel w N (.inl (true, i)) (n + 2)) :=
  rfl

/-- A maximum puts a cap under an object of a row. -/
theorem pairUp_obj_eq {n i : ℕ} (hi : i ≤ n) (hn : n < N) (hn₂ : n + 2 < N)
    (X : RowCategory w N n) :
    ((layerFunctors w hN).flat.pairUp i n).obj X ⟨hn₂⟩ =
      (capTransform w hn.le hn₂.le ⟨i, Nat.lt_succ_of_le hi⟩).obj (X ⟨hn⟩) :=
  rows_obj_eq_of_eq w (flat_pairUp_eq w hN i n)
    (capTransform_eq w hn.le hn₂.le ⟨i, Nat.lt_succ_of_le hi⟩) X
    (rowTransform_obj_eq w (m := n + 2) (layerKernel w N (.inl (false, i)) n) hn hn₂
      (layerKernel_cap w hi hn.le hn₂.le) X)

/-- A minimum puts a cup under an object of a row. -/
theorem pairDown_obj_eq {n i : ℕ} (hi : i ≤ n) (hn₂ : n + 2 < N) (hn : n < N)
    (X : RowCategory w N (n + 2)) :
    ((layerFunctors w hN).flat.pairDown i n).obj X ⟨hn⟩ =
      (cupTransform w hn₂.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩).obj (X ⟨hn₂⟩) :=
  rows_obj_eq_of_eq w (flat_pairDown_eq w hN i n)
    (cupTransform_eq w hn₂.le hn.le ⟨i, Nat.lt_succ_of_le hi⟩) X
    (rowTransform_obj_eq w (m := n) (layerKernel w N (.inl (true, i)) (n + 2)) hn₂ hn
      (layerKernel_cup w hi hn₂.le hn.le) X)

/-- **Models are bounded coherent.** -/
theorem isBoundedCoherent_of_isModel {n : ℕ} {X : RowCategory w N n}
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    ∀ hn : n < N, isBoundedCoherent _ (X ⟨hn⟩) := by
  induction hX with
  | @base X Y hX hY =>
    intro hn
    obtain ⟨s, t, ⟨e⟩⟩ := hX
    obtain ⟨f⟩ := hY
    exact (isBoundedCoherent _).prop_of_iso
      ((Pi.eval (rowModules w N 0) ⟨hn⟩).mapIso f ≪≫ e).symm
      (isBoundedCoherent_shiftTwist_unit w s t)
  | @pairUp n i X Y _ hi hY ih =>
    intro hn
    obtain ⟨f⟩ := hY
    exact (isBoundedCoherent _).prop_of_iso
      ((Pi.eval (rowModules w N (n + 2)) ⟨hn⟩).mapIso f ≪≫
        eqToIso (pairUp_obj_eq w hN hi (show n < N by omega) hn X)).symm
      (isBoundedCoherent_capTransform w _ _ _ (ih (by omega)))

/-- The shifts and twists of the rows. -/
@[reducible] def rowShiftTwist (s t : ℤ) (n : ℕ) : RowCategory w N n ⥤ RowCategory w N n :=
  Functor.pi fun h => (chartDiagram h.down.le 2 w).shiftTwist s t

theorem rowShiftTwist_obj_apply (s t : ℤ) {n : ℕ} (hn : n < N) (Y : RowCategory w N n) :
    (rowShiftTwist w s t n).obj Y ⟨hn⟩ = ((chartDiagram hn.le 2 w).shiftTwist s t).obj (Y ⟨hn⟩) :=
  rfl

/-- Shifts and twists keep models. -/
theorem isModel_shiftTwist (s t : ℤ) {n : ℕ} {X : RowCategory w N n}
    (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) :
    (layerFunctors w hN).IsModel (pointBase w hN) n ((rowShiftTwist w s t n).obj X) := by
  refine isModel_map_of_commutes (F := (layerFunctors w hN).flat)
    (Base := pointBase w hN) (rowShiftTwist w s t) ?_ ?_ hX
  · rintro Y ⟨a, b, ⟨e⟩⟩
    exact ⟨a + s, b + t, ⟨(GradedRingDiagram.shiftTwist _ s t).mapIso e ≪≫
      (shiftTwistAddIso _ rfl rfl).app _⟩⟩
  · intro n i Y _ hi
    by_cases hn : n + 2 < N
    · have hn₀ : n < N := by omega
      obtain ⟨e⟩ := nonempty_capTransform_shiftTwist w hn₀.le hn.le
        ⟨i, Nat.lt_succ_of_le hi⟩ s t (Y ⟨hn₀⟩)
      exact ⟨rowIso w hn ((GradedRingDiagram.shiftTwist _ s t).mapIso
          (eqToIso (pairUp_obj_eq w hN hi hn₀ hn Y)) ≪≫ e.symm ≪≫
        (eqToIso (pairUp_obj_eq w hN hi hn₀ hn ((rowShiftTwist w s t n).obj Y))).symm)⟩
    · exact isDegenerate_rowCategory w (not_lt.1 hn) _ _

end KernelCalculus.KhovanovStudies.KernelModels

end
