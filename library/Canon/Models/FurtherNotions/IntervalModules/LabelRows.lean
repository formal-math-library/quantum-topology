import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.Models.FurtherNotions.IntervalModules.FirstLabels
import Canon.Models.FurtherNotions.IntervalModules.Rows

/-!
# First labels on rows of intervals

On a row of intervals the algebra of first labels on `[-1, 1]` has the same values and the same
products as the monoid of first labels with its two modules.

## Main results

* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_firstLabel`: on the rows the algebra of
  first labels on `[-1, 1]` agrees with the monoid of first labels, which is its own right and left
  module.
-/

open CategoryTheory Limits InfinityCat FoundationalLemmas FactorizationHomology Set
open FactorizationHomology.IntervalOp (constLabelling constLabelling_apply IsLabelling IsBasic
  firstLab_eq_some_iff famRel IsFirst)

namespace ComparisonTheorems.IntervalModules

/-- The three objects of the collage. -/
abbrev sides (G : Type) [Monoid G] : Fin 3 → SelfCollage G :=
  ![Collage.left, Collage.middle, Collage.right]

variable {S : Type}

theorem value_bijective {G : Type} [Monoid G] {i j : Fin 3} (hij : i ≤ j) (hj : (j : ℕ) ≤ i + 1)
    (h : ¬ (i = j ∧ i ≠ 1)) :
    Function.Bijective fun f : sides G i ⟶ sides G j => SelfCollage.value f := by
  fin_cases i <;> fin_cases j <;> first
    | exact Function.bijective_id
    | exact absurd hij (by decide)
    | exact absurd hj (by decide)
    | exact absurd ⟨rfl, by decide⟩ h

theorem bijective_constLabelling_of_nonempty {U : Set ℝ} (hU : U.OrdConnected) (hne : U.Nonempty) :
    Function.Bijective (constLabelling (S := S) U) := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨fun a b hab => ?_, fun g => ⟨g.1 p, Subtype.ext (funext fun t => ?_)⟩⟩
  · exact (constLabelling_apply a hp).symm.trans
      ((congrFun (congrArg Subtype.val hab) p).trans (constLabelling_apply b hp))
  · by_cases ht : t ∈ U
    · exact (constLabelling_apply _ ht).trans (g.2.2 p t (hU.uIcc_subset hp ht))
    · exact ((constLabelling U (g.1 p)).2.eq_none ht).trans (g.2.eq_none ht).symm

/-- The label that a labelling of an interval takes everywhere, as a morphism of the collage. -/
theorem bijective_constLabelling {i j : Fin 3} {U : Set ℝ} (hU : IntervalRow.IsPart i j U)
    (hij : i ≤ j) (hj : (j : ℕ) ≤ i + 1) :
    Function.Bijective fun f : sides (Labels S) i ⟶ sides (Labels S) j =>
      constLabelling U (SelfCollage.value f : Labels S) := by
  rw [IntervalRow.IsPart] at hU
  split_ifs at hU with h
  · subst hU
    obtain ⟨rfl, h1⟩ := h
    have hs : Subsingleton (sides (Labels S) i ⟶ sides (Labels S) i) := by
      fin_cases i
      · exact inferInstanceAs (Subsingleton PUnit)
      · exact absurd rfl h1
      · exact inferInstanceAs (Subsingleton PUnit)
    refine ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨𝟙 _, Subtype.ext (funext fun t => ?_)⟩⟩
    exact ((constLabelling ∅ _).2.eq_none id).trans (g.2.eq_none id).symm
  · exact (bijective_constLabelling_of_nonempty hU.1.2.2.1 hU.1.2.1).comp
      (value_bijective (G := Labels S) hij hj h)

theorem constLabelling_eq_some_iff {U : Set ℝ} {a : Option S} {t : ℝ} {l : S} :
    (constLabelling U a).1 t = some l ↔ t ∈ U ∧ a = some l := by
  by_cases ht : t ∈ U
  · rw [constLabelling_apply a ht, and_iff_right ht]
  · rw [(constLabelling U a).2.eq_none ht]
    exact iff_of_false (Option.some_ne_none l).symm fun h => ht h.1

/-- The functor on rows of intervals given by a monoid, which is its own right and left module. -/
abbrev monoidChains (G : Type) [Monoid G] : IntervalRow.{0} ⥤ TypeProd :=
  IntervalRow.toCells ⋙ (DeltaN.cellular.{1} DeltaN.two).ι.op ⋙ Chain.functor (sides G)

/-- The functor on rows of intervals given by the monoid of first labels. -/
abbrev rowChains (S : Type) : IntervalRow.{0} ⥤ TypeProd :=
  monoidChains (Labels S)

/-- The functor on rows of intervals given by the algebra of first labels on `[-1, 1]`. -/
noncomputable abbrev rowLabels (S : Type) : IntervalRow.{0} ⥤ TypeProd :=
  IntervalRow.toFam ⋙ IntervalOp.Fam.labelFunctor S (Icc (-1) 1)

/-- The labels of the parts of a row as constant labellings of these parts. -/
noncomputable def labelRow (r : IntervalRow.{0}) : (rowChains S).obj r ⟶ (rowLabels S).obj r :=
  ⟨some, fun j x => constLabelling (r.part ((DeltaN.cellEquiv r.shape).symm j))
    (SelfCollage.value (x j rfl) : Labels S)⟩

/-- A labelled part of a row is not empty. -/
theorem nonempty_of_value_eq_of {i j : Fin 3} {U : Set ℝ} (hU : IntervalRow.IsPart i j U)
    (f : sides (Labels S) i ⟶ sides (Labels S) j) {l : S}
    (h : SelfCollage.value f = Labels.of l) : U.Nonempty := by
  rw [IntervalRow.IsPart] at hU
  split_ifs at hU with hij
  · obtain ⟨rfl, h1⟩ := hij
    refine (Labels.of_ne_one l (h.symm.trans ?_)).elim
    fin_cases i
    · rfl
    · exact absurd rfl h1
    · rfl
  · exact hU.1.2.1

/-- The parts of a row are intervals. -/
theorem IntervalRow.ordConnected_part (r : IntervalRow.{0}) (c : DeltaN.Cell r.shape) :
    (r.part c).OrdConnected := by
  have h := r.2.1 c
  rw [IntervalRow.IsPart] at h
  split_ifs at h
  · exact (congrArg OrdConnected h).mpr ordConnected_empty
  · exact h.1.2.2.1

/-- The part of a row with a given number. -/
abbrev IntervalRow.partAt (r : IntervalRow.{0}) (i : Fin (DeltaN.numCells r.shape)) : Set ℝ :=
  r.part ((DeltaN.cellEquiv r.shape).symm i)

/-- The first label of the constant labellings of the parts that a part covers. -/
theorem isFirst_of_value_eq_of {r s : IntervalRow.{0}} (f : r ⟶ s)
    (j : Fin (DeltaN.numCells s.shape))
    (y : ∀ i, ((rowChains S).map f).index i = some j → ((rowChains S).obj r).mem i) {t : ℝ} {l : S}
    (ht : t ∈ s.partAt j)
    (h : SelfCollage.value (((rowChains S).map f).map j y) = Labels.of l) :
    IsFirst (s.partAt j) (famRel ((rowChains S).map f).index j fun i hi =>
      constLabelling (r.partAt i) (SelfCollage.value (y i hi) : Labels S)) t l := by
  obtain ⟨i, hi, hl, hlt⟩ := (Labels.value_famMap_eq_of_iff (S := S) (I := DeltaN.two)
    (sides (Labels S)) ((DeltaN.cellular.{1} DeltaN.two).ι.op.map (IntervalRow.toCells.map f))
    j y l).1 h
  obtain ⟨p, hp⟩ := nonempty_of_value_eq_of (r.2.1 ((DeltaN.cellEquiv r.shape).symm i)) (y i hi) hl
  refine ⟨p, (s.ordConnected_part _).uIcc_subset ((IntervalRow.toFam.map f).down.2.2 i j hi hp) ht,
    ⟨i, hi, constLabelling_eq_some_iff.2 ⟨hp, hl⟩⟩, fun u l' hu _ hl' => ?_⟩
  obtain ⟨i', hi', h'⟩ := hl'
  obtain ⟨hu', hl''⟩ := constLabelling_eq_some_iff.1 h'
  rcases lt_trichotomy (Chain.cell i') (Chain.cell i) with hc | hc | hc
  · exact (Labels.of_ne_one l' (hl''.symm.trans (hlt i' hi' hc))).elim
  · obtain rfl : i' = i :=
      (Chain.num_cell i').symm.trans ((congrArg Chain.num hc).trans (Chain.num_cell i))
    exact Option.some.inj (hl''.symm.trans hl)
  · exact absurd hu (not_le.2 (r.2.2 _ _ hc p hp u hu'))

/-- The labels of the parts of a row are natural in the row. -/
theorem labelRow_naturality {r s : IntervalRow.{0}} (f : r ⟶ s) :
    (rowChains S).map f ≫ labelRow s = labelRow r ≫ (rowLabels S).map f := by
  have key : ∀ (j : Fin (DeltaN.numCells s.shape))
      (y : ∀ i, ((rowChains S).map f).index i = some j → ((rowChains S).obj r).mem i) (t : ℝ)
      (l : S), (constLabelling (s.partAt j)
          (SelfCollage.value (((rowChains S).map f).map j y) : Labels S)).1 t = some l ↔
        IsFirst (s.partAt j) (famRel ((rowChains S).map f).index j fun i hi =>
          constLabelling (r.partAt i) (SelfCollage.value (y i hi) : Labels S)) t l := by
    intro j y t l
    refine constLabelling_eq_some_iff.trans
      ⟨fun h => isFirst_of_value_eq_of f j y h.1 h.2, fun h => ?_⟩
    obtain ⟨p, hp, ⟨i, hi, hl⟩, -⟩ := id h
    refine ⟨hp right_mem_uIcc, ?_⟩
    rcases hv : (SelfCollage.value (((rowChains S).map f).map j y) : Labels S) with _ | l'
    · refine (Labels.of_ne_one l ((constLabelling_eq_some_iff.1 hl).2.symm.trans ?_)).elim
      exact Labels.eq_one_of_value_famMap (S := S) (I := DeltaN.two) (sides (Labels S))
        ((DeltaN.cellular.{1} DeltaN.two).ι.op.map (IntervalRow.toCells.map f)) j y hv i hi
    · exact congrArg some ((isFirst_of_value_eq_of f j y (hp right_mem_uIcc) hv).unique h)
  exact TypeProd.hom_ext (funext fun i => Option.bind_fun_some _) fun j x =>
    Subtype.ext (funext fun t => Option.ext fun l =>
      (key j _ t l).trans firstLab_eq_some_iff.symm)

/-- On rows of intervals, the algebra of first labels and the monoid of first labels with its two
modules are equivalent over pointed finite sets. -/
theorem areNaturallyEquivalentOver_rows (S : Type) :
    AreNaturallyEquivalentOver TypeProd.proj (nerveMap (rowChains S)) (nerveMap (rowLabels S)) := by
  have hiso : ∀ r : IntervalRow.{0}, IsIso (labelRow (S := S) r) := fun r =>
    TypeProd.isIso_of_bijective _ rfl fun j => by
      have hc := r.2.1 ((DeltaN.cellEquiv r.shape).symm j)
      have hb := bijective_constLabelling (S := S) hc
        ((r.cells.obj.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ _))
        (r.cells.property 0 _)
      exact hb.comp ⟨fun x x' h => funext fun i => funext fun hi => by
        obtain rfl := Option.some.inj hi
        exact h, fun a => ⟨fun i hi => Option.some.inj hi ▸ a, rfl⟩⟩
  exact (EquivalentOverSanity.areNaturallyEquivalentOver_nerveMap_iff TypeProd.index).2
    ⟨NatIso.ofComponents (fun r => @asIso _ _ _ _ (labelRow r) (hiso r)) labelRow_naturality,
      fun r => ⟨rfl, rfl⟩⟩

/-- On the rows of intervals the monoid of first labels, with itself as right and as left module,
agrees with the functor of first labels. -/
theorem areNaturallyEquivalentOver_firstLabel (S : Type) :
    AreNaturallyEquivalentOver TypeProd.proj
      (nerveMap IntervalRow.toCells ≫ Chain.alg (sides (Labels S)) ≫ pullback.fst _ _)
      (IntervalRow.famMap ≫ IntervalOp.firstLabel S (Icc (-1) 1)) := by
  rw [Chain.alg_fst]
  exact areNaturallyEquivalentOver_rows S

end ComparisonTheorems.IntervalModules
