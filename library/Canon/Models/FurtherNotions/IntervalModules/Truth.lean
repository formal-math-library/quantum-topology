import Canon.Lemmas.ComparisonTheorems.IntervalModules.TruthAlgebras
import Canon.Lemmas.FactorizationHomology.AssocRL.EndIntervals
import Canon.Models.FurtherNotions.IntervalModules.Rows

/-!
# The modules of a truth-valued functor on the disks in `[-1, 1]`

In the symmetric monoidal ∞-category of truth values, with the disjunction as tensor product, three
propositions give a functor on the disks in `[-1, 1]`, an algebra over `AssocRL`, and a triple of an
algebra and two modules.  On the intervals the functor agrees with the algebra over `AssocRL`, or
with the triple, exactly when the values agree.

## Main results

* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_stepAlg_iff_isPart`: the criterion for
  the triple that a monotone predicate on the boxes of `[2]` gives.
* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_truthTriple_iff`: the criterion for the
  triple of three propositions.
* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_truthAlgebra_truthFunctor_iff`: the
  criterion for the algebra over `AssocRL`.
-/

open CategoryTheory Limits SSet Simplicial Opposite Set InfinityCat FactorizationHomology PropFam
open ComparisonTheorems.IntervalAlgebra

namespace ComparisonTheorems.IntervalModules

variable {φ : Set ℝ → Prop} (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V)
  {Pval : (DeltaN.corolla.{1} 1 ⟶ DeltaN.of DeltaN.two) → Prop}
  (hmono : ∀ ξ ξ', DeltaN.BoxLE ξ ξ' → Pval ξ → Pval ξ')

/-- The values of a triple and of a property of subsets are naturally equivalent on the rows exactly
when they agree on each step of each row. -/
theorem areNaturallyEquivalentOver_stepAlg_iff :
    AreNaturallyEquivalentOver proj.{1}
        (nerveMap IntervalRow.toCells.{0} ≫ stepAlg hmono ≫ pullback.fst _ _)
        (IntervalRow.famMap ≫ IntervalOp.ofPred φ hφ) ↔
      ∀ (r : IntervalRow.{0}) (c : DeltaN.Cell r.shape),
        Pval (DeltaN.cellHom.{1} r.shape c ≫ r.cells.obj.hom) ↔ φ (r.part c) := by
  constructor
  · intro h r c
    exact (val_iff_of_areNaturallyEquivalentOver (F := IntervalRow.toCells)
      (G := IntervalRow.toFam) h r c (DeltaN.cellEquiv r.shape c) rfl).trans
        (iff_of_eq (congrArg (fun c => φ (r.part c)) (Equiv.symm_apply_apply _ c)))
  · intro h
    rw [stepAlg_fst]
    refine (areNaturallyEquivalentOver_nerveMap_iff (P := index)
      (F := IntervalRow.toCells ⋙ stepFunctor hmono)
      (G := IntervalRow.toFam ⋙ IntervalOp.Fam.predFunctor φ hφ)).2 ⟨NatIso.ofComponents
      (fun r => ⟨⟨some, fun a b hab ha => ?_⟩, ⟨some, fun a b hab ha => ?_⟩,
        Subtype.ext rfl, Subtype.ext rfl⟩) fun {r s} f => Subtype.ext ?_, fun r => ⟨rfl, rfl⟩⟩
    · obtain rfl := Option.some.inj hab
      exact (h r _).1 ha
    · obtain rfl := Option.some.inj hab
      exact (h r _).2 ha
    · funext a
      exact Option.bind_fun_some _

/-- The triple that a monotone predicate on boxes gives and a property of subsets agree on the rows
exactly when the value of every step is the value of every part for it. -/
theorem areNaturallyEquivalentOver_stepAlg_iff_isPart :
    AreNaturallyEquivalentOver proj.{1}
        (nerveMap IntervalRow.toCells.{0} ≫ stepAlg hmono ≫ pullback.fst _ _)
        (IntervalRow.famMap ≫ IntervalOp.ofPred φ hφ) ↔
      ∀ (i j : Fin 3) (h : i ≤ j), (j : ℕ) ≤ i + 1 → ∀ U, IntervalRow.IsPart i j U →
        (Pval (DeltaN.box.{1} (I := DeltaN.two) i j h) ↔ φ U) := by
  refine ⟨fun h i j hij hij' U hU => ?_, fun h =>
    (areNaturallyEquivalentOver_stepAlg_iff hφ hmono).2 fun r c => ?_⟩
  · exact box_iff_of_areNaturallyEquivalentOver (F := IntervalRow.toCells) (G := IntervalRow.toFam)
      h (IntervalRow.one i j hij hij' U hU) hij hij' rfl one_pos rfl
  · have hb : DeltaN.cellHom.{1} r.shape c ≫ r.cells.obj.hom = DeltaN.box
        ((r.cells.obj.hom 0).toOrderHom (c 0).castSucc)
        ((r.cells.obj.hom 0).toOrderHom (c 0).succ)
        ((r.cells.obj.hom 0).toOrderHom.monotone (Fin.castSucc_le_succ _)) := by
      refine DeltaN.hom_ext_lo_hi ?_ ?_
      · exact congrArg (r.cells.obj.hom 0).toOrderHom
          (SimplexCategory.mkOfSucc_homToOrderHom_zero (c 0))
      · exact congrArg (r.cells.obj.hom 0).toOrderHom
          (SimplexCategory.mkOfSucc_homToOrderHom_one (c 0))
    rw [hb]
    exact h _ _ _ (r.cells.2 0 (c 0)) _ (r.2.1 c)

/-- The values of the functor of truth values on the parts of a row. -/
theorem truthProperty_part {M A N : Prop} {i j : Fin 3} {U : Set ℝ}
    (hU : IntervalRow.IsPart i j U) :
    truthProperty M A N U ↔ ¬ (i = j ∧ i ≠ 1) ∧ (M ∧ i = 0 ∨ A ∨ N ∧ j = 2) := by
  rw [IntervalRow.IsPart] at hU
  split_ifs at hU with h
  · subst hU
    exact iff_of_false (by rintro (h | h | h) <;> simp at h) fun h' => h'.1 h
  · rw [and_iff_right h, truthProperty, hU.2.1, hU.2.2, and_iff_left hU.1.2.1]

/-- The values of the triple of truth values on the steps. -/
theorem boxValue_box {M A N : Prop} {i j : Fin 3} (h : i ≤ j) (h' : (j : ℕ) ≤ i + 1) :
    boxValue M A N (DeltaN.box.{1} (I := DeltaN.two) i j h) ↔
      ¬ (i = j ∧ i ≠ 1) ∧ (M ∧ i = 0 ∨ A ∨ N ∧ j = 2) := by
  change M ∧ i ≤ (0 : Fin 3) ∧ (1 : Fin 3) ≤ j ∨ A ∧ i ≤ (1 : Fin 3) ∧ (1 : Fin 3) ≤ j ∨
    N ∧ i ≤ (1 : Fin 3) ∧ (2 : Fin 3) ≤ j ↔ _
  fin_cases i <;> fin_cases j <;> simp at h h' ⊢

/-- The triple `M'`, `A'`, `N'` and the functor with the values `M`, `A`, `N` agree on the rows of
intervals exactly when their values on the three kinds of intervals agree. -/
theorem areNaturallyEquivalentOver_truthTriple_iff {M A N M' A' N' : Prop} :
    AreNaturallyEquivalentOver proj.{1}
        (nerveMap IntervalRow.toCells.{0} ≫ truthTriple M' A' N' ≫ pullback.fst _ _)
        (IntervalRow.famMap ≫ truthFunctor M A N) ↔
      (M ∨ A ↔ M' ∨ A') ∧ (A ↔ A') ∧ (A ∨ N ↔ A' ∨ N') := by
  refine (areNaturallyEquivalentOver_stepAlg_iff_isPart truthProperty_mono boxValue_mono).trans
    ⟨fun h => ?_, ?_⟩
  · have key {i j : Fin 3} (hij : i ≤ j) (hij' : (j : ℕ) ≤ i + 1) {U : Set ℝ}
        (hU : IntervalRow.IsPart i j U) :=
      ((truthProperty_part hU).symm.trans (h i j hij hij' U hU).symm).trans (boxValue_box hij hij')
    have h₁ := key (i := 0) (j := 1) (by decide) (by decide)
      (IntervalRow.isPart_zero_one_iff.2 ⟨1, by norm_num, le_rfl, rfl⟩)
    have h₂ := key (i := 1) (j := 1) (by decide) (by decide)
      (IntervalRow.isPart_one_one_iff.2 ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩)
    have h₃ := key (i := 1) (j := 2) (by decide) (by decide)
      (IntervalRow.isPart_one_two_iff.2 ⟨-1, le_rfl, by norm_num, rfl⟩)
    exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩ i j h h' U hU
    rw [boxValue_box h h', truthProperty_part hU]
    fin_cases i <;> fin_cases j <;> simp at h h' ⊢ <;> tauto

/-- The intervals of `[-1, 1]` with the colour `L` are those that contain `-1`. -/
theorem colour_Icc_eq_L_iff {I : Set ℝ} :
    IntervalFam.colour (Icc (-1) 1) I = .L ↔ -1 ∈ I := by
  rw [colour_eq_L_iff]
  exact ⟨fun ⟨x, hx, hx'⟩ => hx'.unique (isLeast_Icc (by norm_num)) ▸ hx,
    fun h => ⟨_, h, isLeast_Icc (by norm_num)⟩⟩

/-- The intervals of `[-1, 1]` with the colour `R` are those that contain `1`. -/
theorem colour_Icc_eq_R_iff {I : Set ℝ} (hI : IntervalOp.IsBasic (Icc (-1) 1) I) :
    IntervalFam.colour (Icc (-1) 1) I = .R ↔ 1 ∈ I := by
  rw [colour_eq_R_iff hI]
  exact ⟨fun ⟨x, hx, hx'⟩ => hx'.unique (isGreatest_Icc (by norm_num)) ▸ hx,
    fun h => ⟨_, h, isGreatest_Icc (by norm_num)⟩⟩

/-- The functor of truth values has on an interval the value of the colour of this interval. -/
theorem truthProperty_iff_colourValue {M A N : Prop} {I : Set ℝ}
    (hI : IntervalOp.IsBasic (Icc (-1) 1) I) :
    truthProperty M A N I ↔ colourValue M A N (IntervalFam.colour (Icc (-1) 1) I) := by
  rw [truthProperty, colourValue, colour_Icc_eq_L_iff, colour_Icc_eq_R_iff hI,
    and_iff_left hI.2.1]

/-- The algebra over `AssocRL` with the values `M'`, `A'`, `N'` and the functor with the values `M`,
`A`, `N` agree on the families of intervals exactly when their values on the three kinds of
intervals agree. -/
theorem areNaturallyEquivalentOver_truthAlgebra_truthFunctor_iff {M A N M' A' N' : Prop} :
    AreNaturallyEquivalentOver proj.{1}
        (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ truthAlgebra M' A' N')
        (IntervalFam.discs (Icc (-1) 1) ≫ truthFunctor M A N) ↔
      (M ∨ A ↔ M' ∨ A') ∧ (A ↔ A') ∧ (A ∨ N ↔ A' ∨ N') := by
  refine areNaturallyEquivalentOver_truthAlgebra_iff.trans
    ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ I hI => ?_⟩
  · have key {I : Set ℝ} (hI : IntervalOp.IsBasic (Icc (-1) 1) I) :=
      ((truthProperty_iff_colourValue hI).trans (h I hI)).symm
    have h₁ := key (IntervalOp.isBasic_Icc_iff.2 (.inl ⟨1, by norm_num, le_rfl, rfl⟩))
    have h₂ := key (IntervalOp.isBasic_Icc_iff.2
      (.inr (.inl ⟨-1, 1, le_rfl, by norm_num, le_rfl, rfl⟩)))
    have h₃ := key (IntervalOp.isBasic_Icc_iff.2 (.inr (.inr ⟨-1, le_rfl, by norm_num, rfl⟩)))
    exact ⟨by simpa [truthProperty] using h₁, by simpa [truthProperty] using h₂,
      by simpa [truthProperty] using h₃⟩
  · rw [truthProperty_iff_colourValue hI]
    rcases colour_cases (IntervalFam.colour (Icc (-1) 1) I) with h | h | h <;> rw [h]
    · simpa [colourValue] using h₂.symm
    · simpa [colourValue] using h₁.symm
    · simpa [colourValue] using h₃.symm

end ComparisonTheorems.IntervalModules
