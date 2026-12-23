import Canon.Bridge.Proofs.CGP.SlicedIsotopy
import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution

/-!
# The bichrome value of a closed expression

A closed expression in elementary graphs has the value of its sliced diagrams when they are
admissible, and zero else.  The value is invariant under the moves and linear in an inner part:
if a combination of the Reshetikhin–Turaev values of parts with a colour of the ideal at an end
vanishes, so does, for all red colours outside a finite set, the combination of the values of
the expressions that hold the parts in the same surroundings.

## Main definitions

* `Lyubashenko.Bichrome.exprValue`: the value of a closed expression.

## Main results

* `Lyubashenko.Bichrome.exprValue_eq`: it is the value of every sliced diagram of its class.
* `Lyubashenko.Bichrome.exists_sum_mul_exprValue_eq_zero`: linearity in an inner part.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction
open RibbonDiagramB.OtherBridge (line lineIso sliced evalFunctor evaluation_map_sliced)

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F) (red : C → Prop)
  {I : ObjectProperty C} {k : Type w} [Zero k] (t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k)

open Classical in
/-- The value of a closed expression: that of a sliced diagram of its class if this is
admissible, zero else. -/
def exprValue (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) : k :=
  let d : SlicedTangle C (Box C) [] [] := Quotient.out (sliced E)
  if IsAdmissible red I d.slices then value j α red t d.slices else 0

variable {j α red t}

/-- The value of an expression depends only on its class modulo the moves. -/
theorem exprValue_congr {E E' : RibbonDiagramB C FreeMonoidalCategory.unit
    FreeMonoidalCategory.unit} (h : RibbonDiagramB.IsotopicB E E') :
    exprValue j α red t E = exprValue j α red t E' := by
  unfold exprValue
  rw [RibbonDiagramB.OtherBridge.sliced_eq_of_isotopic h]

open Classical in
/-- The value of an expression is that of every sliced diagram of its class. -/
theorem exprValue_eq (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
    (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
      t P (f ≫ g) = t Q (g ≫ f))
    {E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (d : SlicedTangle C (Box C) [] []) (hd : sliced E = homMk (X := 𝟙_ _) (Y := 𝟙_ _) d) :
    exprValue j α red t E =
      if IsAdmissible red I d.slices then value j α red t d.slices else 0 := by
  have h : (Quotient.out (sliced E) : SlicedTangle C (Box C) [] []).Equivalent d :=
    Quotient.exact ((Quotient.out_eq (sliced E)).trans hd)
  obtain ⟨hiff, hval⟩ := value_eq_of_equivalent (red := red) (α := α) hj hI ht h
  rw [exprValue]
  by_cases hA : IsAdmissible red I d.slices
  · rw [if_pos hA, if_pos (hiff.2 hA)]
    exact hval (hiff.2 hA)
  · rw [if_neg hA, if_neg fun h' => hA (hiff.1 h')]

end Value

section Linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {I : ObjectProperty C}
  (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
  (tr : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
  (htr : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    tr P (f ≫ g) = tr Q (g ≫ f))

include hj hI htr

open Classical in
/-- Words that hold blue middles with a colour of the ideal at an end in the same surroundings
have vanishing combinations of values where the evaluations of the middles do. -/
theorem sum_mul_value_middle_eq_zero {red : C → Prop} {ι : Type*} [Fintype ι]
    {b a : List (Sl C)} {l s u : List (TangleEnd C)} (hb : IsPath [] b (l ++ s))
    (ha : IsPath (l ++ u) a []) (d : ι → SlicedTangle C (Box C) s u) (c : ι → k)
    (hblue : ∀ e ∈ s ++ u, ¬ red e.1)
    (hmid : ∀ i, ∀ x ∈ (d i).slices, ∀ e ∈ x.src ++ x.tgt, ¬ red e.1)
    (hP : ∃ e ∈ s ++ u, I e.1)
    (h : ∑ i, c i • ((d i).eval id Contraction.boxMap : lineObj s ⟶ lineObj u) = 0) :
    ∑ i, c i * (if IsAdmissible red I (b ++ ((d i).slices.map (Slice.whisker · l []) ++ a)) then
      value j α red (fun P f => tr P f) (b ++ ((d i).slices.map (Slice.whisker · l []) ++ a))
        else 0) = 0 := by
  by_cases hsab : IsSeparated red b ∧ IsSeparated red a
  swap
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg, mul_zero]
    rintro ⟨hs, -⟩
    rw [isSeparated_append, isSeparated_append] at hs
    exact hsab ⟨hs.1, hs.2.2⟩
  obtain ⟨sb, sa⟩ := hsab
  have hb' : IsPath [] b (l ++ (s ++ [])) := by simpa using hb
  have ha' : IsPath (l ++ (u ++ [])) a [] := by simpa using ha
  have hA : ∀ i, IsAdmissible red I (b ++ ((d i).slices.map (Slice.whisker · l []) ++ a)) := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [isSeparated_append, isSeparated_append]
      refine ⟨sb, isSeparated_iff.2 ((couponsBlue_map_whisker _ _).2
        fun x hx s' t' box e z hz => hmid i x hx z ?_), sa⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_append_left _ (by simp [Slice.src, e, Generator.src, hz])
      · exact List.mem_append_right _ (by simp [Slice.tgt, e, Generator.tgt, hz])
    obtain ⟨z, hz, hzI⟩ := hP
    have hm : IsPath (l ++ (s ++ [])) ((d i).slices.map (Slice.whisker · l []))
        (l ++ (u ++ [])) := (d i).isPath.whisker l []
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨z', hz', -⟩ | ⟨z', hz', e⟩ := exists_mem_ends (red := red) hb (a := z)
        (by simp [hz]) (hblue z (List.mem_append_left _ hz))
      · exact absurd hz' List.not_mem_nil
      · exact ⟨z', by simp [nf_append, Normal.below, hz'], e.symm ▸ hzI⟩
    · obtain ⟨z', hz', -⟩ | ⟨z', hz', e⟩ := exists_mem_ends (red := red) (hb'.append hm) (a := z)
        (by simp [hz]) (hblue z (List.mem_append_right _ hz))
      · exact absurd hz' List.not_mem_nil
      · refine ⟨z', ?_, e.symm ▸ hzI⟩
        rw [← List.append_assoc]
        simp [nf_append, Normal.below] at hz' ⊢
        tauto
  obtain ⟨φ, hφ⟩ := exists_linearMap_value_coupon (j := j) (α := α) (red := red) tr
    (l := l) (r := []) (s := s) (u := u) hb' ha' sb sa
  have hv : ∀ i, value j α red (fun P f => tr P f)
      (b ++ ((d i).slices.map (Slice.whisker · l []) ++ a)) =
        φ ((d i).eval id Contraction.boxMap) := fun i => by
    rw [value_middle_eq_coupon hj hI htr (d i) hblue (fun x hx e he => hmid i x hx e
      (List.mem_append_right _ (by simp [Slice.tgt, he, Generator.tgt]))) hb' ha' (hA i) (.inl hP)]
    exact hφ _
  simp only [hA, if_true, hv]
  simpa only [map_sum, map_smul, map_zero, smul_eq_mul] using congrArg φ h

/-- **The value is linear in an inner part.**  Let a colour of the ideal be at an end of the
parts `D i` and a combination of their Reshetikhin–Turaev values vanish.  For all red colours
outside a finite set the combination of the values of expressions that hold the parts in the
same surroundings vanishes. -/
theorem exists_sum_mul_exprValue_eq_zero {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, θ.hom.app X = (RibbonCategory.twist X).hom) {ι : Type*} [Fintype ι]
    {X Y : FreeMonoidalCategory (C × Bool)} (D : ι → RibbonDiagramB C X Y) (c : ι → k)
    (hP : ∃ e ∈ (line X).ends ++ (line Y).ends, I e.1)
    (h : ∑ i, c i • RibbonDiagramB.eval θ (D i) = 0) :
    ∃ S : Set C, S.Finite ∧ ∀ red : C → Prop, (∀ V ∈ S, ¬ red V) →
      ∀ (Z : FreeMonoidalCategory (C × Bool))
        (A : RibbonDiagramB C FreeMonoidalCategory.unit (Z.tensor X))
        (B : RibbonDiagramB C (Z.tensor Y) FreeMonoidalCategory.unit),
        ∑ i, c i * exprValue j α red (fun P f => tr P f)
          (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) = 0 := by
  classical
  choose d hd using fun i => Quotient.exists_rep (sliced (D i))
  let lines : List (TangleEnd C) := (line X).ends ++ (line Y).ends ++
    Finset.univ.toList.flatMap fun i => (d i).slices.flatMap fun x => x.src ++ x.tgt
  refine ⟨{V | ∃ e ∈ lines, e.1 = V}, (lines.finite_toSet.image Prod.fst).subset
    (fun V ⟨e, he, e'⟩ => ⟨e, he, e'⟩), fun red hred Z A B => ?_⟩
  obtain ⟨dA, hdA⟩ := Quotient.exists_rep (sliced A)
  obtain ⟨dB, hdB⟩ := Quotient.exists_rep (sliced B)
  let W : ι → SlicedTangle C (Box C) [] [] := fun i =>
    dA.comp (((SlicedTangle.id (line Z).ends).tensor (d i)).comp dB)
  have hW : ∀ i, sliced (A.comp (((RibbonDiagramB.id Z).tensor (D i)).comp B)) =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _) (W i) := fun i => by
    show sliced A ≫ (𝟙 (line Z) ⊗ₘ sliced (D i)) ≫ sliced B = _
    rw [← hdA, ← hdB, ← hd i]
    rfl
  have hslices : ∀ i, (W i).slices = dA.slices ++
      ((d i).slices.map (Slice.whisker · (line Z).ends []) ++ dB.slices) := fun i => by
    simp only [W, SlicedTangle.tensor]
    rfl
  -- the evaluations
  have heval : ∀ i,
      ((d i).eval id Contraction.boxMap : lineObj (line X).ends ⟶ lineObj (line Y).ends) =
        (lineIso X).hom ≫ RibbonDiagramB.eval θ (D i) ≫ (lineIso Y).inv := fun i => by
    have h₁ : evalFunctor.map (sliced (D i)) = (d i).eval id Contraction.boxMap := by
      rw [← hd i]
      rfl
    rw [← reassoc_of% evaluation_map_sliced θ hθ (D i), Iso.hom_inv_id, Category.comp_id, h₁]
  rw [Finset.sum_congr rfl fun i _ => congrArg (c i * ·)
    ((exprValue_eq (t := fun P f => tr P f) hj hI htr (W i) (hW i)).trans
      (congrArg (fun w => if IsAdmissible red I w then value j α red (fun P f => tr P f) w else 0)
        (hslices i)))]
  refine sum_mul_value_middle_eq_zero hj hI tr htr dA.isPath dB.isPath d c
    (fun e he => hred _ ⟨e, List.mem_append_left _ he, rfl⟩)
    (fun i x hx e he => hred _ ⟨e, List.mem_append_right _ (List.mem_flatMap.2
      ⟨i, Finset.mem_toList.2 (Finset.mem_univ _), List.mem_flatMap.2 ⟨x, hx, he⟩⟩), rfl⟩) hP ?_
  refine (Finset.sum_congr rfl fun i _ => congrArg (c i • ·) (heval i)).trans ?_
  have h0 := congrArg (fun f => (lineIso X).hom ≫ f ≫ (lineIso Y).inv) h
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul,
    Limits.zero_comp, Limits.comp_zero] at h0
  exact h0

end Linear

end Lyubashenko.Bichrome

end
