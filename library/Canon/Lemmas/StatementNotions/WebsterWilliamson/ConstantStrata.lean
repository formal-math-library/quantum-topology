import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Purity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.UnitShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Filtration
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenLoci

/-!
# Constant sheaves on the strata

The restriction of a constant sheaf on a closed stratum to a stratum is constant. By purity the
derived sections with support in the stratum are a shifted constant sheaf.

## Main results

* `WebsterWilliamson.nonempty_stratumPart_false_iso`, `nonempty_stratumPart_true_iso`: the
  restrictions to a stratum.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts

section Single

open DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

section

variable [EnoughInjectives A] (G : A ⥤ A) [G.Additive]

/-- Right derived functors commute with shifts. -/
def rightDerivedShiftIso (X : DerivedCategory.Plus A) (n : ℤ) :
    G.rightDerivedFunctorPlus.obj (X⟦n⟧) ≅ (G.rightDerivedFunctorPlus.obj X)⟦n⟧ :=
  letI := G.rightDerivedPlusCommShift
  (G.rightDerivedFunctorPlus.commShiftIso n).app X

/-- The right derived functor of an exact functor, on an object in one degree. -/
def rightDerivedExactShiftIso [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : A)
    (n : ℤ) : G.rightDerivedFunctorPlus.obj (((Plus.singleFunctor A 0).obj X)⟦n⟧) ≅
      ((Plus.singleFunctor A 0).obj (G.obj X))⟦n⟧ :=
  rightDerivedShiftIso G _ n ≪≫ (shiftFunctor _ n).mapIso ((rightDerivedSingleIso G).app X)

end

/-- An object in degree zero, shifted. -/
def singleShiftIso (X : A) (d : ℤ) :
    ((Plus.singleFunctor A 0).obj X)⟦d⟧ ≅ (Plus.singleFunctor A (-d)).obj X :=
  ((Plus.singleFunctors A).shiftIso d (-d) 0 (add_neg_cancel d)).app X

variable {K : DerivedCategory.Plus A} {X : A} {d j : ℤ}

theorem nonempty_homology_iso (e : Nonempty (K ≅ ((Plus.singleFunctor A 0).obj X)⟦d⟧))
    (hj : j = -d) : Nonempty ((Plus.homologyFunctor A j).obj K ≅ X) := by
  subst hj
  exact e.map fun e ↦ (Plus.homologyFunctor A _).mapIso (e ≪≫ singleShiftIso X d) ≪≫
    (singleFunctorCompHomologyFunctorIso A (-d)).app X

theorem isZero_homology (e : Nonempty (K ≅ ((Plus.singleFunctor A 0).obj X)⟦d⟧)) (hj : j ≠ -d) :
    IsZero ((Plus.homologyFunctor A j).obj K) := by
  obtain ⟨e⟩ := e
  refine IsZero.of_iso ?_ ((Plus.homologyFunctor A j).mapIso (e ≪≫ singleShiftIso X d))
  obtain hj | hj := hj.lt_or_gt
  · exact Plus.isZero_homology_of_isGE _ (-d) j hj
  · exact Plus.isZero_homology_of_isLE _ (-d) j hj

end Single

namespace QuotientStack

open DerivedCategory

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {O : Type} [CommRing O]

section Closed

variable (M : ℕᵒᵖ ⥤ ModuleCat.{0} O) (θ : Aut M) {Z : Set (SemiInvariant S)} {c : SemiInvariant S}
  (n : ℤ)

variable (Z c) in
/-- The restriction of the sheaf of locally constant functions to the zeros of a function. -/
theorem nonempty_closedPart_false_iso : Nonempty ((closedPart F O c.openPart false).obj
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ Z))⟦n⟧) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ (insert c Z)))⟦n⟧) := by
  obtain ⟨_, _⟩ := exact_cokernel_counit (extensionByZeroAdjunction F O c.openPart)
    (restrictionAdjunction F O c.openPart)
  have h₁ := isIso_cokernel_map (F := F) M θ Z c
  have h₂ := isIso_cokernel_π_app (F := F) M θ c (Set.mem_insert c Z)
  let e := asIso ((cokernel (extensionByZeroAdjunction F O c.openPart).counit).map
      ((locallyConstantFunctor F M θ).map (homOfLE (Set.subset_insert c Z)))) ≪≫
    (asIso ((cokernel.π (extensionByZeroAdjunction F O c.openPart).counit).app
      (locallyConstantSheaf F M θ (insert c Z)))).symm
  exact ⟨rightDerivedExactShiftIso _ _ n ≪≫
    (shiftFunctor _ n).mapIso ((Plus.singleFunctor _ 0).mapIso e)⟩

/-- A sheaf that lives on the zeros of a function is its derived sections with support there. -/
theorem nonempty_closedPart_true_iso {X : WeilSheaf S F O}
    (hX : IsZero ((restriction F O c.openPart).obj X)) :
    Nonempty ((closedPart F O c.openPart true).obj
        (((Plus.singleFunctor _ 0).obj X)⟦n⟧) ≅ ((Plus.singleFunctor _ 0).obj X)⟦n⟧) := by
  have := isIso_support_single (extensionByZeroAdjunction F O c.openPart)
    (restrictionAdjunction F O c.openPart) hX
  exact ⟨rightDerivedShiftIso _ _ n ≪≫ (shiftFunctor _ n).mapIso (asIso
    ((derivedMap (kernel.ι (restrictionAdjunction F O c.openPart).unit) ≫
      (rightDerivedIdIso _).hom).app ((Plus.singleFunctor _ 0).obj X)))⟩

end Closed

section Open

variable {c c' : SemiInvariant S} {X : WeilSheaf S F O} {ι : Type*} (f : ι → SemiInvariant S)
  {l : List ι}

variable (c X) in
/-- The extension by zero of the restriction of a sheaf to an open substack. -/
theorem nonempty_extension_iso (n : ℤ) :
    Nonempty ((extension F O c.openPart false).obj (((Plus.singleFunctor _ 0).obj X)⟦n⟧) ≅
      ((Plus.singleFunctor _ 0).obj
        ((restriction F O c.openPart ⋙ extensionByZero F O c.openPart).obj X))⟦n⟧) := by
  have := preservesFiniteLimits_extension (extensionByZeroAdjunction F O c.openPart)
    (restrictionAdjunction F O c.openPart)
  have := (extensionByZeroAdjunction F O c.openPart).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (restriction F O c.openPart ⋙ extensionByZero F O c.openPart) :=
    comp_preservesFiniteColimits _ _
  have : PreservesFiniteLimits (restriction F O c.openPart ⋙ extensionByZero F O c.openPart) :=
    comp_preservesFiniteLimits _ _
  exact ⟨rightDerivedExactShiftIso _ X n⟩

variable (l X) in
/-- The extension by zero from several open substacks. -/
theorem nonempty_foldr_extension_iso (n : ℤ) :
    Nonempty (l.foldr (fun a ↦ (extension F O (f a).openPart false).obj)
        (((Plus.singleFunctor _ 0).obj X)⟦n⟧) ≅
      ((Plus.singleFunctor _ 0).obj (l.foldr
        (fun a ↦ (restriction F O (f a).openPart ⋙ extensionByZero F O (f a).openPart).obj)
          X))⟦n⟧) := by
  induction l with
  | nil =>
    rw [List.foldr_nil, List.foldr_nil]
    exact ⟨Iso.refl _⟩
  | cons a l ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_extension_iso (F := F) (O := O) (f a) _ n
    rw [List.foldr_cons, List.foldr_cons]
    exact ⟨(extension F O (f a).openPart false).mapIso e ≪≫ e'⟩

/-- The extension by zero from an open substack vanishes where the sheaf vanishes. -/
theorem isZero_restriction_extension (h : IsZero ((restriction F O c.openPart).obj X)) :
    IsZero ((restriction F O c.openPart).obj
      ((restriction F O c'.openPart ⋙ extensionByZero F O c'.openPart).obj X)) := by
  have : Mono ((extensionByZeroAdjunction F O c'.openPart).counit.app X) := inferInstance
  exact .of_mono ((restriction F O c.openPart).map
    ((extensionByZeroAdjunction F O c'.openPart).counit.app X)) h

theorem isZero_restriction_foldr (l : List ι) (h : IsZero ((restriction F O c.openPart).obj X)) :
    IsZero ((restriction F O c.openPart).obj (l.foldr
      (fun a ↦ (restriction F O (f a).openPart ⋙ extensionByZero F O (f a).openPart).obj) X)) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact isZero_restriction_extension ih

theorem isZero_foldr_extension {a : ι} (ha : a ∈ l)
    (h : IsZero ((restriction F O (f a).openPart).obj X)) :
    IsZero (l.foldr (fun a ↦
      (restriction F O (f a).openPart ⋙ extensionByZero F O (f a).openPart).obj) X) := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    obtain rfl | ha := List.mem_cons.1 ha
    · exact (extensionByZero F O (f a).openPart).map_isZero (isZero_restriction_foldr f l h)
    · exact (restriction F O (f b).openPart ⋙ extensionByZero F O (f b).openPart).map_isZero (ih ha)

end Open

end QuotientStack

open DerivedCategory QuotientStack

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {O : Type} [CommRing O] {ℓ : ℕ}

theorem toFinset_filter_finRange {m : ℕ} (J : Finset (Fin m)) :
    ((List.finRange m).filter (· ∈ J)).toFinset = J := by
  ext a
  simp

variable {l : List (Fin w.length)} (J S : Finset (Fin w.length))

omit [Fintype k] in
theorem image_letter_union_cons {a : Fin w.length} :
    braidStack.letter w k '' (S ∪ (a :: l).toFinset : Finset _) =
      insert (braidStack.letter w k a) (braidStack.letter w k '' (S ∪ l.toFinset : Finset _)) := by
  rw [List.toFinset_cons, Finset.union_insert, Finset.coe_insert, Set.image_insert_eq]

variable (M : ℕᵒᵖ ⥤ ModuleCat.{0} O) (θ : Aut M) (u : Oˣ) (d : ℤ)

/-- The restriction of a sheaf of locally constant functions to the zeros of several letters. -/
theorem nonempty_foldr_closedPart_false_iso (l : List (Fin w.length)) :
    Nonempty (l.foldr (fun a ↦ (closedPart F O (braidStack.letter w k a).openPart false).obj)
        (((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F M θ (braidStack.letter w k '' S)))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M θ
        (braidStack.letter w k '' (S ∪ l.toFinset : Finset _))))⟦d⟧) := by
  induction l with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty]
    exact ⟨Iso.refl _⟩
  | cons a l ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_closedPart_false_iso (F := F) M θ
      (braidStack.letter w k '' (S ∪ l.toFinset : Finset _)) (braidStack.letter w k a) d
    rw [image_letter_union_cons]
    exact ⟨(closedPart F O (braidStack.letter w k a).openPart false).mapIso e ≪≫ e'⟩

/-- The extension by zero of the restriction of a sheaf to the open cells of the crossings that are
not in `J`. -/
def openCells (X : WeilSheaf (braidStack w k) F O) : WeilSheaf (braidStack w k) F O :=
  ((List.finRange w.length).filter (· ∉ J)).foldr
    (fun a ↦ (restriction F O (braidStack.letter w k a).openPart ⋙
      extensionByZero F O (braidStack.letter w k a).openPart).obj) X

/-- Locally constant functions on a closed stratum that does not contain the stratum of `J`. -/
theorem isZero_openCells {J S : Finset (Fin w.length)} (h : ¬ S ⊆ J) :
    IsZero (openCells J (locallyConstantSheaf F M θ (braidStack.letter w k '' S))) := by
  obtain ⟨a, ha, haJ⟩ := Finset.not_subset.1 h
  exact isZero_foldr_extension (braidStack.letter w k) (List.mem_filter.2 ⟨List.mem_finRange a,
    by simpa using haJ⟩) (isZero_restriction M θ _ (Set.mem_image_of_mem _ ha))

/-- The restriction of a sheaf of locally constant functions to a stratum. -/
theorem nonempty_stratumPart_false_iso :
    Nonempty (stratumPart J false (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F M θ (braidStack.letter w k '' S)))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (openCells J (locallyConstantSheaf F M θ
        (braidStack.letter w k '' (S ∪ J : Finset _)))))⟦d⟧) := by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_false_iso (k := k) (F := F) S M θ d
    ((List.finRange w.length).filter (· ∈ J))
  obtain ⟨e⟩ := nonempty_foldr_mapIso
    (fun a ↦ extension F O (braidStack.letter w k a).openPart false)
    ((List.finRange w.length).filter (· ∉ J)) e
  rw [toFinset_filter_finRange] at e
  obtain ⟨e'⟩ := nonempty_foldr_extension_iso (locallyConstantSheaf F M θ
    (braidStack.letter w k '' (S ∪ J : Finset _))) (braidStack.letter w k)
      ((List.finRange w.length).filter (· ∉ J)) d
  rw [stratumPart, openCells]
  exact ⟨e ≪≫ e'⟩

variable [IsAlgClosed F] [Fact ℓ.Prime] [NeZero (ℓ : k)] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ} (hq : (q : O) = Nat.card k)

include hq

/-- The sections of a constant sheaf with support in the zeros of several letters. -/
theorem nonempty_foldr_closedPart_true_iso (hl : l.Nodup) :
    Nonempty (l.foldr (fun a ↦ (closedPart F O (braidStack.letter w k a).openPart true).obj)
        (((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
          (braidStack.letter w k '' S)))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
        (scalarAut _ (q ^ (l.toFinset \ S).card * u))
          (braidStack.letter w k '' (S ∪ l.toFinset : Finset _))))⟦d -
            2 * (l.toFinset \ S).card⟧) := by
  induction l with
  | nil =>
    rw [List.toFinset_nil, Finset.union_empty, Finset.empty_sdiff, Finset.card_empty]
    simp only [Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_mul]
    exact ⟨Iso.refl _⟩
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨e⟩ := ih hl
    rw [List.toFinset_cons, Finset.union_insert]
    by_cases haS : a ∈ S
    · rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ haS), Finset.insert_sdiff_of_mem _ haS]
      obtain ⟨e'⟩ := nonempty_closedPart_true_iso (d - 2 * (l.toFinset \ S).card)
        (isZero_restriction (F := F) (adicQuotients ℓ O)
          (scalarAut _ (q ^ (l.toFinset \ S).card * u)) _
            (Set.mem_image_of_mem (braidStack.letter w k)
              (Finset.mem_coe.2 (Finset.mem_union_left l.toFinset haS))))
      exact ⟨(closedPart F O (braidStack.letter w k a).openPart true).mapIso e ≪≫ e'⟩
    · have h : a ∉ l.toFinset := fun h ↦ ha (List.mem_toFinset.1 h)
      have hc : (insert a l.toFinset \ S).card = (l.toFinset \ S).card + 1 := by
        rw [Finset.insert_sdiff_of_notMem _ haS, Finset.card_insert_of_notMem fun h' ↦
          h (Finset.sdiff_subset h')]
      obtain ⟨e'⟩ := nonempty_closedPart_locallyConstantSheaf_iso w F ℓ (Z := S ∪ l.toFinset)
        (u := q ^ (l.toFinset \ S).card * u) (v := q ^ (insert a l.toFinset \ S).card * u)
          (by rw [hc, pow_succ', mul_assoc, Units.val_mul, hq]) (Finset.notMem_union.2 ⟨haS, h⟩)
      have h₂ : d - 2 * (insert a l.toFinset \ S).card = d - 2 * (l.toFinset \ S).card - 2 := by
        lia
      rw [h₂]
      exact ⟨(closedPart F O (braidStack.letter w k a).openPart true).mapIso e ≪≫
        rightDerivedShiftIso _ _ _ ≪≫ (shiftFunctor _ _).mapIso e' ≪≫
          (shiftFunctorAdd' _ (-2) _ _ (by lia)).symm.app _⟩

/-- The sections of a constant sheaf with support in a stratum. -/
theorem nonempty_stratumPart_true_iso :
    Nonempty (stratumPart J true (((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
          (braidStack.letter w k '' S)))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (openCells J (locallyConstantSheaf F (adicQuotients ℓ O)
        (scalarAut _ (q ^ (J \ S).card * u))
          (braidStack.letter w k '' (S ∪ J : Finset _)))))⟦d - 2 * (J \ S).card⟧) := by
  obtain ⟨e⟩ := nonempty_foldr_closedPart_true_iso (k := k) (F := F) (ℓ := ℓ) S u d hq
    ((List.nodup_finRange w.length).filter (· ∈ J))
  obtain ⟨e⟩ := nonempty_foldr_mapIso
    (fun a ↦ extension F O (braidStack.letter w k a).openPart false)
    ((List.finRange w.length).filter (· ∉ J)) e
  rw [toFinset_filter_finRange] at e
  obtain ⟨e'⟩ := nonempty_foldr_extension_iso (locallyConstantSheaf F (adicQuotients ℓ O)
    (scalarAut _ (q ^ (J \ S).card * u)) (braidStack.letter w k '' (S ∪ J : Finset _)))
      (braidStack.letter w k) ((List.finRange w.length).filter (· ∉ J)) (d - 2 * (J \ S).card)
  rw [stratumPart, openCells]
  exact ⟨e ≪≫ e'⟩

end WebsterWilliamson
