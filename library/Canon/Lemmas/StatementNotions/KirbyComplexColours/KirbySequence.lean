/-
A sequence of annular objects with the Kirby colour as formal colimit.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StrideStages
import Canon.Lemmas.FoamCategories.Kirby.KirbyColourNonzero
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# The sequence of the Kirby colour

The sums of the tensor powers of the two halves, joined by the symmetrised dotted cups, have the
Kirby colour as formal colimit among colours.  As complexes in degree zero their formal colimit in
the homotopy category is not zero.

## Main definitions

* `FoamCat.KirbyComplexes.kirbySequence`.

## Main results

* `FoamCat.KirbyComplexes.kirbySequenceColimitIso`.
* `FoamCat.KirbyComplexes.not_isZero_colimit_inDegreeZero`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive

namespace FoamCat.KirbyComplexes

section Pairs

variable {C : Type*} [Category C] [Preadditive C] {m : ℕ}

/-- The entries of the diagonal matrix of a tuple of maps. -/
def diagEntry {X Y : Fin m → C} (f : X ⟶ Y) (p q : Fin m) : X p ⟶ Y q :=
  if h : p = q then f p ≫ eqToHom (congrArg Y h) else 0

/-- The entries on the diagonal. -/
theorem diagEntry_self {X Y : Fin m → C} (f : X ⟶ Y) (p : Fin m) : diagEntry f p p = f p := by
  simp [diagEntry]

/-- The entries off the diagonal. -/
theorem diagEntry_of_ne {X Y : Fin m → C} (f : X ⟶ Y) {p q : Fin m} (h : p ≠ q) :
    diagEntry f p q = 0 :=
  dif_neg h

/-- Diagonal matrices multiply entry by entry. -/
theorem sum_diagEntry_comp {X Y Z : Fin m → C} (f : X ⟶ Y) (g : Y ⟶ Z) (p q : Fin m) :
    ∑ u, diagEntry f p u ≫ diagEntry g u q = diagEntry (f ≫ g) p q := by
  rw [Finset.sum_eq_single p (fun u _ hu => by rw [diagEntry_of_ne f (Ne.symm hu), zero_comp])
    fun h => absurd (Finset.mem_univ _) h, diagEntry_self]
  by_cases h : p = q
  · subst h
    rw [diagEntry_self, diagEntry_self]
    rfl
  · rw [diagEntry_of_ne g h, diagEntry_of_ne _ h, comp_zero]

/-- A tuple as a formal sum, and a tuple of maps as a diagonal matrix. -/
def diagonalSum : (Fin m → C) ⥤ Mat_ C where
  obj X :=
    { ι := Fin m
      X := X }
  map f := fun p q => diagEntry f p q
  map_id X := by
    refine Mat_.hom_ext _ _ fun (p : Fin m) (q : Fin m) => ?_
    by_cases h : p = q
    · subst h
      exact (diagEntry_self _ _).trans (Mat_.id_apply_self (⟨Fin m, X⟩ : Mat_ C) p).symm
    · exact (diagEntry_of_ne _ h).trans (Mat_.id_apply_of_ne (⟨Fin m, X⟩ : Mat_ C) p q h).symm
  map_comp f g := by
    refine Mat_.hom_ext _ _ fun (p : Fin m) (q : Fin m) => ?_
    exact (sum_diagEntry_comp f g p q).symm

/-- The projection to one entry. -/
def diagonalProj (p : Fin m) (X : Fin m → C) :
    diagonalSum.obj X ⟶ (Mat_.embedding C).obj (X p) :=
  fun q _ => diagEntry (𝟙 X) q p

/-- The inclusion of one entry. -/
def diagonalIncl (p : Fin m) (X : Fin m → C) :
    (Mat_.embedding C).obj (X p) ⟶ diagonalSum.obj X :=
  fun _ q => diagEntry (𝟙 X) p q

/-- A sum over the index of one object has one term. -/
theorem sum_punit {M : Type*} [AddCommMonoid M] (φ : PUnit → M) : ∑ u, φ u = φ PUnit.unit :=
  Fintype.sum_unique φ

/-- The projection is natural. -/
theorem diagonalSum_map_comp_proj {X Y : Fin m → C} (f : X ⟶ Y) (p : Fin m) :
    diagonalSum.map f ≫ diagonalProj p Y = diagonalProj p X ≫ (Mat_.embedding C).map (f p) := by
  refine Mat_.hom_ext _ _ fun (q : Fin m) _ => ?_
  refine ((sum_diagEntry_comp f (𝟙 Y) q p).trans ?_).trans
    (sum_punit fun _ => diagEntry (𝟙 X) q p ≫ f p).symm
  by_cases h : q = p
  · subst h
    rw [diagEntry_self, diagEntry_self]
    simp
  · rw [diagEntry_of_ne _ h, diagEntry_of_ne _ h, zero_comp]

/-- The inclusion is natural. -/
theorem diagonalIncl_comp_map {X Y : Fin m → C} (f : X ⟶ Y) (p : Fin m) :
    diagonalIncl p X ≫ diagonalSum.map f = (Mat_.embedding C).map (f p) ≫ diagonalIncl p Y := by
  refine Mat_.hom_ext _ _ fun _ (q : Fin m) => ?_
  refine ((sum_diagEntry_comp (𝟙 X) f p q).trans ?_).trans
    (sum_punit fun _ => f p ≫ diagEntry (𝟙 Y) p q).symm
  by_cases h : p = q
  · subst h
    rw [diagEntry_self, diagEntry_self]
    simp
  · rw [diagEntry_of_ne _ h, diagEntry_of_ne _ h, comp_zero]

/-- Inclusion and projection of one entry. -/
theorem diagonalIncl_comp_proj (p : Fin m) (X : Fin m → C) :
    diagonalIncl p X ≫ diagonalProj p X = 𝟙 _ := by
  refine Mat_.hom_ext _ _ fun u v => ?_
  refine ((sum_diagEntry_comp (𝟙 X) (𝟙 X) p p).trans ?_).trans
    (Mat_.id_apply_self ((Mat_.embedding C).obj (X p)) u).symm
  exact (diagEntry_self _ _).trans (Category.id_comp (𝟙 (X p)))

/-- Inclusion and projection of different entries. -/
theorem diagonalIncl_comp_proj_of_ne {p q : Fin m} (h : p ≠ q) (X : Fin m → C) :
    diagonalIncl p X ≫ diagonalProj q X = 0 := by
  refine Mat_.hom_ext _ _ fun u v => ?_
  exact (sum_diagEntry_comp (𝟙 X) (𝟙 X) p q).trans (diagEntry_of_ne _ h)

/-- A diagonal matrix is the sum of its entries. -/
theorem sum_proj_map_incl {X Y : Fin m → C} (f : X ⟶ Y) :
    ∑ p, diagonalProj p X ≫ (Mat_.embedding C).map (f p) ≫ diagonalIncl p Y =
      diagonalSum.map f := by
  simp only [← diagonalIncl_comp_map]
  rw [← Finset.sum_congr rfl fun p _ => Category.assoc _ _ _, ← Preadditive.sum_comp]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  rw [← diagonalSum.map_id X]
  refine Mat_.hom_ext _ _ fun (q : Fin m) (t : Fin m) => ?_
  let entry : (diagonalSum.obj X ⟶ diagonalSum.obj X) →+ (X q ⟶ X t) :=
    AddMonoidHom.mk' (fun M => M q t) fun _ _ => rfl
  show entry (∑ p, diagonalProj p X ≫ diagonalIncl p X) = _
  rw [map_sum]
  refine (Finset.sum_congr rfl fun p _ =>
    sum_punit fun _ => diagEntry (𝟙 X) q p ≫ diagEntry (𝟙 X) p t).trans ?_
  exact (sum_diagEntry_comp (𝟙 X) (𝟙 X) q t).trans
    (congrArg (fun φ => diagEntry φ q t) (Category.id_comp (𝟙 X)))

end Pairs

variable (k : Type) [Field k] [CharZero k]

/-- The tensor powers of the stages of `ω_m`, joined by the symmetrised dotted cups. -/
def powerSequence (m : ℕ) : ℕ ⥤ ShiftedDottedTL k :=
  Functor.ofSequence
    (X := fun j : ℕ => stagePower k m j)
    fun j => dottedSymmetrizer k _ (m + 2 * j) ≫
      ShiftedDottedTL.dottedCup (t := -((m + 2 * j : ℕ) : ℤ))
        (s := -((m + 2 * (j + 1) : ℕ) : ℤ)) (m + 2 * j) (by push_cast; ring) ≫
          dottedSymmetrizer k _ (m + 2 * j + 2)

omit [CharZero k] in
/-- Its steps. -/
theorem powerSequence_map_succ (m j : ℕ) :
    (powerSequence k m).map (homOfLE (Nat.le_succ j)) =
      dottedSymmetrizer k _ (m + 2 * j) ≫
        ShiftedDottedTL.dottedCup (t := -((m + 2 * j : ℕ) : ℤ))
          (s := -((m + 2 * (j + 1) : ℕ) : ℤ)) (m + 2 * j) (by push_cast; ring) ≫
            dottedSymmetrizer k _ (m + 2 * j + 2) :=
  Functor.ofSequence_map_homOfLE_succ _ j

/-- The projections to the symmetric powers. -/
def powerProj (m : ℕ) :
    powerSequence k m ⋙ Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _ ⟶ kirbySystem k m :=
  NatTrans.ofSequence (fun j => symPowerProj (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)) fun j => by
    erw [kirbySystem_map_succ m j (by push_cast; ring)]
    refine Eq.trans (congrArg (fun t => (Mat_.embedding _ ⋙ toKaroubi _).map t ≫ _)
      (powerSequence_map_succ k m j)) ?_
    exact strandStep_comp_proj _ _ (m + 2 * j) (by push_cast; ring)

/-- The inclusions of the symmetric powers. -/
def powerIncl (m : ℕ) :
    kirbySystem k m ⟶ powerSequence k m ⋙ Mat_.embedding (ShiftedDottedTL k) ⋙ toKaroubi _ :=
  NatTrans.ofSequence (fun j => symPowerIncl (-((m + 2 * j : ℕ) : ℤ)) (m + 2 * j)) fun j => by
    erw [kirbySystem_map_succ m j (by push_cast; ring)]
    refine Eq.trans ?_ (congrArg (fun t => _ ≫ (Mat_.embedding _ ⋙ toKaroubi _).map t)
      (powerSequence_map_succ k m j)).symm
    exact symPowerStep_comp_incl _ _ (m + 2 * j) (by push_cast; ring)

/-- **The sequence of the Kirby colour.** -/
def kirbySequence : ℕ ⥤ AnnularBarNatan k :=
  Functor.pi' (fun p : Fin 2 => powerSequence k p) ⋙ diagonalSum

section Squares

variable {D : Type*} [Category D]

/-- Two commuting squares side by side. -/
theorem squares_comp {A A' B B' C C' : D} {f : A ⟶ A'} {g : B ⟶ B'} {h : C ⟶ C'} {x : A ⟶ B}
    {x' : A' ⟶ B'} {y : B ⟶ C} {y' : B' ⟶ C'} (hx : f ≫ x' = x ≫ g) (hy : g ≫ y' = y ≫ h) :
    f ≫ x' ≫ y' = (x ≫ y) ≫ h := by
  rw [← Category.assoc, hx, Category.assoc, hy, Category.assoc]

/-- A composite through a section and its retraction. -/
theorem section_comp_retraction {A B M C : D} (a : A ⟶ B) {m : B ⟶ M} {n : M ⟶ B} (b : B ⟶ C)
    (h : m ≫ n = 𝟙 B) : (a ≫ m) ≫ n ≫ b = a ≫ b := by
  rw [Category.assoc, ← Category.assoc m, h, Category.id_comp]

/-- A composite through two maps with composite zero. -/
theorem comp_middle_zero [HasZeroMorphisms D] {A B M B' C : D} (a : A ⟶ B) {m : B ⟶ M}
    {n : M ⟶ B'} (b : B' ⟶ C) (h : m ≫ n = 0) : (a ≫ m) ≫ n ≫ b = 0 := by
  rw [Category.assoc, ← Category.assoc m, h, zero_comp, comp_zero]

end Squares

/-- The projection to the stages of a half. -/
def halfProj (p : Fin 2) :
    kirbySequence k ⋙ toKaroubi (AnnularBarNatan k) ⟶ kirbySystem k p where
  app j := (toKaroubi _).map (diagonalProj p fun q => (powerSequence k q).obj j) ≫
    (powerProj k p).app j
  naturality _ _ g :=
    squares_comp
      (((toKaroubi _).map_comp _ _).symm.trans ((congrArg _ (diagonalSum_map_comp_proj
        ((Functor.pi' fun q : Fin 2 => powerSequence k q).map g) p)).trans
          ((toKaroubi _).map_comp _ _)))
      ((powerProj k p).naturality g)

/-- The inclusion of the stages of a half. -/
def halfIncl (p : Fin 2) :
    kirbySystem k p ⟶ kirbySequence k ⋙ toKaroubi (AnnularBarNatan k) where
  app j := (powerIncl k p).app j ≫
    (toKaroubi _).map (diagonalIncl p fun q => (powerSequence k q).obj j)
  naturality _ _ g :=
    squares_comp ((powerIncl k p).naturality g)
      (((toKaroubi _).map_comp _ _).symm.trans ((congrArg _ (diagonalIncl_comp_map
        ((Functor.pi' fun q : Fin 2 => powerSequence k q).map g) p).symm).trans
          ((toKaroubi _).map_comp _ _)))

/-- A half is a retract of the sums. -/
theorem halfIncl_comp_halfProj (p : Fin 2) : halfIncl k p ≫ halfProj k p = 𝟙 _ :=
  NatTrans.ext (funext fun _ => (section_comp_retraction _ _
    (((toKaroubi _).map_comp _ _).symm.trans ((congrArg _ (diagonalIncl_comp_proj p _)).trans
      ((toKaroubi _).map_id _)))).trans (Karoubi.decompId _).symm)

/-- Different halves are apart. -/
theorem halfIncl_comp_halfProj_of_ne {p q : Fin 2} (h : p ≠ q) :
    halfIncl k p ≫ halfProj k q = 0 :=
  NatTrans.ext (funext fun _ => comp_middle_zero _ _
    (((toKaroubi _).map_comp _ _).symm.trans ((congrArg _ (diagonalIncl_comp_proj_of_ne h _)).trans
      ((toKaroubi _).map_zero _ _))))

/-- The symmetrisers of all summands of a stage are absorbed by the next step. -/
theorem symmetrizer_comp_step (j : ℕ) :
    (∑ p : Fin 2, (halfProj k p).app j ≫ (halfIncl k p).app j) ≫
        (kirbySequence k ⋙ toKaroubi _).map (homOfLE (Nat.le_succ j)) =
      (kirbySequence k ⋙ toKaroubi _).map (homOfLE (Nat.le_succ j)) := by
  have e : (fun p : Fin 2 => dottedSymmetrizer k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j) :
      (fun p : Fin 2 => (powerSequence k p).obj j) ⟶ fun p => (powerSequence k p).obj j) ≫
        (Functor.pi' fun p : Fin 2 => powerSequence k p).map (homOfLE (Nat.le_succ j)) =
      (Functor.pi' fun p : Fin 2 => powerSequence k p).map (homOfLE (Nat.le_succ j)) := by
    funext p
    show _ ≫ (powerSequence k p).map (homOfLE (Nat.le_succ j)) =
      (powerSequence k p).map (homOfLE (Nat.le_succ j))
    rw [powerSequence_map_succ]
    have idem : dottedSymmetrizer k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j) ≫
        dottedSymmetrizer k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j) =
        dottedSymmetrizer k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j) :=
      isIdempotentElem_dottedSymmetrizer k _ _
    exact (Category.assoc _ _ _).symm.trans (eq_whisker idem _)
  have hs : (∑ p : Fin 2, (halfProj k p).app j ≫ (halfIncl k p).app j) =
      (toKaroubi _).map (diagonalSum.map (fun p : Fin 2 =>
        dottedSymmetrizer k (-((p + 2 * j : ℕ) : ℤ)) (p + 2 * j) :
          (fun p : Fin 2 => (powerSequence k p).obj j) ⟶
            fun p => (powerSequence k p).obj j)) := by
    rw [← sum_proj_map_incl, Functor.map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    show ((toKaroubi _).map _ ≫ symPowerProj _ _) ≫ symPowerIncl _ _ ≫ (toKaroubi _).map _ = _
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, ← Category.assoc (symPowerProj _ _)]
    exact congrArg (fun t => _ ≫ t ≫ _) (Karoubi.decomp_p (symPower k _ _)).symm
  rw [hs]
  exact ((toKaroubi _).map_comp _ _).symm.trans
    (congrArg _ ((diagonalSum.map_comp _ _).symm.trans (congrArg diagonalSum.map e)))

section Retracts

variable {A V : Type*} [Category A] [Preadditive A] [Category V] [Preadditive V]
  (G : A ⥤ V) [G.Additive] [HasColimitsOfShape ℕ V] [HasBinaryCoproducts V]

/-- A sequence with two sequences of orthogonal retracts whose idempotents add up to one at the
next step has as colimit the sum of their colimits. -/
def pairColimitIso {S F₀ F₁ : ℕ ⥤ A} (π₀ : S ⟶ F₀) (π₁ : S ⟶ F₁) (ι₀ : F₀ ⟶ S) (ι₁ : F₁ ⟶ S)
    (h₀ : ι₀ ≫ π₀ = 𝟙 F₀) (h₁ : ι₁ ≫ π₁ = 𝟙 F₁) (h₀₁ : ι₀ ≫ π₁ = 0) (h₁₀ : ι₁ ≫ π₀ = 0)
    (hs : ∀ j, (π₀.app j ≫ ι₀.app j + π₁.app j ≫ ι₁.app j) ≫ S.map (homOfLE (Nat.le_succ j)) =
      S.map (homOfLE (Nat.le_succ j))) :
    colimit (S ⋙ G) ≅ colimit (F₀ ⋙ G) ⨿ colimit (F₁ ⋙ G) where
  hom := colimMap (Functor.whiskerRight π₀ G) ≫ coprod.inl +
    colimMap (Functor.whiskerRight π₁ G) ≫ coprod.inr
  inv := coprod.desc (colimMap (Functor.whiskerRight ι₀ G)) (colimMap (Functor.whiskerRight ι₁ G))
  hom_inv_id := by
    refine colimit.hom_ext fun j => ?_
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, coprod.inl_desc,
      coprod.inr_desc, ι_colimMap_assoc, ι_colimMap, Functor.whiskerRight_app, Category.comp_id]
    rw [← G.map_comp_assoc, ← G.map_comp_assoc, ← Preadditive.add_comp, ← G.map_add,
      ← colimit.w (S ⋙ G) (homOfLE (Nat.le_succ j)), Functor.comp_map, ← Category.assoc,
      ← G.map_comp, hs]
  inv_hom_id := by
    have e₀ : ∀ j, ι₀.app j ≫ π₀.app j = 𝟙 _ := fun j => by rw [← NatTrans.comp_app, h₀]; rfl
    have e₁ : ∀ j, ι₁.app j ≫ π₁.app j = 𝟙 _ := fun j => by rw [← NatTrans.comp_app, h₁]; rfl
    have e₀₁ : ∀ j, ι₀.app j ≫ π₁.app j = 0 := fun j => by
      rw [← NatTrans.comp_app, h₀₁]; rfl
    have e₁₀ : ∀ j, ι₁.app j ≫ π₀.app j = 0 := fun j => by
      rw [← NatTrans.comp_app, h₁₀]; rfl
    refine coprod.hom_ext (colimit.hom_ext fun j => ?_) (colimit.hom_ext fun j => ?_) <;>
      simp only [coprod.inl_desc_assoc, coprod.inr_desc_assoc, Preadditive.comp_add,
        ι_colimMap_assoc, Functor.whiskerRight_app, Category.comp_id] <;>
      simp only [← G.map_comp_assoc, e₀, e₁, e₀₁, e₁₀, G.map_id, G.map_zero, Category.id_comp,
        zero_comp, add_zero, zero_add]

end Retracts

/-- **The formal colimit of the sequence is the Kirby colour.** -/
def kirbySequenceColimitIso :
    colimit (kirbySequence k ⋙ toKaroubi _ ⋙ Ind.yoneda) ≅ kirbyColour k :=
  haveI := Indization.yoneda_additive (A := Karoubi (AnnularBarNatan k))
  pairColimitIso Ind.yoneda (halfProj k 0) (halfProj k 1) (halfIncl k 0) (halfIncl k 1)
    (halfIncl_comp_halfProj k 0) (halfIncl_comp_halfProj k 1)
    (halfIncl_comp_halfProj_of_ne k (by decide)) (halfIncl_comp_halfProj_of_ne k (by decide))
    fun j => (congrArg (· ≫ _) (Fin.sum_univ_two
      fun p : Fin 2 => (halfProj k p).app j ≫ (halfIncl k p).app j).symm).trans
        (symmetrizer_comp_step k j)

/-- As complexes in degree zero the composites from the first stage are not null-homotopic. -/
theorem quotient_single_map_ne_zero {j : ℕ} (f : 0 ⟶ j) :
    (HomotopyCategory.quotient (AnnularBarNatan k) (ComplexShape.up ℤ)).map
      ((HomologicalComplex.single (AnnularBarNatan k) (ComplexShape.up ℤ) 0).map
        ((kirbySequence k).map f)) ≠ 0 := by
  intro hq
  obtain ⟨H⟩ := (HomotopyCategory.quotient_map_eq_zero_iff
    ((HomologicalComplex.single (AnnularBarNatan k) (ComplexShape.up ℤ) 0).map
      ((kirbySequence k).map f))).1 hq
  have h0 := H.comm 0
  rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 (0 + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (0 + -1) 0 from by simp),
    HomologicalComplex.single_obj_d, HomologicalComplex.single_obj_d, zero_comp, comp_zero,
    HomologicalComplex.zero_f, add_zero, add_zero, HomologicalComplex.single_map_f_self] at h0
  have hS : (kirbySequence k).map f = 0 := by
    rw [← cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      ((kirbySequence k).obj j)).inv, ← cancel_epi (HomologicalComplex.singleObjXSelf
      (ComplexShape.up ℤ) 0 ((kirbySequence k).obj 0)).hom, zero_comp, comp_zero]
    exact h0
  refine kirbySystem_map_ne_zero (k := k) ((0 : Fin 2) : ℕ) j f ?_
  have e := (halfIncl k 0).naturality f
  have e' := congrArg (fun t => NatTrans.app t j) (halfIncl_comp_halfProj k 0)
  rw [Functor.comp_map, hS, Functor.map_zero, comp_zero] at e
  have := congrArg (· ≫ (halfProj k 0).app j) e
  simp only [zero_comp, Category.assoc] at this
  rw [← Category.comp_id ((kirbySystem k ((0 : Fin 2) : ℕ)).map f)]
  exact (congrArg (_ ≫ ·) e'.symm).trans this

/-- **The formal colimit in the homotopy category is not zero.** -/
theorem not_isZero_colimit_inDegreeZero :
    ¬ IsZero (colimit (kirbySequence k ⋙ ComplexColour.inDegreeZero k ⋙ Ind.yoneda)) := by
  intro hL
  let F : ℕ ⥤ BoundedHomotopyCategory (AnnularBarNatan k) :=
    kirbySequence k ⋙ ComplexColour.inDegreeZero k
  obtain ⟨j, f, hf⟩ := Indization.exists_map_eq_zero F fun u v => hL.eq_of_tgt u v
  have hh : (F.map f).hom = (0 : F.obj 0 ⟶ F.obj j).hom := by rw [hf]
  exact quotient_single_map_ne_zero k f hh

end FoamCat.KirbyComplexes

end
