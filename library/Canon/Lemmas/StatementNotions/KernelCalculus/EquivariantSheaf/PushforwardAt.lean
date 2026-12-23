/-
The values of the pushforward of a sheaf in one degree.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Pushforward
import Canon.Lemmas.Algebra.Homology.AlternatingCech.HomologyClass

/-!
# The values of the pushforward of a sheaf in one degree

The derived pushforward along a projection `X × Y ⟶ Y` of a sheaf in degree zero has at an open
and a weight of `Y` the cohomology of the ordered Čech complex of the values of the sheaf over
that open in that weight, and nothing in negative degrees.

## Main results

* `GradedRingDiagram.isZero_homology_pushforwardSnd_of_neg`
-/

open CategoryTheory Limits

noncomputable section

universe w₁ w₂ v v' u u'

namespace KernelCalculus.CategoryTheory.AlternatingCech

open _root_.CategoryTheory.AlternatingCech

variable {ι : Type} [LinearOrder ι] [Fintype ι] {E : Type u'} [Category.{v'} E]
  {A : Type u} [Category.{v} A]

section

variable [Preadditive A] [HasFiniteProducts A] [CategoryWithHomology A]

omit [Preadditive A] [HasFiniteProducts A] [CategoryWithHomology A] in
/-- The homology of the ordered complex of a diagram does not depend on the way in which the
addition of maps is found. -/
theorem nonempty_homology_complex_iso {p p' : Preadditive A} (h : p = p')
    {f f' : HasFiniteProducts A}
    [c : @CategoryWithHomology A _ p.preadditiveHasZeroMorphisms]
    [c' : @CategoryWithHomology A _ p'.preadditiveHasZeroMorphisms] (S : Finset ι ⥤ A) (q : ℕ) :
    Nonempty (@HomologicalComplex.homology A _ p.preadditiveHasZeroMorphisms ℕ _
        (@FinsetComplex.complex ι _ _ A _ p f S) q _ ≅
      @HomologicalComplex.homology A _ p'.preadditiveHasZeroMorphisms ℕ _
        (@FinsetComplex.complex ι _ _ A _ p' f' S) q _) := by
  subst h
  exact ⟨Iso.refl _⟩

end

variable [Abelian E] [Abelian A] [HasDerivedCategory.{w₁} E] [HasDerivedCategory.{w₂} A]
  (Φ : E ⥤ Finset ι ⥤ A) [Φ.Additive]
  [CochainComplex.MapsQuasiIsos (totalOn Φ (isUpperFamily_nonemptyFamily ι))]

/-- The derived functor of the Čech complexes has the homology of the Čech complex. -/
def homologyDescendSingleIso (H : E) (n : ℤ) :
    (DerivedCategory.homologyFunctor A n).obj
        ((CochainComplex.descend (totalOn Φ (isUpperFamily_nonemptyFamily ι))).obj
          ((DerivedCategory.singleFunctor E 0).obj H)) ≅
      ((totalOn Φ (isUpperFamily_nonemptyFamily ι)).obj
        ((HomologicalComplex.single E (ComplexShape.up ℤ) 0).obj H)).homology n :=
  (DerivedCategory.homologyFunctor A n).mapIso
      ((CochainComplex.descend _).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app H) ≪≫
        (CochainComplex.descendFactors (totalOn Φ (isUpperFamily_nonemptyFamily ι))).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors A n).app _

/-- From degree zero on it is that of the ordered complex. -/
theorem nonempty_homology_descend_single_iso (H : E) (q : ℕ) {S : Finset ι ⥤ A}
    (hS : Φ.obj H = S) :
    Nonempty ((DerivedCategory.homologyFunctor A (q : ℤ)).obj
        ((CochainComplex.descend (totalOn Φ (isUpperFamily_nonemptyFamily ι))).obj
          ((DerivedCategory.singleFunctor E 0).obj H)) ≅
      (FinsetComplex.complex S).homology q) := by
  subst hS
  obtain ⟨i⟩ := homology_totalOn_single_iso Φ (Iso.refl H) (Int.natCast_nonneg q)
  rw [show ((q : ℤ) - 0).toNat = q by simp] at i
  exact ⟨homologyDescendSingleIso Φ H q ≪≫ i⟩

/-- In negative degrees it vanishes. -/
theorem isZero_homology_descend_single (H : E) {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj
      ((CochainComplex.descend (totalOn Φ (isUpperFamily_nonemptyFamily ι))).obj
        ((DerivedCategory.singleFunctor E 0).obj H))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_totalOn_single Φ H hn)).of_iso
    (homologyDescendSingleIso Φ H n)

end KernelCalculus.CategoryTheory.AlternatingCech

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}

/-- The homology of the pushforward is that of the ordered complex of the restrictions. -/
theorem nonempty_homology_pushforwardSnd_iso (M : (X.prod Y).Modules) (q : ℕ)
    {S : Finset ι ⥤ Y.Modules}
    (hS : (sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h).obj M = S) :
    Nonempty ((DerivedCategory.homologyFunctor Y.Modules (q : ℤ)).obj
        ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≅
      (FinsetComplex.complex S).homology q) := by
  obtain ⟨i⟩ := CategoryTheory.AlternatingCech.nonempty_homology_descend_single_iso
    (sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h) M q hS
  obtain ⟨j⟩ := CategoryTheory.AlternatingCech.nonempty_homology_complex_iso
    (p := (instAbelianModules Y).toPreadditive) (p' := Preadditive.fullSubcategory _) rfl S q
  exact ⟨i ≪≫ j⟩

/-- There is nothing in negative degrees. -/
theorem isZero_homology_pushforwardSnd_of_neg (M : (X.prod Y).Modules) {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor Y.Modules n).obj
      ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M))) :=
  CategoryTheory.AlternatingCech.isZero_homology_descend_single
    (sndSystem (X := X) (Y := Y) chartPos fun hS h => chartPos_mono hS h) M hn

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
