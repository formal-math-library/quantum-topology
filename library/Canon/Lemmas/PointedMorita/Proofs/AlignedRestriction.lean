import Canon.Lemmas.InfinityCat.Proofs.MapsOverBaseChange
import Canon.Lemmas.PointedMorita.Proofs.BasicOpens
import Canon.Lemmas.PointedMorita.Proofs.CellValues

/-!
# Restriction of constructible factorization algebras to aligned families of boxes

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes.  A constructible factorization algebra is
a left Kan extension from the families of basic boxes, those which meet at most one hyperplane
perpendicular to each axis.  On these it is a left Kan extension from the aligned families, relative
to all families of open subsets.  So restriction to the aligned families of all boxes is an
equivalence from the infinity-category of constructible factorization algebras to that of their
restrictions.

## Main results

* `FactorizationHomology.isEquivalence_mapsOverMap_aligned`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat TopologicalSpace

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} (s : ∀ d, Fin (K d).len → ℝ)

/-- **Restriction to aligned families of boxes is an equivalence** from the infinity-category of
algebras on families of open subsets that do not distinguish boxes with the same labels and are, as
sections over the families of open subsets, left Kan extensions from the families of basic boxes. -/
theorem isEquivalence_mapsOverMap_aligned (hs : ∀ d, StrictMono (s d))
    (C : SymmetricMonoidalInfinityCategory.{u}) {X : SSet.{u}} {top : X ⟶ C.total}
    {p : X ⟶ nerve (OpenFam (ULift.{u} (Fin n → ℝ)))}
    (sq : IsPullback top p C.proj (OpenFam.proj _))
    {A : Set (nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total)}
    {A' : Set (nerve (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory ⟶
      C.total)} {h : ∀ a ∈ A, nerveMap (ObjectProperty.ι _) ≫ a ≫ 𝟙 C.total ∈ A'}
    (hA : ∀ a ∈ A, IsOperadMap (OpenFam.proj _) C.proj a) (hA' : ∀ a ∈ A, InvertsSameLabels s a)
    (hcol : ∀ t, t ≫ top ∈ A → t ≫ p = 𝟙 _ → ∀ U, ¬ BoxTuple.opensWith.{u} (BoxTuple.IsBasic s) U →
      NerveCone.IsColimitOver p (nerveMap (KanExtension.cone
        (BoxTuple.opensWith.{u} (BoxTuple.IsBasic s)) (ComposableArrows.mk₀ U)) ≫ t))
    (ess : ∀ a' ∈ A', a' ≫ C.proj = nerveMap (ObjectProperty.ι _) ≫ OpenFam.proj _ →
      ∃ a ∈ A, a ≫ C.proj = OpenFam.proj _ ∧
        AreNaturallyEquivalentOver C.proj (nerveMap (ObjectProperty.ι _) ≫ a) a') :
    IsEquivalence (mapsOverMap (p := OpenFam.proj _) (nerveMap (ObjectProperty.ι _)) (𝟙 C.total) rfl
      (Category.id_comp C.proj) h) := by
  have hq := C.isSymmetricMonoidal
  have : InnerFibration C.proj := hq.isCoCartesianFibration.1
  have := (hq.isCoCartesianFibration.of_isPullback sq).1
  refine KanExtension.isEquivalence_mapsOverMap_of_isPullback sq
    (Y := BoxTuple.opensWith.{u} (BoxTuple.IsAligned ⊓ BoxTuple.IsBasic s))
    (BoxTuple.opensWith_mono inf_le_left) rfl (fun t ht htp U hU => ?_) ess
  obtain ⟨N, hN, hNt⟩ := exists_isAlgebra_cells (hA _ ht) (hA' _ ht) hs
  have key (W) (hW : BoxTuple.opensWith.{u} (BoxTuple.IsBasic s) W) (hW') :=
    BoxTuple.isColimitOver_of_alignedOpens s sq htp (hA _ ht) (hN _) hNt hW hW'
  by_cases hUb : BoxTuple.opensWith.{u} (BoxTuple.IsBasic s) U
  · exact key U hUb hU
  · exact (KanExtension.isColimitOver_cone_iff (BoxTuple.opensWith_mono inf_le_right) t key U).2
      (hcol t ht htp U hUb)

end FactorizationHomology
