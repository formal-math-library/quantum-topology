import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.Sifted
import Canon.Lemmas.PointedMorita.EuclideanAlgebras
import Canon.Lemmas.PointedMorita.Proofs.BoxAlgebras
import Canon.Lemmas.PointedMorita.Proofs.BoxCones
import Canon.Lemmas.PointedMorita.Proofs.RowCellValues

/-!
# Factorization algebras are extended from boxes in all rows

A symmetric monoidal `(∞, 1 + m)`-category is given by rows, and the row at `(0, …, 0)` maps to
every row.  A factorization algebra in the row at `(0, …, 0)` is multiplicative in every row.  The
value of a constructible factorization algebra at an open subset of `ℝⁿ` is the colimit of its
values at unions of disjoint basic boxes.  This is a sifted colimit, as the algebra inverts the
renumberings that keep flats.  So it stays a colimit in every row if the rows have small sifted
colimits, and constructible factorization algebras are left Kan extensions from the families of
basic boxes.

## Main results

* `FactorizationHomology.Stratification.IsEuclideanConstructible.invertsKeepingFlats`
* `HigherCat.PointedPresentation.isCoCartesianEdge_toUnion_rows`
* `HigherCat.PointedPresentation.isExtendedFromBoxes_rows`
* `HigherCat.PointedPresentation.isColimitOver_cone_isBasic`
-/

universe u

open CategoryTheory Opposite SSet Simplicial TopologicalSpace InfinityCat FactorizationHomology

noncomputable section

namespace FactorizationHomology

variable {n m : ℕ} {𝒯 : Set (Set (Fin n))} {X : Stratification n m}
  {C : SymmetricMonoidalInfinityCategory.{u + 1}}
  {A : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ C.total}

/-- The values of a constructible factorization algebra at unions of disjoint basic boxes invert the
renumberings that keep flats. -/
theorem Stratification.IsEuclideanConstructible.invertsKeepingFlats
    (hA : X.IsEuclideanConstructible 𝒯 C A) :
    BoxesIn.InvertsKeepingFlats X.basicBoxes X.marks 𝒯 (BoxesIn.opensDiagram A hA.1.1.1) := by
  intro s t f hf
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  let i (s : BoxesIn X.basicBoxes) : (BoxTuple.toOpenFam.{u + 1} n).obj s.tuple ⟶
      (BoxesIn.singleOpen n).obj (BoxesIn.span s) :=
    ⟨fun _ => some (0 : Fin 1), fun a _ _ _ hx => Set.mem_iUnion.2 ⟨a, hx⟩, fun a b _ _ _ h =>
      (s.disjoint h).preimage ULift.down⟩
  have hi (s) : IsCoCartesianEdge C.proj (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (i s))) :=
    isCoCartesianEdge_of_le_iSup hC.1 hA.1.1 hA.1.2.1 _ fun x hx => by
      obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
      exact Opens.mem_iSup.2 ⟨⟨a, rfl⟩, ha⟩
  have e : (BoxTuple.toOpenFam n).map ((BoxesIn.toBoxTuple _).map f) ≫ i t =
      i s ≫ (BoxesIn.singleOpen n).map ((BoxesIn.spanFunctor _).map f) :=
    Subtype.ext (funext fun a => rfl)
  have e' : ((BoxesIn.opensToFamilies.{u + 1} n).app (op ⦋1⦌)
      ⟨ComposableArrows.mk₁ ((BoxesIn.spanFunctor _).map f)⟩ : ComposableArrows _ 1) =
        ComposableArrows.mk₁ ((BoxesIn.singleOpen n).map ((BoxesIn.spanFunctor _).map f)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine (isInvertibleEdge_iff_isEquivalenceEdge _).1 (hC.isInvertibleEdge_fibre _ ?_)
  refine (congrArg (fun x => IsCoCartesianEdge C.proj (A.app (op ⦋1⦌) x)) e').mpr
    (ComplementaryLemmas.isCoCartesianEdge_of_comp hC.1 A (hi s) (e ▸ ComplementaryLemmas.isCoCartesianEdge_comp
      hC.1 A (X.isCoCartesianEdge_of_constructible 𝒯 hA.1.1 hA.2 (U := ⟨s.tuple, s.mem⟩)
        (V := ⟨t.tuple, t.mem⟩) (ObjectProperty.homMk ((BoxesIn.toBoxTuple _).map f)) hf) (hi t)))

end FactorizationHomology

namespace FactorizationHomology.BoxesIn

variable {n : ℕ} {L : Set (RnBox n)}

/-- A diagram extended from boxes stays so under a map that preserves the colimits of its values at
the unions of disjoint boxes. -/
theorem IsExtendedFromBoxes.comp {X Y : SSet.{u}}
    {G : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ X}
    (hG : IsExtendedFromBoxes L G) {f : X ⟶ Y} (hf : ∀ U : Opens (Fin n → ℝ), PreservesColimitOf f
      (SSet.uliftFunctor.{u, 0}.map (nerveMap (spanFunctor (boxesInside L U))) ≫ G)) :
    IsExtendedFromBoxes L (G ≫ f) := fun U => by
  have e : Canon.coneCylinder (G ≫ f) (spanFunctor (boxesInside L U)) (span_le U) =
      Canon.coneCylinder G (spanFunctor (boxesInside L U)) (span_le U) ≫ f := by
    simp only [Canon.coneCylinder, Category.assoc]
  rw [e]
  exact hf U _ _ (Canon.ι₀_coneCylinder G _ _) (hG U)

end FactorizationHomology.BoxesIn

namespace HigherCat.PointedPresentation

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)} {P : PointedPresentation S n B}
  {A : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ P.values.total}
  (l : (Fin m → SimplexCategory)ᵒᵖ)

/-- A factorization algebra in the row at `(0, …, 0)` is multiplicative in every row. -/
theorem isCoCartesianEdge_toUnion_rows (hA : IsFactorizationAlgebra P.values A)
    (U : OpenFam (ULift.{u + 1} (Fin n → ℝ)))
    (hU : Pairwise fun a a' => Disjoint (U.mem a : Set (ULift.{u + 1} (Fin n → ℝ))) (U.mem a')) :
    IsCoCartesianEdge (P.proj.app l) ((A ≫ P.rows.map (toZero l.unop).op).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (U.toUnion hU))) := by
  obtain ⟨hπ, Y, -, -, -, hY, -⟩ := P.isRowPresentation
  exact Bridge.isCoCartesianEdge_map_toZero hπ hY l.unop _ (hA.2.1 U hU)

variable (hP : P.HasSiftedColimits) {𝒯 : Set (Set (Fin n))} {X : Stratification n m}

include hP

/-- **A constructible factorization algebra is extended from basic boxes in every row**, if the rows
have small sifted colimits. -/
theorem isExtendedFromBoxes_rows (hA : X.IsEuclideanConstructible 𝒯 P.values A) :
    BoxesIn.IsExtendedFromBoxes X.basicBoxes
      (BoxesIn.opensDiagram (C := ⟨_, _, P.isRowPresentation.1 l⟩)
        (A ≫ P.rows.map (toZero l.unop).op) (P.isOperadMap_rows hA.1.1 l).1) := by
  have := BoxesIn.quasicategory_underlying (C := P.values)
  have := BoxesIn.quasicategory_underlying (C := ⟨_, P.proj.app l, P.isRowPresentation.1 l⟩)
  choose Λ ℓ hs hΛ hℓ hfac using fun U : Opens (Fin n → ℝ) =>
    BoxesIn.exists_siftedLocalization.{u} X.isBoxBasis_basicBoxes (X.meetsOnce_of_mem_basicBoxes 𝒯)
      U.isOpen
  have key (U) := hP (Λ U) (hs U) ⟨(hΛ U).1, (Export.isCofinal_iff_o _).2 (hΛ U).2⟩
  obtain ⟨G, hG, -⟩ := (key ⊤).2 l.unop
  have e : BoxesIn.opensDiagram A hA.1.1.1 ≫ G = BoxesIn.opensDiagram
      (C := ⟨_, _, P.isRowPresentation.1 l⟩) _ (P.isOperadMap_rows hA.1.1 l).1 :=
    (cancel_mono (Subcomplex.ι _)).1 ((Category.assoc _ _ _).trans
      (congrArg (BoxesIn.opensDiagram A hA.1.1.1 ≫ ·) hG))
  refine e ▸ (BoxesIn.isExtendedFromBoxes_of_hasWeissCodescent X.isBoxBasis_basicBoxes
    ((BoxesIn.hasWeissCodescent_opensDiagram_iff hA.1.1.1).2 hA.1.2.2)).comp fun U => ?_
  obtain ⟨G', hG', h⟩ := (key U).2 l.unop
  obtain rfl : G' = G := (cancel_mono (Subcomplex.ι _)).1 (hG'.trans hG.symm)
  obtain ⟨a, ha⟩ := hfac U (d := SSet.uliftFunctor.{u + 1, 0}.map (nerveMap (BoxesIn.spanFunctor
    (boxesInside X.basicBoxes U))) ≫ BoxesIn.opensDiagram A hA.1.1.1) fun s t f hf =>
      isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _)
        (congrArg ((BoxesIn.opensDiagram A hA.1.1.1).app _)
          (ULift.ext _ _ (Canon.functor_ext_thin fun i => by fin_cases i <;> rfl)))
        (hA.invertsKeepingFlats (s := ⟨s.tuple, fun a => (s.mem a).1, s.disjoint⟩)
          (t := ⟨t.tuple, fun a => (t.mem a).1, t.disjoint⟩) (homOfLE (leOfHom f)) hf)
  obtain ⟨k, z, hk, hz⟩ := (key U).1.1 (NFin.pt 1) rfl a
  exact ha ▸ PreservesColimitOf.precomp_cofinal (hℓ U)
    ⟨k, z, hk, isColimitCocone_iff_isColimitCylinder.1 hz⟩ fun k z _ hk =>
      isColimitCocone_iff_isColimitCylinder.1 (h k z (isColimitCocone_iff_isColimitCylinder.2 hk))

/-- **Constructible factorization algebras are left Kan extensions from basic boxes** in every row,
relative to the families of open subsets. -/
theorem isColimitOver_cone_isBasic {W : SSet.{u + 1}} {top : W ⟶ P.rows.obj l}
    {p : W ⟶ nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ)))}
    (sq : IsPullback top p (P.proj.app l) (OpenFam.proj _))
    {t : nerve (OpenFam (ULift.{u + 1} (Fin n → ℝ))) ⟶ W}
    (ht : t ≫ top ∈ P.constructibleAlgebras 𝒯 X l) (htp : t ≫ p = 𝟙 _)
    (U : OpenFam (ULift.{u + 1} (Fin n → ℝ))) :
    NerveCone.IsColimitOver p (nerveMap (KanExtension.cone
      (BoxTuple.opensWith.{u + 1} (BoxTuple.IsBasic X.cut)) (ComposableArrows.mk₀ U)) ≫ t) := by
  obtain ⟨A, hA, hAt⟩ := ht
  exact isColimitOver_cone_boxes (C := ⟨_, _, P.isRowPresentation.1 l⟩)
    (P.isOperadMap_rows hA.1.1 l) (isCoCartesianEdge_toUnion_rows l hA.1)
    (isExtendedFromBoxes_rows l hP hA) sq hAt.symm htp U

end HigherCat.PointedPresentation
