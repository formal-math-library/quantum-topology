/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveWeights

/-!
# Functions along a homomorphism of reductive groups

A homomorphism `M ⟶ G` of connected reductive groups gives a map `BM ⟶ BG` of classifying stacks.
The trivial representation of `M` is a summand of the functions on `M`, which are the direct image
from the point.  So its direct image is a summand of that from the point to `BG`, the functions on
`G`, a sum of representations.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Definition
2.2, Example 2.3, Theorem 2.3; Gille, Introduction to reductive group schemes over rings, 6.6.1.

## Main results

* `MainEquivalence.isTrivialTorsorPoint_comp`: the trivial torsor of `M` induces that of `G`.
* `MainEquivalence.exists_retract_representations`: the direct image of the structure sheaf.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Simplicial DerivedGeometry Opposite SSet
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory HopfAlgebra
open InfinityCat.Operators (colourMapComp)

/-- **Right adjoints at corresponding objects** of two functors that agree up to equivalences. -/
theorem CategoryTheory.Adjunction.nonempty_iso_of_equivalence {A A' B B' D : Type*} [Category* A]
    [Category* A'] [Category* B] [Category* B'] [Category* D] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    {L₁ : A ⥤ A'} {R₁ : A' ⥤ A} (adj₁ : L₁ ⊣ R₁) {L₂ : A' ⥤ B'} {R₂ : B' ⥤ A'} (adj₂ : L₂ ⊣ R₂)
    {E : B ⥤ D} [E.IsEquivalence] {E' : B' ⥤ D} [E'.IsEquivalence] (i : L ⋙ E ≅ L₁ ⋙ L₂ ⋙ E')
    {x : B} {x' : B'} (e : E.obj x ≅ E'.obj x') : Nonempty (R.obj x ≅ R₁.obj (R₂.obj x')) := by
  have a := adj.comp E.asEquivalence.toAdjunction
  have a' := adj₁.comp (adj₂.comp E'.asEquivalence.toAdjunction)
  exact ⟨R.mapIso (E.asEquivalence.unitIso.app x) ≪≫
    ((a.ofNatIsoLeft i).rightAdjointUniq a').app (E.obj x) ≪≫
      R₁.mapIso (R₂.mapIso (E'.inv.mapIso e ≪≫ E'.asEquivalence.unitIso.symm.app x'))⟩

namespace MainEquivalence

variable {k : Type u} [Field k] {W Z : Prestack k} {C H : Type u} [CommRing C] [HopfAlgebra k C]
  [CommRing H] [HopfAlgebra k H] {η : classifyingPoints k C ⟶ Z.obj}
  {η' : classifyingPoints k H ⟶ W.obj} {φ : C →ₐc[k] H} {v : W ⟶ Z}

/-- The trivial torsor of a group induces that of another group. -/
theorem isTrivialTorsorPoint_comp (hφ : IsInducedClassifyingMap φ η' η v) {π : point k ⟶ W}
    (hπ : IsTrivialTorsorPoint k H η' π) : IsTrivialTorsorPoint k C η (π ≫ v) := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : Quasicategory Z.obj.left := quasicategory_of_innerFibration Z.proj
  have hm : (classifyingPointsMap φ).left.app (op ⦋0⦌) (trivialTorsor k H) = trivialTorsor k C :=
    ComposableArrows.ext₀ rfl
  obtain ⟨-, h, h₀, h₁, -⟩ := areNaturallyEquivalentOver_symm hφ
  obtain ⟨t⟩ := hπ
  obtain ⟨e, -⟩ := InfinityCat.exists_compStruct
    (MapEdge.component h h₀ h₁ (trivialTorsor k H)) (t.map (Hom.points v))
  exact ⟨e.ofEq (congrArg (η.left.app (op ⦋0⦌)) hm) rfl⟩

variable [CharZero k] [Algebra.FiniteType k C]

/-- A point that is the trivial torsor is equivalent to the slice under the trivial torsor. -/
theorem exists_isPointwiseEquivalence_trivialTorsor (hη : IsClassifyingStack k C η)
    {π : point k ⟶ Z} (hπ : IsTrivialTorsorPoint k C η π) :
    ∃ j : point k ⟶ pointSlice Z (η.left.app _ (trivialTorsor k C)),
      j ≫ pointSlice.toBase Z _ = π ∧ IsPointwiseEquivalence j := by
  obtain ⟨j, hj, -⟩ := exists_lift_pointSlice_trivialTorsor (isEquivalence_toAnimated k) hπ
  exact ⟨j, hj, isPointwiseEquivalence_of_section (p := toPoint _)
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Hom.points_proj j)))
    (rlp_monomorphisms_pointSlice_proj Z _ (isAffineMorphism_trivialTorsor hη).2)⟩

/-- **The direct image of the structure sheaf** along the map of classifying stacks of a
homomorphism of connected reductive groups is a direct summand of a sum of finite-dimensional
representations. -/
theorem exists_retract_representations [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum C)]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hC : IsReductive k C)
    (hH : IsReductive k H) (hη : IsClassifyingStack k C η) (hη' : IsClassifyingStack k H η')
    (hφ : IsInducedClassifyingMap φ η' η v) {S : sheafColours W ⥤ sheafColours Z}
    (adj : colourPullback v ⊣ S) :
    ∃ (J : Type u) (V : J → FDComod.{u, u} k C) (x : J → sheafColours Z) (c : Cofan x),
      (∀ j, IsRepresentationClass η (degreeZero (V j)) (toSkeleton (x j))) ∧
        Nonempty (IsColimit c) ∧ Nonempty (Retract (S.obj (𝟙_ _)) c.pt) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨S₁, a₁, -⟩ := exists_affineProjection hm _ (pointSlice.leftFibrations_points Z _)
    (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨S₂, a₂, -⟩ := exists_affineProjection hm _ (pointSlice.leftFibrations_points W _)
    (isAffineMorphism_trivialTorsor hη').1
  obtain ⟨r⟩ := nonempty_retract_trivialTorsor hH hη' a₂
  obtain ⟨Λ, V, hs, hV, hall⟩ := exists_simpleComodules k C
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨x, hx⟩ := Tori.exists_toSkeleton_eq fun l => c (degreeZero (V l))
  have hx' (l) : IsRepresentationClass η (degreeZero (V l)) (toSkeleton (x l)) := hx l ▸ hc _
  obtain ⟨J, f, d, -, hd, ⟨e⟩⟩ := CoarseFunctor.exists_isColimit_regular hC hη V hV hall hx' a₁
  -- the trivial torsor of the first group induces that of the second
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η'
  obtain ⟨j, hj, hj'⟩ := exists_isPointwiseEquivalence_trivialTorsor hη' hπ
  obtain ⟨i, hi, hi'⟩ := exists_isPointwiseEquivalence_trivialTorsor hη
    (isTrivialTorsorPoint_comp hφ hπ)
  have := Tori.isEquivalence_colourPullback hj'
  have := Tori.isEquivalence_colourPullback hi'
  let P {X Y : Prestack k} (f : X ⟶ Y) := isSymmetricMonoidalFunctor_pullback f
  obtain ⟨t⟩ := a₁.nonempty_iso_of_equivalence adj a₂ (E := colourPullback i)
    (E' := colourPullback j) (colourMapComp (P _) (P _) (P (π ≫ v)) (by rw [← pullback_comp, hi]) ≪≫
      (colourMapComp (P v) (P π) _ (pullback_comp π v).symm).symm ≪≫ Functor.isoWhiskerLeft _
        (colourMapComp (P _) (P _) _ (by rw [← pullback_comp, hj])).symm) (x := 𝟙_ _) (x' := 𝟙_ _)
    ((Functor.Monoidal.εIso _).symm ≪≫ Functor.Monoidal.εIso _)
  exact ⟨J, fun j => V (f j), _, d, fun j => hx' _, hd,
    ⟨(r.map S).trans (.ofIso (t.symm ≪≫ e.symm))⟩⟩

end MainEquivalence

end
