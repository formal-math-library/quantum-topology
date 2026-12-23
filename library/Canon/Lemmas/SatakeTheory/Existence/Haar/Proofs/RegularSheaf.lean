import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Proofs.ClassifyingArtin
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.RegularRepresentation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.TorsorSections
import Canon.Lemmas.SatakeTheory.Existence.Haar.InjectiveComodules
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SplitSheaves
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# The regular representation splits products with the classifying stack

Comodules of a reductive group are injective, so the trivial one is a direct summand of the regular
one, the pushforward of the structure sheaf from the trivial torsor.  By base change and the
projection formula every sheaf on a product with the classifying stack is a direct summand of the
product of the regular representation with a pullback from the other factor.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Theorem 2.4;
Theorem 2.3(1); Baker, Notes on Hopf algebras over fields, Theorem 4.7; Rognes, Spectral Sequences,
Example 7.7.16.

## Main results

* `SatakeTheory.nonempty_retract_trivialTorsor`: the direct summand.
* `SatakeTheory.splitsProducts_pointSlice`: sheaves pushed forward from a point.
* `SatakeTheory.splitsProducts_trivialTorsor`: the regular representation.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}

/-- **The unit is a direct summand of the regular representation**, the pushforward of the structure
sheaf from the trivial torsor. -/
theorem nonempty_retract_trivialTorsor [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    {S : sheafColours (pointSlice Z (η.left.app _ (trivialTorsor k H))) ⥤ sheafColours Z}
    (adj : colourPullback (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))) ⊣ S) :
    Nonempty (Retract (𝟙_ _) (S.obj (𝟙_ _))) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨s, hs, G, hsη, hG, hGe, hGR⟩ := exists_sectionsEquivalence hm hη
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k _ (isEquivalence_toAnimated (k := k)) η
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs hsη hG hGe hGR adj
  obtain ⟨V, ⟨e⟩, ⟨j⟩⟩ :=
    exists_iso_unit_representationColours (isSymMonFunctor_toSections_comp hG)
  have := injective_comod hH V
  let r : Retract V ((Comod.cofree k _).obj (ModuleCat.of k k)) :=
    { i := Comod.coactHom k _ V ≫ (Comod.cofree k _).map e.hom
      r := (Comod.cofree k _).map e.inv ≫ Injective.factorThru (𝟙 V) (Comod.coactHom k _ V)
      retract := by
        rw [Category.assoc, Iso.map_hom_inv_id_assoc, Injective.comp_factorThru] }
  exact ⟨(Retract.ofIso (j.symm ≪≫ (representationColoursIso hG).symm.app V)).trans
    ((r.map _).trans (Retract.ofIso i))⟩

/-- Products with the pushforward of the unit are known from pullbacks, for an adjunction with the
projection formula. -/
theorem nonempty_tensor_pushforward_iso {C E : Type*} [Category* C] [Category* E]
    [MonoidalCategory C] [MonoidalCategory E] {F : C ⥤ E} [F.Monoidal] {G : E ⥤ C} (adj : F ⊣ G)
    (h : ∀ X Y, IsIso (adj.projectionMap X Y)) {X X' : C} (e : F.obj X ≅ F.obj X') :
    Nonempty (X ⊗ G.obj (𝟙_ E) ≅ X' ⊗ G.obj (𝟙_ E)) :=
  ⟨asIso (adj.projectionMap X (𝟙_ E)) ≪≫ G.mapIso (whiskerRightIso e _) ≪≫
    (asIso (adj.projectionMap X' (𝟙_ E))).symm⟩

/-- Pushforwards of the unit have base change. -/
theorem nonempty_pullback_pushforward_iso {P B Y D : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p))
    {S : sheafColours P ⥤ sheafColours B} (adj : colourPullback p ⊣ S) (f : D ⟶ B) {a : Y ⟶ P}
    {q : Y ⟶ D} (w : a ≫ p = q ≫ f)
    (hsq : IsPullback (Hom.points a) (Hom.points q) (Hom.points p) (Hom.points f))
    {Γ : sheafColours Y ⥤ sheafColours D} (adjΓ : colourPullback q ⊣ Γ) :
    Nonempty ((colourPullback f).obj (S.obj (𝟙_ _)) ≅ Γ.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e, -, -, hE⟩ :=
    exists_baseChangeSquare (isCoCartesianFamily_moduleFamilyProj k) p hp ha f w hsq
  exact ⟨@asIso _ _ _ _ _ (hE adj adjΓ (𝟙_ _)) ≪≫
    Γ.mapIso (Functor.Monoidal.εIso (colourPullback a)).symm⟩

/-- Sheaves are pullbacks along composites that are equivalences. -/
theorem exists_pullback_iso {P Y D : Prestack k} {q : Y ⟶ P} {r : P ⟶ D}
    (h : IsPointwiseEquivalence (q ≫ r)) (M : sheafColours Y) :
    ∃ N, Nonempty (M ≅ (colourPullback q).obj ((colourPullback r).obj N)) :=
  have := isEquivalence_colourPullback h
  ⟨(colourPullback (q ≫ r)).objPreimage M, CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
    rw [toSkeleton_colourPullback, toSkeleton_colourPullback, pullbackClass_pullbackClass,
      ← toSkeleton_colourPullback]
    exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      ⟨(colourPullback (q ≫ r)).objObjPreimageIso M⟩).symm)⟩

section

variable {B : Prestack k} (z : B.points _⦋0⦌) (hz : IsStronglyInitial (B.proj.app _ z))
  (ha : IsAffineMorphism (Hom.points (pointSlice.toBase B z)))
  {S : sheafColours (pointSlice B z) ⥤ sheafColours B}
  (adj : colourPullback (pointSlice.toBase B z) ⊣ S)

/-- The slice under a point of `B`, times `D`, as a prestack over the product. -/
abbrev sliceProduct (D : Prestack k) : Prestack k :=
  strictPullback (Prestack.prod.fst B D) (pointSlice.toBase B z)
    (pointSlice.leftFibrations_points B z)

/-- The map of the slice, times `D`, to the product. -/
abbrev sliceProduct.toProd (D : Prestack k) : sliceProduct z D ⟶ Prestack.prod B D :=
  strictPullback.fst (Prestack.prod.fst B D) (pointSlice.toBase B z)
    (pointSlice.leftFibrations_points B z)

include hz in
omit [CharZero k] in
/-- The slice under a point over the ground field, times `D`, is equivalent to `D`. -/
theorem isPointwiseEquivalence_sliceProduct (D : Prestack k) :
    IsPointwiseEquivalence (sliceProduct.toProd z D ≫ Prestack.prod.snd B D) := by
  have := pointSlice.quasicategory_base B
  exact isPointwiseEquivalence_of_rlp
    (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
      ((strictPullback.isPullback_points _ _ _).flip.paste_vert
        (DerivedPoint.isPullback_points_prod B D))
      (by rw [Hom.points_proj]; exact rlp_monomorphisms_pointSlice_proj B z hz))

include ha adj in
/-- Pushforward from the slice under a point, times `D`, has the projection formula, and its value
at the unit is pulled back from `B`. -/
theorem exists_pushforward_sliceProduct (D : Prestack k) :
    ∃ (Γ : sheafColours (sliceProduct z D) ⥤ sheafColours (Prestack.prod B D))
      (adjΓ : colourPullback (sliceProduct.toProd z D) ⊣ Γ),
      (∀ X Y, IsIso (adjΓ.projectionMap X Y)) ∧
        Nonempty ((colourPullback (Prestack.prod.fst B D)).obj (S.obj (𝟙_ _)) ≅ Γ.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  have hp := pointSlice.leftFibrations_points B z
  have hsq := (strictPullback.isPullback_points (Prestack.prod.fst B D) _ hp).flip
  obtain ⟨Γ, adjΓ, hΓ⟩ := exists_affineProjection (isCoCartesianFamily_moduleFamilyProj k)
    (sliceProduct.toProd z D)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp)
    (ha.of_isPullback_over hp B.property
      (by rw [Hom.points_proj (Prestack.prod.fst B D)]; exact (Prestack.prod B D).property) hsq)
  exact ⟨Γ, adjΓ, hΓ, nonempty_pullback_pushforward_iso _ hp ha adj _
    (strictPullback.condition _ _ hp).symm hsq adjΓ⟩

include hz ha adj in
/-- **Pushforwards from a point split products.**  Let `z` be a point of `B` over the ground field
such that the slice under `z` is affine over `B` and the unit is a direct summand of the pushforward
of the unit from it.  Then this pushforward splits products with `B`. -/
theorem splitsProducts_pointSlice (hS : Nonempty (Retract (𝟙_ _) (S.obj (𝟙_ _)))) :
    SplitsProducts B (toSkeleton (S.obj (𝟙_ _))) := by
  refine .of_prod fun D M => ?_
  obtain ⟨Γ, adjΓ, hΓ, ⟨i⟩⟩ := exists_pushforward_sliceProduct z ha adj D
  obtain ⟨N, ⟨j⟩⟩ := exists_pullback_iso (isPointwiseEquivalence_sliceProduct z hz D)
    ((colourPullback (sliceProduct.toProd z D)).obj M)
  obtain ⟨j⟩ := nonempty_tensor_pushforward_iso adjΓ hΓ j
  obtain ⟨r⟩ := hS
  let v := Prestack.prod.fst B D
  refine ⟨toSkeleton N, ?_⟩
  rw [← toSkeleton_colourPullback, ← toSkeleton_colourPullback, ← Skeleton.toSkeleton_tensorObj,
    isRetractOfClass_toSkeleton]
  exact ⟨(Retract.ofIso ((ρ_ M).symm ≪≫ whiskerLeftIso M
    (Functor.Monoidal.εIso (colourPullback v)))).trans
      (((r.map (colourPullback v)).map (tensorLeft M)).trans
        (.ofIso (whiskerLeftIso M i ≪≫ j ≪≫ whiskerLeftIso _ i.symm)))⟩

end

/-- The slice under the trivial torsor is affine over the classifying stack, and the trivial torsor
lies over the ground field. -/
theorem isAffineMorphism_trivialTorsor [Algebra.FiniteType k H] (hη : IsClassifyingStack k H η) :
    IsAffineMorphism (Hom.points (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H)))) ∧
      IsStronglyInitial (Z.proj.app _ (η.left.app _ (trivialTorsor k H))) := by
  have := quasicategory_dgAlgebra k
  refine ⟨isAffineMorphism_forget_points (isEquivalence_toAnimated k)
    (hasAffineDiagonal_of_isClassifyingStack hη) _,
    (congrArg IsStronglyInitial ?_).mpr (isStronglyInitial_ofAlgebraFunctor_ground k)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w η) (op ⦋0⦌)) _).trans
    (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- **The regular representation splits products with the classifying stack** of a reductive
group. -/
theorem splitsProducts_trivialTorsor [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    {S : sheafColours (pointSlice Z (η.left.app _ (trivialTorsor k H))) ⥤ sheafColours Z}
    (adj : colourPullback (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))) ⊣ S) :
    SplitsProducts Z (toSkeleton (S.obj (𝟙_ _))) :=
  have h := isAffineMorphism_trivialTorsor hη
  splitsProducts_pointSlice _ h.2 h.1 adj (nonempty_retract_trivialTorsor hH hη adj)

end SatakeTheory

end
