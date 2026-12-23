import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.BundleMaps
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.Diagonal
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.OrbitTelescope
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.SemiInvariantSections
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AffineReductions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.TensorSummands

/-!
# Invertible matrices up to pairs

Pairs of invertible matrices act on all matrices.  On the quotient the determinant is a section of a
line, and the part where it splits is the classifying stack of the general linear group, embedded
by its diagonal.  The functions there are the telescope of the powers of the line along this
section.

## Main results

* `MainEquivalence.isIso_of_simple`: Schur's lemma for sheaves on a classifying stack.
* `MainEquivalence.IsAffineQuotient.exists_semiInvariantSection`: semi-invariant functions as
  sections of lines, with the ideals of their coefficients.
* `MainEquivalence.IsGeneralLinear.exists_invertiblePart`: the invertible part of the quotient.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack FDComod HopfAlgebra Pretriangulated Functor.LaxMonoidal
  CategoryTheory.Triangulated.CompactThick BraidRep
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence
open CategoryTheory.Triangulated.CompactLocalizing (exists_triangle_oneSubShift_const)
open scoped TensorProduct

namespace MainEquivalence

/-- The telescope of isomorphisms is the first term. -/
theorem nonempty_iso_of_isIso_steps {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCoproducts.{u} C] {E : ℕ → C} {s : ∀ n, E n ⟶ E (n + 1)} (hs : ∀ n, IsIso (s n)) {T : C}
    {a : _ ⟶ T} {b : T ⟶ _} (hT : Triangle.mk (telescopeMap.{u} E s) a b ∈ distTriang C) :
    Nonempty (T ≅ E 0) := by
  obtain ⟨δ, hδ⟩ := exists_triangle_oneSubShift_const.{u} (E 0)
  exact nonempty_iso_of_telescopes (F := fun _ => E 0) (t := fun _ => 𝟙 _) hT hδ (Iso.refl _)
    fun n e => ⟨(asIso (s n)).symm ≪≫ e, by simp⟩

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B Y Z : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours hasCoproductsColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- The telescope of isomorphisms after a section `κ`, where `κ` is an isomorphism. -/
theorem nonempty_iso_of_isIso_map {f : Z ⟶ Y} {E₁ : ColoursQCoh hm Y} {E : ℕ → ColoursQCoh hm Y}
    {p : ∀ n, E₁ ⊗ E n ⟶ E (n + 1)} (hp : ∀ n, IsIso (p n))
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E₁} {T : ColoursQCoh hm Z} {a : _ ⟶ T} {b : T ⟶ _}
    (hT : Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (E n)) fun n =>
      (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) E₁ (E n) ≫
        (pullbackColourMap hm f).map (p n)) a b ∈ distTriang (ColoursQCoh hm Z)) {g : B ⟶ Z}
    [IsIso ((pullbackColourMap hm g).map κ)] :
    Nonempty ((pullbackColourMap hm g).obj T ≅
      (pullbackColourMap hm g).obj ((pullbackColourMap hm f).obj (E 0))) := by
  have := Tori.preservesCoproducts_pullbackColourMap g (hq := hm) (ULift.{u} ℕ)
  obtain ⟨a', b', hT'⟩ := exists_telescope_map (pullbackColourMap hm g) hT
  refine nonempty_iso_of_isIso_steps (fun n => ?_) hT'
  rw [Functor.map_comp, Functor.map_comp, Functor.Monoidal.map_whiskerRight]
  infer_instance

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ B.obj}

/-- **Schur's lemma** for sheaves on a classifying stack: maps between the sheaves of irreducible
representations that are not zero are isomorphisms. -/
theorem isIso_of_simple (hη : IsClassifyingStack k H η) {V W : FDComod.{u, u} k H} [Simple V]
    [Simple W] {M N : ColoursQCoh hm B} (hM : IsRepresentationClass η (degreeZero V) (toSkeleton M))
    (hN : IsRepresentationClass η (degreeZero W) (toSkeleton N)) {φ : M ⟶ N} (hφ : φ ≠ 0) :
    IsIso φ := by
  obtain ⟨Ψ, _, _, -, _, hΨ⟩ := exists_representationColours (hm := hm) hη
  obtain ⟨i⟩ := hΨ V.toComod M hM
  obtain ⟨j⟩ := hΨ W.toComod N hN
  obtain ⟨f, hf⟩ := Ψ.map_surjective (i.hom ≫ φ ≫ j.inv)
  have e : φ = i.inv ≫ Ψ.map f ≫ j.hom := by simp [hf]
  have : IsIso (FDComod.ofHom f.1 f.2 : V ⟶ W) := isIso_of_hom_simple fun h => hφ (by
    have := additive_of_preservesCoproducts.{u} (Φ := Ψ)
    have h₀ : f = 0 := Comod.hom_ext (congrArg FDComod.Hom.toLinearMap h)
    rw [e, h₀, Ψ.map_zero, zero_comp, comp_zero])
  have : IsIso f := inferInstanceAs (IsIso ((toComod k H).map (FDComod.ofHom f.1 f.2 : V ⟶ W)))
  rw [e]
  infer_instance

section Semiinvariants

variable {f : Z ⟶ B} {χ : H} (hχ : IsGroupLikeElem k χ) {O : ColoursQCoh hm B}
  (hO : IsRepresentationClass η (degreeZero (characterComodule χ hχ)) (toSkeleton O))

include hO

omit [Algebra.FiniteType k H] in
/-- **Semi-invariant functions are sections of lines** on the quotient, with the ideals of their
coefficients. -/
theorem IsAffineQuotient.exists_semiInvariantSection [IsAlgClosed k] (hη : IsClassifyingStack k H η)
    {R : Type u} [CommRing R] [Algebra k R] {c : AffineCoaction k H R}
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient η c ζ f) {r : R} (hr : c.coact r = χ ⊗ₜ r) :
    ∃ (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O)
      (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, J z = ⊤ ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ)) ∧
      ∀ (A : CommAlgCat.{u} k) (τ : R →ₐ[k] A),
        J (imagePoint ζ (quotientPoint c A τ)) = ⊤ ↔ (Ideal.span {r}).map τ = ⊤ := by
  obtain ⟨κ, hκ⟩ := h.exists_section_of_semiInvariant hη hχ hr hO
  obtain ⟨J, hJ, hJκ, -⟩ :=
    exists_pointIdeals_of_section (toSkeleton_pullback_mem_bundleClasses f
      (mem_bundleClasses_of_isRepresentationClass hη hO)) κ
  refine ⟨κ, J, hJ, hJκ, fun A τ => ?_⟩
  rw [hJκ, hκ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]

omit [Algebra.FiniteType k H] in
/-- Sections of the line of a character that are not zero on a classifying stack are isomorphisms
there. -/
theorem isIso_map_of_ne_zero {P : Type u} [CommRing P] [HopfAlgebra k P] [Algebra.FiniteType k P]
    {BP : Prestack k} {ηP : classifyingPoints k P ⟶ BP.obj} (hP : IsClassifyingStack k P ηP)
    {π : H →ₐc[k] P} {d : BP ⟶ B} (hd : IsInducedClassifyingMap π ηP η d) {g : BP ⟶ Z}
    (hg : g ≫ f = d) {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O}
    (hκ : (pullbackColourMap hm g).map κ ≠ 0) : IsIso ((pullbackColourMap hm g).map κ) := by
  let V := restrictRep π (characterComodule χ hχ)
  have : Simple V := FDComod.simple_of_finrank_eq_one V (Module.finrank_self k)
  have hV : IsRepresentationClass ηP (degreeZero V) (pullbackClass d (toSkeleton O)) :=
    hO.pullbackClass hd
  have h₁ := isRepresentationClass_tensorPow hP hV 0
  refine isIso_of_simple hP (V := 𝟙_ _) (W := V) ?_ ?_ hκ
  · rw [pow_zero, ← map_one (pullbackClass g)] at h₁
    rw [RK1.toSkeleton_pullbackColourMap]
    exact h₁
  · rw [RK1.toSkeleton_pullbackColourMap, RK1.toSkeleton_pullbackColourMap,
      pullbackClass_pullbackClass, hg]
    exact hV

end Semiinvariants

variable {n : ℕ} {u : Fin n → Fin n → H} {f : Z ⟶ prod B B}

/-- **Invertible matrices up to pairs** are the classifying stack: they are the part of
the quotient where the determinant splits, and functions there are a telescope. -/
theorem IsGeneralLinear.exists_invertiblePart [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    (hu : IsGeneralLinear (k := k) u)
    {ζ : (ClassicalPrestack.quotient (affineAction hu.coaction)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient (productClassifyingMap η η) hu.coaction ζ f)
    {O : ColoursQCoh hm (prod B B)} (hO : IsRepresentationClass (productClassifyingMap η η)
      (degreeZero (characterComodule _ hu.isGroupLikeElem_determinantRatio)) (toSkeleton O)) :
    ∃ (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O)
      (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : B ⟶ subprestack Z hS) (T : ColoursQCoh hm Z) (a : _ ⟶ T) (b : T ⟶ _)
      (β : (pullbackColourMap hm (𝟙 B ≫ t ≫ subprestackMap Z hS)).obj T ⟶ 𝟙_ _),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧ InfinityCat.IsEquivalence (Hom.points t) ∧
      t ≫ subprestackMap Z hS ≫ f = prod.lift (𝟙 B) (𝟙 B) ∧
      IsAffineMorphism (Hom.points (𝟙 B ≫ t ≫ subprestackMap Z hS)) ∧
      (Triangle.mk (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (tensorPow O n))
        fun n => (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) O (tensorPow O n) ≫
          (pullbackColourMap hm f).map (𝟙 (tensorPow O (n + 1)))) a b ∈
            distTriang (ColoursQCoh hm Z)) ∧
      ∀ N, Function.Bijective fun φ : N ⟶ T =>
        (pullbackColourMap hm (𝟙 B ≫ t ≫ subprestackMap Z hS)).map φ ≫ β := by
  have : Algebra.FiniteType k (H ⊗[k] H) := .trans (S := H) inferInstance inferInstance
  have : Algebra.Smooth k H := hH.1
  have hη' := isClassifyingStack_productClassifyingMap hη hη
  have hv := hu.isOpenOrbit
  have hd := isInducedClassifyingMap_diagonal η
  -- the part where the determinant splits
  obtain ⟨κ, J, hJ, hJκ, hJI⟩ := h.exists_semiInvariantSection _ hO hη' hu.coaction_det
  have hSJ := hv.mem_coveredPoints_iff h hJ ((hJI (.of k k) _).2 hv.map_eq_top) fun A τ =>
    (hJI A τ).1
  have hSκ (z) := (hSJ z).trans (hJκ z)
  -- the diagonal is affine over the quotient
  obtain ⟨t, ht, htf⟩ := hv.exists_isEquivalence hη' h hη hd
  let g := t ≫ orbitPartι ζ _
  have hg : g ≫ f = prod.lift (𝟙 B) (𝟙 B) := (Category.assoc _ _ _).trans htf
  obtain ⟨ν, hν⟩ := hH.exists_isNormalizedIntegral
  have hga : IsAffineMorphism (Hom.points g) :=
    isAffineMorphism_of_comp_affine g (h.isAffineMorphism hη')
      (hg ▸ isAffineMorphism_of_isNormalizedIntegral hη' hη hv.surjective hν hd)
  -- the section does not vanish on the diagonal
  obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  have := isIso_map_of_ne_zero _ hO hη hd hg (map_ne_zero_of_isSplitMono s g ((hSκ _).1
    ((vertex_mem_fullSubcomplex_iff _).1 ((Hom.points (s ≫ t)).app _ (groundPoint k).1.1).2)))
  obtain ⟨T, a, b, hT⟩ := distinguished_cocone_triangle
    (telescopeMap.{u} (fun n => (pullbackColourMap hm f).obj (tensorPow O n))
        fun n => (λ_ _).inv ≫ κ ▷ _ ≫ μ (pullbackColourMap hm f) O (tensorPow O n) ≫
          (pullbackColourMap hm f).map (𝟙 (tensorPow O (n + 1))))
  obtain ⟨i⟩ := nonempty_iso_of_isIso_map (g := g) (fun n => inferInstanceAs (IsIso (𝟙 _))) hT
  let i' := i ≪≫ (pullbackColourMap hm g).mapIso
    (Functor.Monoidal.εIso (pullbackColourMap hm f)).symm ≪≫
      (Functor.Monoidal.εIso (pullbackColourMap hm g)).symm
  have := isEquivalence_pullbackColourMap hm t ht
  have h₁ := bijective_map_of_comp_equivalence (pullbackColourMapComp hm t (orbitPartι ζ _))
    (bijective_map_of_telescope (toSkeleton_pullback_mem_bundleClasses f
      (mem_bundleClasses_of_isRepresentationClass hη' hO)) κ
      (coveredPoints_forward _ _) hSκ _ hT)
  refine ⟨κ, J, _, coveredPoints_forward _ _, t, T, a, b, ?_⟩
  rw [Category.id_comp]
  exact ⟨i'.hom, hJ, hSJ, ht, htf, hga, hT, fun N => i'.homToEquiv.bijective.comp (h₁ N)⟩

end MainEquivalence

end
