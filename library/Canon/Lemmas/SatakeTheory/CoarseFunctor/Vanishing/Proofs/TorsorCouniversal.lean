import Canon.Lemmas.CategoryTheory.Monoidal.ActedArrow
import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeBijective
import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.DerivedPointTriangle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CompactColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.TorsorMaps
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.Generation

/-!
# Couniversal arrows after pullback to a torsor

Let `r : Y' ⟶ Y` be a map of prestacks and `c` a sheaf on `Y'`.  An arrow `r^* h ⊗ c ⟶ M` is
couniversal if maps `Z ⟶ h` of sheaves on `Y` are the same as maps `r^* Z ⊗ c ⟶ M`.  Such arrows
stay couniversal on the torsor of a map from `Y` to the classifying stack of a connected reductive
group, if the right adjoint of `r^* (-) ⊗ c` preserves coproducts: the functions on the torsor are a
sum of dualisable sheaves.

Original citation: Jantzen, Representations of Algebraic Groups.
See more: Timashev, Homogeneous spaces and equivariant embeddings, arXiv:math/0602228, Theorem 2.4;
Theorem 2.3(1); Adámek, Herrlich and Strecker, Abstract and Concrete Categories.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_of_affinePullback`: sheaves pulled back along affine maps
  detect couniversal arrows.
* `SatakeTheory.CoarseFunctor.bijective_baseChangeArrow_of_torsor`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne Triangulated
  Functor.LaxMonoidal Functor.OplaxMonoidal InfinityFoundations InfinityCat

open scoped ZeroObject

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftRightColours
  isTriangulatedRightColours commShiftPullback isTriangulated_pullbackColourMap
  isTriangulatedColours hasCoproductsColours preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

section

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Sheaves pulled back along affine maps** detect couniversal arrows. -/
theorem bijective_of_affinePullback {P Y D : Prestack k} {q : P ⟶ Y}
    (hq : leftFibrations (Hom.points q)) (ha : IsAffineMorphism (Hom.points q)) {r : D ⟶ P}
    {h : ColoursQCoh hm P} {c M : ColoursQCoh hm D}
    {ε : (pullbackColourMap hm r).obj h ⊗ c ⟶ M}
    (H : ∀ Z, Function.Bijective fun g : (pullbackColourMap hm q).obj Z ⟶ h =>
      (pullbackColourMap hm r).map g ▷ c ≫ ε) (N : ColoursQCoh hm P) :
    Function.Bijective fun g : N ⟶ h => (pullbackColourMap hm r).map g ▷ c ≫ ε := by
  obtain ⟨Γ, adj, -⟩ := exists_affineProjection hm q hq ha
  have := preservesCoproducts_affinePushforward hq ha adj
  have := reflectsIsomorphisms_affinePushforward hm q hq ha adj
  let := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : Γ.IsTriangulated := adj.isTriangulated_rightAdjoint
  let F := pullbackColourMap hm r ⋙ tensorRight c
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F := comp_preservesColimitsOfShape _ _
  refine bijectiveFrom_of_conservative (F := F) adj (fun X hX => ?_) H N
  have : IsIso (Γ.map (0 : X ⟶ 0)) := hX.isIso (Γ.map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (@asIso _ _ _ _ (0 : X ⟶ 0) (isIso_of_reflects_iso _ Γ))

end

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Y B Y' P' : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj} {v : Y ⟶ B} {r : Y' ⟶ Y} {a : P' ⟶ Y'} {r' : P' ⟶ torsor η v}

/-- **Couniversal arrows stay couniversal on torsors.** -/
theorem bijective_baseChangeArrow_of_torsor (hH : HopfAlgebra.IsReductive k H)
    (hη : IsClassifyingStack k H η)
    (hsq : IsPullback (Hom.points r') (Hom.points a) (Hom.points (torsor.proj η v)) (Hom.points r))
    {e : colourPullback r ⋙ colourPullback a ≅ colourPullback (torsor.proj η v) ⋙ colourPullback r'}
    (he : ∀ A, ∃ h, e.hom.app A = eqToHom h) {h : sheafColours Y} {c M : sheafColours Y'}
    {ε : (colourPullback r).obj h ⊗ c ⟶ M}
    (hε : ∀ Z, Function.Bijective fun f : Z ⟶ h => (colourPullback r).map f ▷ c ≫ ε)
    {R : sheafColours Y' ⥤ sheafColours Y} (adj : colourPullback r ⋙ tensorRight c ⊣ R)
    (hR : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R) (N : sheafColours (torsor η v)) :
    Function.Bijective fun g : N ⟶ (colourPullback (torsor.proj η v)).obj h =>
      (colourPullback r').map g ▷ (colourPullback a).obj c ≫ baseChangeArrow e ε := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let q := torsor.proj η v
  have hq := isAffineMorphism_torsor_proj v hη
  have w : r' ≫ q = a ≫ r := ObjectProperty.hom_ext _ (Over.OverMorphism.ext hsq.w)
  have ha : leftFibrations (Hom.points a) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hq.1
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Y
  have ha' : IsAffineMorphism (Hom.points a) := hq.2.of_isPullback_over hq.1 Y.property
    (by rw [Hom.points_proj r]; exact Y'.property) hsq
  obtain ⟨Γ, adjΓ, hΓ⟩ := exists_affineProjection hm q hq.1 hq.2
  obtain ⟨Γ', adjΓ', hΓ'⟩ := exists_affineProjection hm a ha ha'
  obtain ⟨e', hmon, he', hE⟩ := exists_baseChangeSquare hm q hq.1 hq.2 r w hsq
  obtain rfl : e' = e := by
    ext A
    exact (he' A).choose_spec.trans (he A).choose_spec.symm
  obtain ⟨J, V, V', x, hV, ⟨L⟩, ⟨i⟩⟩ := exists_isColimit_torsor v hH hη adjΓ
  let ω : (colourPullback q).obj x.pt ⟶ 𝟙_ _ := (adjΓ.homEquiv _ _).symm i.hom
  have hω : IsIso (adjΓ.homEquiv _ _ ω) := by
    rw [Equiv.apply_symm_apply]
    infer_instance
  have hp (h : sheafColours Y) : IsIso (adjΓ.projectionMapRight (𝟙_ _) h) := by
    have := hΓ h (𝟙_ _)
    rw [adjΓ.projectionMapRight_eq]
    infer_instance
  have hp' (h : sheafColours Y') : IsIso (adjΓ'.projectionMapRight (𝟙_ _) h) := by
    have := hΓ' h (𝟙_ _)
    rw [adjΓ'.projectionMapRight_eq]
    infer_instance
  have hω' : IsIso (adjΓ'.homEquiv _ _ (e'.hom.app x.pt ≫ (colourPullback r').map ω ≫
      Functor.OplaxMonoidal.η (colourPullback r'))) :=
    isIso_homEquiv_baseChange e' ω adjΓ adjΓ' hω (hE adjΓ adjΓ' _)
  have := preservesCoproducts_tensorRight (hm := hm) h J
  have : PreservesColimitsOfShape (Discrete J) (colourPullback r ⋙ tensorRight M ⋙ R) :=
    have := Tori.preservesCoproducts_pullbackColourMap (hq := hm) r J
    have := preservesCoproducts_tensorRight (hm := hm) M J
    have := hR J
    inferInstance
  have hx (j) : ∃ X', Nonempty (ExactPairing
      ((Discrete.functor fun j => (colourPullback v).obj (V j)).obj j) X') := by
    obtain ⟨_⟩ := hV j.as
    exact ⟨_, ⟨Functor.Monoidal.mapExactPairing (colourPullback v) (V j.as) (V' j.as)⟩⟩
  exact bijective_of_affinePullback hq.1 hq.2 (bijective_baseChangeArrow e' ε ω
    (bijective_counit_tensor adjΓ hω h (hp h)) (bijective_counit_tensor adjΓ' hω' M (hp' M))
    (bijective_tensorArrow_of_isColimit _ _ adj hε L hx)) N

end SatakeTheory.CoarseFunctor

end
