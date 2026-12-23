import Canon.Lemmas.MainEquivalence.Exchange.Proofs.HalfTwistedIntegrals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.HalfTwistedCoefficients
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelSquares

/-!
# Direct images of half-twisted crystals

Let `Y` have a perfect cover of the tuples of points of a curve, and let `N` be a half-twisted
crystal on the product of a stack with the tuples. The direct image on the stack of the product of
`N` with a sheaf on `Y` that has a dual is half-twisted: maps to it are maps to `N` from products
with a crystal on the tuples, and these products keep the sign.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImage.exists_bijective`: maps to a direct image.
* `SatakeTheory.MainEquivalence.exists_ofHalfTwisted_iso_of_isDirectImage`: direct images of
  half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicGeometry DerivedGeometry
open DerivedGeometry.Prestack LanglandsSpectral ClassicalLanglands LanglandsStatement
open SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- **Maps to an object that represents maps to a product with a dual.** -/
theorem exists_bijective_of_tensor {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory D] [MonoidalCategory E] {P : C ⥤ D} {R : D ⥤ E} [R.LaxMonoidal] {Φ : C ⥤ E}
    (hΦ : Φ = P ⋙ R) {V V' : E} [ExactPairing V' V] {A : D} {κ : V' ⟶ R.obj A}
    (hκ : ∀ K, R.IsUniversalArrowTo (R.obj K ◁ κ ≫ μ R K A)) {F : C} {N : D}
    {a : Φ.obj F ⟶ R.obj N ⊗ V} (ha : ∀ G, Function.Bijective fun φ : G ⟶ F => Φ.map φ ≫ a) :
    ∃ b : P.obj F ⊗ A ⟶ N, ∀ G, Function.Bijective fun φ : G ⟶ F => P.map φ ▷ A ≫ b := by
  subst hΦ
  let θ (X : E) := (tensorRightHomEquiv X V' V (R.obj N)).symm
  obtain ⟨b, hb⟩ := (hκ (P.obj F) N).2 (θ _ a)
  refine ⟨b, fun G => (Function.Bijective.of_comp_iff' (hκ (P.obj G) N) _).1 ?_⟩
  refine Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) ((θ _).bijective.comp (ha G))
  refine (tensorRightHomEquiv_symm_naturality _ _).trans ((congrArg _ hb.symm).trans ?_)
  dsimp
  simp only [Functor.map_comp, Category.assoc, ← whisker_exchange_assoc, μ_natural_left_assoc]

variable {k : Type u} [Field k] [CharZero k]

/-- **Maps to a direct image**: let `q` and `d` be the base changes of `t` and of a map `c` such
that pullback has a left adjoint. Maps to the direct image of the product of `N` on the base with a
sheaf that has a dual are maps to `N` from products with a pullback along `t`. -/
theorem IsDirectImage.exists_bijective {A B Q Y Z : Prestack k} {c : Y ⟶ A}
    (hc : IsUniversallyLeftAdjointable c) (hc' : SSet.leftFibrations c.hom.left) {q : Q ⟶ Y}
    {d : Q ⟶ B} {t : B ⟶ A} (sq : IsPullback q.hom.left d.hom.left c.hom.left t.hom.left)
    {p : B ⟶ Z} {f : Q ⟶ Z} (hf : d ≫ p = f) {N : sheafColours B} {V V' : sheafColours Y}
    [ExactPairing V' V] {F : sheafColours Z}
    {a : (colourPullback f).obj F ⟶ (colourPullback d).obj N ⊗ (colourPullback q).obj V}
    (ha : IsDirectImage f a) :
    ∃ (K : sheafColours A) (b : (colourPullback p).obj F ⊗ (colourPullback t).obj K ⟶ N),
      ∀ G, Function.Bijective fun φ : G ⟶ F =>
        (colourPullback p).map φ ▷ (colourPullback t).obj K ≫ b := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : SSet.InnerFibration (moduleFamilyProj k) := hm.1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have w : q ≫ c = d ≫ t := ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  have := isRightAdjoint_colourPullback hm hc
  obtain ⟨e, -, he⟩ := exists_colourPullback_square w
  obtain ⟨K, η, hη⟩ : ∃ (K : _) (η : V' ⟶ (colourPullback c).obj K),
      (colourPullback c).IsUniversalArrowTo η :=
    ⟨_, _, (Adjunction.ofIsRightAdjoint (colourPullback c)).isUniversalArrowTo_unit V'⟩
  have hκ := isUniversalArrowTo_colourPullback_push w (fun ζ hζ =>
    (hc.isLeftAdjointableAt_field (𝟙 A)).isKeptUniversal_of_isPullback hc' sq w hζ) hη he
  let _ : ExactPairing ((colourPullback q).obj V') ((colourPullback q).obj V) :=
    Functor.Monoidal.mapExactPairing (colourPullback q) V' V
  exact ⟨K, exists_bijective_of_tensor ((congrArg colourPullback hf.symm).trans
    (colourPullback_comp rfl)) (isUniversalArrowTo_whiskerLeft (hc.of_isPullback hc' sq) hκ) ha⟩

/-- **Direct images of half-twisted crystals are half-twisted.** -/
theorem exists_ofHalfTwisted_iso_of_isDirectImage {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
    {W : ClassicalPrestack k} {L : StackLine W} {Y : Prestack k} {c : Y ⟶ tuplesDeRham X ι}
    (hc : IsPerfectCover c)
    {d : prod (squareRootGerbe L).deRham Y ⟶ ((squareRootGerbe L).prod (pointsStack X ι)).deRham}
    (hd : d ≫ Tori.bundlePart X (squareRootGerbe L) ι = prod.fst _ _)
    (hd' : d ≫ Tori.tuplePart (squareRootGerbe L) ι = prod.snd _ _ ≫ c)
    (N : HoHalfTwistedProd L (pointsStack X ι)) (V V' : sheafColours Y) [ExactPairing V' V]
    {F : sheafColours (squareRootGerbe L).deRham}
    {a : (colourPullback (prod.fst (squareRootGerbe L).deRham Y)).obj F ⟶
      (colourPullback d).obj ((toSheafColours _).obj ((ofHalfTwistedProd L _).obj N)) ⊗
        (colourPullback (prod.snd _ _)).obj V} (ha : IsDirectImage _ a) :
    ∃ F' : HoHalfTwisted L, Nonempty ((toSheafColours _).obj ((ofHalfTwisted L).obj F') ≅ F) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  let Z := squareRootGerbe L
  let β := prodNegCentre (k := .of k) L (pointsStack X ι)
  have hβ : β * β = 1 := prodNegCentre_mul_self (k := .of k) L _
  have sq := (LanglandsTheory.isPullback_points_of_bases (isPullback_bundlePart Z).flip
    (LanglandsTheory.isPullback_points_prodSnd Z.deRham Y) hd' hd).flip
  obtain ⟨K, b, hb⟩ := ha.exists_bijective (V' := V') hc.isUniversallyLeftAdjointable
    hc.leftFibrations sq hd
  have hN := (centralSign_eq_neg_iff hm β hβ N.as.as.1).2
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 N.as.as.2)
  have hK : centralSign hm _ β hβ ((colourPullback (Tori.tuplePart Z ι)).obj K) = 𝟙 _ :=
    centralSign_eq_id_of_iso hm hβ (eqToIso (colourPullback_obj_of_comp rfl K))
      (centralSign_eq_id hm β hβ (ClassicalPrestack.fiberProductSnd _ _) (fun _ => rfl) _)
  have hF := (hb F).1 (map_centralSign_comp hm hβ (p := ClassicalPrestack.fiberProductFst _ _)
    (fun _ => rfl) hK b hN)
  have : (toSheafColours Z.deRham).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor Z.deRham)
  let M := (toSheafColours Z.deRham).objPreimage F
  let i := (toSheafColours Z.deRham).objObjPreimageIso F
  exact ⟨SSet.hoObj ⟨M.as.as, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ((centralSign_eq_neg_iff hm (gerbeCentre L) (gerbeCentre_mul_self L) M.as.as).1
      (centralSign_eq_neg_of_iso hm _ i hF))⟩, ⟨i⟩⟩

end SatakeTheory.MainEquivalence

end
