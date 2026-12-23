import Canon.Lemmas.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.LoopSpaces
import Canon.Lemmas.SatakeTheory.Existence.SmoothParts
import Canon.Lemmas.SatakeTheory.OpenWindow.SmoothProducts

/-!
# Products of crystals on open and closed parts

A product of crystals that vanish off open and closed parts has the maps of its restriction to the
product of these parts.  This holds for the crystals of the lifts of Satake modules to graphs and
the component of the graphs of loops.

## Main results

* `SatakeTheory.bijective_colourPullback_prodMap`, `SatakeTheory.bijective_colourPullback_prodMap₃`:
  maps out of products of two and three crystals.
* `SatakeTheory.exists_compl_loopSpace`: the crystals of lifts.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSatake LanglandsStatement
  MonoidalCategory
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open DerivedGeometry.Prestack (schemeDeRham)
open InfinityCat.Operators (isEquivalence_underlyingToColours underlyingToColoursIso)
open LanglandsTheory (classicalPointAt_dgPointsMap isZero_iff_forall_homologyVanishes)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.Hecke (additive_pullbackColours monoidalPreadditive_sheafColours
  preadditiveSheafColours)
open LanglandsSpectral (colourPullback isSymmetricMonoidalFunctor_pullback sheafColours sheafTensor
  toSheafColours)
open SatakeTheory.OneLabel

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k]

section

variable {A B Y Z : Prestack k}

/-- A sheaf on `Y` that is zero on all prestacks over `Y` whose map to `A` lands in `B`. -/
def ZeroAlong (π : Y ⟶ A) (j : B ⟶ A) (M : sheafColours Y) : Prop :=
  ∀ ⦃W : Prestack k⦄ (c : W ⟶ Y) (t : W ⟶ B), c ≫ π = t ≫ j → IsZero ((colourPullback c).obj M)

variable {π : Y ⟶ A} {j : B ⟶ A}

/-- The pullback of a sheaf that is zero on `B`. -/
theorem ZeroAlong.of_isZero {F : sheafColours A} (hF : IsZero ((colourPullback j).obj F)) :
    ZeroAlong π j ((colourPullback π).obj F) := fun W c t h => by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let _ : ∀ T : Prestack k, Preadditive (sheafColours T) := preadditiveSheafColours hq
  have : (colourPullback t).Additive := additive_pullbackColours hq t
  let κ := PullbackComp.sheaves k
  exact ((colourPullback t).map_isZero hF).of_iso (κ.iso h F ≪≫ (κ.iso rfl F).symm)

namespace ZeroAlong

variable {M : sheafColours Y} (hM : ZeroAlong π j M)

include hM

/-- Products with a sheaf that is zero on `B`. -/
theorem tensor_left (N : sheafColours Y) : ZeroAlong π j (M ⊗ N) := fun W c t h => by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let _ : Preadditive (sheafColours W) := preadditiveSheafColours hq W
  have : MonoidalPreadditive (sheafColours W) := monoidalPreadditive_sheafColours hq W
  exact ((tensorRight ((colourPullback c).obj N)).map_isZero (hM c t h)).of_iso
    (Functor.Monoidal.μIso (colourPullback c) M N).symm

/-- Products with a sheaf that is zero on `B`. -/
theorem tensor_right (N : sheafColours Y) : ZeroAlong π j (N ⊗ M) := fun _ c t h =>
  (hM.tensor_left N c t h).of_iso ((colourPullback c).mapIso (β_ N M))

/-- Pullbacks of a sheaf that is zero on `B`. -/
theorem pullback {φ : Z ⟶ Y} {π' : Z ⟶ A} (w : φ ≫ π = π') :
    ZeroAlong π' j ((colourPullback φ).obj M) := fun _ c t h =>
  (hM (c ≫ φ) t ((Category.assoc _ _ _).trans ((congrArg (c ≫ ·) w).trans h))).of_iso
    ((PullbackComp.sheaves k).iso rfl M)

end ZeroAlong

end

/-- Images of composites. -/
theorem map_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h) : F.map f ≫ F.map g = F.map h :=
  (F.map_comp f g).symm.trans (congrArg F.map w)

/-- Pullback along a composite is bijective on maps if both pullbacks are. -/
theorem bijective_colourPullback_comp {X Y Z : Prestack k} {ψ : X ⟶ Y} {φ : Y ⟶ Z} {χ : X ⟶ Z}
    (w : ψ ≫ φ = χ) {F : sheafColours Z}
    (h : ∀ G, Function.Bijective fun f : F ⟶ G => (colourPullback φ).map f)
    (h' : ∀ G, Function.Bijective fun f : (colourPullback φ).obj F ⟶ G => (colourPullback ψ).map f)
    (G : sheafColours Z) : Function.Bijective fun f : F ⟶ G => (colourPullback χ).map f := by
  let κ := PullbackComp.sheaves k
  have e : (fun f : F ⟶ G => (colourPullback χ).map f) =
      ((κ.iso w F).homCongr (κ.iso w G)) ∘ fun f =>
        (colourPullback ψ).map ((colourPullback φ).map f) := by
    funext f
    exact ((Iso.inv_comp_eq _).2 (κ.naturality w f)).symm
  rw [e]
  exact (Equiv.bijective _).comp ((h' _).comp (h G))

/-- **Maps of crystals over an open and closed part**: a crystal that is zero over the complement of
a part has the maps of its restriction to the points over this part. -/
theorem bijective_colourPullback_of_isPullback {A T T' Z Z₁ : Over (Spec (.of k))}
    (hZ : smoothSeparatedFiniteType k Z) {i : T ⟶ A} {j : T' ⟶ A} [IsOpenImmersion i.left]
    [IsOpenImmersion j.left] (h : IsCompl (Set.range i.left) (Set.range j.left)) {π : Z ⟶ A}
    {i' : Z₁ ⟶ Z} {p : Z₁ ⟶ T} (sq : IsPullback i' p π i)
    {M : sheafColours ((schemeDeRham k).obj Z)}
    (hM : ZeroAlong ((schemeDeRham k).map π) ((schemeDeRham k).map j) M)
    (G : sheafColours ((schemeDeRham k).obj Z)) :
    Function.Bijective fun f : M ⟶ G => (colourPullback ((schemeDeRham k).map i')).map f := by
  have sq' := IsPullback.of_hasPullback π j
  have hi := sq.map (Over.forget _)
  have hj := sq'.map (Over.forget _)
  have h₁ : IsOpenImmersion i'.left := MorphismProperty.of_isPullback hi.flip ‹_›
  have h₂ : IsOpenImmersion (pullback.fst π j).left := MorphismProperty.of_isPullback hj.flip ‹_›
  let Z₁' : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨Z₁, smoothSeparatedFiniteType_of_isOpenImmersion hZ i'⟩
  let Z₂ : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨_, smoothSeparatedFiniteType_of_isOpenImmersion hZ (pullback.fst π j)⟩
  let a : Z₁' ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk i'
  let b : Z₂ ⟶ ⟨Z, hZ⟩ := ObjectProperty.homMk (pullback.fst π j)
  have : IsOpenImmersion a.hom.left := h₁
  have : IsOpenImmersion b.hom.left := h₂
  refine bijective_colourPullback_of_isCompl a b ?_
    (hM _ ((schemeDeRham k).map (pullback.snd π j)) ?_) G
  · have e₁ : Set.range a.hom.left = π.left ⁻¹' Set.range i.left :=
      range_eq_preimage_of_isPullback hi
    have e₂ : Set.range b.hom.left = π.left ⁻¹' Set.range j.left :=
      range_eq_preimage_of_isPullback hj
    rw [e₁, e₂, ← h.compl_eq]
    exact isCompl_compl
  · exact (Functor.map_comp _ _ _).symm.trans
      ((congrArg (schemeDeRham k).map sq'.w).trans (Functor.map_comp _ _ _))

end

section

variable {k : Type u} [Field k] [CharZero k]
  {A₁ T₁ T₁' A₂ T₂ T₂' A₃ T₃ T₃' : (smoothSeparatedFiniteType k).FullSubcategory} (i₁ : T₁ ⟶ A₁)
  (j₁ : T₁' ⟶ A₁) (i₂ : T₂ ⟶ A₂) (j₂ : T₂' ⟶ A₂) (i₃ : T₃ ⟶ A₃) (j₃ : T₃' ⟶ A₃)
  [IsOpenImmersion i₁.hom.left] [IsOpenImmersion j₁.hom.left] [IsOpenImmersion i₂.hom.left]
  [IsOpenImmersion j₂.hom.left] [IsOpenImmersion i₃.hom.left] [IsOpenImmersion j₃.hom.left]
  (h₁ : IsCompl (Set.range i₁.hom.left) (Set.range j₁.hom.left))
  (h₂ : IsCompl (Set.range i₂.hom.left) (Set.range j₂.hom.left))
  (h₃ : IsCompl (Set.range i₃.hom.left) (Set.range j₃.hom.left))
  {F₁ : sheafColours ((schemeDeRham k).obj A₁.obj)}
  (hF₁ : IsZero ((colourPullback ((schemeDeRham k).map j₁.hom)).obj F₁))
  {F₂ : sheafColours ((schemeDeRham k).obj A₂.obj)}
  (hF₂ : IsZero ((colourPullback ((schemeDeRham k).map j₂.hom)).obj F₂))
  {F₃ : sheafColours ((schemeDeRham k).obj A₃.obj)}
  (hF₃ : IsZero ((colourPullback ((schemeDeRham k).map j₃.hom)).obj F₃))

include h₁ h₂ hF₁ hF₂

/-- **Maps of crystals out of a product of two crystals** that vanish off open and closed parts. -/
theorem bijective_colourPullback_prodMap
    (G : sheafColours ((schemeDeRham k).obj (A₁.obj ⨯ A₂.obj))) :
    Function.Bijective fun f : (colourPullback ((schemeDeRham k).map
        (prod.fst : A₁.obj ⨯ A₂.obj ⟶ _))).obj F₁ ⊗ (colourPullback ((schemeDeRham k).map
          (prod.snd : A₁.obj ⨯ A₂.obj ⟶ _))).obj F₂ ⟶ G =>
      (colourPullback ((schemeDeRham k).map (prod.map i₁.hom i₂.hom))).map f := by
  refine bijective_colourPullback_comp (φ := (schemeDeRham k).map (prod.map i₁.hom (𝟙 A₂.obj)))
    (ψ := (schemeDeRham k).map (prod.map (𝟙 T₁.obj) i₂.hom)) (map_comp_eq _ (by simp))
    (fun G => ?_) (fun G => ?_) G
  · exact bijective_colourPullback_of_isPullback
      (OpenWindow.smoothSeparatedFiniteType_prod A₁.property A₂.property) h₁
      (isPullback_prod_map_id_right i₁.hom A₂.obj) ((ZeroAlong.of_isZero hF₁).tensor_left _) G
  · exact bijective_colourPullback_of_isPullback
      (OpenWindow.smoothSeparatedFiniteType_prod T₁.property A₂.property) h₂
      (isPullback_prod_map_id T₁.obj i₂.hom) (((ZeroAlong.of_isZero hF₂).tensor_right _).pullback
        (map_comp_eq _ (by simp))) G

include h₃ hF₃

/-- **Maps of crystals out of a product of three crystals** that vanish off open and closed
parts. -/
theorem bijective_colourPullback_prodMap₃
    (G : sheafColours ((schemeDeRham k).obj ((A₁.obj ⨯ A₂.obj) ⨯ A₃.obj))) :
    Function.Bijective fun f : ((colourPullback ((schemeDeRham k).map
        ((prod.fst : (A₁.obj ⨯ A₂.obj) ⨯ A₃.obj ⟶ _) ≫ prod.fst))).obj F₁ ⊗
          (colourPullback ((schemeDeRham k).map
            ((prod.fst : (A₁.obj ⨯ A₂.obj) ⨯ A₃.obj ⟶ _) ≫ prod.snd))).obj F₂) ⊗
          (colourPullback ((schemeDeRham k).map
            (prod.snd : (A₁.obj ⨯ A₂.obj) ⨯ A₃.obj ⟶ _))).obj F₃ ⟶ G =>
      (colourPullback ((schemeDeRham k).map (prod.map (prod.map i₁.hom i₂.hom) i₃.hom))).map f := by
  have hp {P Q R : (smoothSeparatedFiniteType k).FullSubcategory} :
      smoothSeparatedFiniteType k ((P.obj ⨯ Q.obj) ⨯ R.obj) :=
    OpenWindow.smoothSeparatedFiniteType_prod
      (OpenWindow.smoothSeparatedFiniteType_prod P.property Q.property) R.property
  let φ₁ := prod.map (prod.map i₁.hom (𝟙 A₂.obj)) (𝟙 A₃.obj)
  let φ₂ := prod.map (prod.map (𝟙 T₁.obj) i₂.hom) (𝟙 A₃.obj)
  let φ₃ := prod.map (𝟙 (T₁.obj ⨯ T₂.obj)) i₃.hom
  refine bijective_colourPullback_comp (φ := (schemeDeRham k).map φ₁)
    (ψ := (schemeDeRham k).map (φ₃ ≫ φ₂)) (map_comp_eq _ (by simp [φ₁, φ₂, φ₃])) (fun G => ?_)
    (bijective_colourPullback_comp (φ := (schemeDeRham k).map φ₂) (ψ := (schemeDeRham k).map φ₃)
      (map_comp_eq _ rfl) (fun G => ?_) fun G => ?_) G
  · exact bijective_colourPullback_of_isPullback hp h₁
      ((isPullback_prod_map_id_right _ A₃.obj).paste_vert
        (isPullback_prod_map_id_right i₁.hom A₂.obj))
      (((ZeroAlong.of_isZero hF₁).tensor_left _).tensor_left _) G
  · exact bijective_colourPullback_of_isPullback hp h₂
      ((isPullback_prod_map_id_right _ A₃.obj).paste_vert (isPullback_prod_map_id T₁.obj i₂.hom))
      ((((ZeroAlong.of_isZero hF₂).tensor_right _).tensor_left _).pullback
        (map_comp_eq _ (by simp [φ₁]))) G
  · exact bijective_colourPullback_of_isPullback hp h₃ (isPullback_prod_map_id _ i₃.hom)
      ((((ZeroAlong.of_isZero hF₃).tensor_right _).pullback
        (map_comp_eq _ (h := prod.snd) (by simp [φ₁]))).pullback (map_comp_eq _ (by simp [φ₂]))) G

end

/-- Pullbacks are zero when the values at the images are acyclic. -/
theorem isZero_colourPullback_toSheafColours {k : Type u} [Field k] [CharZero k] {A B : Prestack k}
    {f : A ⟶ B} {M : Prestack.qcohHo.obj (Opposite.op B)} (h : ∀ y n a, ((Prestack.valueTuple B
      M.as.as ((Prestack.dgPointsMap f).app _ y)).obj a).toDGModule.HomologyVanishes n) :
    IsZero ((colourPullback f).obj ((toSheafColours B).obj M)) := by
  have : (toSheafColours A).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  have h' : IsZero ((Prestack.sheafPullback f).obj M) :=
    (isZero_iff_forall_homologyVanishes _).2 fun y => by
      have h := h y
      rw [← Prestack.valueTuple_pullback f M.as.as y] at h
      exact h
  exact (InfinityCat.Operators.isZero_obj_of_isEquivalence (toSheafColours A) h').of_iso
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).app M)

/-- The crystal of a module in one degree restricts to zero on an open part on which the module is
zero. -/
theorem IsCrystalComparison.isZero_colourPullback_single {k : Type u} [Field k] [CharZero k]
    {T Y : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule Y.obj)]
    {E : DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : IsCrystalComparison Y E) (j : T ⟶ Y) [IsOpenImmersion j.hom.left] {M : DModule Y.obj}
    (hM : ClassicalLanglands.IsZeroOn M.obj j.hom.left.opensRange) (d : ℤ) :
    IsZero ((colourPullback ((schemeDeRham k).map j.hom)).obj ((toSheafColours _).obj
      (E.obj ((DerivedCategory.singleFunctor _ d).obj M)))) :=
  isZero_colourPullback_toSheafColours fun _ n =>
    (hE.vanishesOn_single (Iso.refl _) hM).homologyVanishes
      ((range_ofFunctorMap_obj j.hom).le ⟨_, (classicalPointAt_dgPointsMap _ _).symm⟩) n

/-- So do the values of a functor that gives such crystals. -/
theorem IsCrystalComparison.isZero_colourPullback_comp {k : Type u} [Field k] [CharZero k]
    {T Y : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule Y.obj)]
    {E : DerivedCategory (DModule Y.obj) ⥤
      SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
    (hE : IsCrystalComparison Y E) (j : T ⟶ Y) [IsOpenImmersion j.hom.left] {𝒞 : Type*}
    [Category* 𝒞] {S : 𝒞 ⥤ DModule Y.obj} {K} {d : ℤ}
    (hK : K = S ⋙ DerivedCategory.singleFunctor _ d ⋙ E) {M : 𝒞}
    (hM : ClassicalLanglands.IsZeroOn (S.obj M).obj j.hom.left.opensRange) :
    IsZero ((colourPullback ((schemeDeRham k).map j.hom)).obj
      ((toSheafColours _).obj (K.obj M))) := by
  subst hK
  exact hE.isZero_colourPullback_single j hM d

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

/-- **The crystals of lifts vanish off the component of the graphs of loops**, which has an open
complement. -/
theorem exists_compl_loopSpace (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hρ : IsSelfDual ρ)
    {a b : ℕ} (hab : a ≤ b) :
    ∃ (T : (smoothSeparatedFiniteType k).FullSubcategory) (j : T ⟶ graphSmooth ρ a b),
      IsOpenImmersion j.hom.left ∧
      IsCompl (Set.range (loopι ρ a b).map.left) (Set.range j.hom.left) ∧
      ∀ M : (ρ.IsSatakeModule P b).FullSubcategory, IsZero ((colourPullback
        ((schemeDeRham k).map j.hom)).obj ((toSheafColours _).obj
          ((graphCrystal ρ P E a b).obj M))) := by
  obtain ⟨hc, -, hl⟩ := hρ.loopPart_spec hab
  let U : (graphAmbient ρ a b).left.Opens := ⟨(loopPart ρ a b)ᶜ, hc.isOpen_compl⟩
  let i : Over.mk (U.ι ≫ (graphAmbient ρ a b).hom) ⟶ graphAmbient ρ a b := Over.homMk U.ι
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion U.ι)
  let j : (⟨_, smoothSeparatedFiniteType_of_isOpenImmersion (graphSmooth ρ a b).property i⟩ :
    (smoothSeparatedFiniteType k).FullSubcategory) ⟶ graphSmooth ρ a b := ObjectProperty.homMk i
  have hj : IsOpenImmersion j.hom.left := hi
  refine ⟨_, j, hj, ?_, fun M => ?_⟩
  · have h₁ : Set.range (loopι ρ a b).map.left = loopPart ρ a b := (loopPart ρ a b).range_ι
    have h₂ : Set.range j.hom.left = (loopPart ρ a b : Set (graphAmbient ρ a b).left)ᶜ := U.range_ι
    rw [h₁, h₂]
    exact isCompl_compl
  · exact (hE (graphSmooth ρ a b)).isZero_colourPullback_comp j (S := satakeLift ρ P a b)
      (K := graphCrystal ρ P E a b) rfl fun V hV =>
        isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b M.obj) V
          fun x hx hxE => (U.opensRange_ι.le (hV hx)) (hl hxE)

end SatakeTheory

end
