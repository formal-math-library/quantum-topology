import Canon.Lemmas.MainEquivalence.CompactValues.CompactAgreement
import Canon.Lemmas.MainEquivalence.CompactValues.FlatObjects
import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveCones
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.PureWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.AffineInclusions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ThickColours

/-!
# Words of compact crystals

The values of a homological functor which keeps coproducts at the words in some labels are the
colimits of its values at the words with compact crystals.  So two such functors that agree on the
words with compact crystals agree on all words in these labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.AgreeOnCompactWords`: functors that agree on words with compact
  crystals.
* `SatakeTheory.MainEquivalence.AgreeOnCompactWords.agreeOnWordsIn`: they agree on all words.
-/

noncomputable section

universe t u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory
  SatakeTheory.CoarseFunctor CategoryTheory.Triangulated.HomologicalColimit

open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

section Colours

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours isTriangulatedColours hasCoproductsColours
  commShiftPullback isTriangulated_pullbackColourMap Tori.preservesCoproducts_pullbackColourMap
  monoidalPreadditiveColours commShiftLeftColours isTriangulatedLeftColours
  Tori.preservesCoproducts_tensorLeft

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {T Y Z : Prestack k}

/-- Direct images of products, with a homological functor that keeps coproducts. -/
theorem isHomological_integral_comp {I : ColoursQCoh hm Z ⥤ ColoursQCoh hm T} {p : Z ⟶ T}
    (a : I ⊣ pullbackColourMap hm p) (q : Z ⟶ Y) (W : ColoursQCoh hm Z)
    {F : StableHomotopy (isStableCategory_qcoh T) ⥤ AddCommGrpCat.{t}}
    (hF : F.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F) :
    (pullbackColourMap hm q ⋙ tensorLeft W ⋙ I ⋙ (toColours hm T).inv ⋙ F).IsHomological ∧
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
        (pullbackColourMap hm q ⋙ tensorLeft W ⋙ I ⋙ (toColours hm T).inv ⋙ F) := by
  obtain ⟨_, hF⟩ := hF
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours hm T
  let := a.leftAdjointCommShift ℤ
  have := a.commShift_of_rightAdjoint ℤ
  have := a.isTriangulated_leftAdjoint
  refine ⟨inferInstance, fun J => ?_⟩
  have := hF J
  have := a.leftAdjoint_preservesColimits.{u, u}
  infer_instance

variable (hm Y) in
/-- **Compact sheaves** in the monoidal homotopy category. -/
abbrev compactColours : ObjectProperty (ColoursQCoh hm Y) :=
  (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh Y))).inverseImage
    (toColours hm Y).inv

/-- Compact sheaves are the compact objects of the monoidal homotopy category. -/
theorem compactColours_eq : compactColours hm Y = factorsFiniteSums.{u} _ := by
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    (isCocomplete_qcoh Y)
  have : (toColours hm Y).inv.Additive := Functor.additive_of_preserves_binary_products _
  let a : toColours hm Y ⊣ (toColours hm Y).inv := (toColours hm Y).asEquivalence.toAdjunction
  let b : (toColours hm Y).inv ⊣ toColours hm Y := (toColours hm Y).asEquivalence.symm.toAdjunction
  exact funext fun C => propext ⟨fun h => (factorsFiniteSums.{u} _).prop_of_iso
    ((toColours hm Y).asEquivalence.counitIso.app C) (Triangulated.factorsFiniteSums_obj a h),
      fun h => Triangulated.factorsFiniteSums_obj b h⟩

/-- Values at compact sheaves give those at all sheaves. -/
theorem good_of_integral_iso {I : ColoursQCoh hm Z ⥤ ColoursQCoh hm T} {p : Z ⟶ T}
    (a : I ⊣ pullbackColourMap hm p) (q : Z ⟶ Y) (W : ColoursQCoh hm Z)
    {F : StableHomotopy (isStableCategory_qcoh T) ⥤ AddCommGrpCat.{t}}
    (hF : F.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F)
    (hY : HasCompactGenerators.{u} (ColoursQCoh hm Y)) {H : ColoursQCoh hm Y ⥤ AddCommGrpCat.{t}}
    (e : pullbackColourMap hm q ⋙ tensorLeft W ⋙ I ⋙ (toColours hm T).inv ⋙ F ≅ H)
    (P : ColoursQCoh hm Y) : Good H (compactColours hm Y) P := by
  obtain ⟨_, h⟩ := isHomological_integral_comp a q W hF
  obtain ⟨_, _, G, hG, hgen⟩ := hY
  have := Functor.IsHomological.of_iso e
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) H :=
    have := h J
    preservesColimitsOfShape_of_natIso e
  rw [compactColours_eq]
  exact good_of_preservesCoproducts _ hG hgen P

/-- Maps from compact sheaves to inverse images come from compact sheaves. -/
theorem exists_comp_pullback_map_eq (hY : HasCompactGenerators.{u} (ColoursQCoh hm Y)) {f : Z ⟶ Y}
    {C : ColoursQCoh hm Z} (hC : compactColours hm Z C) {P : ColoursQCoh hm Y}
    (u : C ⟶ (pullbackColourMap hm f).obj P) :
    ∃ (D : ColoursQCoh hm Y) (g : C ⟶ (pullbackColourMap hm f).obj D) (v : D ⟶ P),
      compactColours hm Y D ∧ g ≫ (pullbackColourMap hm f).map v = u := by
  obtain ⟨_, _, G, hG, hgen⟩ := hY
  rw [compactColours_eq] at hC ⊢
  obtain ⟨D, v, g, hD, h⟩ :=
    (_root_.MainEquivalence.good_coyoneda_comp hG hgen (pullbackColourMap hm f) hC P).1 u
  exact ⟨D, g, v, hD, h⟩

/-- Compact sheaves are directed. -/
theorem exists_compact_of_compact {A B P : ColoursQCoh hm Y} (hA : compactColours hm Y A)
    (hB : compactColours hm Y B) (u : A ⟶ P) (v : B ⟶ P) :
    ∃ (D : ColoursQCoh hm Y) (i : A ⟶ D) (j : B ⟶ D) (w : D ⟶ P), compactColours hm Y D ∧
      i ≫ w = u ∧ j ≫ w = v := by
  rw [compactColours_eq] at hA hB ⊢
  exact ⟨A ⊞ B, biprod.inl, biprod.inr, biprod.desc u v, (factorsFiniteSums.{u}
    (ColoursQCoh hm Y)).ext_of_isTriangulatedClosed₂ _
      (Pretriangulated.binaryBiproductTriangle_distinguished A B) hA hB, biprod.inl_desc _ _,
        biprod.inr_desc _ _⟩

variable (hm) in
/-- Crystals on the tuples of points have compact generators. -/
theorem hasCompactGenerators_tuples (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsProper X.hom] (ι : Type u) [Finite ι] :
    HasCompactGenerators.{u} (ColoursQCoh hm (tuplesDeRham X ι)) := by
  obtain ⟨_, _, hq, -⟩ := exists_dualityCover_tuplesDeRham X hm ι
  exact hq.hasCompactGenerators

end Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- **Compact crystals** on the tuples of points. -/
abbrev compactCrystals (n : ℕ) : ObjectProperty (sheafColours (pointTuples X n)) :=
  (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh _))).inverseImage (ofSheafColours _)

variable [IsProper X.hom] {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 𝒲 : Type*}
  [Category* 𝒱] [Category* 𝒲] {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

section Maps

variable {m n : ℕ} {f : pointTuples X m ⟶ pointTuples X n} {L : 𝒱 × (Fin m → 𝒲)}
  {L' : 𝒱 × (Fin n → 𝒲)} (φ : (wordValues x V E m).obj L ⟶
    (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L'))

/-- Maps of words are natural in the crystals. -/
def wordTransformation : colourPullback f ⋙ Prod.sectR L _ ⋙ labelWords x V E m ⟶
    Prod.sectR L' _ ⋙ labelWords x V E n where
  app P := wordMap φ P
  naturality _ _ g := wordMap_naturality (a := 𝟙 L) (b := 𝟙 L') (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]) g

/-- **Maps of words with a map of crystals.** -/
def crystalMap {C : sheafColours (pointTuples X m)} {P : sheafColours (pointTuples X n)}
    (g : C ⟶ (colourPullback f).obj P) :
    (labelWords x V E m).obj (L, C) ⟶ (labelWords x V E n).obj (L', P) :=
  (labelWords x V E m).map (Prod.mkHom (𝟙 L) g) ≫ wordMap φ P

end Maps

/-- Words in given labels are colimits of those with compact crystals. -/
theorem good_labelWords [Smooth X.hom]
    {F : StableHomotopy (isStableCategory_qcoh (localSystems X B)) ⥤ AddCommGrpCat.{t}}
    (hF : F.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F) {n : ℕ}
    (L : 𝒱 × (Fin n → 𝒲)) (P : sheafColours (pointTuples X n)) :
    Good (Prod.sectR L _ ⋙ labelWords x V E n ⋙ ofSheafColours _ ⋙ F) (compactCrystals X n) P := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  refine good_of_integral_iso (hm := hm)
    (H := Prod.sectR L _ ⋙ labelWords x V E n ⋙ ofSheafColours _ ⋙ F)
    (integrateAdjunction X (localSystems X B) _) (prod.snd _ _) ((wordValues x V E n).obj L) hF
      (hasCompactGenerators_tuples hm X _) (NatIso.ofComponents (fun P => Iso.refl _) fun g =>
        (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)) P
  exact congrArg (fun a => (ofSheafColours _ ⋙ F).map ((integrate X _ _).map a))
    ((id_tensorHom _ _).symm.trans (congrArg (· ⊗ₘ _) ((wordValues x V E n).map_id L).symm))

variable [MonoidalCategory 𝒱] [V.Monoidal] [MonoidalCategory 𝒲] [E.Monoidal]

variable (x V E) in
/-- Two functors **agree on the words with compact crystals** in labels of a class `Q`, with
neighbouring labels that change places, labels that move and labels that come together. -/
def AgreeOnCompactWords (Q : ∀ n, ObjectProperty (𝒱 × (Fin n → 𝒲))) {𝒰 : Type*} [Category* 𝒰]
    (F F' : sheafColours (localSystems X B) ⥤ 𝒰) : Prop :=
  ∃ Φ : ∀ {n L}, Q n L → ∀ {C}, compactCrystals X n C →
      (F.obj ((labelWords x V E n).obj (L, C)) ≅ F'.obj ((labelWords x V E n).obj (L, C))),
    (∀ {n L L'} (h : Q n L) (h' : Q n L') {C C'} (hC : compactCrystals X n C)
      (hC' : compactCrystals X n C') (f : (L, C) ⟶ (L', C')),
      F.map ((labelWords x V E n).map f) ≫ (Φ h' hC').hom =
        (Φ h hC).hom ≫ F'.map ((labelWords x V E n).map f)) ∧
    (∀ {n : ℕ} (i : Fin n) {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
      (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) {U : 𝒱}
      {W : Fin (n + 1) → 𝒲} (h : Q (n + 1) (U, W)) (h' : Q (n + 1) (U, W ∘ exchangeIndex i))
      {C P} (hC : compactCrystals X _ C) (hP : compactCrystals X _ P)
      (g : C ⟶ (colourPullback s).obj P),
      F.map (crystalMap (exchangeValues x V E i hs U W) g) ≫ (Φ h' hP).hom =
        (Φ h hC).hom ≫ F'.map (crystalMap (exchangeValues x V E i hs U W) g)) ∧
    (∀ {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
      (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒱} {W₀ : 𝒲}
      {W : Fin n → 𝒲} (h : Q n (U ⊗ E.obj W₀, W)) (h' : Q (n + 1) (U, Fin.cons W₀ W))
      {C P} (hC : compactCrystals X _ C) (hP : compactCrystals X _ P)
      (g : C ⟶ (colourPullback f).obj P),
      F.map (crystalMap (moveValues V E h₀ hf U W₀ W) g) ≫ (Φ h' hP).hom =
        (Φ h hC).hom ≫ F'.map (crystalMap (moveValues V E h₀ hf U W₀ W) g)) ∧
    ∀ {n : ℕ} {f : pointTuples X (n + 1) ⟶ pointTuples X (n + 2)}
      (h₀ : f ≫ entryPoint X ⟨0⟩ = entryPoint X ⟨0⟩)
      (hf : ∀ j : Fin (n + 1), f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) {U : 𝒱} {W₀ : 𝒲}
      {W : Fin (n + 1) → 𝒲} (h : Q (n + 1) (U, Fin.cons (W₀ ⊗ W 0) fun j => W j.succ))
      (h' : Q (n + 2) (U, Fin.cons W₀ W)) {C P} (hC : compactCrystals X _ C)
      (hP : compactCrystals X _ P) (g : C ⟶ (colourPullback f).obj P),
      F.map (crystalMap (joinValues x V E h₀ hf U W₀ W) g) ≫ (Φ h' hP).hom =
        (Φ h hC).hom ≫ F'.map (crystalMap (joinValues x V E h₀ hf U W₀ W) g)

/-- **Functors that agree on the words with compact crystals** agree on all words in these labels,
if they are homological and keep coproducts. -/
theorem AgreeOnCompactWords.agreeOnWordsIn [Smooth X.hom]
    {Q : ∀ n, ObjectProperty (𝒱 × (Fin n → 𝒲))}
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X B)) ⥤ AddCommGrpCat.{t}}
    (hF : F.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F)
    (hF' : F'.IsHomological ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F')
    (h : AgreeOnCompactWords x V E Q (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F')) :
    AgreeOnWordsIn x V E Q (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F') := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Φ, h₁, h₂, h₃, h₄⟩ := h
  have key {n} {L : 𝒱 × (Fin n → 𝒲)} (hL : Q n L) :
      ∃ Ψ : (Prod.sectR L _ ⋙ labelWords x V E n ⋙ ofSheafColours _ ⋙ F) ≅
        (Prod.sectR L _ ⋙ labelWords x V E n ⋙ ofSheafColours _ ⋙ F'),
          ∀ {C} (hC : compactCrystals X n C), Ψ.hom.app C = (Φ hL hC).hom :=
    exists_iso_of_good (good_labelWords hF L) (good_labelWords hF' L)
      (fun hA hB => exists_compact_of_compact (hm := hm) hA hB) (fun hC => Φ hL hC)
        fun hC hD f => h₁ hL hL hC hD (Prod.mkHom (𝟙 L) f)
  choose Ψ hΨ using @key
  have maps {m n} {f : pointTuples X m ⟶ pointTuples X n} {L : 𝒱 × (Fin m → 𝒲)}
      {L' : 𝒱 × (Fin n → 𝒲)} (hL : Q m L) (hL' : Q n L') (φ : (wordValues x V E m).obj L ⟶
        (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj ((wordValues x V E n).obj L'))
      (h : ∀ {C P} (hC : compactCrystals X _ C) (hP : compactCrystals X _ P)
        (g : C ⟶ (colourPullback f).obj P), (ofSheafColours _ ⋙ F).map (crystalMap φ g) ≫
          (Φ hL' hP).hom = (Φ hL hC).hom ≫ (ofSheafColours _ ⋙ F').map (crystalMap φ g)) (P) :
      (ofSheafColours _ ⋙ F).map (wordMap φ P) ≫ (Ψ hL').hom.app P =
        (Ψ hL).hom.app _ ≫ (ofSheafColours _ ⋙ F').map (wordMap φ P) :=
    comp_eq_of_good (G := colourPullback f) (Ψ := (Ψ hL).hom) (Ψ' := (Ψ hL').hom)
      (τ := Functor.whiskerRight (wordTransformation φ) (ofSheafColours _ ⋙ F))
      (τ' := Functor.whiskerRight (wordTransformation φ) (ofSheafColours _ ⋙ F'))
      (good_labelWords hF L) (fun hC u => exists_comp_pullback_map_eq
        (hasCompactGenerators_tuples hm X _) hC u)
      (fun {C D} hC hD g => by
        rw [hΨ hL' hD, hΨ hL hC]
        have h' := h hC hD g
        rw [crystalMap, Functor.map_comp, Functor.map_comp, Category.assoc] at h'
        exact h') P
  refine ⟨fun hL P => (Ψ hL).app P, ?_, fun i _ hs _ _ hL hL' P => maps hL hL' _ (h₂ i hs hL hL') P,
    fun h₀ hf _ _ _ hL hL' P => maps hL hL' _ (h₃ h₀ hf hL hL') P,
    fun h₀ hf _ _ _ hL hL' P => maps hL hL' _ (h₄ h₀ hf hL hL') P⟩
  intro n L L' hL hL' P P' f
  let τ : Prod.sectR L (sheafColours (pointTuples X n)) ⟶ Prod.sectR L' _ :=
    { app P := Prod.mkHom f.1 (𝟙 P)
      naturality _ _ _ := Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) }
  have key := comp_eq_of_good (G := 𝟭 (sheafColours (pointTuples X n))) (Ψ := (Ψ hL).hom)
    (Ψ' := (Ψ hL').hom)
    (τ := Functor.whiskerRight τ (labelWords x V E n ⋙ ofSheafColours _ ⋙ F))
    (τ' := Functor.whiskerRight τ (labelWords x V E n ⋙ ofSheafColours _ ⋙ F'))
    (good_labelWords hF L) (fun {C X} hC u => ⟨C, 𝟙 C, u, hC, Category.id_comp u⟩)
    (fun {C D} hC hD g => by
      have h := h₁ hL hL' hC hD (Prod.mkHom (𝟙 L) g ≫ Prod.mkHom f.1 (𝟙 D))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Category.assoc] at h
      rw [hΨ hL' hD, hΨ hL hC]
      exact h) P
  have h₅ : (ofSheafColours _ ⋙ F).map ((labelWords x V E n).map (Prod.mkHom (𝟙 L') f.2)) ≫
      (Ψ hL').hom.app P' = (Ψ hL').hom.app P ≫ (ofSheafColours _ ⋙ F').map
        ((labelWords x V E n).map (Prod.mkHom (𝟙 L') f.2)) := (Ψ hL').hom.naturality f.2
  have e : f = Prod.mkHom f.1 (𝟙 P) ≫ Prod.mkHom (𝟙 L') f.2 :=
    Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
  rw [e, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact ((CommSq.mk key).horiz_comp ⟨h₅⟩).w

end SatakeTheory.MainEquivalence

end
