import Canon.Lemmas.MainEquivalence.Reducible.AgreeingWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordIntegrals

/-!
# Functors that agree on words agree on products

Let `S` be a perfect Artin stack with a family of local systems on a proper curve.  The direct
images, along the projection from `S`, of products of labels at `x` with powers of an integral over
the curve are words.  So functors that agree on words agree on these direct images, with the
permutations of the factors and the labels that move.

## Main results

* `SatakeTheory.MainEquivalence.AgreeOnWords.agreeOnProducts`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  Functor.LaxMonoidal BraidRep _root_.MainEquivalence SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint)

namespace SatakeTheory.MainEquivalence

/-- Maps of the first factor of an exterior product. -/
theorem prod_tensor_map_id {𝒞 𝒱 𝒲 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒱]
    [Category* 𝒲] (P : 𝒱 ⥤ 𝒞) (Q : 𝒲 ⥤ 𝒞) {U U' : 𝒱} (a : U ⟶ U') (W : 𝒲) :
    (P.prod Q ⋙ tensor 𝒞).map (Prod.mkHom a (𝟙 W)) = P.map a ▷ Q.obj W := by
  simp

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- Two neighbouring entries of a tuple change places. -/
theorem exists_pointTuple_exchange {n : ℕ} (i : Fin n) :
    ∃ s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1), ∀ j,
      s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩ :=
  ⟨tuplesDiagonal X fun j => ULift.up (exchangeIndex i j.down),
    fun _ => tuplesDiagonal_comp_entryPoint _ _⟩

/-- **Tuples that begin with** `x`. -/
theorem exists_pointTuple_cons (x : point k ⟶ schemeDeRham X) (n : ℕ) :
    ∃ f : pointTuples X n ⟶ pointTuples X (n + 1), f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x ∧
      ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩ := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (Hom.points (𝟙 (pointTuples X (n + 1)))) := inferInstanceAs (IsIso (𝟙 _))
  have h := isPullback_tuple_succ (X := X) (n := n) (p := toPoint _) (y := 𝟙 _)
    (IsPullback.of_vert_isIso ⟨(Hom.points_proj _).trans (Category.id_comp _).symm⟩)
  obtain ⟨g, h₁, h₂⟩ := h.exists_lift (Hom.points (prod.lift (toPoint _) (toPoint _ ≫ x))) (𝟙 _)
    ((Hom.points_proj _).trans (Category.id_comp _).symm)
  let f : pointTuples X n ⟶ pointTuples X (n + 1) := ObjectProperty.homMk (Over.homMk g
    ((congrArg (g ≫ ·) (Hom.points_proj _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pointTuples X n).proj) h₂).trans (Category.id_comp _)))))
  have h₁ : f ≫ prod.lift (toPoint _) (𝟙 _ ≫ entryPoint X ⟨0⟩) =
      prod.lift (toPoint _) (toPoint _ ≫ x) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₁)
  have h₂ : f ≫ 𝟙 _ ≫ tuplesDiagonal X _ = 𝟙 _ :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext h₂)
  refine ⟨f, ?_, fun j => ?_⟩
  · rw [← prod.lift_snd (toPoint _) (toPoint _ ≫ x), ← h₁, Category.assoc, prod.lift_snd,
      Category.id_comp]
  · rw [← Category.id_comp (entryPoint X (ULift.up j)), ← h₂, Category.assoc, Category.assoc,
      tuplesDiagonal_comp_entryPoint, Category.id_comp]

end Tuples

/-- Direct images, from the monoidal homotopy category to the triangulated one. -/
theorem exists_rightAdjoint_colourPullback {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    {f : Y ⟶ Z} {R : StableHomotopy (isStableCategory_qcoh Y) ⥤
      StableHomotopy (isStableCategory_qcoh Z)} (a : inverseImage f ⊣ R) :
    ∃ R' : sheafColours Y ⥤ sheafColours Z, Nonempty (colourPullback f ⊣ R') ∧
      Nonempty (R' ⋙ ofSheafColours Z ≅ ofSheafColours Y ⋙ R) := by
  have := quasicategory_dgAlgebra k
  have h (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  have := h Y
  have := h Z
  let i : inverseImage f ⋙ toSheafColours Y ≅ toSheafColours Z ⋙ colourPullback f :=
    Tori.hoToColoursSquare (isCoCartesianFamily_moduleFamilyProj k) f
  let j : ((toSheafColours Z).inv ⋙ inverseImage f) ⋙ toSheafColours Y ≅ colourPullback f :=
    Functor.isoWhiskerLeft (toSheafColours Z).inv i ≪≫
      Functor.isoWhiskerRight (toSheafColours Z).asEquivalence.counitIso (colourPullback f)
  exact ⟨_, ⟨(((toSheafColours Z).asEquivalence.symm.toAdjunction.comp a).comp
    (toSheafColours Y).asEquivalence.toAdjunction).ofNatIsoLeft j⟩,
      ⟨Functor.isoWhiskerLeft ((toSheafColours Y).inv ⋙ R)
        (toSheafColours Z).asEquivalence.unitIso.symm⟩⟩

section Integrals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {B S : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲]
  {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}

/-- Words with equal labels. -/
theorem labelWords_map_id (n : ℕ) (L : 𝒱 × (Fin n → 𝒲)) {P P' : sheafColours (pointTuples X n)}
    (χ : P ⟶ P') : (labelWords x V E n).map (Prod.mkHom (𝟙 L) χ) =
      (integrate X _ _).map (𝟙 _ ⊗ₘ (colourPullback (prod.snd _ _)).map χ) :=
  congrArg (integrate X _ _).map (congrArg (· ⊗ₘ (colourPullback (prod.snd _ _)).map χ)
    ((wordValues x V E n).map_id L))

variable (hS : IsPerfectArtinStack S) {σ : S ⟶ localSystems X B} {W : 𝒲} {W' : 𝒱}
  {C : sheafColours (prod (localSystems X B) S)}
  {η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj (E.obj W)) ⊗
    (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
      (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
  {R : sheafColours (prod (localSystems X B) S) ⥤ sheafColours (localSystems X B)}
  {adj : colourPullback (prod.fst (localSystems X B) S) ⊣ R} {n : ℕ}
  {K K' : 𝒱 × (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.FullSubcategory}

include hS

/-- The integrals of words are natural in the labels. -/
theorem exists_word_map {P P' : sheafColours (pointTuples X n)} {A : (integrate X _ _).obj
      (labelledValues x (V.obj (E.obj W)) (V.obj K.1) n ⊗ (colourPullback (prod.snd _ _)).obj P) ⟶
        R.obj ((labelProducts (pointLabels x V σ) C n).obj K)}
    (hA : IsWordIntegral adj (wordArrow x η (V.obj K.1) K.2.obj n) A) {A' : (integrate X _ _).obj
      (labelledValues x (V.obj (E.obj W)) (V.obj K'.1) n ⊗ (colourPullback (prod.snd _ _)).obj P') ⟶
        R.obj ((labelProducts (pointLabels x V σ) C n).obj K')}
    (hA' : IsWordIntegral adj (wordArrow x η (V.obj K'.1) K'.2.obj n) A') (f : K ⟶ K') :
    ∃ χ : P ⟶ P', (labelWords x V E n).map (Prod.mkHom (Prod.mkHom f.1 (𝟙 fun _ => W)) χ) ≫ A' =
      A ≫ R.map ((pointLabels x V σ).map f ▷ tensorPow C n) := by
  obtain ⟨χ, hχ⟩ := hA'.exists_map_comp hS hA (wordArrow_naturality x η (V.map f.1) f.2.hom n)
  refine ⟨χ, (congrArg (· ≫ A') ?_).trans hχ⟩
  refine congrArg (integrate X (localSystems X B) (ULift.{u} (Fin n))).map ?_
  have hφ := prod_tensor_map_id (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B))
    (Functor.pi (fun j => E ⋙ V ⋙ colourPullback (universalValue X B j)) ⋙ tensorTuples _ n) f.1
      fun _ => W
  exact congrArg (· ⊗ₘ (colourPullback (prod.snd _ _)).map χ) hφ

/-- **Neighbouring labels change places** in the integrals of words. -/
theorem exists_word_exchange {P : sheafColours (pointTuples X (n + 1))} {A : (integrate X _ _).obj
      (labelledValues x (V.obj (E.obj W)) (V.obj K.1) (n + 1) ⊗
        (colourPullback (prod.snd _ _)).obj P) ⟶
          R.obj ((labelProducts (pointLabels x V σ) C (n + 1)).obj K)}
    (hA : IsWordIntegral adj (wordArrow x η (V.obj K.1) K.2.obj (n + 1)) A) (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) :
    ∃ χ : P ⟶ (colourPullback s).obj P,
      ((labelWords x V E (n + 1)).map (Prod.mkHom (𝟙 (K.1, fun _ => W)) χ) ≫
        wordMap (exchangeValues x V E i hs K.1 fun _ => W) P) ≫ A =
          A ≫ R.map ((pointLabels x V σ).obj K ◁ (gen C n i).hom) := by
  have h₁ := colourPullback_obj_eq (prod.map_snd (𝟙 (localSystems X B)) s).symm P
  obtain ⟨ψ, hψ⟩ := exists_wordArrow_exchange (x := x) (W := W) η i hs K.1 K.2.obj
  obtain ⟨χ, hχ⟩ := hA.exists_integralMap_comp hS s hA hψ h₁
  refine ⟨χ, (Category.assoc _ _ _).trans ?_⟩
  rw [labelWords_map_id, wordMap]
  exact hχ

/-- **A label moves** in the integrals of words. -/
theorem exists_word_move [MonoidalCategory 𝒱] [V.Monoidal]
    {P : sheafColours (pointTuples X (n + 1))} {A : (integrate X _ _).obj
      (labelledValues x (V.obj (E.obj W)) (V.obj K.1) (n + 1) ⊗
        (colourPullback (prod.snd _ _)).obj P) ⟶
          R.obj ((labelProducts (pointLabels x V σ) C (n + 1)).obj K)}
    (hA : IsWordIntegral adj (wordArrow x η (V.obj K.1) K.2.obj (n + 1)) A)
    {P' : sheafColours (pointTuples X n)} {A' : (integrate X _ _).obj
      (labelledValues x (V.obj (E.obj W)) (V.obj (K.1 ⊗ E.obj W)) n ⊗
        (colourPullback (prod.snd _ _)).obj P') ⟶ R.obj ((labelProducts (pointLabels x V σ) C n).obj
          (K ⊗ pointLabel x V σ (E.obj W) W'))}
    (hA' : IsWordIntegral adj (wordArrow x η (V.obj (K.1 ⊗ E.obj W))
      (K ⊗ pointLabel x V σ (E.obj W) W').2.obj n) A')
    {f : pointTuples X n ⟶ pointTuples X (n + 1)} (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) :
    ∃ χ : P' ⟶ (colourPullback f).obj P,
      ((labelWords x V E n).map (Prod.mkHom (𝟙 (K.1 ⊗ E.obj W, fun _ => W)) χ) ≫
        wordMap (moveTuple V E h₀ hf K.1 fun _ => W) P) ≫ A =
          A' ≫ R.map (moveLabel (insertLabel x η) n K) := by
  have h₁ := colourPullback_obj_eq (prod.map_snd (𝟙 (localSystems X B)) f).symm P
  obtain ⟨ψ, hψ⟩ := exists_wordArrow_move (W := W) η h₀ hf K
  obtain ⟨χ, hχ⟩ := hA.exists_integralMap_comp hS f hA' hψ h₁
  refine ⟨χ, (Category.assoc _ _ _).trans ?_⟩
  rw [labelWords_map_id, wordMap]
  exact hχ

end Integrals

/-- **Functors that agree on words agree on products of direct images**, in the monoidal homotopy
category. -/
theorem AgreeOnWords.agreeOnImages {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : point k ⟶ schemeDeRham X}
    {B S : Prestack k} {𝒱 𝒲 𝒰 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲]
    [MonoidalCategory 𝒲] {V : 𝒱 ⥤ sheafColours B} [V.Monoidal] {E : 𝒲 ⥤ 𝒱} [E.Monoidal]
    [Category* 𝒰] {F F' : sheafColours (localSystems X B) ⥤ 𝒰} (h : AgreeOnWords x V E F F')
    (hS : IsPerfectArtinStack S) {σ : S ⟶ localSystems X B} {W : 𝒲} {W' : 𝒱}
    {C : sheafColours (prod (localSystems X B) S)}
    {η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj (E.obj W)) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η)
    {R : sheafColours (prod (localSystems X B) S) ⥤ sheafColours (localSystems X B)}
    (adj : colourPullback (prod.fst (localSystems X B) S) ⊣ R) :
    AgreeOnProducts (insertLabel x η) (R ⋙ F) (R ⋙ F') := by
  obtain ⟨Φ, hΦ₁, hΦ₂, -⟩ := h
  have key (n : ℕ) (K : 𝒱 × (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.FullSubcategory) :=
    exists_isWordIntegral adj hS (isUniversalArrowTo_wordArrow x hη (V.obj K.1) K.2.obj n)
  choose P A hA hA' using key
  refine agreeOnProducts_of_words (L := labelWords x V E) Φ
    (w := fun n K => ((K.1, fun _ => W), P n K)) A hA' ?_ ?_ ?_
  · intro n K K' f
    obtain ⟨χ, hχ⟩ := exists_word_map hS (hA n K) (hA n K') f
    exact ⟨_, hχ⟩
  · intro n K i
    obtain ⟨s, hs⟩ := exists_pointTuple_exchange X i
    obtain ⟨χ, hχ⟩ := exists_word_exchange hS (hA (n + 1) K) i hs
    have hg := map_comp_of_natIso (Φ (n + 1)) (Prod.mkHom (𝟙 (K.1, fun _ => W)) χ)
      (hΦ₁ n i s hs K.1 (fun _ => W) (P (n + 1) K))
    exact ⟨_, hχ, hg⟩
  · intro n K
    obtain ⟨f, h₀, hf⟩ := exists_pointTuple_cons x n
    obtain ⟨χ, hχ⟩ := exists_word_move hS (hA (n + 1) K)
      (hA n (K ⊗ pointLabel x V σ (E.obj W) W')) h₀ hf
    have h (W : Fin (n + 1) → 𝒲) (P : sheafColours (pointTuples X (n + 1))) :
        F.map (wordMap (moveTuple V E h₀ hf K.1 W) P) ≫ (Φ (n + 1)).hom.app ((K.1, W), P) =
          (Φ n).hom.app ((K.1 ⊗ E.obj (W 0), fun j => W j.succ), (colourPullback f).obj P) ≫
            F'.map (wordMap (moveTuple V E h₀ hf K.1 W) P) := by
      obtain ⟨W₀, W₁, rfl⟩ : ∃ W₀ W₁, W = Fin.cons W₀ W₁ := ⟨_, _, (Fin.cons_self_tail W).symm⟩
      exact hΦ₂ n f h₀ hf K.1 W₀ W₁ P
    have hg := map_comp_of_natIso (Φ n) (Prod.mkHom (𝟙 (K.1 ⊗ E.obj W, fun _ => W)) χ)
      (h (fun _ => W) (P (n + 1) K))
    exact ⟨_, hχ, hg⟩

/-- **Functors that agree on words agree on products of direct images.** -/
theorem AgreeOnWords.agreeOnProducts {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {x : point k ⟶ schemeDeRham X}
    {B S : Prestack k} {𝒱 𝒲 𝒰 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒲]
    [MonoidalCategory 𝒲] {V : 𝒱 ⥤ sheafColours B} [V.Monoidal] {E : 𝒲 ⥤ 𝒱} [E.Monoidal]
    [Category* 𝒰]
    {F F' : StableHomotopy (isStableCategory_qcoh (localSystems X B)) ⥤ 𝒰}
    (h : AgreeOnWords x V E (ofSheafColours _ ⋙ F) (ofSheafColours _ ⋙ F'))
    (hS : IsPerfectArtinStack S) {σ : S ⟶ localSystems X B} {W : 𝒲} {W' : 𝒱}
    {C : sheafColours (prod (localSystems X B) S)}
    {η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj (E.obj W)) ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
        (colourPullback (prod.fst _ (schemeDeRham X))).obj C}
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η)
    {R : StableHomotopy (isStableCategory_qcoh (prod (localSystems X B) S)) ⥤
      StableHomotopy (isStableCategory_qcoh (localSystems X B))}
    (a : inverseImage (prod.fst (localSystems X B) S) ⊣ R) :
    AgreeOnProducts (insertLabel x η) (ofSheafColours _ ⋙ R ⋙ F) (ofSheafColours _ ⋙ R ⋙ F') := by
  obtain ⟨R', ⟨adj⟩, ⟨e⟩⟩ := exists_rightAdjoint_colourPullback a
  exact (h.agreeOnImages hS hη adj).of_iso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e F ≪≫ Functor.associator _ _ _)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e F' ≪≫ Functor.associator _ _ _)

end SatakeTheory.MainEquivalence

end
