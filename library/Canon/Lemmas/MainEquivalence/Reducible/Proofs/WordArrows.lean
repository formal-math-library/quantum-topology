import Canon.Lemmas.MainEquivalence.Reducible.LabelTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedSplits
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Words over a proper curve

Let `σ` be a family of local systems over `S`, and `C` the integral over the curve of the product of
the values of two labels, in the universal local system and in `σ`.  Products of labels at `x` with
powers of `C` are integrals, over the tuples of points, of values in labels.  They are written here
with universal arrows from exterior products: two neighbouring factors change places as the points
of a tuple do, and a label at `x` moves into the integral.

## Main definitions

* `SatakeTheory.MainEquivalence.labelArrow`: labels at `x`.
* `SatakeTheory.MainEquivalence.entryArrow`: labels at a point that moves.
* `SatakeTheory.MainEquivalence.wordArrow`: words.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalArrowTo_wordArrow`: words are integrals.
* `SatakeTheory.MainEquivalence.exists_wordArrow_exchange`: two neighbouring labels change places.
* `SatakeTheory.MainEquivalence.exists_wordArrow_move`: a label moves.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal BraidRep
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint universalMap)

namespace SatakeTheory.MainEquivalence

/-- Monoidal maps, with products. -/
theorem app_tensor_comp_map_δ {𝒦 𝒟 𝒵 𝒯 : Type*} [Category* 𝒦] [Category* 𝒟] [Category* 𝒵]
    [Category* 𝒯] [MonoidalCategory 𝒦] [MonoidalCategory 𝒟] [MonoidalCategory 𝒵]
    [MonoidalCategory 𝒯] {D : 𝒦 ⥤ 𝒟} [D.Monoidal] {F : 𝒟 ⥤ 𝒵} [F.Monoidal] {Ψ : 𝒦 ⥤ 𝒯} [Ψ.Monoidal]
    {Φ : 𝒯 ⥤ 𝒵} [Φ.LaxMonoidal] (κ : D ⋙ F ⟶ Ψ ⋙ Φ) [NatTrans.IsMonoidal κ] (K J : 𝒦) :
    κ.app (K ⊗ J) ≫ Φ.map (δ Ψ K J) = F.map (δ D K J) ≫
      joinArrows (Φ := Φ) (c := Ψ.obj K) (c' := Ψ.obj J) (κ.app K) (κ.app J) := by
  have h := NatTrans.IsMonoidal.tensor (τ := κ) K J
  rw [comp_μ, comp_μ, Category.assoc] at h
  have h₁ : F.map (μ D K J) ≫ F.map (δ D K J) = 𝟙 _ := by
    rw [← F.map_comp, Functor.Monoidal.μ_δ, F.map_id]
  have h₂ : Φ.map (μ Ψ K J) ≫ Φ.map (δ Ψ K J) = 𝟙 _ := by
    rw [← Φ.map_comp, Functor.Monoidal.μ_δ, Φ.map_id]
  rw [← cancel_epi (F.map (μ D K J)), reassoc_of% h₁, ← cancel_epi (μ F _ _), joinArrows,
    Functor.Monoidal.μ_δ_assoc, reassoc_of% h, arrowMul, h₂, Category.comp_id]

/-- Monoidal maps to exterior products, with products. -/
theorem comp_map_δ_of_exterior {𝒜 ℬ 𝒜' ℬ' 𝒵 𝒯 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒜']
    [Category* ℬ'] [Category* 𝒵] [Category* 𝒯] [MonoidalCategory 𝒜] [MonoidalCategory ℬ]
    [MonoidalCategory 𝒜'] [MonoidalCategory ℬ'] [MonoidalCategory 𝒵] [BraidedCategory 𝒵]
    [MonoidalCategory 𝒯] {l : 𝒜 ⥤ 𝒜'} {s : ℬ ⥤ ℬ'} {G : 𝒜' ⥤ 𝒵} {H : ℬ' ⥤ 𝒵} {Ψ : 𝒜 × ℬ ⥤ 𝒯}
    {Φ : 𝒯 ⥤ 𝒵} [l.Monoidal] [s.Monoidal] [G.Monoidal] [H.Monoidal] [Ψ.Monoidal] [Φ.LaxMonoidal]
    (κ : l.prod s ⋙ G.prod H ⋙ tensor 𝒵 ⟶ Ψ ⋙ Φ) [NatTrans.IsMonoidal κ] (K J : 𝒜 × ℬ)
    {e₀ : G.obj (l.obj (K.1 ⊗ J.1)) ⊗ H.obj (s.obj (K.2 ⊗ J.2)) ⟶ Φ.obj (Ψ.obj (K ⊗ J))}
    {e₁ : G.obj (l.obj K.1) ⊗ H.obj (s.obj K.2) ⟶ Φ.obj (Ψ.obj K)}
    {e₂ : G.obj (l.obj J.1) ⊗ H.obj (s.obj J.2) ⟶ Φ.obj (Ψ.obj J)} (h₀ : κ.app (K ⊗ J) = e₀)
    (h₁ : κ.app K = e₁) (h₂ : κ.app J = e₂) :
    e₀ ≫ Φ.map (δ Ψ K J) =
      (G.prod H ⋙ tensor 𝒵).map (Prod.mkHom (δ l K.1 J.1) (δ s K.2 J.2)) ≫
        joinArrows (F := G.prod H ⋙ tensor 𝒵) (a := (l.obj K.1, s.obj K.2))
          (a' := (l.obj J.1, s.obj J.2)) e₁ e₂ := by
  subst h₀ h₁ h₂
  exact app_tensor_comp_map_δ κ K J

section Base

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B S L Y Y' : Prestack k}

variable (S L) in
/-- A point of the curve over the base. -/
abbrev tripleToCurve (y : Y ⟶ schemeDeRham X) :
    prod S (prod L Y) ⟶ prod (prod L S) (schemeDeRham X) :=
  prod.lift (toBase S L Y) ((prod.snd _ _ ≫ prod.snd _ _) ≫ y)

/-- The values of a family at points of the curve. -/
abbrev pointValue (σ : S ⟶ localSystems X B) (y : Y ⟶ schemeDeRham X) : prod S Y ⟶ B :=
  prod.map σ y ≫ universalMap X B

theorem tripleToCurve_map {L' : Prestack k} (τ : prod L S ⟶ L') (y : Y ⟶ schemeDeRham X) :
    tripleToCurve S L y ≫ prod.map τ (𝟙 _) =
      prod.lift (toBase S L Y ≫ τ) ((prod.snd _ _ ≫ prod.snd _ _) ≫ y) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, ← Category.assoc, prod.lift_fst, prod.lift_fst]
  · rw [Category.assoc, prod.map_snd, ← Category.assoc, prod.lift_snd, prod.lift_snd,
      Category.comp_id]

theorem familyValue_fst (y : Y ⟶ schemeDeRham X) :
    prod.snd S _ ≫ pointValue (𝟙 (localSystems X B)) y =
      tripleToCurve S (localSystems X B) y ≫ familyValue (prod.fst _ S) := by
  rw [← Category.assoc, ← Category.assoc, tripleToCurve_map]
  congr 1
  refine prod.hom_ext ?_ ?_
  · rw [prod.lift_fst, toBase_fst, Category.assoc, prod.map_fst, Category.comp_id]
  · rw [prod.lift_snd, Category.assoc, prod.map_snd, Category.assoc]

theorem familyValue_snd (σ : S ⟶ localSystems X B) (y : Y ⟶ schemeDeRham X) :
    prod.map (𝟙 S) (prod.snd L Y) ≫ pointValue σ y =
      tripleToCurve S L y ≫ familyValue (prod.snd L S ≫ σ) := by
  rw [← Category.assoc, ← Category.assoc, tripleToCurve_map]
  congr 1
  refine prod.hom_ext ?_ ?_
  · rw [prod.lift_fst, ← Category.assoc, toBase_snd, Category.assoc, Category.assoc, prod.map_fst]
  · rw [prod.lift_snd, Category.assoc, prod.map_snd, ← Category.assoc, prod.map_snd]

theorem prodMap_tripleToCurve {f : Y' ⟶ Y} {y : Y ⟶ schemeDeRham X} {y' : Y' ⟶ schemeDeRham X}
    (h : f ≫ y = y') :
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ tripleToCurve S L y = tripleToCurve S L y' := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, prodMap_toBase]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, ← Category.assoc,
      prod.map_snd, Category.assoc (prod.snd S _), prod.map_snd, ← Category.assoc, Category.assoc,
      h]

theorem toBase_constantPoint (x : point k ⟶ schemeDeRham X) :
    toBase S L Y ≫ constantPoint _ x = tripleToCurve S L (toPoint Y ≫ x) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst, Category.comp_id]
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd, ← Category.assoc, ← Category.assoc]
    congr 1
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Hom.points_proj _).trans (Hom.points_proj _).symm))

theorem prodMap_pointValue (σ : S ⟶ localSystems X B) {f : Y' ⟶ Y}
    {y : Y ⟶ schemeDeRham X} {y' : Y' ⟶ schemeDeRham X} (h : f ≫ y = y') :
    prod.map (𝟙 S) f ≫ pointValue σ y = pointValue σ y' := by
  rw [← Category.assoc, prod.map_map, Category.id_comp, h]

theorem pointValue_of_point (x : point k ⟶ schemeDeRham X) (σ : S ⟶ localSystems X B)
    (Y : Prestack k) : pointValue σ (toPoint Y ≫ x) = prod.fst S Y ≫ σ ≫ evaluationAt x B := by
  have h : prod.map σ (toPoint Y ≫ x) =
      constantPoint (prod S Y) x ≫ prod.map (prod.fst S Y ≫ σ) (𝟙 _) := by
    rw [constantPoint_map]
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, prod.lift_fst, Category.comp_id]
    · rw [prod.map_snd, Category.assoc, prod.lift_snd, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ x) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Hom.points_proj _).trans (Hom.points_proj _).symm)))
  rw [pointValue, h, Category.assoc, constantPoint_familyValue, Category.assoc]

instance : IsIso (prod.lift (toBase S L Y) (prod.snd _ _ ≫ prod.snd _ _)) := by
  have h₁ {A B C D : Prestack k} (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ D) :
      prod.lift f g ≫ prod.fst B C ≫ h = f ≫ h := by rw [← Category.assoc, prod.lift_fst]
  have h₂ {A B C D : Prestack k} (f : A ⟶ B) (g : A ⟶ C) (h : C ⟶ D) :
      prod.lift f g ≫ prod.snd B C ≫ h = g ≫ h := by rw [← Category.assoc, prod.lift_snd]
  refine ⟨prod.lift (prod.fst _ _ ≫ prod.snd _ _) (prod.lift (prod.fst _ _ ≫ prod.fst _ _)
    (prod.snd _ _)), prod.hom_ext ?_ (prod.hom_ext ?_ ?_), prod.hom_ext (prod.hom_ext ?_ ?_) ?_⟩ <;>
  simp only [Category.assoc, prod.lift_fst, prod.lift_snd, h₁, h₂, prod.map_fst, prod.map_snd,
    Category.comp_id, Category.id_comp]

end Base

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

variable {B S Y Y' : Prestack k}

/-- The sheaf with values in labels, and an arrow over a point. -/
def entryArrow {σ : S ⟶ localSystems X B} {N N' : sheafColours B}
    {C : sheafColours (prod (localSystems X B) S)}
    (η : (colourPullback (familyValue (prod.fst _ _))).obj N ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj N' ⟶
        (colourPullback (prod.fst _ _)).obj C)
    (y : Y ⟶ schemeDeRham X) :
    (colourPullback (prod.snd S (prod (localSystems X B) Y))).obj
        ((colourPullback (pointValue (𝟙 (localSystems X B)) y)).obj N) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd (localSystems X B) Y))).obj
        ((colourPullback (pointValue σ y)).obj N') ⟶
      (colourPullback (toBase S (localSystems X B) Y)).obj C :=
  restrictPairing (tripleToCurve S _ y) η (colourPullback_obj_eq (familyValue_fst y) N)
    (colourPullback_obj_eq (familyValue_snd σ y) N')
    (colourPullback_obj_of_comp (prod.lift_fst _ _) C).symm

/-- **A label at a point**, with parameters. -/
def labelArrow {L : Prestack k} (v : L ⟶ B) (N : sheafColours B) (Q : sheafColours S)
    (Y : Prestack k) :
    (colourPullback (prod.snd S (prod L Y))).obj ((colourPullback (prod.fst L Y ≫ v)).obj N) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj
        ((colourPullback (prod.fst S Y)).obj Q) ⟶
      (colourPullback (toBase S L Y)).obj ((colourPullback (prod.fst L S ≫ v)).obj N ⊗
        (colourPullback (prod.snd L S)).obj Q) :=
  restrictPairing (toBase S L Y) (𝟙 _) (colourPullback_obj_eq (by
    rw [← Category.assoc, ← toBase_fst, Category.assoc]) N)
      (colourPullback_obj_eq toBase_snd.symm Q) rfl

/-- **Labels at a point**, with parameters. -/
theorem exists_labelArrow {L : Prestack k} (v : L ⟶ B) {𝒱 𝒮 : Type*} [Category* 𝒱] [Category* 𝒮]
    [MonoidalCategory 𝒱] [MonoidalCategory 𝒮] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal]
    (A : 𝒮 ⥤ sheafColours S) [A.Monoidal] (Y : Prestack k) :
    ∃ κ : (V ⋙ colourPullback (prod.fst L Y ≫ v)).prod (A ⋙ colourPullback (prod.fst S Y)) ⋙
        ((colourPullback (prod.snd S (prod L Y))).prod
          (colourPullback (prod.map (𝟙 S) (prod.snd L Y))) ⋙ tensor _) ⟶
        ((V ⋙ colourPullback (prod.fst L S ≫ v)).prod (A ⋙ colourPullback (prod.snd L S)) ⋙
          tensor _) ⋙ colourPullback (toBase S L Y),
      NatTrans.IsMonoidal κ ∧ ∀ (U : 𝒱) (Q : 𝒮),
        κ.app (U, Q) = labelArrow v (V.obj U) (A.obj Q) Y := by
  have w₁ : prod.snd S (prod L Y) ≫ prod.fst L Y ≫ v = toBase S L Y ≫ prod.fst L S ≫ v := by
    rw [← Category.assoc, ← toBase_fst, Category.assoc]
  obtain ⟨i, _, hi⟩ := exists_monoidal_square w₁.symm V
  obtain ⟨j, _, hj⟩ := exists_monoidal_square (toBase_snd (S := S) (L := L) (Y := Y)) A
  refine ⟨exteriorMap i j, inferInstance, fun U Q => ?_⟩
  rw [labelArrow, restrictPairing, (colourPullback _).map_id, eqToHom_refl, Category.comp_id,
    Category.comp_id]
  exact congrArg₂ (fun x y => (x ⊗ₘ y) ≫ μ (colourPullback (toBase S L Y)) _ _) (hi U) (hj Q)

/-- Restrictions of labels at a point. -/
theorem restrictPairing_labelArrow {L : Prestack k} (v : L ⟶ B) (N : sheafColours B)
    (Q : sheafColours S) (f : Y' ⟶ Y) (h₃ h₄ h₅) :
    restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (labelArrow v N Q Y) h₃ h₄ h₅ =
      labelArrow v N Q Y' :=
  restrictPairing_restrictPairing (prodMap_toBase S _ f) _ _ _ _ _ _ _

/-- Restrictions of labels that move. -/
theorem restrictPairing_entryArrow {σ : S ⟶ localSystems X B} {N N' : sheafColours B}
    {C : sheafColours (prod (localSystems X B) S)}
    (η : (colourPullback (familyValue (prod.fst _ _))).obj N ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj N' ⟶
        (colourPullback (prod.fst _ _)).obj C) {f : Y' ⟶ Y} {y : Y ⟶ schemeDeRham X}
    {y' : Y' ⟶ schemeDeRham X} (h : f ≫ y = y') (h₃ h₄ h₅) :
    restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 _) f)) (entryArrow η y) h₃ h₄ h₅ =
      entryArrow η y' :=
  restrictPairing_restrictPairing (prodMap_tripleToCurve h) _ _ _ _ _ _ _

/-- Restrictions of arrows from products, with an isomorphism of the values. -/
theorem exists_restrictPairing_eq {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' N : sheafColours Z₀}
    (η : A ⊗ A' ⟶ N) {W W' M : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (h'' : (colourPullback z).obj N = M) :
    ∃ i : W ⊗ W' ≅ (colourPullback z).obj (A ⊗ A'),
      restrictPairing z η h h' h'' = i.hom ≫ (colourPullback z).map η ≫ eqToHom h'' := by
  subst h h' h''
  exact ⟨Functor.Monoidal.μIso _ _ _, by simp [restrictPairing]⟩

/-- Labels at a point are natural. -/
theorem labelArrow_naturality {L : Prestack k} (v : L ⟶ B) {N N' : sheafColours B}
    {Q Q' : sheafColours S} (u : N ⟶ N') (q : Q ⟶ Q') (Y : Prestack k) :
    ((colourPullback (prod.snd S (prod L Y))).map ((colourPullback (prod.fst L Y ≫ v)).map u) ⊗ₘ
        (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).map
          ((colourPullback (prod.fst S Y)).map q)) ≫ labelArrow v N' Q' Y =
      labelArrow v N Q Y ≫ (colourPullback (toBase S L Y)).map
        ((colourPullback (prod.fst L S ≫ v)).map u ⊗ₘ (colourPullback (prod.snd L S)).map q) := by
  obtain ⟨κ, _, hκ⟩ := exists_labelArrow v (𝟭 _) (𝟭 (sheafColours S)) Y
  have h := κ.naturality (Prod.mkHom u q)
  rw [hκ, hκ] at h
  exact h

instance isIso_labelArrow {L : Prestack k} (v : L ⟶ B) (N : sheafColours B) (Q : sheafColours S)
    (Y : Prestack k) : IsIso (labelArrow v N Q Y) := by
  rw [labelArrow, restrictPairing]
  infer_instance

section Words

variable (x : point k ⟶ schemeDeRham X) {σ : S ⟶ localSystems X B} {N N' : sheafColours B}
    {C : sheafColours (prod (localSystems X B) S)}
    (η : (colourPullback (familyValue (prod.fst _ _))).obj N ⊗
      (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj N' ⟶
        (colourPullback (prod.fst _ _)).obj C)

variable (σ N') in
/-- Values of the parameters. -/
abbrev paramValues (Q : sheafColours S) (n : ℕ) : sheafColours (prod S (pointTuples X n)) :=
  (colourPullback (prod.fst S _)).obj Q ⊗
    tensorTuple fun j : Fin n => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj N'

variable (N) in
/-- Values of words. -/
abbrev labelledValues (U : sheafColours B) (n : ℕ) :
    sheafColours (prod (localSystems X B) (pointTuples X n)) :=
  (colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj U ⊗
    tensorTuple fun j : Fin n => (colourPullback (universalValue X B j)).obj N

/-- **The arrow of a word.** -/
def wordArrow (U : sheafColours B) (Q : sheafColours S) (n : ℕ) :
    (colourPullback (prod.snd S _)).obj (labelledValues x N U n) ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd _ _))).obj (paramValues σ N' Q n) ⟶
    (colourPullback (toBase S (localSystems X B) (pointTuples X n))).obj
      (((colourPullback (prod.fst _ S ≫ evaluationAt x B)).obj U ⊗
        (colourPullback (prod.snd _ S)).obj Q) ⊗ tensorPow C n) :=
  exteriorWord (labelArrow (evaluationAt x B) U Q (pointTuples X n))
    (a' := fun j : Fin n => (colourPullback (universalValue X B j)).obj N)
    (b' := fun j : Fin n => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj N')
    fun j => entryArrow (Y := pointTuples X n) η (entryPoint X (ULift.up j))

/-- **Words are natural** in the labels. -/
theorem wordArrow_naturality {U U' : sheafColours B} {Q Q' : sheafColours S} (u : U ⟶ U')
    (q : Q ⟶ Q') (n : ℕ) :
    ((colourPullback (prod.snd S _)).map
          ((colourPullback (prod.fst _ (pointTuples X n) ≫ evaluationAt x B)).map u ▷ _) ⊗ₘ
        (colourPullback (prod.map (𝟙 S) (prod.snd _ _))).map
          ((colourPullback (prod.fst S (pointTuples X n))).map q ▷ _)) ≫ wordArrow x η U' Q' n =
      wordArrow x η U Q n ≫ (colourPullback (toBase S _ _)).map
        (((colourPullback (prod.fst _ S ≫ evaluationAt x B)).map u ⊗ₘ
          (colourPullback (prod.snd _ S)).map q) ▷ _) :=
  exteriorWord_naturality (labelArrow_naturality (evaluationAt x B) u q (pointTuples X n)) _

variable {η} in
/-- **Words of universal arrows are universal.** -/
theorem isUniversalArrowTo_wordArrow [IsProper X.hom]
    (hη : (colourPullback (prod.fst _ (schemeDeRham X))).IsUniversalArrowTo η) (U : sheafColours B)
    (Q : sheafColours S) (n : ℕ) :
    (colourPullback (toBase S (localSystems X B) (pointTuples X n))).IsUniversalArrowTo
      (wordArrow x η U Q n) := by
  refine (isTensorUniversal_exteriorWord _ ?_).isUniversalArrowTo
  obtain ⟨g, hg⟩ : ∃ g, g = fun j : Fin n =>
    entryArrow η (Y := pointTuples X n) (entryPoint X (ULift.up j)) := ⟨_, rfl⟩
  rw [← hg]
  have H (j : Fin n) : ∃ i : _ ≅ (colourPullback
      (tripleToCurve S (localSystems X B) (entryPoint X (ULift.up j)))).obj _,
      g j = i.hom ≫ (colourPullback (tripleToCurve S (localSystems X B)
        (entryPoint X (ULift.up j)))).map η ≫
          eqToHom (colourPullback_obj_of_comp (prod.lift_fst _ _) C).symm := by
    rw [hg]
    exact exists_restrictPairing_eq _ η _ _ _
  choose i hi using H
  rw [funext hi]
  exact isTensorUniversal_tupleMap (n := n) (p := toBase S (localSystems X B) _)
    (y := prod.snd _ _ ≫ prod.snd _ _) (η := fun _ => η) (fun _ => hη) i

end Words

section Labels

variable (x : point k ⟶ schemeDeRham X) {𝒱 : Type*} [Category* 𝒱] {V : 𝒱 ⥤ sheafColours B}
  {σ : S ⟶ localSystems X B} {W W' : 𝒱} {C : sheafColours (prod (localSystems X B) S)}
  (η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj W) ⊗
    (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
      (colourPullback (prod.fst _ _)).obj C)

/-- A label at `x` in the integral is the restriction to `x`. -/
theorem insertLabel_eq_restrictPairing : insertLabel x η = restrictPairing (constantPoint _ x) η
    (colourPullback_familyValue_obj x _ _).symm
    ((colourPullback_obj_of_comp (Category.assoc _ _ _).symm (V.obj W')).symm.trans
      (colourPullback_familyValue_obj x _ _).symm)
    ((colourPullback_obj_of_comp (prod.lift_fst _ _) C).symm.trans (colourPullback_id_obj C)) := by
  rw [insertLabel, insertValues, insertPoint, restrictPairing, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_trans]

theorem restrictPairing_id_comp_map {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' N : sheafColours Z₀}
    (ρ : A ⊗ A' ⟶ N) {W W' : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') :
    restrictPairing z (𝟙 (A ⊗ A')) h h' rfl ≫ (colourPullback z).map ρ =
      restrictPairing z ρ h h' rfl := by
  subst h h'
  simp [restrictPairing]

/-- The label at `x` in the integral, with parameters. -/
theorem labelArrow_comp_insertLabel (Y : Prestack k) {h h' h''} :
    labelArrow (evaluationAt x B) (V.obj W) ((colourPullback (σ ≫ evaluationAt x B)).obj (V.obj W'))
        Y ≫ (colourPullback (toBase S _ Y)).map (insertLabel x η) =
      restrictPairing (tripleToCurve S _ (toPoint Y ≫ x)) η h h' h'' := by
  rw [insertLabel_eq_restrictPairing, labelArrow]
  exact (restrictPairing_id_comp_map _ _ _ _).trans
    (restrictPairing_restrictPairing (toBase_constantPoint x) _ _ _ _ _ _ _)

end Labels

section Maps

variable {x : point k ⟶ schemeDeRham X} {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲]
  {V : 𝒱 ⥤ sheafColours B} {E : 𝒲 ⥤ 𝒱}
  {σ : S ⟶ localSystems X B} {W : 𝒲} {W' : 𝒱}
  {C : sheafColours (prod (localSystems X B) S)}
  (η : (colourPullback (familyValue (prod.fst _ _))).obj (V.obj (E.obj W)) ⊗
    (colourPullback (familyValue (prod.snd _ _ ≫ σ))).obj (V.obj W') ⟶
      (colourPullback (prod.fst _ _)).obj C)

/-- **Two neighbouring labels change places.** -/
theorem exists_wordArrow_exchange {n : ℕ} (i : Fin n)
    {s : pointTuples X (n + 1) ⟶ pointTuples X (n + 1)}
    (hs : ∀ j, s ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨exchangeIndex i j⟩) (U : 𝒱)
    (Q : sheafColours S) :
    ∃ ψ : paramValues σ (V.obj W') Q (n + 1) ⟶
        (colourPullback (prod.map (𝟙 S) s)).obj (paramValues σ (V.obj W') Q (n + 1)),
      IsWordSquare s (exchangeValues x V E i hs U fun _ => W) ψ (wordArrow x η (V.obj U) Q (n + 1))
        (wordArrow x η (V.obj U) Q (n + 1)) (_ ◁ (gen C n i).hom) := by
  have hQ : (colourPullback (prod.fst S (pointTuples X (n + 1)))).obj Q =
      (colourPullback (prod.map (𝟙 S) s)).obj ((colourPullback (prod.fst S _)).obj Q) :=
    colourPullback_obj_of_comp ((prod.map_fst _ _).trans (Category.comp_id _)) Q
  have hU : (colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj (V.obj U) =
      (colourPullback (prod.map (𝟙 _) s)).obj
        ((colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj (V.obj U)) :=
    colourPullback_obj_of_comp (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) (V.obj U)
  refine ⟨_, isWordSquare_exchange s i
    (a' := fun j => (colourPullback (universalValue X B j)).obj (V.obj (E.obj W)))
    (a₁' := fun j => (colourPullback (universalValue X B j)).obj (V.obj (E.obj W)))
    (b' := fun j => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj (V.obj W'))
    (b₁' := fun j => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj (V.obj W'))
    (e := labelArrow (evaluationAt x B) (V.obj U) Q (pointTuples X (n + 1)))
    (e₁ := labelArrow (evaluationAt x B) (V.obj U) Q (pointTuples X (n + 1)))
    (g := fun j => entryArrow (Y := pointTuples X (n + 1)) η (entryPoint X (ULift.up j)))
    (g₁ := fun j => entryArrow (Y := pointTuples X (n + 1)) η (entryPoint X (ULift.up j)))
    hU hQ ?_
    (fun j => colourPullback_obj_of_comp (prodMap_universalValue (hs j)) _)
    (fun j => colourPullback_obj_of_comp (prodMap_pointValue σ (hs j)) _) ?_⟩
  · exact restrictPairing_labelArrow _ _ _ _
  · exact fun j => restrictPairing_entryArrow η (hs j)

variable [MonoidalCategory 𝒱] [V.Monoidal]

variable (V E) in
/-- **A label at `x` moves**, the first one of a tuple. -/
def moveTuple {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩) (U : 𝒱)
    (W : Fin (n + 1) → 𝒲) : (wordValues x V E n).obj (U ⊗ E.obj (W 0), fun j => W j.succ) ⟶
      (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
        ((wordValues x V E (n + 1)).obj (U, W)) :=
  δ (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)) U (E.obj (W 0)) ▷ _ ≫ (α_ _ _ _).hom ≫
    (fixedValue x V f U ⊗ₘ (eqToHom
      (colourPullback_obj_of_comp (prodMap_universalValue_of_point h₀) _) ⊗ₘ
        tupleMap (colourPullback _) fun j => eqToHom
          (colourPullback_obj_of_comp (prodMap_universalValue (hf j)) _)) ≫
            μ (colourPullback _) _ _) ≫ μ (colourPullback _) _ _

/-- **A label moves.** -/
theorem exists_wordArrow_move {n : ℕ} {f : pointTuples X n ⟶ pointTuples X (n + 1)}
    (h₀ : f ≫ entryPoint X ⟨0⟩ = toPoint _ ≫ x)
    (hf : ∀ j : Fin n, f ≫ entryPoint X ⟨j.succ⟩ = entryPoint X ⟨j⟩)
    (K : 𝒱 × (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage.FullSubcategory) :
    ∃ ψ : paramValues σ (V.obj W') (K ⊗ pointLabel x V σ (E.obj W) W').2.obj n ⟶
        (colourPullback (prod.map (𝟙 S) f)).obj (paramValues σ (V.obj W') K.2.obj (n + 1)),
      IsWordSquare f (moveTuple V E h₀ hf K.1 fun _ => W) ψ
        (wordArrow x η (V.obj K.1) K.2.obj (n + 1))
        (wordArrow x η (V.obj (K.1 ⊗ E.obj W)) (K ⊗ pointLabel x V σ (E.obj W) W').2.obj n)
        (moveLabel (insertLabel x η) n K) := by
  have hU : (colourPullback (prod.fst _ (pointTuples X n) ≫ evaluationAt x B)).obj (V.obj K.1) =
      (colourPullback (prod.map (𝟙 _) f)).obj
        ((colourPullback (prod.fst _ _ ≫ evaluationAt x B)).obj (V.obj K.1)) :=
    colourPullback_obj_of_comp (by rw [← Category.assoc, prod.map_fst, Category.comp_id]) _
  have hQ : (colourPullback (prod.fst S (pointTuples X n))).obj K.2.obj =
      (colourPullback (prod.map (𝟙 S) f)).obj ((colourPullback (prod.fst S _)).obj K.2.obj) :=
    colourPullback_obj_of_comp ((prod.map_fst _ _).trans (Category.comp_id _)) _
  have hW : (colourPullback (prod.fst S (pointTuples X n))).obj
      ((colourPullback (σ ≫ evaluationAt x B)).obj (V.obj W')) =
        (colourPullback (prod.map (𝟙 S) f)).obj
          ((colourPullback (pointValue σ (entryPoint X (ULift.up 0)))).obj (V.obj W')) :=
    colourPullback_obj_eq ((pointValue_of_point x σ _).symm.trans (prodMap_pointValue σ h₀).symm) _
  refine ⟨_, isWordSquare_move f
    (a' := fun j => (colourPullback (universalValue X B j)).obj (V.obj (E.obj W)))
    (a₁' := fun j => (colourPullback (universalValue X B j)).obj (V.obj (E.obj W)))
    (b' := fun j => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj (V.obj W'))
    (b₁' := fun j => (colourPullback (pointValue σ (entryPoint X (ULift.up j)))).obj (V.obj W'))
    (e := labelArrow (evaluationAt x B) (V.obj K.1) K.2.obj (pointTuples X (n + 1)))
    (e₀ := labelArrow (evaluationAt x B) (V.obj (K.1 ⊗ E.obj W))
      (K ⊗ pointLabel x V σ (E.obj W) W').2.obj (pointTuples X n))
    (e₁ := labelArrow (evaluationAt x B) (V.obj K.1) K.2.obj (pointTuples X n))
    (e₂ := labelArrow (evaluationAt x B) (V.obj (E.obj W))
      ((colourPullback (σ ≫ evaluationAt x B)).obj (V.obj W')) (pointTuples X n))
    (g := fun j => entryArrow (Y := pointTuples X (n + 1)) η (entryPoint X (ULift.up j)))
    (g₁ := fun j => entryArrow (Y := pointTuples X n) η (entryPoint X (ULift.up j)))
    (d := δ (V ⋙ colourPullback (prod.fst _ _ ≫ evaluationAt x B)) K.1 (E.obj W))
    (d' := δ (ObjectProperty.ι _ ⋙ colourPullback (prod.fst S _)) K.2
      (pointLabel x V σ (E.obj W) W').2)
    (θ := δ (pointLabels x V σ) K (pointLabel x V σ (E.obj W) W')) ?_ hU hQ
    (restrictPairing_labelArrow _ _ _ _)
    (colourPullback_obj_of_comp (prodMap_universalValue_of_point h₀) _) hW (i := insertLabel x η)
    ?_ (fun j => colourPullback_obj_of_comp (prodMap_universalValue (hf j)) _)
    (fun j => colourPullback_obj_of_comp (prodMap_pointValue σ (hf j)) _)
    fun j => restrictPairing_entryArrow η (hf j)⟩
  · obtain ⟨κ, _, hκ⟩ := exists_labelArrow (S := S) (evaluationAt x B) V
      (ObjectProperty.ι (V ⋙ colourPullback (σ ≫ evaluationAt x B)).essImage) (pointTuples X n)
    exact comp_map_δ_of_exterior κ K (pointLabel x V σ (E.obj W) W') (hκ _ _) (hκ _ _) (hκ _ _)
  · intro h₃ h₄ h₅
    exact (restrictPairing_restrictPairing (prodMap_tripleToCurve h₀) _ _ _ _ _ _ _).trans
      (labelArrow_comp_insertLabel x η _).symm

end Maps

end SatakeTheory.MainEquivalence

end
