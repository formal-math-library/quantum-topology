import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelMaps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedTwice

/-!
# Words and transformations of the values of labels

A transformation of the values of labels gives maps of words.  They compose, they are isomorphisms
if the transformation is, and for monoidal transformations they keep products with values.

## Main definition and results

* `SatakeTheory.MainEquivalence.transformWord`: the maps of words.
* `SatakeTheory.MainEquivalence.transformWord_comp`: composites.
* `SatakeTheory.MainEquivalence.transformWord_multiplyWord`: products with values.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor MonoidalCategory Functor.LaxMonoidal
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section General

/-- Squares of maps with one factor more. -/
theorem tensorHom_comp_mapWithFactor {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    {a b b' a₁ b₁ b₁' : 𝒜} {j : a ⟶ a₁} {φ : b ⟶ b₁} {φ' : b' ⟶ b₁'} {m : a ⊗ b ⟶ b'}
    {m₁ : a₁ ⊗ b₁ ⟶ b₁'} (h : (j ⊗ₘ φ) ≫ m₁ = m ≫ φ') {t t₁ : 𝒜} (ψ : t ⟶ t₁) :
    (j ⊗ₘ (φ ⊗ₘ ψ)) ≫ mapWithFactor m₁ t₁ = mapWithFactor m t ≫ (φ' ⊗ₘ ψ) := by
  rw [mapWithFactor, mapWithFactor, associator_inv_naturality_assoc, Category.assoc,
    ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h,
    Category.comp_id, Category.id_comp]

/-- Products of values are natural in the functor. -/
private theorem tensorHom_comp_values {𝒱 ℬ 𝒴 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    [Category* ℬ] [MonoidalCategory ℬ] [Category* 𝒴] [MonoidalCategory 𝒴] {V V' : 𝒱 ⥤ ℬ}
    [V.LaxMonoidal] [V'.LaxMonoidal] (τ : V ⟶ V') [NatTrans.IsMonoidal τ] (P : ℬ ⥤ 𝒴)
    [P.LaxMonoidal] {L : 𝒱} {a a' : 𝒴} {j : a ⟶ P.obj (V.obj L)} {j' : a' ⟶ P.obj (V'.obj L)}
    {s : a ⟶ a'} (h : s ≫ j' = j ≫ P.map (τ.app L)) (U : 𝒱) :
    (s ⊗ₘ P.map (τ.app U)) ≫ j' ▷ P.obj (V'.obj U) ≫ μ (V' ⋙ P) L U =
      (j ▷ P.obj (V.obj U) ≫ μ (V ⋙ P) L U) ≫ P.map (τ.app (L ⊗ U)) := by
  have h' := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight τ P) L U
  dsimp only [Functor.whiskerRight_app, Functor.comp_obj] at h'
  rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, h, Category.comp_id,
    Category.assoc, h', tensorHom_comp_tensorHom_assoc, Category.id_comp]

end General

variable {k : Type u} [Field k] [CharZero k]

/-- Transformations of values keep products of values. -/
theorem app_comp_multiplyValue {Y T B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    {V V' : 𝒱 ⥤ sheafColours B} [V.Monoidal] [V'.Monoidal] (τ : V ⟶ V') [NatTrans.IsMonoidal τ]
    {p : Y ⟶ T} {q : T ⟶ B} {v : Y ⟶ B} (h : p ≫ q = v) (L U : 𝒱) :
    ((colourPullback p).map ((colourPullback q).map (τ.app L)) ⊗ₘ
        (colourPullback v).map (τ.app U)) ≫ multiplyValue V' h L U =
      multiplyValue V h L U ≫ (colourPullback v).map (τ.app (L ⊗ U)) :=
  tensorHom_comp_values τ (colourPullback v) (map_comp_eqToHom
    ((colourPullback_comp (rfl : p ≫ q = _)).symm.trans (congrArg colourPullback h)) (τ.app L)
      (colourPullback_obj_of_comp h _).symm (colourPullback_obj_of_comp h _).symm) U

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Products with integrals are natural. -/
theorem tensorHom_comp_multiplyIntegral {T : Prestack k} {ι : Type u} [Fintype ι]
    {A A' : sheafColours T} (t : A ⟶ A') {C C' C'' : sheafColours (prod T (tuplesDeRham X ι))}
    (c : C ⟶ C') (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A' ⊗ C' ⟶ C'') :
    (t ⊗ₘ (integrate X T ι).map c) ≫ multiplyIntegral r =
      multiplyIntegral (((colourPullback (prod.fst T (tuplesDeRham X ι))).map t ⊗ₘ c) ≫ r) := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, map_comp_multiplyIntegral,
    whiskerRight_comp_multiplyIntegral, MonoidalCategory.tensorHom_def, Category.assoc]

variable (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 : Type*} [Category* 𝒱]
  {V V' V'' : 𝒱 ⥤ sheafColours B} (τ : V ⟶ V') {n : ℕ}

/-- **The maps of words** of a transformation of the values of labels. -/
def transformWord (U : 𝒱) (W : Fin n → 𝒱) (P : sheafColours (pointTuples X n)) :
    (labelWords x V (𝟭 𝒱) n).obj ((U, W), P) ⟶ (labelWords x V' (𝟭 𝒱) n).obj ((U, W), P) :=
  mapWords x (J := 𝟭 𝒱) (τ ≫ V'.leftUnitor.inv) (𝟭 𝒱).leftUnitor.hom U W P

theorem transformWord_id (U : 𝒱) (W : Fin n → 𝒱) (P : sheafColours (pointTuples X n)) :
    transformWord x (𝟙 V) U W P = 𝟙 _ := by
  refine Eq.trans ?_ (mapWords_id x (V := V) (E := 𝟭 𝒱) U W P)
  exact congrArg (mapWord · P) (congrArg₂ (· ⊗ₘ ·) (congrArg _ (Category.comp_id _))
    (congrArg tensorTupleMap (funext fun j => congrArg _
      (congrArg (· ≫ V.map _) (Category.comp_id _)))))

theorem transformWord_comp (τ' : V' ⟶ V'') (U : 𝒱) (W : Fin n → 𝒱)
    (P : sheafColours (pointTuples X n)) :
    transformWord x (τ ≫ τ') U W P = transformWord x τ U W P ≫ transformWord x τ' U W P := by
  refine Eq.trans ?_ (mapWords_comp x (J := 𝟭 𝒱) (J' := 𝟭 𝒱) _ _ _ _ U W P).symm
  refine congrArg (mapWord · P) (congrArg₂ (· ⊗ₘ ·) (congrArg _ ?_) (congrArg tensorTupleMap
    (funext fun j => congrArg _ ?_)))
  · simp
  · simp

instance [IsIso τ] (U : 𝒱) (W : Fin n → 𝒱) (P : sheafColours (pointTuples X n)) :
    IsIso (transformWord x τ U W P) :=
  ⟨transformWord x (inv τ) U W P,
    (transformWord_comp x τ (inv τ) U W P).symm.trans
      ((congrArg (transformWord x · U W P) (IsIso.hom_inv_id τ)).trans (transformWord_id x U W P)),
    (transformWord_comp x (inv τ) τ U W P).symm.trans
      ((congrArg (transformWord x · U W P) (IsIso.inv_hom_id τ)).trans (transformWord_id x U W P))⟩

/-- Transformations between restrictions of one functor are maps of labels. -/
theorem transformWord_whiskerRight {ℬ : Type*} [Category* ℬ] {F F' : 𝒱 ⥤ ℬ} (p : F ⟶ F')
    (G : ℬ ⥤ sheafColours B) (U : 𝒱) (W : Fin n → 𝒱) (P : sheafColours (pointTuples X n)) :
    transformWord x (Functor.whiskerRight p G) U W P = (labelWords x G (𝟭 ℬ) n).map
      (Prod.mkHom (Prod.mkHom (p.app U) fun j => p.app (W j)) (𝟙 P)) := by
  refine congrArg (integrate X (localSystems X B) (ULift.{u} (Fin n))).map (congrArg₂ (· ⊗ₘ ·)
    (congrArg₂ (· ⊗ₘ ·) (congrArg _ (Category.comp_id _)) (congrArg tensorTupleMap (funext fun j =>
      congrArg _ ?_))) (CategoryTheory.Functor.map_id (colourPullback (prod.snd _ _)) P).symm)
  simp

variable [MonoidalCategory 𝒱] [V.Monoidal] [V'.Monoidal]

variable {x} in
/-- Maps of values keep products of words with values. -/
theorem tensorHom_comp_multiplyWord {L L' U U' : 𝒱} {W W' : Fin n → 𝒱}
    {t : (colourPullback (evaluationAt x B)).obj (V.obj L) ⟶
      (colourPullback (evaluationAt x B)).obj (V'.obj L')}
    {a : (wordValues x V (𝟭 𝒱) n).obj (U, W) ⟶ (wordValues x V' (𝟭 𝒱) n).obj (U', W')}
    {a' : (wordValues x V (𝟭 𝒱) n).obj (L ⊗ U, W) ⟶ (wordValues x V' (𝟭 𝒱) n).obj (L' ⊗ U', W')}
    (h : ((colourPullback (prod.fst (localSystems X B) (tuplesDeRham X (ULift.{u} (Fin n))))).map t
      ⊗ₘ a) ≫ multiplyLabels x V' (𝟭 𝒱) L' U' W' = multiplyLabels x V (𝟭 𝒱) L U W ≫ a')
    (P : sheafColours (pointTuples X n)) :
    (t ⊗ₘ mapWord a P) ≫ (multiplyWord x V' (𝟭 𝒱) L' U' W' P).hom =
      (multiplyWord x V (𝟭 𝒱) L U W P).hom ≫ mapWord a' P := by
  rw [multiplyWord_hom, multiplyWord_hom]
  exact (tensorHom_comp_multiplyIntegral t _ _).trans ((congrArg multiplyIntegral
    (tensorHom_comp_mapWithFactor h (𝟙 _))).trans (multiplyIntegral_comp_map _ _).symm)

/-- **Monoidal transformations** of the values of labels keep products of words with values. -/
theorem transformWord_multiplyWord [NatTrans.IsMonoidal τ] (L U : 𝒱) (W : Fin n → 𝒱)
    (P : sheafColours (pointTuples X n)) :
    ((colourPullback (evaluationAt x B)).map (τ.app L) ⊗ₘ transformWord x τ U W P) ≫
        (multiplyWord x V' (𝟭 𝒱) L U W P).hom =
      (multiplyWord x V (𝟭 𝒱) L U W P).hom ≫ transformWord x τ (L ⊗ U) W P := by
  have e (U : 𝒱) : (τ ≫ V'.leftUnitor.inv).app U = τ.app U := Category.comp_id _
  refine tensorHom_comp_multiplyWord ?_ P
  unfold mapValues
  rw [e, e]
  exact tensorHom_comp_mapWithFactor (app_comp_multiplyValue τ
    (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L U) _

end SatakeTheory.MainEquivalence

end
