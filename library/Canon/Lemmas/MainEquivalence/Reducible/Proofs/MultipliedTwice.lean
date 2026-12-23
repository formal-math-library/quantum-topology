import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedSquares

/-!
# Words absorb two values, one after the other

The product of a word of labels with the value at `x` of one more label is a word.  This is natural
in the label that is absorbed.  Two labels that are absorbed in turn are absorbed as their product.

## Main results

* `SatakeTheory.MainEquivalence.multiplyWord_comp_map`: maps of the value that a word absorbs.
* `SatakeTheory.MainEquivalence.multiplyWord_comp_multiplyWord`: one value after the other.
* `SatakeTheory.MainEquivalence.multiplyWord_comp`: labels that come from another category.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Factors

variable {𝒜 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜] {a a' b b' b'' : 𝒜}

/-- A map before a map with one factor more. -/
theorem whiskerRight_comp_mapWithFactor (e : a' ⟶ a) (m : a ⊗ b ⟶ b') (t : 𝒜) :
    e ▷ (b ⊗ t) ≫ mapWithFactor m t = mapWithFactor (e ▷ b ≫ m) t := by
  simp [mapWithFactor]

/-- Two maps with one factor more, one after the other. -/
theorem associator_comp_mapWithFactor (m' : a' ⊗ b ⟶ b') (m : a ⊗ b' ⟶ b'') (t : 𝒜) :
    (α_ a a' (b ⊗ t)).hom ≫ a ◁ mapWithFactor m' t ≫ mapWithFactor m t =
      mapWithFactor ((α_ a a' b).hom ≫ a ◁ m' ≫ m) t := by
  simp [mapWithFactor]

end Factors

section Triangle

variable {𝒱 ℬ 𝒴 𝒴' : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* ℬ] [MonoidalCategory ℬ]
  [Category* 𝒴] [MonoidalCategory 𝒴] [Category* 𝒴'] [MonoidalCategory 𝒴'] (V : 𝒱 ⥤ ℬ)
  [V.LaxMonoidal] {H : ℬ ⥤ 𝒴} {H' : ℬ ⥤ 𝒴'} {F : 𝒴 ⥤ 𝒴'} [H.LaxMonoidal] [H'.LaxMonoidal]
  [F.LaxMonoidal] (e : H ⋙ F ⟶ H')

omit [MonoidalCategory 𝒴] [H.LaxMonoidal] [F.LaxMonoidal] in
private theorem map_value_comp_μ {L L' : 𝒱} (f : L ⟶ L') (U : 𝒱) :
    F.map (H.map (V.map f)) ▷ _ ≫ e.app (V.obj L') ▷ _ ≫ μ (V ⋙ H') L' U =
      (e.app (V.obj L) ▷ _ ≫ μ (V ⋙ H') L U) ≫ (V ⋙ H').map (f ▷ U) := by
  have h := e.naturality (V.map f)
  dsimp only [Functor.comp_map] at h
  rw [← comp_whiskerRight_assoc, h, Category.assoc, ← μ_natural_left, comp_whiskerRight_assoc]
  rfl

private theorem associator_comp_μ [NatTrans.IsMonoidal e] (L L' U : 𝒱) :
    (α_ _ _ _).hom ≫ F.obj (H.obj (V.obj L)) ◁ (e.app (V.obj L') ▷ _ ≫ μ (V ⋙ H') L' U) ≫
        e.app (V.obj L) ▷ _ ≫ μ (V ⋙ H') L (L' ⊗ U) =
      (μ F _ _ ≫ F.map (μ (V ⋙ H) L L')) ▷ _ ≫ (e.app (V.obj (L ⊗ L')) ▷ _ ≫
        μ (V ⋙ H') (L ⊗ L') U) ≫ (V ⋙ H').map (α_ L L' U).hom := by
  have h₀ : μ F _ _ ≫ F.map (μ (V ⋙ H) L L') ≫ e.app (V.obj (L ⊗ L')) =
      arrowMul (V ⋙ H') (e.app (V.obj L)) (e.app (V.obj L')) := by
    have he := NatTrans.IsMonoidal.tensor (τ := e) (V.obj L) (V.obj L')
    have hn := e.naturality (μ V L L')
    dsimp only [Functor.comp_obj, Functor.comp_map] at he hn
    rw [comp_μ, Category.assoc] at he
    rw [arrowMul, comp_μ, comp_μ, ← reassoc_of% he, ← hn, F.map_comp]
    simp
  have h := associator_comp_arrowMul (F := V ⋙ H') (a := e.app (V.obj L)) (b := e.app (V.obj L'))
    (c := 𝟙 ((V ⋙ H').obj U))
  have h₁ : F.obj (H.obj (V.obj L)) ◁ (e.app (V.obj L') ▷ _ ≫ μ (V ⋙ H') L' U) ≫
      e.app (V.obj L) ▷ _ ≫ μ (V ⋙ H') L (L' ⊗ U) = arrowMul (V ⋙ H') (e.app (V.obj L))
        (arrowMul (V ⋙ H') (e.app (V.obj L')) (𝟙 ((V ⋙ H').obj U))) := by
    rw [whisker_exchange_assoc]
    simp [arrowMul, MonoidalCategory.tensorHom_def]
  refine (congrArg (_ ≫ ·) h₁).trans (h.trans ?_)
  rw [← h₀]
  simp [arrowMul]

end Triangle

private theorem arrowMul_comp_map_associator {𝒯 𝒜 : Type*} [Category* 𝒯] [MonoidalCategory 𝒯]
    [Category* 𝒜] [MonoidalCategory 𝒜] {p : 𝒯 ⥤ 𝒜} [p.Monoidal] {A A' M M' M'' : 𝒯}
    {C C' C'' : 𝒜} {u : C ⟶ p.obj M} {u' : C' ⟶ p.obj M'} {u'' : C'' ⟶ p.obj M''}
    {m' : A' ⊗ M ⟶ M'} {m : A ⊗ M' ⟶ M''} {r' : p.obj A' ⊗ C ⟶ C'} {r : p.obj A ⊗ C' ⟶ C''}
    {r₂ : p.obj (A ⊗ A') ⊗ C ⟶ C''} (h' : arrowMul p (𝟙 (p.obj A')) u ≫ p.map m' = r' ≫ u')
    (h : arrowMul p (𝟙 (p.obj A)) u' ≫ p.map m = r ≫ u'')
    (h₂ : (α_ _ _ _).hom ≫ p.obj A ◁ r' ≫ r = μ p A A' ▷ C ≫ r₂) :
    arrowMul p (𝟙 (p.obj (A ⊗ A'))) u ≫ p.map ((α_ A A' M).hom ≫ A ◁ m' ≫ m) = r₂ ≫ u'' := by
  have e : μ p A A' ▷ C ≫ arrowMul p (𝟙 (p.obj (A ⊗ A'))) u =
      arrowMul p (arrowMul p (𝟙 (p.obj A)) (𝟙 (p.obj A'))) u := by
    simp [arrowMul, MonoidalCategory.tensorHom_def]
  have e' : arrowMul p (𝟙 (p.obj A)) (arrowMul p (𝟙 (p.obj A')) u) ≫ p.map (A ◁ m') =
      p.obj A ◁ r' ≫ arrowMul p (𝟙 (p.obj A)) u' := by
    rw [← id_tensorHom, ← id_tensorHom, ← arrowMul_comp_map, h', ← comp_arrowMul, p.map_id,
      Category.comp_id]
  rw [← cancel_epi (μ p A A' ▷ C), p.map_comp, p.map_comp, reassoc_of% e,
    ← reassoc_of% associator_comp_arrowMul, reassoc_of% e', h, reassoc_of% h₂]

section Integrals

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T : Prestack k} {ι : Type u} [Fintype ι] {A A' : sheafColours T}
  {C C' C'' : sheafColours (prod T (tuplesDeRham X ι))}

/-- Products with integrals are natural in the sheaf on the base. -/
theorem whiskerRight_comp_multiplyIntegral (a : A ⟶ A')
    (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A' ⊗ C ⟶ C') :
    a ▷ _ ≫ multiplyIntegral r = multiplyIntegral ((colourPullback _).map a ▷ _ ≫ r) := by
  let p := colourPullback (prod.fst T (tuplesDeRham X ι))
  have h : arrowMul p (𝟙 (p.obj A)) ((integrateAdjunction X T ι).unit.app C) ≫
      p.map (a ▷ (integrate X T ι).obj C) = p.map a ▷ C ≫
        arrowMul p (𝟙 (p.obj A')) ((integrateAdjunction X T ι).unit.app C) := by
    rw [← tensorHom_id, ← tensorHom_id, ← arrowMul_comp_map, ← comp_arrowMul, p.map_id,
      Category.comp_id, Category.comp_id, Category.id_comp, Category.id_comp]
  refine (isUniversalArrowTo_arrowMul_unit A C _).1 ?_
  beta_reduce
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, arrowMul_unit_comp_multiplyIntegral,
    arrowMul_unit_comp_multiplyIntegral, Category.assoc]

/-- **Two products with sheaves on the base**, one after the other. -/
theorem multiplyIntegral_comp_multiplyIntegral
    {r' : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A' ⊗ C ⟶ C'}
    {r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C' ⟶ C''}
    {s : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj (A ⊗ A') ⊗ C ⟶ C''}
    (h : (α_ _ _ _).hom ≫ _ ◁ r' ≫ r = μ (colourPullback _) A A' ▷ _ ≫ s) :
    A ◁ multiplyIntegral r' ≫ multiplyIntegral r = (α_ _ _ _).inv ≫ multiplyIntegral s := by
  rw [Iso.eq_inv_comp]
  refine (isUniversalArrowTo_arrowMul_unit (A ⊗ A') C _).1 ?_
  beta_reduce
  rw [arrowMul_unit_comp_multiplyIntegral]
  exact arrowMul_comp_map_associator (arrowMul_unit_comp_multiplyIntegral r')
    (arrowMul_unit_comp_multiplyIntegral r) h

end Integrals

section Values

variable {k : Type u} [Field k] [CharZero k] {Y T B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] [Category* 𝒲] [MonoidalCategory 𝒲] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal]
  {p : Y ⟶ T} {q : T ⟶ B} {v : Y ⟶ B} (h : p ≫ q = v)

theorem map_comp_multiplyValue {L L' : 𝒱} (f : L ⟶ L') (U : 𝒱) :
    (colourPullback p).map ((colourPullback q).map (V.map f)) ▷ _ ≫ multiplyValue V h L' U =
      multiplyValue V h L U ≫ (V ⋙ colourPullback v).map (f ▷ U) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp h
  rw [multiplyValue, multiplyValue, ← he, ← he]
  exact map_value_comp_μ V e.hom f U

theorem multiplyValue_comp_multiplyValue (L L' U : 𝒱) :
    (α_ _ _ _).hom ≫ _ ◁ multiplyValue V h L' U ≫ multiplyValue V h L (L' ⊗ U) =
      (μ (colourPullback p) _ _ ≫ (colourPullback p).map (μ (V ⋙ colourPullback q) L L')) ▷ _ ≫
        multiplyValue V h (L ⊗ L') U ≫ (V ⋙ colourPullback v).map (α_ L L' U).hom := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp h
  rw [multiplyValue, multiplyValue, multiplyValue, ← he, ← he, ← he]
  exact associator_comp_μ V e.hom L L' U

theorem multiplyValue_comp (E : 𝒲 ⥤ 𝒱) [E.Monoidal] (L U : 𝒲) :
    multiplyValue (E ⋙ V) h L U = multiplyValue V h (E.obj L) (E.obj U) ≫
      (V ⋙ colourPullback v).map (μ E L U) := by
  rw [multiplyValue, multiplyValue, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  simp [comp_μ]

end Values

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (x : point k ⟶ schemeDeRham X) {B : Prestack k} {𝒱 𝒲 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (E : 𝒲 ⥤ 𝒱) {n : ℕ} (U : 𝒱)
  (W : Fin n → 𝒲) (P : sheafColours (pointTuples X n))

/-- Words absorb a value, and then a map of the label at `x`. -/
theorem multiplyWord_hom_comp_map (L : 𝒱) {U' : 𝒱} (u : L ⊗ U ⟶ U') :
    (multiplyWord x V E L U W P).hom ≫
        (labelWords x V E n).map (Prod.mkHom (Prod.mkHom u (𝟙 W)) (𝟙 P)) =
      multiplyIntegral (mapWithFactor (mapWithFactor (multiplyValue V
        (p := prod.fst (localSystems X B) (pointTuples X n)) rfl L U ≫ (labelAtPoint x V n).map u)
          (tupleOfValues V E W)) ((colourPullback (prod.snd _ _)).obj P)) := by
  have h := (Category.comp_id _).symm.trans ((multiplyLabels_comp_map x V E L U u W (𝟙 _)).trans
    (congrArg (_ ≫ ·) (Category.comp_id _)))
  have h' := (Category.comp_id _).symm.trans ((mapWithFactor_comp (multiplyLabels x V E L U W)
    ((wordValues x V E n).map (Prod.mkHom u (𝟙 W)))
      (CategoryTheory.Functor.map_id (colourPullback (prod.snd (localSystems X B) _)) P)
        (𝟙 _)).trans (congrArg (_ ≫ ·) (Category.comp_id _)))
  rw [multiplyWord_hom]
  exact (multiplyIntegral_comp_map _ _).trans (congrArg multiplyIntegral
    (h'.symm.trans (congrArg (mapWithFactor · _) h.symm)))

/-- **Maps of the value** that a word absorbs. -/
theorem multiplyWord_comp_map {L L' : 𝒱} (f : L ⟶ L') :
    (colourPullback (evaluationAt x B)).map (V.map f) ▷ _ ≫ (multiplyWord x V E L' U W P).hom =
      (multiplyWord x V E L U W P).hom ≫ (labelWords x V E n).map
        (Prod.mkHom (Prod.mkHom (f ▷ U) (𝟙 W)) (𝟙 P)) := by
  rw [multiplyWord_hom_comp_map, ← map_comp_multiplyValue, multiplyWord_hom]
  exact (whiskerRight_comp_multiplyIntegral _ _).trans (congrArg multiplyIntegral
    ((whiskerRight_comp_mapWithFactor _ _ _).trans (congrArg (mapWithFactor · _)
      (whiskerRight_comp_mapWithFactor _ _ _))))

/-- **Words absorb one value after the other.** -/
theorem multiplyWord_comp_multiplyWord (L L' : 𝒱) :
    (colourPullback (evaluationAt x B)).obj (V.obj L) ◁ (multiplyWord x V E L' U W P).hom ≫
        (multiplyWord x V E L (L' ⊗ U) W P).hom =
      (α_ _ _ _).inv ≫ μ (V ⋙ colourPullback (evaluationAt x B)) L L' ▷ _ ≫
        (multiplyWord x V E (L ⊗ L') U W P).hom ≫ (labelWords x V E n).map
          (Prod.mkHom (Prod.mkHom (α_ L L' U).hom (𝟙 W)) (𝟙 P)) := by
  rw [multiplyWord_hom_comp_map, multiplyWord_hom, multiplyWord_hom]
  refine (multiplyIntegral_comp_multiplyIntegral ?_).trans
    (congrArg (_ ≫ ·) (whiskerRight_comp_multiplyIntegral _ _).symm)
  refine (associator_comp_mapWithFactor _ _ _).trans ((congrArg (mapWithFactor · _)
    ((associator_comp_mapWithFactor _ _ _).trans (congrArg (mapWithFactor · _)
      (multiplyValue_comp_multiplyValue V rfl L L' U)))).trans ?_)
  exact (congrArg (mapWithFactor · _) (whiskerRight_comp_mapWithFactor _ _ _).symm).trans
    ((whiskerRight_comp_mapWithFactor _ _ _).symm.trans ((congrArg (· ≫ _)
      (comp_whiskerRight _ _ _)).trans (Category.assoc _ _ _)))

/-- Values in labels that come from another category. -/
theorem multiplyWord_comp [MonoidalCategory 𝒲] [E.Monoidal] (L U : 𝒲) :
    (multiplyWord x (E ⋙ V) (𝟭 𝒲) L U W P).hom =
      (multiplyWord x V E (E.obj L) (E.obj U) W P).hom ≫ (labelWords x V E n).map
        (Prod.mkHom (Prod.mkHom (μ E L U) (𝟙 W)) (𝟙 P)) := by
  rw [multiplyWord_hom_comp_map, ← multiplyValue_comp]
  exact multiplyWord_hom x (E ⋙ V) (𝟭 𝒲) L U W P

end SatakeTheory.MainEquivalence
