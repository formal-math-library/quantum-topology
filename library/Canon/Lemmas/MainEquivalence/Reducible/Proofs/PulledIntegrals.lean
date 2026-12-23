import Canon.Lemmas.MainEquivalence.Kernels.Proofs.IntegralBaseChange
import Canon.Lemmas.MainEquivalence.Reducible.AdjointSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals

/-!
# Base change for integrals of labels

A map `r : B' ⟶ B` takes local systems with values in `B'` to those with values in `B`. The inverse
image of an integral of labels over the curve is the integral of the inverse images of the values.
This respects products of labels and crystals, and labels at a point `x` that begin to move.

## Main definition and results

* `SatakeTheory.MainEquivalence.pulledLabel`: the inverse image of a value, with a crystal.
* `SatakeTheory.MainEquivalence.map_insertSheaf_comp_eq`: base change for the fibre at `x`.
* `SatakeTheory.MainEquivalence.exists_labelIntegrals_iso`: base change for integrals of labels.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory SatakeTheory.CoarseFunctor
  Functor.LaxMonoidal Functor.OplaxMonoidal _root_.MainEquivalence

open SatakeTheory.Tori (universalMap prodMap_localSystemsMap_universal)

namespace SatakeTheory.MainEquivalence

section Formal

variable {𝒲 𝒱 𝒱' 𝒟 𝒟' 𝒬 𝒬' 𝒞 𝒞' : Type*} [Category* 𝒲] [Category* 𝒱] [Category* 𝒱'] [Category* 𝒟]
  [Category* 𝒟'] [Category* 𝒬] [Category* 𝒬'] [Category* 𝒞] [Category* 𝒞'] {V : 𝒱 ⥤ 𝒟} {U : 𝒟 ⥤ 𝒬}
  {U' : 𝒟' ⥤ 𝒬'} {R : 𝒟 ⥤ 𝒟'} {G : 𝒬 ⥤ 𝒬'}

private theorem map_comp_comp_eq {X Y Z : 𝒬} {x : X ⟶ Y} {t : Y ⟶ Z} {A B T : 𝒬'}
    {q : G.obj Z ⟶ T} {p : G.obj Y ⟶ A} {t' : A ⟶ T} {f : G.obj X ⟶ B} {y : B ⟶ A}
    (h : G.map x ≫ p = f ≫ y) (h' : G.map t ≫ q = p ≫ t') : G.map (x ≫ t) ≫ q = f ≫ y ≫ t' := by
  rw [G.map_comp, Category.assoc, h', reassoc_of% h]

/-- The restriction of an equation to a section, where all squares are strict. -/
private theorem map_section_comp_eq {P : 𝒞 ⥤ 𝒬} {P' : 𝒞' ⥤ 𝒬'} {H : 𝒞 ⥤ 𝒞'} {s : 𝒬 ⥤ 𝒞}
    {s' : 𝒬' ⥤ 𝒞'} {v : 𝒟 ⥤ 𝒞} {v' : 𝒟' ⥤ 𝒞'} (hs : G ⋙ s' = s ⋙ H) (hv' : U' ⋙ s' = v')
    (hP' : P' ⋙ s' = 𝟭 _) {N : 𝒟} {N' : 𝒟'} {a : R.obj N ⟶ N'} {C : 𝒞} {C' : 𝒞'}
    {η : U.obj N ⟶ P.obj C} {η' : U'.obj N' ⟶ P'.obj C'} {c : H.obj C ⟶ C'}
    {h₁ : G.obj (P.obj C) = P'.obj (H.obj C)} {h₂ : G.obj (U.obj N) = U'.obj (R.obj N)}
    (w : G.map η ≫ eqToHom h₁ ≫ P'.map c = eqToHom h₂ ≫ U'.map a ≫ η')
    (h₃ : v.obj N = s.obj (U.obj N)) (h₄ : s.obj (P.obj C) = C)
    (h₅ : H.obj (v.obj N) = v'.obj (R.obj N)) (h₆ : v'.obj N' = s'.obj (U'.obj N'))
    (h₇ : s'.obj (P'.obj C') = C') : H.map (eqToHom h₃ ≫ s.map η ≫ eqToHom h₄) ≫ c =
      eqToHom h₅ ≫ v'.map a ≫ eqToHom h₆ ≫ s'.map η' ≫ eqToHom h₇ := by
  subst hv'
  have h := congrArg s'.map w
  have e₁ := Functor.congr_hom hs η
  have e₂ := Functor.congr_hom hP' c
  simp only [Functor.comp_map, Functor.id_map] at e₁ e₂
  simp only [Functor.map_comp, eqToHom_map, e₁, e₂, Category.assoc, eqToHom_trans_assoc] at h ⊢
  rw [← cancel_mono (eqToHom h₇.symm), ← cancel_epi (eqToHom ((congrArg s'.obj h₂).trans h₅.symm))]
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Category.id_comp, Functor.comp_map] using h

variable [MonoidalCategory 𝒲] [MonoidalCategory 𝒬] [MonoidalCategory 𝒬']

private theorem map_comp_whiskerLeft_ε {S : 𝒲 ⥤ 𝒬} {S' : 𝒲 ⥤ 𝒬'} [S.LaxMonoidal] [G.Monoidal]
    [S'.LaxMonoidal] (β : S ⋙ G ⟶ S') [NatTrans.IsMonoidal β] {M : 𝒬} {M' : 𝒬'}
    (f : G.obj M ⟶ M') :
    G.map ((ρ_ M).inv ≫ M ◁ ε S) ≫ δ G M (S.obj (𝟙_ 𝒲)) ≫ (f ⊗ₘ β.app (𝟙_ 𝒲)) =
      f ≫ (ρ_ M').inv ≫ M' ◁ ε S' := by
  have h : ε S' = ε G ≫ G.map (ε S) ≫ β.app (𝟙_ 𝒲) := by
    rw [← NatTrans.IsMonoidal.unit (τ := β), comp_ε, Category.assoc]
  rw [h, G.map_comp, Category.assoc, ← δ_natural_right_assoc, Functor.Monoidal.map_rightUnitor_inv]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def', whiskerLeft_comp,
    whisker_exchange, whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

variable [MonoidalCategory 𝒱] [MonoidalCategory 𝒱'] [MonoidalCategory 𝒟] [MonoidalCategory 𝒟']

private theorem exists_isMonoidal_square {F : 𝒲 ⥤ 𝒱} {F' : 𝒲 ⥤ 𝒱'} {V' : 𝒱' ⥤ 𝒟'} [F.Monoidal]
    [V.Monoidal] [U.Monoidal] [G.Monoidal] [R.Monoidal] [U'.Monoidal] [F'.Monoidal] [V'.Monoidal]
    (α : U ⋙ G ≅ R ⋙ U') [NatTrans.IsMonoidal α.hom] (e : F ⋙ V ⋙ R ≅ F' ⋙ V')
    [NatTrans.IsMonoidal e.hom] : ∃ σ : (F ⋙ V ⋙ U) ⋙ G ≅ F' ⋙ V' ⋙ U',
      NatTrans.IsMonoidal σ.hom ∧
        ∀ W, σ.hom.app W = α.hom.app (V.obj (F.obj W)) ≫ U'.map (e.hom.app W) := by
  refine ⟨Functor.associator F (V ⋙ U) G ≪≫ Functor.isoWhiskerLeft F (Functor.associator V U G ≪≫
    Functor.isoWhiskerLeft V α ≪≫ (Functor.associator V R U').symm) ≪≫
      (Functor.associator F (V ⋙ R) U').symm ≪≫ Functor.isoWhiskerRight e U' ≪≫
        Functor.associator F' V' U', ?_, fun W => by simp⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  infer_instance

end Formal

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B B' : Prestack k}

/-- **Base change for the fibre at `x`** in an integral over the curve. -/
theorem map_insertSheaf_comp_eq {r : B' ⟶ B} {N : sheafColours B} {N' : sheafColours B'}
    {a : (colourPullback r).obj N ⟶ N'} {C : sheafColours (localSystems X B)}
    {C' : sheafColours (localSystems X B')}
    {η : (colourPullback (universalMap X B)).obj N ⟶ (colourPullback (prod.fst _ _)).obj C}
    {η' : (colourPullback (universalMap X B')).obj N' ⟶ (colourPullback (prod.fst _ _)).obj C'}
    {c : (colourPullback (localSystemsMap X r)).obj C ⟶ C'}
    (w : (colourPullback (prod.map (localSystemsMap X r) (𝟙 (schemeDeRham X)))).map η ≫
      eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X r) (𝟙 (schemeDeRham X))) C) ≫
        (colourPullback (prod.fst (localSystems X B') (schemeDeRham X))).map c =
      eqToHom (colourPullback_obj_eq (prodMap_localSystemsMap_universal X r) N) ≫
        (colourPullback (universalMap X B')).map a ≫ η') :
    (colourPullback (localSystemsMap X r)).map (insertSheaf x η) ≫ c =
      eqToHom (colourPullback_obj_eq (localSystemsMap_comp_evaluationAt x r) N) ≫
        (colourPullback (evaluationAt x B')).map a ≫ insertSheaf x η' := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_id (prod.lift_fst (𝟙 (localSystems X B'))
    (toPoint _ ≫ x))
  exact map_section_comp_eq (colourPullback_square (constantPoint_map x (localSystemsMap X r)))
    (colourPullback_of_comp (constantPoint_universalMap x B')) (Functor.ext_of_iso e _ he) w
      _ _ _ _ _

variable (r : B' ⟶ B)

/-- The inverse image of a value in a label, with a crystal. -/
def pulledLabel {N : sheafColours B} {N' : sheafColours B'} (a : (colourPullback r).obj N ⟶ N')
    (Q : sheafColours (schemeDeRham X)) :
    (colourPullback (prod.map (localSystemsMap X r) (𝟙 (schemeDeRham X)))).obj
      ((colourPullback (universalMap X B)).obj N ⊗ (colourPullback (prod.snd _ _)).obj Q) ⟶
    (colourPullback (universalMap X B')).obj N' ⊗ (colourPullback (prod.snd _ _)).obj Q :=
  δ (colourPullback _) _ _ ≫ ((eqToHom (colourPullback_obj_eq
    (prodMap_localSystemsMap_universal X r) N) ≫ (colourPullback (universalMap X B')).map a) ⊗ₘ
      eqToHom (colourPullback_obj_of_comp ((prod.map_snd _ _).trans (Category.comp_id _)) Q).symm)

variable [IsProper X.hom] {𝒱 𝒱' 𝒲 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒱']
  [MonoidalCategory 𝒱'] [Category* 𝒲] [MonoidalCategory 𝒲] {V : 𝒱 ⥤ sheafColours B} [V.Monoidal]
  {E : 𝒲 ⥤ 𝒱} [E.Monoidal] {V' : 𝒱' ⥤ sheafColours B'} [V'.Monoidal] {E' : 𝒲 ⥤ 𝒱'} [E'.Monoidal]

/-- **Base change for integrals of labels.** -/
theorem exists_labelIntegrals_iso (e : E ⋙ V ⋙ colourPullback r ≅ E' ⋙ V')
    [NatTrans.IsMonoidal e.hom] : ∃ c : labelIntegrals (X := X) V E ⋙
      colourPullback (localSystemsMap X r) ≅ labelIntegrals V' E',
      (∀ w w', δ (labelIntegrals V E ⋙ colourPullback (localSystemsMap X r)) w w' ≫
        (c.hom.app w ⊗ₘ c.hom.app w') = c.hom.app (w ⊗ w') ≫ δ (labelIntegrals V' E') w w') ∧
      (∀ W, (colourPullback (localSystemsMap X r)).map ((insertLabels x V E).app W) ≫
        c.hom.app (W, 𝟙_ _) = eqToHom (colourPullback_obj_eq (localSystemsMap_comp_evaluationAt x r)
          (V.obj (E.obj W))) ≫ (colourPullback (evaluationAt x B')).map (e.hom.app W) ≫
            (insertLabels x V' E').app W) ∧
      ∀ W Q, (colourPullback (prod.map (localSystemsMap X r) (𝟙 _))).map (toIntegral V E W Q) ≫
        eqToHom (colourPullback_obj_eq (prod.map_fst (localSystemsMap X r) (𝟙 (schemeDeRham X)))
          ((labelIntegrals V E).obj (W, Q))) ≫
          (colourPullback (prod.fst (localSystems X B') (schemeDeRham X))).map (c.hom.app (W, Q)) =
        pulledLabel r (e.hom.app W) Q ≫ toIntegral V' E' W Q := by
  let L := localSystemsMap X r
  let G := colourPullback (prod.map L (𝟙 (schemeDeRham X)))
  obtain ⟨θ, hθ, hθ'⟩ := exists_colourPullback_square (prod.map_fst L (𝟙 (schemeDeRham X)))
  obtain ⟨α, hα, hα'⟩ := exists_colourPullback_square (prodMap_localSystemsMap_universal X r)
  obtain ⟨β, hβ, hβ'⟩ : ∃ β : colourPullback (prod.snd _ _) ⋙ G ≅ colourPullback (prod.snd _ _),
      NatTrans.IsMonoidal β.hom ∧ ∀ M, ∃ h, β.hom.app M = eqToHom h := by
    rw [← (prod.map_snd L (𝟙 (schemeDeRham X))).trans (Category.comp_id _)]
    exact exists_colourPullback_comp _ _
  obtain ⟨σ, hσ, hσ'⟩ := exists_isMonoidal_square α e
  obtain ⟨c, hc, hc'⟩ := exists_prod_leftAdjoint_iso
    (integrateCurveAdjunction X (localSystems X B)) (integrateCurveAdjunction X (localSystems X B'))
      θ σ β fun M => by
        rw [hθ']
        exact isUniversalArrowTo_prodMap_fst L
          ((integrateCurveAdjunction X (localSystems X B)).isUniversalArrowTo_unit M)
  have h₁ (W Q) : G.map (toIntegral V E W Q) ≫ eqToHom (colourPullback_obj_eq
      (prod.map_fst L (𝟙 (schemeDeRham X))) ((labelIntegrals V E).obj (W, Q))) ≫
        (colourPullback (prod.fst (localSystems X B') (schemeDeRham X))).map (c.hom.app (W, Q)) =
      pulledLabel r (e.hom.app W) Q ≫ toIntegral V' E' W Q := by
    have h := hc' W Q
    obtain ⟨_, h₂⟩ := hβ' Q
    rw [hθ', hσ', hα', h₂] at h
    exact (Category.assoc _ _ _).symm.trans h
  refine ⟨c, hc, fun W => map_insertSheaf_comp_eq ?_, h₁⟩
  let u := eqToHom (colourPullback_obj_eq (prodMap_localSystemsMap_universal X r)
    (V.obj (E.obj W)))
  let v := (colourPullback (universalMap X B')).map (e.hom.app W)
  have h₂ := map_comp_whiskerLeft_ε β.hom (u ≫ v)
  obtain ⟨_, h₃⟩ := hβ' (𝟙_ _)
  rw [h₃] at h₂
  exact (congrArg (· ≫ _) (congrArg G.map (Category.assoc _ _ _).symm)).trans
    ((map_comp_comp_eq h₂ (h₁ W (𝟙_ _))).trans ((Category.assoc _ _ _).trans
      (congrArg (u ≫ v ≫ ·) (Category.assoc _ _ _))))

end SatakeTheory.MainEquivalence

end
