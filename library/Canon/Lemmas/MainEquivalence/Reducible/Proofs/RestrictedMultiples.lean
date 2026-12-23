import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedWords

/-!
# Restriction of words and products with values

Along a map of the labels, products of words with values at a point restrict to the products of the
restricted words with the restricted values.

## Main results

* `SatakeTheory.MainEquivalence.map_multiplyIntegral_comp_restrictIntegral`: products of integrals
  with sheaves on the base restrict.
* `SatakeTheory.MainEquivalence.restrictWord_multiplyWord`: products of words with values restrict.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section Squares

variable {𝒯 𝒯₀ 𝒜 𝒜₀ : Type*} [Category* 𝒯] [Category* 𝒯₀] [Category* 𝒜] [Category* 𝒜₀]
  [MonoidalCategory 𝒯] [MonoidalCategory 𝒯₀] [MonoidalCategory 𝒜] [MonoidalCategory 𝒜₀]
  {p : 𝒯 ⥤ 𝒜} {p₀ : 𝒯₀ ⥤ 𝒜₀} {Q : 𝒯 ⥤ 𝒯₀} {R : 𝒜 ⥤ 𝒜₀} [p.LaxMonoidal] [p₀.LaxMonoidal]
  [Q.Monoidal] [R.Monoidal] (e : p ⋙ R ⟶ Q ⋙ p₀) [NatTrans.IsMonoidal e] {A B : 𝒯} {A₀ B₀ : 𝒯₀}
  {C : 𝒜} {t : Q.obj A ⟶ A₀} {η : C ⟶ p.obj B} {b : Q.obj B ⟶ B₀}

/-- Products of arrows over a square of functors. -/
private theorem map_arrowMul_comp :
    (R.map (arrowMul p (𝟙 (p.obj A)) η) ≫ e.app (A ⊗ B)) ≫ p₀.map (δ Q A B ≫ (t ⊗ₘ b)) =
      δ R (p.obj A) C ≫ arrowMul p₀ (e.app A ≫ p₀.map t) ((R.map η ≫ e.app B) ≫ p₀.map b) := by
  have h := NatTrans.IsMonoidal.tensor (τ := e) A B
  rw [comp_μ, comp_μ, Category.assoc] at h
  refine (cancel_epi (μ R (p.obj A) C)).1 ?_
  rw [Functor.Monoidal.μ_δ_assoc, arrowMul, arrowMul, R.map_comp, Category.assoc, Category.assoc,
    ← μ_natural_assoc, reassoc_of% h, R.map_id, ← p₀.map_comp, Functor.Monoidal.μ_δ_assoc,
    ← μ_natural, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.assoc]

/-- Maps that agree after a universal arrow, in a square of functors. -/
private theorem map_arrowMul_comp_eq {M : 𝒯} {M₀ : 𝒯₀} {C' : 𝒜} {C₀ C₀' : 𝒜₀} {η' : C' ⟶ p.obj M}
    {η₀ : C₀ ⟶ p₀.obj B₀} {η₀' : C₀' ⟶ p₀.obj M₀} {r : p.obj A ⊗ C ⟶ C'}
    {r₀ : p₀.obj A₀ ⊗ C₀ ⟶ C₀'} {m : A ⊗ B ⟶ M} {m₀ : A₀ ⊗ B₀ ⟶ M₀} {s : R.obj C ⟶ C₀}
    {s' : R.obj C' ⟶ C₀'} {b' : Q.obj M ⟶ M₀}
    (hm : arrowMul p (𝟙 (p.obj A)) η ≫ p.map m = r ≫ η')
    (hm₀ : arrowMul p₀ (𝟙 (p₀.obj A₀)) η₀ ≫ p₀.map m₀ = r₀ ≫ η₀')
    (hb : (R.map η ≫ e.app B) ≫ p₀.map b = s ≫ η₀)
    (hb' : (R.map η' ≫ e.app M) ≫ p₀.map b' = s' ≫ η₀')
    (h : R.map r ≫ s' = δ R _ _ ≫ (e.app A ≫ p₀.map t ⊗ₘ s) ≫ r₀) :
    (R.map (arrowMul p (𝟙 (p.obj A)) η) ≫ e.app (A ⊗ B)) ≫ p₀.map (Q.map m ≫ b') =
      (R.map (arrowMul p (𝟙 (p.obj A)) η) ≫ e.app (A ⊗ B)) ≫
        p₀.map ((δ Q A B ≫ (t ⊗ₘ b)) ≫ m₀) := by
  have h₁ := e.naturality m
  have h₂ := comp_arrowMul (F := p₀) (a := 𝟙 (p₀.obj A₀)) (b := η₀) (e.app A ≫ p₀.map t) s
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁
  rw [p₀.map_comp _ m₀, ← Category.assoc _ (p₀.map (δ Q A B ≫ (t ⊗ₘ b))), map_arrowMul_comp, hb]
  rw [Category.comp_id] at h₂
  rw [h₂, Category.assoc, Category.assoc, Category.assoc, hm₀, p₀.map_comp, ← reassoc_of% h₁,
    ← R.map_comp_assoc, hm, R.map_comp, Category.assoc, ← Category.assoc (R.map η'), hb',
    reassoc_of% h]

end Squares

section General

variable {𝒜 𝒜' : Type*} [Category* 𝒜] [Category* 𝒜'] {F : 𝒜' ⥤ 𝒜}

variable (F) in
/-- Maps between equal objects, under a functor. -/
private theorem eqToHom_comp_map {a b : 𝒜'} {c d : 𝒜} (h : c = F.obj a) (h' : a = b) (e : c = d)
    (e' : d = F.obj b) : eqToHom h ≫ F.map (eqToHom h') = eqToHom e ≫ eqToHom e' := by
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

variable (F) in
/-- Maps between equal objects that are inverse to each other, under a functor. -/
private theorem eqToHom_comp_map_comp {a b : 𝒜'} {c : 𝒜} (h : c = F.obj a) (h' : a = b)
    (e : F.obj b = c) : (eqToHom h ≫ F.map (eqToHom h')) ≫ eqToHom e = 𝟙 c := by
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_refl]

variable [MonoidalCategory 𝒜] [MonoidalCategory 𝒜']

/-- Products over a monoidal functor with a map of the first factor. -/
private theorem arrowMul_comp_map_whiskerRight [F.LaxMonoidal] {a a₁ b : 𝒜} {a' a₁' b' d' : 𝒜'}
    {t : a ⟶ F.obj a'} {t₁ : a₁ ⟶ F.obj a₁'} {j' : a' ⟶ a₁'} {j : a ⟶ a₁}
    (h : t ≫ F.map j' = j ≫ t₁) (φ : b ⟶ F.obj b') (g : a₁' ⊗ b' ⟶ d') :
    arrowMul F t φ ≫ F.map (j' ▷ b' ≫ g) = j ▷ b ≫ arrowMul F t₁ φ ≫ F.map g := by
  have h₁ := arrowMul_comp_map (F := F) (a := t) (b := φ) j' (𝟙 b')
  have h₂ := comp_arrowMul (F := F) (a := t₁) (b := φ) j (𝟙 b)
  rw [F.map_id, Category.comp_id, tensorHom_id, h] at h₁
  rw [Category.id_comp, tensorHom_id] at h₂
  rw [F.map_comp, ← reassoc_of% h₁, h₂, Category.assoc]

/-- A square of maps over a monoidal functor, with the inverse maps. -/
private theorem map_comp_inv_of_arrowMul [F.Monoidal] {a b d : 𝒜} {a' b' d' : 𝒜'}
    {t : a ⟶ F.obj a'} {s : F.obj a' ⟶ a} (ht : s ≫ t = 𝟙 _) {φ : b ⟶ F.obj b'} {ψ : d ⟶ F.obj d'}
    [IsIso φ] [IsIso ψ] {r : a' ⊗ b' ⟶ d'} {r₀ : a ⊗ b ⟶ d}
    (h : arrowMul F t φ ≫ F.map r = r₀ ≫ ψ) :
    F.map r ≫ inv ψ = δ F a' b' ≫ (s ⊗ₘ inv φ) ≫ r₀ := by
  rw [IsIso.comp_inv_eq, Category.assoc, Category.assoc, ← h, arrowMul, Category.assoc,
    tensorHom_comp_tensorHom_assoc, ht, IsIso.inv_hom_id, id_tensorHom_id, Category.id_comp,
    Functor.Monoidal.δ_μ_assoc]

end General

variable {k : Type u} [Field k] [CharZero k]

/-- Products of values restrict. -/
theorem arrowMul_comp_map_μ {Y Y₀ B B₀ : Prestack k} {f : Y₀ ⟶ Y} {p : Y ⟶ B} {p₀ : Y₀ ⟶ B₀}
    {b : B₀ ⟶ B} (w : f ≫ p = p₀ ≫ b) {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
    (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] (L U : 𝒱) :
    arrowMul (colourPullback f) (eqToHom (colourPullback_obj_comm w.symm (V.obj L)))
        (eqToHom (colourPullback_obj_comm w.symm (V.obj U))) ≫
          (colourPullback f).map (μ (V ⋙ colourPullback p) L U) =
      μ ((V ⋙ colourPullback b) ⋙ colourPullback p₀) L U ≫
        eqToHom (colourPullback_obj_comm w.symm (V.obj (L ⊗ U))) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_square w.symm
  have h := NatTrans.IsMonoidal.tensor (τ := e.hom) (V.obj L) (V.obj U)
  have h' := e.hom.naturality (μ V L U)
  rw [he, he] at h'
  rw [he, he, he, comp_μ, comp_μ, Category.assoc] at h
  dsimp only [Functor.comp_map, Functor.comp_obj] at h h'
  rw [arrowMul, comp_μ, comp_μ, comp_μ, Functor.map_comp, Category.assoc, Functor.map_comp,
    Category.assoc, Category.assoc]
  dsimp only [Functor.comp_map, Functor.comp_obj]
  rw [h', reassoc_of% h]

variable {X : Over (Spec (CommRingCat.of k))}

/-- **Products with integrals restrict** to products of the restrictions. -/
theorem map_multiplyIntegral_comp_restrictIntegral [IsProper X.hom] {T T₀ : Prestack k}
    {ι : Type u} [Fintype ι] {q : T₀ ⟶ T} {A : sheafColours T} {A₀ : sheafColours T₀}
    {t : (colourPullback q).obj A ⟶ A₀} {C C' : sheafColours (prod T (tuplesDeRham X ι))}
    {C₀ C₀' : sheafColours (prod T₀ (tuplesDeRham X ι))}
    {r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C'}
    {r₀ : (colourPullback (prod.fst T₀ (tuplesDeRham X ι))).obj A₀ ⊗ C₀ ⟶ C₀'}
    {s : (colourPullback (prod.map q (𝟙 _))).obj C ⟶ C₀}
    {s' : (colourPullback (prod.map q (𝟙 _))).obj C' ⟶ C₀'}
    (h : (colourPullback (prod.map q (𝟙 _))).map r ≫ s' =
      δ (colourPullback (prod.map q (𝟙 _))) _ _ ≫
        (eqToHom (colourPullback_obj_comm (prod.map_fst q (𝟙 _)) A) ≫
          (colourPullback (prod.fst T₀ (tuplesDeRham X ι))).map t ⊗ₘ s) ≫ r₀) :
    (colourPullback q).map (multiplyIntegral r) ≫ restrictIntegral q s' =
      (δ (colourPullback q) _ _ ≫ (t ⊗ₘ restrictIntegral q s)) ≫ multiplyIntegral r₀ := by
  have := quasicategory_dgAlgebra k
  obtain ⟨e, _, he⟩ := exists_colourPullback_square (prod.map_fst q (𝟙 (tuplesDeRham X ι)))
  have hu := isUniversalArrowTo_prodMap (isCoCartesianFamily_moduleFamilyProj k)
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X ι) q
      (isUniversalArrowTo_arrowMul_unit A C)
  rw [(pullbackSquare_hom_app (isCoCartesianFamily_moduleFamilyProj k)
    (prod.map_fst q (𝟙 (tuplesDeRham X ι))).symm _).choose_spec] at hu
  refine (hu _).1 ?_
  have key := map_arrowMul_comp_eq e.hom (t := t) (s := s) (s' := s')
    (arrowMul_unit_comp_multiplyIntegral r) (arrowMul_unit_comp_multiplyIntegral r₀)
    (by rw [he]; exact unit_comp_restrictIntegral s)
    (by rw [he]; exact unit_comp_restrictIntegral s') (by rw [he]; exact h)
  rw [he] at key
  exact key

variable {B B₀ : Prestack k} (x : point k ⟶ schemeDeRham X) (b : B₀ ⟶ B) {𝒱 𝒲 : Type*}
  [Category* 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B)

/-- The restriction of a value at `x` is the value in the restricted label. -/
theorem colourPullback_evaluationAt_obj (L : 𝒱) :
    (colourPullback (localSystemsMap X b)).obj
        ((colourPullback (evaluationAt x B)).obj (V.obj L)) =
      (colourPullback (evaluationAt x B₀)).obj ((V ⋙ colourPullback b).obj L) :=
  colourPullback_obj_comm (localSystemsMap_comp_evaluationAt x b) (V.obj L)

variable [MonoidalCategory 𝒱] [V.Monoidal] (E : 𝒲 ⥤ 𝒱) (L U : 𝒱) {n : ℕ} (W : Fin n → 𝒲)
  (P : sheafColours (pointTuples X n))

/-- Restriction of the factors of a word commutes with products with a value at `x`. -/
theorem arrowMul_restrictedFactors
    (h : (colourPullback (prod.fst (localSystems X B₀) (pointTuples X n))).obj
      ((colourPullback (evaluationAt x B₀)).obj ((V ⋙ colourPullback b).obj L)) =
        (restrictTuples X b n).obj ((colourPullback (prod.fst _ _)).obj
          ((colourPullback (evaluationAt x B)).obj (V.obj L)))) :
    arrowMul (restrictTuples X b n) (eqToHom h) (restrictedFactors x b V E U W P) ≫
        (restrictTuples X b n).map (multiplyFactors x V E L U W P).hom =
      (multiplyFactors x (V ⋙ colourPullback b) E L U W P).hom ≫
        restrictedFactors x b V E (L ⊗ U) W P := by
  have h₁ : arrowMul (restrictTuples X b n) (eqToHom
        (colourPullback_obj_comm (prodMap_comp_fixedPoint b x n).symm (V.obj L)))
      (restrictedValues x b V E U W) ≫ (restrictTuples X b n).map (multiplyValues x V E L U W).hom =
        (multiplyValues x (V ⋙ colourPullback b) E L U W).hom ≫
          restrictedValues x b V E (L ⊗ U) W :=
    arrowMul_arrowMul_comp_map (arrowMul_comp_map_μ (prodMap_comp_fixedPoint b x n) V L U) _
  have h₂ := arrowMul_arrowMul_comp_map h₁ (eqToHom (colourPullback_obj_of_comp
    ((prod.map_snd (localSystemsMap X b) (𝟙 (pointTuples X n))).trans (Category.comp_id _)) P))
  exact (arrowMul_comp_map_whiskerRight (eqToHom_comp_map (restrictTuples X b n) _
    (colourPullback_obj_of_comp rfl _).symm (colourPullback_obj_of_comp rfl _).symm _) _ _).trans
      ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

theorem map_multiplyFactors_comp_inv :
    (colourPullback (prod.map (localSystemsMap X b) (𝟙 _))).map
        (multiplyFactors x V E L U W P).hom ≫ inv (restrictedFactors x b V E (L ⊗ U) W P) =
      δ (colourPullback (prod.map (localSystemsMap X b) (𝟙 _))) _ _ ≫
        (eqToHom (colourPullback_obj_comm (prod.map_fst (localSystemsMap X b) (𝟙 (pointTuples X n)))
          ((colourPullback (evaluationAt x B)).obj (V.obj L))) ≫
            (colourPullback (prod.fst (localSystems X B₀)
              (tuplesDeRham X (ULift.{u} (Fin n))))).map
                (eqToHom (colourPullback_evaluationAt_obj x b V L)) ⊗ₘ
                  inv (restrictedFactors x b V E U W P)) ≫
                    (multiplyFactors x (V ⋙ colourPullback b) E L U W P).hom := by
  have h := colourPullback_evaluationAt_obj x b V L
  have h' := colourPullback_obj_comm (prod.map_fst (localSystemsMap X b) (𝟙 (pointTuples X n)))
    ((colourPullback (evaluationAt x B)).obj (V.obj L))
  have e := (h'.trans (congrArg (colourPullback (prod.fst _ _)).obj h)).symm
  exact map_comp_inv_of_arrowMul (eqToHom_comp_map_comp (colourPullback
    (prod.fst (localSystems X B₀) (tuplesDeRham X (ULift.{u} (Fin n))))) h' h e)
      (arrowMul_restrictedFactors x b V E L U W P e)

/-- **Products of words with values restrict.** -/
theorem restrictWord_multiplyWord [IsProper X.hom] :
    (colourPullback (localSystemsMap X b)).map (multiplyWord x V E L U W P).hom ≫
        (restrictWord x b V E (L ⊗ U) W P).hom =
      (δ (colourPullback (localSystemsMap X b)) _ _ ≫
        (eqToHom (colourPullback_evaluationAt_obj x b V L) ⊗ₘ
          (restrictWord x b V E U W P).hom)) ≫
            (multiplyWord x (V ⋙ colourPullback b) E L U W P).hom := by
  have h : (colourPullback (localSystemsMap X b)).map
      (multiplyIntegral (multiplyFactors x V E L U W P).hom) ≫ restrictIntegral _ _ =
    (δ (colourPullback (localSystemsMap X b)) _ _ ≫
      (eqToHom (colourPullback_evaluationAt_obj x b V L) ⊗ₘ restrictIntegral _ _)) ≫
        multiplyIntegral (multiplyFactors x (V ⋙ colourPullback b) E L U W P).hom :=
    map_multiplyIntegral_comp_restrictIntegral (map_multiplyFactors_comp_inv x b V E L U W P)
  exact h

end SatakeTheory.MainEquivalence

end
