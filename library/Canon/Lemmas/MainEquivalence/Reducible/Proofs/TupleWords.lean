import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelIntegrals
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TimesWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Words of labels are products of integrals

The value in a moving label at an entry of a tuple, with the value of a crystal there, maps to the
integral of the label with the crystal.  So the product of the value in a label at `x` with such
values maps to a product of integrals.  The adjoint is an isomorphism from a word to this product.

## Main definitions

* `SatakeTheory.MainEquivalence.entryWord`: the value at an entry, in the integral.
* `SatakeTheory.MainEquivalence.wordToProduct`: words map to products of integrals.

## Main results

* `SatakeTheory.MainEquivalence.isIso_wordToProduct`: words are products of integrals.
* `SatakeTheory.MainEquivalence.map_comp_wordToProduct`: they are so naturally.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

open SatakeTheory.Tori (entryPoint universalMap)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {m n : ℕ}

section Values

variable (j : Fin n)

omit [CharZero k] in
theorem universalValue_eq : prod.map (𝟙 (localSystems X B)) (entryPoint X ⟨j⟩) ≫ universalMap X B =
    universalValue X B j := rfl

theorem universalValue_obj (N : sheafColours B) : (colourPullback (universalValue X B j)).obj N =
    (colourPullback (prod.map (𝟙 (localSystems X B)) (entryPoint X ⟨j⟩))).obj
      ((colourPullback (universalMap X B)).obj N) :=
  colourPullback_obj_of_comp (universalValue_eq j) N

/-- The value of a map at a moving label at an entry. -/
abbrev entryValue {N N' : sheafColours B} {C : sheafColours (localSystems X B)} (h : N = N')
    (η : (colourPullback (universalMap X B)).obj N' ⟶ (colourPullback (prod.fst _ _)).obj C) :
    (colourPullback (universalValue X B j)).obj N ⟶ (colourPullback (prod.fst _ _)).obj C :=
  restrictHom (prod.map (𝟙 _) (entryPoint X (ULift.up j))) η
    ((universalValue_obj j N).trans (congrArg _ (congrArg _ h)))
      (prodMap_pullback_fst_obj (entryPoint X (ULift.up j)) C)

variable {j}

/-- A value at `x`, in two steps. -/
theorem restrictHom_entryValue {f : pointTuples X m ⟶ pointTuples X n}
    (h₀ : f ≫ entryPoint X ⟨j⟩ = toPoint _ ≫ x) {N N' : sheafColours B} (hN : N = N')
    {C : sheafColours (localSystems X B)}
    (η : (colourPullback (universalMap X B)).obj N' ⟶ (colourPullback (prod.fst _ _)).obj C)
    {M : sheafColours (prod (localSystems X B) (pointTuples X m))}
    (h : M = (colourPullback (prod.map (𝟙 (localSystems X B)) f)).obj
      ((colourPullback (universalValue X B j)).obj N))
    (h' : M = (colourPullback (prod.fst (localSystems X B) (pointTuples X m))).obj
      ((colourPullback (evaluationAt x B)).obj N')) :
    restrictHom (prod.map (𝟙 (localSystems X B)) f) (entryValue j hN η) h
        (prodMap_pullback_fst_obj f C) =
      eqToHom h' ≫ (colourPullback (prod.fst (localSystems X B) (pointTuples X m))).map
        (insertSheaf x η) := by
  have w : prod.map (𝟙 (localSystems X B)) f ≫ prod.map (𝟙 _) (entryPoint X ⟨j⟩) =
      prod.fst _ _ ≫ constantPoint _ x := by
    rw [prod.map_map, Category.id_comp, h₀]
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, Category.assoc, prod.lift_fst]
    · rw [prod.map_snd, Category.assoc, prod.lift_snd, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ x) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((Hom.points_proj _).trans (Hom.points_proj _).symm)))
  have h₁ : insertSheaf x η = restrictHom (constantPoint (localSystems X B) x) η
      (colourPullback_obj_of_comp (constantPoint_universalMap x B) N')
        ((colourPullback_obj_of_comp (prod.lift_fst _ _) C).symm.trans (colourPullback_id_obj C)) :=
    rfl
  have h₂ : eqToHom h' ≫ (colourPullback (prod.fst (localSystems X B) (pointTuples X m))).map
      (insertSheaf x η) = restrictHom (prod.fst _ _) (insertSheaf x η) h' rfl := by
    rw [restrictHom, eqToHom_refl, Category.comp_id]
  rw [h₂, h₁, restrictMap_restrictMap w, restrictMap_restrictMap rfl]

end Values

variable [IsProper X.hom] {𝒱 𝒲 : Type*} [Category* 𝒱] [Category* 𝒲] (V : 𝒱 ⥤ sheafColours B)
  (E : 𝒲 ⥤ 𝒱)

/-- The value in a moving label at an entry, with a crystal, in the integral. -/
def entryWord (j : Fin n) {J : 𝒲} (W : 𝒲 × sheafColours (schemeDeRham X)) (h : J = W.1) :
    (colourPullback (universalValue X B j)).obj (V.obj (E.obj J)) ⊗
      (colourPullback (prod.snd (localSystems X B) (pointTuples X n))).obj
        ((colourPullback (entryPoint X ⟨j⟩)).obj W.2) ⟶
      (colourPullback (prod.fst _ _)).obj ((labelIntegrals V E).obj W) :=
  pullTimes (entryPoint X (ULift.up j)) (toIntegral V E W.1 W.2) ((universalValue_obj j _).trans
    (congrArg _ (congrArg _ (congrArg V.obj (congrArg E.obj h))))) rfl

variable {V E}

/-- Maps of tuples restrict the entries. -/
theorem pullTimes_entryWord {f : pointTuples X m ⟶ pointTuples X n} {i : Fin m} {j : Fin n}
    (w : f ≫ entryPoint X ⟨j⟩ = entryPoint X ⟨i⟩) {J : 𝒲} (W : 𝒲 × sheafColours (schemeDeRham X))
    (hJ : J = W.1) (h h') :
    pullTimes f (entryWord V E j W hJ) h h' = entryWord V E i W hJ :=
  pullTimes_pullTimes w (toIntegral V E W.1 W.2) _ _ h h' _ _

/-- The value in a moving label without a crystal. -/
theorem tensorHom_comp_entryWord (j : Fin n) (J : 𝒲) {J' : 𝒲} (h : J' = J) :
    (𝟙 ((colourPullback (universalValue X B j)).obj (V.obj (E.obj J'))) ⊗ₘ
        (colourPullback (prod.snd (localSystems X B) (pointTuples X n))).map
          (ε (colourPullback (entryPoint X (ULift.up j))))) ≫ entryWord V E j (J, 𝟙_ _) h =
      withUnit (colourPullback (prod.snd (localSystems X B) (pointTuples X n)))
        (entryValue j (congrArg V.obj (congrArg E.obj h)) ((integralUnit X V E).app J)) := by
  have h₁ : toIntegral V E J (𝟙_ _) = withUnit
      (colourPullback (prod.snd (localSystems X B) (schemeDeRham X)))
        ((integralUnit X V E).app J) := (withUnit_ε _ _).symm
  have h₂ := restrictTimes_comp (pullSnd (localSystems X B) (entryPoint X (ULift.up j)))
    (pullFst _ _) (𝟙 _) (ε (colourPullback (entryPoint X (ULift.up j))))
      (eqToHom ((universalValue_obj j (V.obj (E.obj J'))).trans
        (congrArg _ (congrArg _ (congrArg V.obj (congrArg E.obj h)))))) (𝟙 _)
          (toIntegral V E J (𝟙_ _))
  refine h₂.symm.trans ?_
  rw [Category.comp_id, Category.id_comp, h₁]
  exact (restrictTimes_withUnit _ _ _ _).trans
    (congrArg (withUnit _) (eqToHom_comp_map_comp_pullFst_eq _ _))

/-- The values in moving labels at an entry are natural. -/
theorem map_comp_entryWord (j : Fin n) {w w' : 𝒲 × sheafColours (schemeDeRham X)} (v : w ⟶ w') :
    ((colourPullback (universalValue X B j)).map (V.map (E.map v.1)) ⊗ₘ
        (colourPullback (prod.snd (localSystems X B) (pointTuples X n))).map
          ((colourPullback (entryPoint X (ULift.up j))).map v.2)) ≫ entryWord V E j w' rfl =
      entryWord V E j w rfl ≫ (colourPullback (prod.fst _ _)).map ((labelIntegrals V E).map v) := by
  have h₁ : ((colourPullback (universalMap X B)).map (V.map (E.map v.1)) ⊗ₘ
      (colourPullback (prod.snd (localSystems X B) (schemeDeRham X))).map v.2) ≫
        toIntegral V E w'.1 w'.2 = toIntegral V E w.1 w.2 ≫
          (colourPullback (prod.fst _ _)).map ((labelIntegrals V E).map v) :=
    (integrateCurveAdjunction X (localSystems X B)).unit.naturality _
  have h₂ := colourPullback_map_eqToHom (universalValue_eq (X := X) (B := B) j) (V.map (E.map v.1))
  have h₃ := restrictTimes_comp (pullSnd (localSystems X B) (entryPoint X (ULift.up j)))
    (pullFst _ _) ((colourPullback (universalValue X B j)).map (V.map (E.map v.1)))
      ((colourPullback (entryPoint X (ULift.up j))).map v.2)
        (eqToHom (universalValue_obj j (V.obj (E.obj w'.1)))) (𝟙 _) (toIntegral V E w'.1 w'.2)
  have h₄ := restrictTimes_comp_map (pullSnd (localSystems X B) (entryPoint X (ULift.up j)))
    (pullFst _ _) (eqToHom (universalValue_obj j (V.obj (E.obj w.1)))) (𝟙 _)
      ((colourPullback (universalMap X B)).map (V.map (E.map v.1))) v.2 (toIntegral V E w'.1 w'.2)
  have h₅ := restrictTimes_map (pullSnd (localSystems X B) (entryPoint X (ULift.up j)))
    (pullFst _ _) (eqToHom (universalValue_obj j (V.obj (E.obj w.1)))) (𝟙 _)
      (toIntegral V E w.1 w.2) ((labelIntegrals V E).map v)
  rw [Category.comp_id, h₂] at h₃
  rw [Category.id_comp, h₁] at h₄
  exact h₃.symm.trans (h₄.trans h₅)

/-- The product of the values of crystals at the entries of a tuple. -/
abbrev entryCrystals (W : Fin n → 𝒲 × sheafColours (schemeDeRham X)) :
    sheafColours (pointTuples X n) :=
  𝟙_ _ ⊗ tensorTuple fun j => (colourPullback (entryPoint X ⟨j⟩)).obj (W j).2

variable (x V E) in
/-- The product of the value in a label at `x` with values in moving labels, with crystals, in the
product of their integrals. -/
def tupleWord (K : 𝒱) {L : Fin n → 𝒲} (W : Fin n → 𝒲 × sheafColours (schemeDeRham X))
    (h : ∀ j, L j = (W j).1) : (wordValues x V E n).obj (K, L) ⊗
      (colourPullback (prod.snd (localSystems X B) (pointTuples X n))).obj (entryCrystals W) ⟶
      (colourPullback (prod.fst _ _)).obj ((tupleProducts (V ⋙ colourPullback (evaluationAt x B))
        (labelIntegrals V E) n).obj (K, W)) :=
  timesWord (colourPullback (prod.snd (localSystems X B) (pointTuples X n)))
    (Φ := colourPullback (prod.fst (localSystems X B) (pointTuples X n)))
    (eqToHom (colourPullback_obj_of_comp (p := evaluationAt x B) rfl (V.obj K)))
      (fun j => entryWord V E j (W j) (h j))

variable (x V E) in
/-- Words map to products of integrals. -/
def wordToProduct (K : 𝒱) {L : Fin n → 𝒲} (W : Fin n → 𝒲 × sheafColours (schemeDeRham X))
    (h : ∀ j, L j = (W j).1) : (labelWords x V E n).obj ((K, L), entryCrystals W) ⟶
      (tupleProducts (V ⋙ colourPullback (evaluationAt x B)) (labelIntegrals V E) n).obj (K, W) :=
  ((integrateAdjunction X _ _).homEquiv _ _).symm (tupleWord x V E K W h)

/-- The product of the entries is universal. -/
theorem isTensorUniversal_tupleMap_entryWord {L : Fin n → 𝒲}
    (W : Fin n → 𝒲 × sheafColours (schemeDeRham X)) (h : ∀ j, L j = (W j).1) :
    IsTensorUniversal (colourPullback (prod.fst (localSystems X B) (pointTuples X n)))
      (tupleMap (colourPullback (prod.fst (localSystems X B) (pointTuples X n)))
        fun j => entryWord V E j (W j) (h j)) := by
  have : IsIso (prod.lift (prod.fst (localSystems X B) (pointTuples X n)) (prod.snd _ _)) := by
    rw [show prod.lift (prod.fst (localSystems X B) (pointTuples X n)) (prod.snd _ _) = 𝟙 _ from
      prod.hom_ext ((prod.lift_fst _ _).trans (Category.id_comp _).symm)
        ((prod.lift_snd _ _).trans (Category.id_comp _).symm)]
    infer_instance
  have hη (j) : (colourPullback (prod.fst (localSystems X B) (schemeDeRham X))).IsUniversalArrowTo
      (toIntegral V E (W j).1 (W j).2) :=
    (integrateCurveAdjunction X (localSystems X B)).isUniversalArrowTo_unit _
  have hz (j : Fin n) : prod.map (𝟙 (localSystems X B)) (entryPoint X (ULift.up j)) =
      prod.lift (prod.fst _ _) (prod.snd _ _ ≫ entryPoint X (ULift.up j)) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.map_fst, prod.lift_fst, Category.comp_id]
    · rw [prod.map_snd, prod.lift_snd]
  choose i hi using fun j => exists_iso_comp_eq_pullTimes (hz j) (toIntegral V E (W j).1 (W j).2)
    ((universalValue_obj j (V.obj (E.obj (L j)))).trans (congrArg _ (congrArg _ (congrArg V.obj
      (congrArg E.obj (h j)))))) rfl (colourPullback_obj_of_comp (prod.lift_fst _ _) _).symm
  have key := isTensorUniversal_tupleMap (p := prod.fst (localSystems X B) (pointTuples X n))
    (y := prod.snd _ _) hη i
  exact (congrArg (fun g => IsTensorUniversal _ (tupleMap _ g)) (funext hi)).mp key

variable (x V E) in
/-- **Words are products of integrals.** -/
instance isIso_wordToProduct (K : 𝒱) {L : Fin n → 𝒲}
    (W : Fin n → 𝒲 × sheafColours (schemeDeRham X)) (h : ∀ j, L j = (W j).1) :
    IsIso (wordToProduct x V E K W h) :=
  ((integrateAdjunction X _ _).isUniversalArrowTo_iff _).1
    (isTensorUniversal_timesWord (colourPullback (prod.snd (localSystems X B) (pointTuples X n)))
      (Φ := colourPullback (prod.fst (localSystems X B) (pointTuples X n))) _
      (isTensorUniversal_tupleMap_entryWord W h)).isUniversalArrowTo

/-- Words map to products of integrals naturally. -/
theorem map_comp_wordToProduct {K K' : 𝒱} (f : K ⟶ K')
    {W W' : Fin n → 𝒲 × sheafColours (schemeDeRham X)} (v : ∀ j, W j ⟶ W' j) :
    (labelWords x V E n).map (Prod.mkHom (Prod.mkHom f fun j => (v j).1) (𝟙_ _ ◁ tensorTupleMap
        fun j => (colourPullback (entryPoint X (ULift.up j))).map (v j).2)) ≫
          wordToProduct x V E K' W' (fun _ => rfl) =
      wordToProduct x V E K W (fun _ => rfl) ≫ (tupleProducts (V ⋙ colourPullback
        (evaluationAt x B)) (labelIntegrals V E) n).map (Prod.mkHom f v) := by
  have h₁ := timesWord_naturality (colourPullback (prod.snd (localSystems X B) (pointTuples X n)))
    (Φ := colourPullback (prod.fst (localSystems X B) (pointTuples X n)))
    (colourPullback_map_eqToHom (f := prod.fst (localSystems X B) (pointTuples X n))
      (g := evaluationAt x B) rfl (V.map f)) fun j => map_comp_entryWord (V := V) (E := E) j (v j)
  let a := integrateAdjunction X (localSystems X B) (ULift.{u} (Fin n))
  exact (a.homEquiv_naturality_left_symm _ _).symm.trans
    ((congrArg (a.homEquiv _ _).symm h₁).trans (a.homEquiv_naturality_right_symm _ _))

end SatakeTheory.MainEquivalence

end
