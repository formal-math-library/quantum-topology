import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PowersOrthogonal
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CurveIntegrals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# Base change for integrals of values of local systems

The integral over the curve of the products of the values of two families of local systems has an
inverse image along a map of the bases.  If the families there come from local systems with other
values, this is the integral for those, and the fibres at a point of the curve map to it in the same
way.

## Main results

* `SatakeTheory.sheaves_iso`: pullbacks along composites, for sheaves.
* `SatakeTheory.MainEquivalence.exists_insertValues_eq`: base change.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace SatakeTheory

section Strict

open InfinityCat InfinityCat.Operators SymmetricMonoidalInfinityCategory

private theorem exists_iso_ofStrict {ℬ : Type*} [Category* ℬ]
    {T : ℬ → SymmetricMonoidalInfinityCategory.{u}}
    {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
    {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
    (hF' : ∀ {X Y Z : ℬ} (f : X ⟶ Y) (g : Y ⟶ Z), F (f ≫ g) = F g ≫ F f) {X Y Z : ℬ} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (A : Colours (isOperatorCategory_homotopyIndex (T Z))) :
    ∃ p, ((PullbackComp.ofStrict T F hF hF').iso w A).hom = eqToHom p :=
  exists_colourMapComp_app (hF g) (hF f) (hF h) ((hF' f g).symm.trans (congrArg F w)) A

end Strict

section Pull

variable {ℬ : Type*} [Category* ℬ] {𝒞 : ℬ → Type*} [∀ X, Category* (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull) {P Q B' B : ℬ}

/-- The pullback of a map from a twofold pullback. -/
theorem PullbackComp.pullHom_inv_comp_map {s : P ⟶ Q} {g : Q ⟶ B'} {m : P ⟶ B'} {v : B' ⟶ B}
    {n : P ⟶ B} (w : s ≫ g = m) (r : s ≫ g ≫ v = n) (e : m ≫ v = n) {V : 𝒞 B} {W : 𝒞 B'}
    (a : (pull v).obj V ⟶ W) : κ.pullHom r w ((κ.iso rfl V).inv ≫ (pull g).map a) =
      (κ.iso e V).inv ≫ (pull m).map a := by
  rw [pullHom, Functor.map_comp, Category.assoc, κ.naturality, κ.map_inv_iso_assoc rfl r w e,
    Iso.inv_hom_id_assoc]

end Pull

variable {k : Type u} [Field k] [CharZero k]

/-- The isomorphisms of pullbacks of sheaves along composites are identifications of objects. -/
theorem sheaves_iso {X Y Z : Prestack k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (w : f ≫ g = h)
    (A : sheafColours Z) : (PullbackComp.sheaves k).iso w A =
      eqToIso (MainEquivalence.colourPullback_obj_of_comp w A).symm := by
  obtain ⟨p, hp⟩ := exists_iso_ofStrict Prestack.pullback_comp w A
  exact Iso.ext hp

namespace MainEquivalence

section Formal

variable {𝒞 𝒟 : Type*} [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟]
  (F : 𝒞 ⥤ 𝒟) [F.Monoidal] {A A' M N : 𝒞} {a a' m b b' p p' : 𝒟}

/-- The image of a map from a product, from its form between isomorphic objects. -/
theorem map_comp_eq_of_conjugate (y : A ⊗ A' ⟶ M) (e : M ⟶ N) {i : F.obj A ≅ a}
    {i' : F.obj A' ≅ a'} {j : F.obj M ⟶ m} {q : m ⟶ p} {e' : p ⟶ p'} {t : a ⟶ b} {t' : a' ⟶ b'}
    {y' : b ⊗ b' ⟶ p} {c : F.obj N ⟶ p'}
    (h : ((i.inv ⊗ₘ i'.inv) ≫ μ F _ _ ≫ F.map y ≫ j) ≫ q = (t ⊗ₘ t') ≫ y')
    (hc : j ≫ q ≫ e' = F.map e ≫ c) :
    δ F _ _ ≫ ((i.hom ≫ t) ⊗ₘ (i'.hom ≫ t')) ≫ y' ≫ e' = F.map (y ≫ e) ≫ c := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, ← reassoc_of% h, F.map_comp, Category.assoc,
    ← hc, tensorHom_comp_tensorHom_assoc]
  simp

end Formal

variable {X : Over (Spec (CommRingCat.of k))} {B B' T P : Prestack k}

omit [CharZero k] in
/-- The values of the inverse image of a family. -/
theorem prodMap_familyValue (w : P ⟶ T) (τ : T ⟶ localSystems X B) :
    prod.map w (𝟙 _) ≫ familyValue τ = familyValue (w ≫ τ) := by
  rw [familyValue, familyValue, ← Category.assoc, prodMap_comp_prodMap, Category.comp_id]

omit [CharZero k] in
/-- The values of the family of a map of values. -/
theorem familyValue_localSystemsMap (v : B' ⟶ B) (τ : T ⟶ localSystems X B') :
    familyValue (τ ≫ localSystemsMap X v) = familyValue τ ≫ v := by
  rw [← prodMap_familyValue, familyValue, Category.assoc,
    ← Tori.prodMap_localSystemsMap_universal]

variable (x : point k ⟶ schemeDeRham X)

/-- The values at `x` in the integral, as the restriction of the universal map. -/
theorem insertValues_eq {τ : T ⟶ localSystems X B} {τ' : T ⟶ localSystems X B'}
    {V : sheafColours B} {V' : sheafColours B'} {C : sheafColours T}
    (η : (colourPullback (familyValue τ)).obj V ⊗ (colourPullback (familyValue τ')).obj V' ⟶
      (colourPullback (prod.fst _ _)).obj C) :
    insertValues x η = (PullbackComp.sheaves k).pullMul (constantPoint_familyValue x τ)
      (constantPoint_familyValue x τ') (prod.lift_fst _ _) η ≫
        eqToHom (colourPullback_id_obj C) := by
  simp only [insertValues, insertPoint, PullbackComp.pullMul, sheaves_iso, eqToIso.inv,
    eqToIso.hom, Category.assoc, eqToHom_trans]

variable [IsProper X.hom]

/-- **Base change for integrals over a proper scheme.** -/
theorem isUniversalArrowTo_prodMap_fst (w : P ⟶ T) {F : sheafColours (prod T (schemeDeRham X))}
    {C : sheafColours T} {ζ : F ⟶ (colourPullback (prod.fst _ _)).obj C}
    (hζ : (colourPullback (prod.fst _ _)).IsUniversalArrowTo ζ) :
    (colourPullback (prod.fst P (schemeDeRham X))).IsUniversalArrowTo
      (N := (colourPullback w).obj C) ((colourPullback (prod.map w (𝟙 _))).map ζ ≫
        eqToHom (colourPullback_obj_eq (prod.map_fst w (𝟙 _)) C)) := by
  have := quasicategory_dgAlgebra k
  have hX : IsUniversallyLeftAdjointable (prod.fst T (schemeDeRham X)) :=
    isUniversallyLeftAdjointable_prodFst_algebraPoints X T
  have h := isUniversalArrowTo_prodMap (isCoCartesianFamily_moduleFamilyProj k) hX w hζ
  rwa [(pullbackSquare_hom_app (isCoCartesianFamily_moduleFamilyProj k)
    (prod.map_fst w (𝟙 (schemeDeRham X))).symm C).choose_spec] at h

variable {v : B' ⟶ B}

/-- **Base change for integrals of values**, with the values at a point. -/
theorem exists_insertValues_eq {τ τ' : T ⟶ localSystems X B} {w : P ⟶ T}
    {ρ ρ' : P ⟶ localSystems X B'} (h : w ≫ τ = ρ ≫ localSystemsMap X v)
    (h' : w ≫ τ' = ρ' ≫ localSystemsMap X v) {V V' : sheafColours B} {C : sheafColours T}
    {ζ : (colourPullback (familyValue τ)).obj V ⊗ (colourPullback (familyValue τ')).obj V' ⟶
      (colourPullback (prod.fst _ _)).obj C}
    (hζ : (colourPullback (prod.fst _ _)).IsUniversalArrowTo ζ) {W W' : sheafColours B'}
    {C' : sheafColours P}
    {ζ' : (colourPullback (familyValue ρ)).obj W ⊗ (colourPullback (familyValue ρ')).obj W' ⟶
      (colourPullback (prod.fst _ _)).obj C'}
    (hζ' : (colourPullback (prod.fst _ _)).IsUniversalArrowTo ζ')
    (a : (colourPullback v).obj V ≅ W) (a' : (colourPullback v).obj V' ≅ W') :
    ∃ (c : (colourPullback w).obj C ≅ C') (h₁ : _) (h₂ : _), δ (colourPullback w) _ _ ≫
      ((eqToHom h₁ ≫ (colourPullback (ρ ≫ evaluationAt x B')).map a.hom) ⊗ₘ
        (eqToHom h₂ ≫ (colourPullback (ρ' ≫ evaluationAt x B')).map a'.hom)) ≫
          insertValues x ζ' = (colourPullback w).map (insertValues x ζ) ≫ c.hom := by
  let κ := PullbackComp.sheaves k
  have ha : prod.map w (𝟙 (schemeDeRham X)) ≫ familyValue τ = familyValue ρ ≫ v := by
    rw [prodMap_familyValue, h, familyValue_localSystemsMap]
  have ha' : prod.map w (𝟙 (schemeDeRham X)) ≫ familyValue τ' = familyValue ρ' ≫ v := by
    rw [prodMap_familyValue, h', familyValue_localSystemsMap]
  have hp := prod.map_fst w (𝟙 (schemeDeRham X))
  let t := (κ.iso rfl V).inv ≫ (colourPullback (familyValue ρ)).map a.hom
  let t' := (κ.iso rfl V').inv ≫ (colourPullback (familyValue ρ')).map a'.hom
  have hu : (colourPullback (prod.fst P (schemeDeRham X))).IsUniversalArrowTo
      (κ.pullMul ha ha' hp ζ ≫ (κ.iso rfl C).inv) := by
    have h₀ : κ.pullMul ha ha' hp ζ ≫ (κ.iso rfl C).inv =
        (((κ.iso ha V).inv ⊗ₘ (κ.iso ha' V').inv) ≫ μ (colourPullback (prod.map w (𝟙 _))) _ _) ≫
          (colourPullback (prod.map w (𝟙 _))).map ζ ≫ eqToHom (colourPullback_obj_eq hp C) := by
      simp only [κ, PullbackComp.pullMul, sheaves_iso, eqToIso.hom, eqToIso.inv, Category.assoc,
        eqToHom_trans]
    rw [h₀]
    exact (Functor.IsUniversalArrowTo.precomp_iff _ _).2 (isUniversalArrowTo_prodMap_fst w hζ)
  have hu' : (colourPullback (prod.fst P (schemeDeRham X))).IsUniversalArrowTo
      ((t ⊗ₘ t') ≫ ζ') := (Functor.IsUniversalArrowTo.precomp_iff _ _).2 hζ'
  obtain ⟨c, hc⟩ := (hu C').2 ((t ⊗ₘ t') ≫ ζ')
  obtain ⟨d, hd⟩ := (hu' _).2 (κ.pullMul ha ha' hp ζ ≫ (κ.iso rfl C).inv)
  dsimp only at hc hd
  have hcd : c ≫ d = 𝟙 _ := (hu _).1 (by
    dsimp only
    rw [Functor.map_comp, ← Category.assoc, hc, hd, CategoryTheory.Functor.map_id,
      Category.comp_id])
  have hdc : d ≫ c = 𝟙 _ := (hu' _).1 (by
    dsimp only
    rw [Functor.map_comp, ← Category.assoc, hd, hc, CategoryTheory.Functor.map_id,
      Category.comp_id])
  have r : constantPoint P x ≫ familyValue ρ ≫ v = (ρ ≫ evaluationAt x B') ≫ v := by
    rw [← Category.assoc, constantPoint_familyValue]
  have r' : constantPoint P x ≫ familyValue ρ' ≫ v = (ρ' ≫ evaluationAt x B') ≫ v := by
    rw [← Category.assoc, constantPoint_familyValue]
  have hs := prod.lift_fst (𝟙 P) (toPoint P ≫ x)
  have key := congrArg (κ.pullMul r r' hs) ((Category.assoc _ _ _).symm.trans hc)
  have q : prod.lift (𝟙 P) (toPoint P ≫ x) ≫ prod.fst P (schemeDeRham X) ≫ w = w := by
    rw [← Category.assoc, hs, Category.id_comp]
  have l : w ≫ τ ≫ evaluationAt x B = (ρ ≫ evaluationAt x B') ≫ v := by
    rw [← r, ← ha, ← constantPoint_familyValue, ← Category.assoc, ← constantPoint_map,
      Category.assoc]
  have l' : w ≫ τ' ≫ evaluationAt x B = (ρ' ≫ evaluationAt x B') ≫ v := by
    rw [← r', ← ha', ← constantPoint_familyValue, ← Category.assoc, ← constantPoint_map,
      Category.assoc]
  rw [κ.tensor_comp_pullMul (constantPoint_familyValue x ρ) (constantPoint_familyValue x ρ'),
    κ.pullMul_comp r r' q hs,
    κ.pullMul_square ha ha' hp r r' q (constantPoint_familyValue x τ)
      (constantPoint_familyValue x τ') (prod.lift_fst (𝟙 T) (toPoint T ≫ x)) l l'
      (Category.comp_id w) (constantPoint_map x w)] at key
  have ht : ∃ h₁, (κ.iso l V).hom ≫ κ.pullHom r (constantPoint_familyValue x ρ) t =
      eqToHom h₁ ≫ (colourPullback (ρ ≫ evaluationAt x B')).map a.hom := by
    rw [κ.pullHom_inv_comp_map _ r rfl, sheaves_iso, sheaves_iso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans_assoc]
    exact ⟨_, rfl⟩
  have ht' : ∃ h₂, (κ.iso l' V').hom ≫ κ.pullHom r' (constantPoint_familyValue x ρ') t' =
      eqToHom h₂ ≫ (colourPullback (ρ' ≫ evaluationAt x B')).map a'.hom := by
    rw [κ.pullHom_inv_comp_map _ r' rfl, sheaves_iso, sheaves_iso, eqToIso.hom, eqToIso.inv,
      eqToHom_trans_assoc]
    exact ⟨_, rfl⟩
  have hc' : (κ.iso (Category.comp_id w) C).hom ≫ κ.pullHom q hs
      ((κ.iso rfl C).inv ≫ (colourPullback (prod.fst P (schemeDeRham X))).map c) ≫
        eqToHom (colourPullback_id_obj C') =
      (colourPullback w).map (eqToHom (colourPullback_id_obj C)) ≫ c := by
    obtain ⟨e, -, he⟩ := exists_colourPullback_id hs
    have n := e.hom.naturality c
    rw [he, he] at n
    simp only [κ, PullbackComp.pullHom, sheaves_iso, eqToIso.hom, eqToIso.inv, Functor.map_comp,
      eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    refine (congrArg (_ ≫ ·) n).trans ?_
    rw [eqToHom_trans_assoc]
    rfl
  obtain ⟨h₁, ht⟩ := ht
  obtain ⟨h₂, ht'⟩ := ht'
  refine ⟨⟨c, d, hcd, hdc⟩, h₁, h₂, ?_⟩
  rw [insertValues_eq, insertValues_eq, ← ht, ← ht']
  exact map_comp_eq_of_conjugate (colourPullback w) _ _ key hc'

end MainEquivalence

end SatakeTheory

end
