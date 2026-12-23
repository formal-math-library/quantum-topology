import Canon.Lemmas.CategoryTheory.Monoidal.ActedArrow
import Canon.Lemmas.MainEquivalence.Kunneth.FieldSums

/-!
# Maps between exterior products

Let `p : C ⥤ Z` and `w : Q ⥤ Z` be monoidal functors that agree on a category `P` with monoidal
functors `S` to `C` and `A` to `Q`.  The exterior product of `U : C` and `K : Q` is `p U ⊗ w K`.
Maps between exterior products are sums of exterior products of maps in one way if maps from `K` to
`L` are those to an object `E` of `P` and maps between the exterior products are those from `U` to
`N ⊗ S E`.

## Main definitions and results

* `MainEquivalence.squareHom`: arrows out of tensor products with objects of `P`.
* `MainEquivalence.bijective_exteriorSum`: maps between exterior products.
-/

noncomputable section

open CategoryTheory Category Limits Function MonoidalCategory Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace MainEquivalence

variable {P C Q Z : Type*} [Category* P] [Category* C] [Category* Q] [Category* Z]
  [MonoidalCategory P] [MonoidalCategory C] [MonoidalCategory Q] [MonoidalCategory Z]
  {S : P ⥤ C} {p : C ⥤ Z} {A : P ⥤ Q} {w : Q ⥤ Z} [S.Monoidal] [p.Monoidal] [A.Monoidal]
  [w.Monoidal] (e : S ⋙ p ≅ A ⋙ w)

/-- The image of an arrow out of a tensor product with an object of `P`. -/
def squareHom {E : P} {K L : Q} (θ : A.obj E ⊗ K ⟶ L) :
    p.obj (S.obj E) ⊗ w.obj K ⟶ w.obj L :=
  e.hom.app E ▷ w.obj K ≫ μ w _ K ≫ w.map θ

/-- The unit of `P` acts on images by an isomorphism. -/
def squareUnit (K : Q) : w.obj K ≅ w.obj K :=
  (λ_ (w.obj K)).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso (S ⋙ p)) (w.obj K) ≪≫
    whiskerRightIso (e.app (𝟙_ P)) (w.obj K) ≪≫ Functor.Monoidal.μIso w _ K ≪≫
      w.mapIso (whiskerRightIso (Functor.Monoidal.εIso A).symm K ≪≫ λ_ K)

omit [MonoidalCategory P] [MonoidalCategory C] [S.Monoidal] [p.Monoidal] [A.Monoidal] in
theorem map_whiskerRight_squareHom {E E' : P} (x : E ⟶ E') {K L : Q} (θ : A.obj E' ⊗ K ⟶ L) :
    p.map (S.map x) ▷ w.obj K ≫ squareHom e θ = squareHom e (A.map x ▷ K ≫ θ) := by
  have h := e.hom.naturality x
  dsimp only [Functor.comp_map] at h
  rw [squareHom, squareHom, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    μ_natural_left_assoc, w.map_comp]

theorem squareHom_unit {K L : Q} (φ : A.obj (𝟙_ P) ⊗ K ⟶ L) :
    squareHom e φ = η (S ⋙ p) ▷ w.obj K ≫ (λ_ (w.obj K)).hom ≫ (squareUnit e K).hom ≫
      w.map ((λ_ K).inv ≫ ε A ▷ K ≫ φ) := by
  simp only [squareHom, squareUnit, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Iso.app_hom,
    Functor.Monoidal.εIso_inv, Iso.hom_inv_id_assoc, Category.assoc, ← Functor.map_comp]
  rw [← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
    Category.id_comp, ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight,
    Category.id_comp]

theorem map_comp_tensorArrow_squareHom {E : P} {K L : Q} (θ : A.obj E ⊗ K ⟶ L) {U N : C}
    (f : U ⟶ N ⊗ S.obj (𝟙_ P)) (x : 𝟙_ P ⟶ E) :
    p.map (f ≫ N ◁ S.map x) ▷ w.obj K ≫ tensorArrow p N (squareHom e θ) =
      p.obj U ◁ (squareUnit e K).hom ≫ p.map (f ≫ N ◁ η S ≫ (ρ_ N).hom) ▷ w.obj K ≫
        p.obj N ◁ w.map ((λ_ K).inv ≫ ε A ▷ K ≫ A.map x ▷ K ≫ θ) := by
  have h₁ : p.map (f ≫ N ◁ S.map x) ▷ w.obj K ≫ tensorArrow p N (squareHom e θ) =
      p.map f ▷ w.obj K ≫ tensorArrow p N (squareHom e (A.map x ▷ K ≫ θ)) := by
    rw [← map_whiskerRight_squareHom, tensorArrow, tensorArrow, p.map_comp, comp_whiskerRight,
      assoc, ← comp_whiskerRight_assoc (p.map (N ◁ S.map x)), ← δ_natural_right,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc, whiskerLeft_comp]
  have h₂ : δ p N (S.obj (𝟙_ P)) ▷ w.obj K ≫ (α_ _ _ _).hom ≫ p.obj N ◁ (η (S ⋙ p) ▷ w.obj K ≫
      (λ_ (w.obj K)).hom) = p.map (N ◁ η S ≫ (ρ_ N).hom) ▷ w.obj K := by
    simp only [comp_η, comp_whiskerRight, assoc, whiskerLeft_comp, Functor.map_comp,
      Functor.Monoidal.map_rightUnitor]
    rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, δ_natural_right,
      comp_whiskerRight_assoc, ← associator_naturality_middle_assoc, triangle]
  rw [h₁, squareHom_unit, tensorArrow]
  simp only [whiskerLeft_comp] at h₂ ⊢
  rw [reassoc_of% h₂, whisker_exchange_assoc]
  simp only [p.map_comp, comp_whiskerRight, assoc]

variable [Preadditive P] [Preadditive C] [Preadditive Q] [Preadditive Z] [MonoidalPreadditive C]
  [MonoidalPreadditive Q] [MonoidalPreadditive Z] [S.Additive] [p.Additive] [A.Additive]
  [w.Additive]

/-- **Maps between exterior products** are sums of exterior products of maps in one way. -/
theorem bijective_exteriorSum {E : P} {K L : Q} {θ : A.obj E ⊗ K ⟶ L} {U N : C} {I : Type*}
    {f : I → (U ⟶ N ⊗ S.obj (𝟙_ P))} (hf : Bijective (imageSum (S ⋙ tensorLeft N) f E))
    (hθ : Bijective fun x : 𝟙_ P ⟶ E => A.map x ▷ K ≫ θ)
    (hN : Bijective fun φ : U ⟶ N ⊗ S.obj E =>
      p.map φ ▷ w.obj K ≫ tensorArrow p N (squareHom e θ)) :
    Bijective (imageSum (w ⋙ tensorLeft (p.obj N))
      (fun i => p.map (f i ≫ N ◁ η S ≫ (ρ_ N).hom) ▷ w.obj K) L) := by
  let t : (𝟙_ P ⟶ E) ≃+ (K ⟶ L) :=
    { Equiv.ofBijective _ (((λ_ K).symm ≪≫
        whiskerRightIso (Functor.Monoidal.εIso A) K).symm.homFromEquiv.bijective.comp hθ) with
      map_add' := fun x y => by
        simp [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
          Preadditive.comp_add] }
  let u : p.obj U ⊗ w.obj K ≅ p.obj U ⊗ w.obj K := whiskerLeftIso _ (squareUnit e K)
  refine (Bijective.of_comp_iff _ (Finsupp.mapRange.addEquiv t).bijective).1
    ((Bijective.of_comp_iff' u.symm.homFromEquiv.bijective _).1
      ((congrArg Bijective (funext fun g => ?_)).mp (hN.comp hf)))
  induction g using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [comp_apply, map_add, Functor.map_add, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Iso.homFromEquiv_apply, Preadditive.comp_add] at ha hb ⊢
    rw [ha, hb]
  | single i x =>
    have h : Finsupp.mapRange.addEquiv t (.single i x) = .single i (t x) :=
      Finsupp.mapRange_single (hf := t.map_zero)
    rw [comp_apply, comp_apply, comp_apply, h, imageSum_single, imageSum_single]
    refine (map_comp_tensorArrow_squareHom e θ (f i) x).trans ?_
    simp [u, t]

end MainEquivalence
