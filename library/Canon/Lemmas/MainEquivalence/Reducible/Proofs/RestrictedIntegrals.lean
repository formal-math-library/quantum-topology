import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.PullbackSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Restriction of integrals

Integrals over the tuples of points of a proper curve restrict to the integrals of the restrictions.
So a map from the restriction of a sheaf on a product with the tuples gives a map from the
restriction of its integral, and this is natural for all maps of integrals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.restrictIntegral`: the map.
* `SatakeTheory.MainEquivalence.integralMap_comp_restrictIntegral`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

private theorem map_map_comp_eqToHom {𝒜 𝒜' ℬ 𝒞 : Type*} [Category* 𝒜] [Category* 𝒜'] [Category* ℬ]
    [Category* 𝒞] {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒞} {F' : 𝒜 ⥤ 𝒜'} {G' : 𝒜' ⥤ 𝒞} (h : F ⋙ G = F' ⋙ G')
    {A B : 𝒜} (a : A ⟶ B) (e : G.obj (F.obj A) = G'.obj (F'.obj A))
    (e' : G.obj (F.obj B) = G'.obj (F'.obj B)) :
    G.map (F.map a) ≫ eqToHom e' = eqToHom e ≫ G'.map (F'.map a) :=
  map_comp_eqToHom h a e e'

/-- Maps that agree after a universal arrow, in a prism of functors. -/
private theorem comp_eq_of_prism {𝒯 𝒯₀ 𝒜 𝒜' 𝒜₀ 𝒜₀' : Type*} [Category* 𝒯] [Category* 𝒯₀]
    [Category* 𝒜] [Category* 𝒜'] [Category* 𝒜₀] [Category* 𝒜₀'] {p : 𝒯 ⥤ 𝒜} {p' : 𝒯 ⥤ 𝒜'}
    {p₀ : 𝒯₀ ⥤ 𝒜₀} {p₀' : 𝒯₀ ⥤ 𝒜₀'} {F : 𝒜' ⥤ 𝒜} {F₀ : 𝒜₀' ⥤ 𝒜₀} {Q : 𝒯 ⥤ 𝒯₀} {R : 𝒜 ⥤ 𝒜₀}
    {R' : 𝒜' ⥤ 𝒜₀'} (h₂ : p₀' ⋙ F₀ = p₀) (h₃ : p ⋙ R = Q ⋙ p₀) (h₅ : F ⋙ R = R' ⋙ F₀) {A : 𝒜}
    {A' : 𝒜'} {A₀ : 𝒜₀} {A₀' : 𝒜₀'} {M M' : 𝒯} {M₀ M₀' : 𝒯₀} {η : A ⟶ p.obj M}
    {η' : A' ⟶ p'.obj M'} {η₀ : A₀ ⟶ p₀.obj M₀} {η₀' : A₀' ⟶ p₀'.obj M₀'} {φ : A ⟶ F.obj A'}
    {φ₀ : A₀ ⟶ F₀.obj A₀'} {r : R.obj A ⟶ A₀} {r' : R'.obj A' ⟶ A₀'} {m : M ⟶ M'} {m₀ : M₀ ⟶ M₀'}
    {s : Q.obj M ⟶ M₀} {s' : Q.obj M' ⟶ M₀'}
    (e₁ : F.obj (p'.obj M') = p.obj M') (hm : η ≫ p.map m = φ ≫ F.map η' ≫ eqToHom e₁)
    (e₂ : F₀.obj (p₀'.obj M₀') = p₀.obj M₀') (hm₀ : η₀ ≫ p₀.map m₀ = φ₀ ≫ F₀.map η₀' ≫ eqToHom e₂)
    (e₃ : R.obj (p.obj M) = p₀.obj (Q.obj M)) (hs : R.map η ≫ eqToHom e₃ ≫ p₀.map s = r ≫ η₀)
    (e₄ : R'.obj (p'.obj M') = p₀'.obj (Q.obj M'))
    (hs' : R'.map η' ≫ eqToHom e₄ ≫ p₀'.map s' = r' ≫ η₀')
    (e₅ : R.obj (F.obj A') = F₀.obj (R'.obj A')) (h : R.map φ ≫ eqToHom e₅ ≫ F₀.map r' = r ≫ φ₀) :
    (R.map η ≫ eqToHom e₃) ≫ p₀.map (Q.map m ≫ s') = (R.map η ≫ eqToHom e₃) ≫ p₀.map (s ≫ m₀) := by
  have h₆ := map_comp_eqToHom h₃ m e₃ (Functor.congr_obj h₃ M')
  have h₇ := map_comp_eqToHom h₅ η' e₅ (Functor.congr_obj h₅ _)
  have h₈ := map_comp_eqToHom h₂ s' (Functor.congr_obj h₂ _) e₂
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₆ h₇ h₈
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% hs, hm₀,
    ← reassoc_of% h, ← Functor.map_comp_assoc, ← hs', ← reassoc_of% h₆, ← Functor.map_comp_assoc,
    hm]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map, h₈, ← reassoc_of% h₇,
    eqToHom_trans_assoc]

/-- Pullbacks along the sides of a square agree on objects. -/
theorem colourPullback_obj_comm {k : Type u} [Field k] [CharZero k] {Y Y' Z Z' : Prestack k}
    {f : Y ⟶ Y'} {g : Y' ⟶ Z} {f' : Y ⟶ Z'} {g' : Z' ⟶ Z} (w : f ≫ g = f' ≫ g')
    (A : sheafColours Z) : (colourPullback f).obj ((colourPullback g).obj A) =
      (colourPullback f').obj ((colourPullback g').obj A) :=
  colourPullback_obj_eq w A

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T T₀ : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ] (q : T₀ ⟶ T)

theorem unit_comp_integralMap {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι}
    {A : sheafColours (prod T (tuplesDeRham X κ))} {A' : sheafColours (prod T (tuplesDeRham X ι))}
    (φ : A ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A') :
    (integrateAdjunction X T κ).unit.app A ≫
      (colourPullback (prod.fst T (tuplesDeRham X κ))).map (integralMap f φ) =
        φ ≫ (colourPullback (prod.map (𝟙 T) f)).map ((integrateAdjunction X T ι).unit.app A') ≫
          eqToHom (colourPullback_obj_of_comp (prodMap_id_fst T f) _).symm :=
  ((integrateAdjunction X T κ).homEquiv_unit _ _ _).symm.trans
    (((integrateAdjunction X T κ).homEquiv _ _).apply_symm_apply _)

/-- **Integrals restrict to integrals.** -/
theorem isUniversalArrowTo_restrict (A : sheafColours (prod T (tuplesDeRham X ι))) :
    (colourPullback (prod.fst T₀ (tuplesDeRham X ι))).IsUniversalArrowTo
      (N := (colourPullback q).obj ((integrate X T ι).obj A))
        ((colourPullback (prod.map q (𝟙 _))).map ((integrateAdjunction X T ι).unit.app A) ≫
          eqToHom (colourPullback_obj_comm (prod.map_fst q (𝟙 _)) _)) := by
  have := quasicategory_dgAlgebra k
  have h := isUniversalArrowTo_prodMap (isCoCartesianFamily_moduleFamilyProj k)
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X ι) q
      (m := (integrateAdjunction X T ι).unit.app A)
        fun N => ((integrateAdjunction X T ι).homEquiv A N).bijective
  rwa [(pullbackSquare_hom_app (isCoCartesianFamily_moduleFamilyProj k)
    (prod.map_fst q (𝟙 (tuplesDeRham X ι))).symm _).choose_spec] at h

/-- A map from the restriction of a sheaf gives **a map from the restriction of its integral**. -/
def restrictIntegral {A : sheafColours (prod T (tuplesDeRham X ι))}
    {A₀ : sheafColours (prod T₀ (tuplesDeRham X ι))}
    (r : (colourPullback (prod.map q (𝟙 _))).obj A ⟶ A₀) :
    (colourPullback q).obj ((integrate X T ι).obj A) ⟶ (integrate X T₀ ι).obj A₀ :=
  ((isUniversalArrowTo_restrict q A _).2 (r ≫ (integrateAdjunction X T₀ ι).unit.app A₀)).choose

variable {q} {A A' : sheafColours (prod T (tuplesDeRham X ι))}
  {A₀ A₀' : sheafColours (prod T₀ (tuplesDeRham X ι))}

theorem unit_comp_restrictIntegral (r : (colourPullback (prod.map q (𝟙 _))).obj A ⟶ A₀) :
    ((colourPullback (prod.map q (𝟙 _))).map ((integrateAdjunction X T ι).unit.app A) ≫
      eqToHom (colourPullback_obj_comm (prod.map_fst q (𝟙 _)) _)) ≫
        (colourPullback (prod.fst T₀ (tuplesDeRham X ι))).map (restrictIntegral q r) =
          r ≫ (integrateAdjunction X T₀ ι).unit.app A₀ :=
  ((isUniversalArrowTo_restrict q A _).2
    (r ≫ (integrateAdjunction X T₀ ι).unit.app A₀)).choose_spec

/-- Integrals of isomorphic restrictions are isomorphic. -/
theorem isIso_restrictIntegral (r : (colourPullback (prod.map q (𝟙 _))).obj A ⟶ A₀) [IsIso r] :
    IsIso (restrictIntegral q r) := by
  refine (isUniversalArrowTo_restrict q A).isIso_of_comp ?_
  rw [unit_comp_restrictIntegral]
  exact (Functor.IsUniversalArrowTo.precomp_iff r _).2
    fun N => ((integrateAdjunction X T₀ ι).homEquiv A₀ N).bijective

theorem restrictIntegral_comp_map (r : (colourPullback (prod.map q (𝟙 _))).obj A ⟶ A₀)
    (a : A₀ ⟶ A₀') :
    restrictIntegral q r ≫ (integrate X T₀ ι).map a = restrictIntegral q (r ≫ a) := by
  refine (isUniversalArrowTo_restrict q A _).1 ?_
  beta_reduce
  rw [Functor.map_comp, ← Category.assoc, unit_comp_restrictIntegral, unit_comp_restrictIntegral,
    Category.assoc, Category.assoc]
  exact congrArg (r ≫ ·) ((integrateAdjunction X T₀ ι).unit.naturality a).symm

theorem map_comp_restrictIntegral (a : A ⟶ A')
    (r : (colourPullback (prod.map q (𝟙 _))).obj A' ⟶ A₀) :
    (colourPullback q).map ((integrate X T ι).map a) ≫ restrictIntegral q r =
      restrictIntegral q ((colourPullback (prod.map q (𝟙 _))).map a ≫ r) := by
  have h := (integrateAdjunction X T ι).unit.naturality a
  have h₃ : colourPullback (prod.fst T (tuplesDeRham X ι)) ⋙ colourPullback (prod.map q (𝟙 _)) =
      colourPullback q ⋙ colourPullback (prod.fst T₀ (tuplesDeRham X ι)) :=
    ((colourPullback_comp rfl).symm.trans (congrArg colourPullback (prod.map_fst q (𝟙 _)))).trans
      (colourPullback_comp rfl)
  have h' := map_map_comp_eqToHom h₃ ((integrate X T ι).map a)
    (colourPullback_obj_comm (prod.map_fst q (𝟙 _)) _)
    (colourPullback_obj_comm (prod.map_fst q (𝟙 _)) _)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_map, Functor.id_obj] at h
  have e := unit_comp_restrictIntegral ((colourPullback (prod.map q (𝟙 _))).map a ≫ r)
  rw [Category.assoc _ r, ← unit_comp_restrictIntegral r] at e
  simp only [Category.assoc] at e
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, reassoc_of% h', ← Functor.map_comp] at e
  exact (isUniversalArrowTo_restrict q A _).1
    ((Category.assoc _ _ _).trans (e.symm.trans (Category.assoc _ _ _).symm))

/-- **Restrictions of integrals are natural** for the maps of integrals. -/
theorem integralMap_comp_restrictIntegral {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι}
    {D : sheafColours (prod T (tuplesDeRham X κ))} {D₀ : sheafColours (prod T₀ (tuplesDeRham X κ))}
    {φ : D ⟶ (colourPullback (prod.map (𝟙 T) f)).obj A}
    {φ₀ : D₀ ⟶ (colourPullback (prod.map (𝟙 T₀) f)).obj A₀}
    {r : (colourPullback (prod.map q (𝟙 _))).obj D ⟶ D₀}
    {r' : (colourPullback (prod.map q (𝟙 _))).obj A ⟶ A₀}
    (h : (colourPullback (prod.map q (𝟙 _))).map φ ≫
      eqToHom (colourPullback_obj_comm (prodMap_square q f).symm A) ≫
        (colourPullback (prod.map (𝟙 T₀) f)).map r' = r ≫ φ₀) :
    (colourPullback q).map (integralMap f φ) ≫ restrictIntegral q r' =
      restrictIntegral q r ≫ integralMap f φ₀ := by
  have h₂ : colourPullback (prod.fst T₀ (tuplesDeRham X ι)) ⋙ colourPullback (prod.map (𝟙 T₀) f) =
      colourPullback (prod.fst T₀ (tuplesDeRham X κ)) :=
    (colourPullback_comp rfl).symm.trans (congrArg colourPullback (prodMap_id_fst T₀ f))
  have h₃ : colourPullback (prod.fst T (tuplesDeRham X κ)) ⋙ colourPullback (prod.map q (𝟙 _)) =
      colourPullback q ⋙ colourPullback (prod.fst T₀ (tuplesDeRham X κ)) :=
    ((colourPullback_comp rfl).symm.trans (congrArg colourPullback (prod.map_fst q (𝟙 _)))).trans
      (colourPullback_comp rfl)
  have h₅ : colourPullback (prod.map (𝟙 T) f) ⋙ colourPullback (prod.map q (𝟙 _)) =
      colourPullback (prod.map q (𝟙 _)) ⋙ colourPullback (prod.map (𝟙 T₀) f) :=
    ((colourPullback_comp rfl).symm.trans (congrArg colourPullback (prodMap_square q f).symm)).trans
      (colourPullback_comp rfl)
  refine (isUniversalArrowTo_restrict q D _).1 ?_
  have h₁ := unit_comp_restrictIntegral r
  have h₁' := unit_comp_restrictIntegral r'
  rw [Category.assoc] at h₁ h₁'
  exact comp_eq_of_prism (p' := colourPullback (prod.fst T (tuplesDeRham X ι))) h₂ h₃ h₅
    _ (unit_comp_integralMap φ) _ (unit_comp_integralMap φ₀) _ h₁ _ h₁' _ h

end SatakeTheory.MainEquivalence

end
