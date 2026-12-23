import Canon.Lemmas.LanglandsSpectral.HK.Proofs.LeftAdjointClauses
import Canon.Lemmas.LanglandsSpectral.SL.LeftProjectionUniversal
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedImages
import Canon.Lemmas.MainEquivalence.LinearFunctions.TensoredArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.RestrictedIntegrals

/-!
# Products of integrals with sheaves on the base

The product of a sheaf on the base with an integral over the tuples of points of a proper curve is
an integral of a product.  So a map from the product of the inverse image of the sheaf with a sheaf
on the product with the tuples gives a map from the product with its integral, and this is natural
for all maps of integrals.

## Main definitions and results

* `SatakeTheory.MainEquivalence.multiplyIntegral`: the map.
* `SatakeTheory.MainEquivalence.integralMap_comp_multiplyIntegral`: it is natural.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Functor.LaxMonoidal _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Products of maps of integrals, with a product of sheaves on the base. -/
private theorem arrowMul_comp_map_eq {𝒯 𝒜 𝒜' : Type*} [Category* 𝒯] [Category* 𝒜] [Category* 𝒜']
    [MonoidalCategory 𝒯] [MonoidalCategory 𝒜] [MonoidalCategory 𝒜'] {p : 𝒯 ⥤ 𝒜} {p' : 𝒯 ⥤ 𝒜'}
    {F : 𝒜' ⥤ 𝒜} [p.LaxMonoidal] [p'.LaxMonoidal] [F.LaxMonoidal] {e : p' ⋙ F ⟶ p}
    [NatTrans.IsMonoidal e] {A M N M₀ N₀ : 𝒯} {D D₀ : 𝒜} {C C₀ : 𝒜'} {η : D ⟶ p.obj M}
    {η' : C ⟶ p'.obj N} {η₀ : D₀ ⟶ p.obj M₀} {η₀' : C₀ ⟶ p'.obj N₀} {φ : D ⟶ F.obj C}
    {φ₀ : D₀ ⟶ F.obj C₀} {i : M ⟶ N} {i₀ : M₀ ⟶ N₀} {r : p.obj A ⊗ D ⟶ D₀}
    {r' : p'.obj A ⊗ C ⟶ C₀} {m : A ⊗ M ⟶ M₀} {m' : A ⊗ N ⟶ N₀} {t : p.obj A ⟶ F.obj (p'.obj A)}
    (hi : η ≫ p.map i = φ ≫ F.map η' ≫ e.app N) (hi₀ : η₀ ≫ p.map i₀ = φ₀ ≫ F.map η₀' ≫ e.app N₀)
    (hm : arrowMul p (𝟙 (p.obj A)) η ≫ p.map m = r ≫ η₀)
    (hm' : arrowMul p' (𝟙 (p'.obj A)) η' ≫ p'.map m' = r' ≫ η₀') (ht : t ≫ e.app A = 𝟙 _)
    (h : arrowMul F t φ ≫ F.map r' = r ≫ φ₀) :
    arrowMul p (𝟙 (p.obj A)) η ≫ p.map (A ◁ i ≫ m') =
      arrowMul p (𝟙 (p.obj A)) η ≫ p.map (m ≫ i₀) := by
  have h₁ : arrowMul p (𝟙 (p.obj A)) η ≫ p.map (A ◁ i) =
      arrowMul F t φ ≫ F.map (arrowMul p' (𝟙 (p'.obj A)) η') ≫ e.app (A ⊗ N) := by
    have h₂ := arrowMul_comp_map (F := p) (a := 𝟙 (p.obj A)) (b := η) (𝟙 A) i
    rw [← id_tensorHom, ← h₂, p.map_id, Category.comp_id, hi, ← ht]
    have h₃ := arrowMul_comp_app (F := p' ⋙ F) (a := t ≫ F.map (𝟙 (p'.obj A)))
      (b := φ ≫ F.map η') e
    rw [arrowMul_comp (F := F) (G := p') (a := t) (b := φ) (𝟙 (p'.obj A)) η', F.map_id,
      Category.comp_id, Category.assoc, Category.assoc] at h₃
    exact h₃
  have h₂ := e.naturality m'
  dsimp only [Functor.comp_map] at h₂
  rw [p.map_comp, p.map_comp, ← Category.assoc, h₁, reassoc_of% hm, hi₀, ← reassoc_of% h,
    Category.assoc, Category.assoc, ← h₂, ← F.map_comp_assoc, hm', F.map_comp_assoc]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {T : Prestack k} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- **The projection formula** for integrals. -/
theorem isUniversalArrowTo_arrowMul_unit (A : sheafColours T)
    (C : sheafColours (prod T (tuplesDeRham X ι))) :
    (colourPullback (prod.fst T (tuplesDeRham X ι))).IsUniversalArrowTo
      (arrowMul (colourPullback (prod.fst T (tuplesDeRham X ι))) (𝟙 ((colourPullback _).obj A))
        ((integrateAdjunction X T ι).unit.app C)) := by
  obtain ⟨_, _, hf, ⟨l, ⟨adj⟩⟩, hlin⟩ := hasLinearLeftAdjoint_pullback
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X ι)
  have h := isUniversalArrowTo_whiskerRight_of_leftProjectionFormula
    (isSymmetricMonoidalFunctor_pullback _) adj (hlin l adj)
      (fun N => ((integrateAdjunction X T ι).homEquiv C N).bijective) A
  rw [arrowMul, id_tensorHom]
  exact (Functor.IsUniversalArrowTo.whiskerRight_iff _ _).1 h

variable {A : sheafColours T} {C C' C'' : sheafColours (prod T (tuplesDeRham X ι))}

/-- A map from the product with a sheaf on the base gives **a map from the product with the
integral**. -/
def multiplyIntegral (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C') :
    A ⊗ (integrate X T ι).obj C ⟶ (integrate X T ι).obj C' :=
  ((isUniversalArrowTo_arrowMul_unit A C _).2
    (r ≫ (integrateAdjunction X T ι).unit.app C')).choose

theorem arrowMul_unit_comp_multiplyIntegral
    (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C') :
    arrowMul (colourPullback (prod.fst T (tuplesDeRham X ι))) (𝟙 ((colourPullback _).obj A))
        ((integrateAdjunction X T ι).unit.app C) ≫ (colourPullback _).map (multiplyIntegral r) =
      r ≫ (integrateAdjunction X T ι).unit.app C' :=
  ((isUniversalArrowTo_arrowMul_unit A C _).2
    (r ≫ (integrateAdjunction X T ι).unit.app C')).choose_spec

/-- Products with integrals are integrals of products. -/
theorem isIso_multiplyIntegral
    (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C') [IsIso r] :
    IsIso (multiplyIntegral r) := by
  refine (isUniversalArrowTo_arrowMul_unit A C).isIso_of_comp ?_
  rw [arrowMul_unit_comp_multiplyIntegral]
  exact (Functor.IsUniversalArrowTo.precomp_iff r _).2
    fun N => ((integrateAdjunction X T ι).homEquiv C' N).bijective

theorem multiplyIntegral_comp_map
    (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C') (c : C' ⟶ C'') :
    multiplyIntegral r ≫ (integrate X T ι).map c = multiplyIntegral (r ≫ c) := by
  refine (isUniversalArrowTo_arrowMul_unit A C _).1 ?_
  beta_reduce
  rw [Functor.map_comp, ← Category.assoc, arrowMul_unit_comp_multiplyIntegral,
    arrowMul_unit_comp_multiplyIntegral, Category.assoc, Category.assoc]
  exact congrArg (r ≫ ·) ((integrateAdjunction X T ι).unit.naturality c).symm

theorem map_comp_multiplyIntegral (c : C ⟶ C')
    (r : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C' ⟶ C'') :
    A ◁ (integrate X T ι).map c ≫ multiplyIntegral r = multiplyIntegral (_ ◁ c ≫ r) := by
  let p := colourPullback (prod.fst T (tuplesDeRham X ι))
  have h := (integrateAdjunction X T ι).unit.naturality c
  have h₁ : arrowMul p (𝟙 (p.obj A)) ((integrateAdjunction X T ι).unit.app C) ≫
      p.map (A ◁ (integrate X T ι).map c) = p.obj A ◁ c ≫
        arrowMul p (𝟙 (p.obj A)) ((integrateAdjunction X T ι).unit.app C') := by
    rw [← id_tensorHom, ← id_tensorHom, ← arrowMul_comp_map, ← comp_arrowMul, p.map_id,
      Category.comp_id]
    exact congrArg (arrowMul p _) h.symm
  refine (isUniversalArrowTo_arrowMul_unit A C _).1 ?_
  beta_reduce
  rw [Functor.map_comp, ← Category.assoc, h₁, Category.assoc, arrowMul_unit_comp_multiplyIntegral,
    arrowMul_unit_comp_multiplyIntegral, Category.assoc]

/-- **Products with integrals are natural** for the maps of integrals. -/
theorem integralMap_comp_multiplyIntegral {f : tuplesDeRham X κ ⟶ tuplesDeRham X ι}
    {D D₀ : sheafColours (prod T (tuplesDeRham X κ))}
    {φ : D ⟶ (colourPullback (prod.map (𝟙 T) f)).obj C}
    {φ₀ : D₀ ⟶ (colourPullback (prod.map (𝟙 T) f)).obj C'}
    {r : (colourPullback (prod.fst T (tuplesDeRham X κ))).obj A ⊗ D ⟶ D₀}
    {r' : (colourPullback (prod.fst T (tuplesDeRham X ι))).obj A ⊗ C ⟶ C'}
    (h : arrowMul (colourPullback (prod.map (𝟙 T) f))
      (eqToHom (colourPullback_obj_of_comp (prodMap_id_fst T f) A)) φ ≫
        (colourPullback (prod.map (𝟙 T) f)).map r' = r ≫ φ₀) :
    A ◁ integralMap f φ ≫ multiplyIntegral r' = multiplyIntegral r ≫ integralMap f φ₀ := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp (prodMap_id_fst T f)
  refine (isUniversalArrowTo_arrowMul_unit A D _).1 ?_
  refine arrowMul_comp_map_eq (p' := colourPullback (prod.fst T (tuplesDeRham X ι))) (e := e.hom)
    ?_ ?_ (arrowMul_unit_comp_multiplyIntegral r) (arrowMul_unit_comp_multiplyIntegral r') ?_ h
  · rw [he]
    exact unit_comp_integralMap φ
  · rw [he]
    exact unit_comp_integralMap φ₀
  · rw [he]
    exact eqToHom_trans _ _

end SatakeTheory.MainEquivalence

end
