import Canon.Lemmas.LanglandsTheory.Family.Proofs.DGPointPushes
import Canon.Lemmas.SatakeTheory.DisjointAction.UniversalSquares

/-!
# Universal arrows out of tuples of sheaves under homotopy base change

Let `f` be a universally left adjointable map of prestacks and let a square with `f` commute and
map to the fibre product by paths by a pointwise equivalence.  An arrow from a tuple of sheaves to
the pullback of one sheaf along `f` that is universal among the arrows out of the tuple stays
universal after pullback along the square.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.isKeptUniversal_of_lift`: universal arrows to pullbacks of sheaves.
* `SatakeTheory.isUniversalOver_of_lift`: universal arrows out of tuples, on spaces isomorphic to the
  dg points.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory InfinityCat
  InfinityCat.Operators DerivedGeometry LanglandsSpectral DerivedGeometry.Prestack
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X U V T : Prestack k} {f : X ⟶ V} {g : U ⟶ V}
  {a : T ⟶ X} {b : T ⟶ U} (hf : IsUniversallyLeftAdjointable f) (w : a ≫ f = b ≫ g)
  (hl : IsPointwiseEquivalence (fibreProduct.lift a b w))

include hf hl in
/-- **Universal arrows are kept by homotopy base change.** -/
theorem isKeptUniversal_of_lift {M : qcohHo.obj (op X)} {N : qcohHo.obj (op V)}
    {η : M ⟶ (sheafPullback f).obj N} (hη : (sheafPullback f).IsUniversalArrowTo η) :
    IsKeptUniversal w η := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have := hl.isEquivalence_qcohHo_map
  have := isEquivalence_qcohHo_map_incl g
  have e : fibreProduct.lift a b w ≫ fibreProduct.toPathReplacement f g =
      b ≫ pathReplacement.incl g := by
    rw [show pathReplacement.incl g = fibreProduct.lift g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm) from rfl]
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, fibreProduct.toPathReplacement_fst, fibreProduct.lift_fst_assoc,
        Category.assoc, fibreProduct.lift_fst, w]
    · rw [Category.assoc, fibreProduct.toPathReplacement_snd, fibreProduct.lift_snd,
        Category.assoc, fibreProduct.lift_snd, Category.comp_id]
    · refine (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (fibreProduct.toPathReplacement_path f g)).trans ?_)
      refine (fibreProduct.lift_path a b w).trans ?_
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
        (fibreProduct.lift_path g (𝟙 U) _))).symm
      rw [w, Category.comp_id]
      exact Category.assoc _ _ _
  have key := (isKeptUniversal_cube_iff (κ := 𝟙 X) (ι := 𝟙 V)
    (κ' := fibreProduct.lift a b w) (ι' := pathReplacement.incl g)
    (fibreProduct.toPathReplacement_proj f g).symm w (by simp) e
    (by rw [fibreProduct.lift_fst, Category.comp_id])
    ((fibreProduct.lift_fst g (𝟙 U)
      ((Category.comp_id g).trans (Category.id_comp g).symm)).trans (Category.comp_id g).symm)
      η).2 (hf.isKeptUniversal_proj η hη g)
  rw [IsKeptUniversal] at key ⊢
  have hn := CategoryTheory.Functor.congr_hom (sheafPullback_id X) η
  simp only [hn, Functor.map_comp, eqToHom_map, Functor.id_map, Category.assoc,
    eqToHom_trans] at key
  exact (Functor.IsUniversalArrowTo.precomp_iff _ _).1 key

variable {c d : FinPtd.{u + 1}} (hd : d = FinPtd.of 1) {φ : c ⟶ d}

include hf hl hd in
/-- **Homotopy base change of universal arrows out of tuples of sheaves** along a universally left
adjointable map. -/
theorem isUniversalOver_dgPointsMap_of_lift
    {x : SectionsHo (moduleFamilyProj k) (dgPoints.algebra X)}
    {y : SectionsHo (moduleFamilyProj k) (dgPoints.algebra V)}
    {θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) (dgPointsMap f) (dgPointsMap_algebra f)).obj y}
    (hθ : (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra X)).IsHomLift φ θ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra X))
      (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra V))
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap f) (dgPointsMap_algebra f)) φ (𝟙 d) θ)
    {θ' : (sectionsFunctor (moduleFamilyProj k) (dgPointsMap a) (dgPointsMap_algebra a)).obj x ⟶
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap b) (dgPointsMap_algebra b)).obj
        ((sectionsFunctor (moduleFamilyProj k) (dgPointsMap g) (dgPointsMap_algebra g)).obj y)}
    (hθ' : θ' ≍
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap a) (dgPointsMap_algebra a)).map θ)
    ⦃m : FinPtd.{u + 1}⦄ (ψ : d ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra T))
      (sectionsIndex (moduleFamilyProj k) (dgPoints.algebra U))
      (sectionsFunctor (moduleFamilyProj k) (dgPointsMap b) (dgPointsMap_algebra b)) φ ψ θ' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine isUniversalOver_of_underlying_square (C := sectionsCategory hq _)
    (D := sectionsCategory hq _) (C' := sectionsCategory hq _) (D' := sectionsCategory hq _)
    (isSymMonFunctor_sectionsPullback hq (dgPointsMap f) (dgPointsMap_algebra f))
    (isSymMonFunctor_sectionsPullback hq (dgPointsMap g) (dgPointsMap_algebra g))
    (isSymMonFunctor_sectionsPullback hq (dgPointsMap a) (dgPointsMap_algebra a))
    (isSymMonFunctor_sectionsPullback hq (dgPointsMap b) (dgPointsMap_algebra b))
    ?_ ?_ hd hθ hu rfl rfl hθ' ψ hψ
  · refine (sectionsPullback_comp _ _ _ _ _).trans
      (Eq.trans ?_ (sectionsPullback_comp _ _ _ _ _).symm)
    simp only [← dgPointsMap_comp, w]
  have key : ∀ {F : sectionsOn (moduleFamilyProj k) (dgPoints.algebra V) ⟶
        sectionsOn (moduleFamilyProj k) (dgPoints.algebra X)}
      {G : sectionsOn (moduleFamilyProj k) (dgPoints.algebra V) ⟶
        sectionsOn (moduleFamilyProj k) (dgPoints.algebra U)}
      {A : sectionsOn (moduleFamilyProj k) (dgPoints.algebra X) ⟶
        sectionsOn (moduleFamilyProj k) (dgPoints.algebra T)}
      {B : sectionsOn (moduleFamilyProj k) (dgPoints.algebra U) ⟶
        sectionsOn (moduleFamilyProj k) (dgPoints.algebra T)}
      (_ : F = Prestack.pullback f) (_ : G = Prestack.pullback g) (_ : A = Prestack.pullback a)
      (_ : B = Prestack.pullback b)
      (hF : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) F)
      (hG : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) G)
      (hA : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) A)
      (hB : IsSymmetricMonoidalFunctor (sectionsCategory hq _) (sectionsCategory hq _) B)
      (M N) (η : M ⟶ (HoCat.functor (underlyingFunctor hF)).obj N),
      (HoCat.functor (underlyingFunctor hF)).IsUniversalArrowTo η →
      ∀ h : (HoCat.functor (underlyingFunctor hA)).obj
          ((HoCat.functor (underlyingFunctor hF)).obj N) =
        (HoCat.functor (underlyingFunctor hB)).obj
          ((HoCat.functor (underlyingFunctor hG)).obj N),
      (HoCat.functor (underlyingFunctor hB)).IsUniversalArrowTo
        ((HoCat.functor (underlyingFunctor hA)).map η ≫ eqToHom h) := by
    rintro _ _ _ _ rfl rfl rfl rfl _ _ _ _ M N η hη _
    exact isKeptUniversal_of_lift hf w hl hη
  exact key (LanglandsTheory.sectionsPullback_dgPointsMap f)
    (LanglandsTheory.sectionsPullback_dgPointsMap g) (LanglandsTheory.sectionsPullback_dgPointsMap a)
    (LanglandsTheory.sectionsPullback_dgPointsMap b) _ _ _ _

variable {K L K' L' : SSet.{u + 1}} {α : K ⟶ DGAlgebra k} {β : L ⟶ DGAlgebra k}
  {α' : K' ⟶ DGAlgebra k} {β' : L' ⟶ DGAlgebra k}
  {i : (dgPoints X : SSet.{u + 1}) ≅ K} (hi : i.hom ≫ α = dgPoints.algebra X)
  {j : (dgPoints V : SSet.{u + 1}) ≅ L} (hj : j.hom ≫ β = dgPoints.algebra V)
  {i' : (dgPoints T : SSet.{u + 1}) ≅ K'} (hi' : i'.hom ≫ α' = dgPoints.algebra T)
  {j' : (dgPoints U : SSet.{u + 1}) ≅ L'} (hj' : j'.hom ≫ β' = dgPoints.algebra U)
  {t : K ⟶ L} (ht : t ≫ β = α) (hft : i.hom ≫ t = dgPointsMap f ≫ j.hom)
  {t' : K' ⟶ L'} (ht' : t' ≫ β' = α') (hbt : i'.hom ≫ t' = dgPointsMap b ≫ j'.hom)
  {r : K' ⟶ K} (hr : r ≫ α = α') (har : i'.hom ≫ r = dgPointsMap a ≫ i.hom)
  {s : L' ⟶ L} (hs : s ≫ β = β') (hgs : j'.hom ≫ s = dgPointsMap g ≫ j.hom)

include hf hl hd hi hj hi' hj' hft hbt har hgs in
/-- **Homotopy base change of universal arrows out of tuples of sheaves**, on spaces isomorphic to
the dg points of the square of prestacks. -/
theorem isUniversalOver_of_lift {x : SectionsHo (moduleFamilyProj k) α}
    {y : SectionsHo (moduleFamilyProj k) β}
    {θ : x ⟶ (sectionsFunctor (moduleFamilyProj k) t ht).obj y}
    (hθ : (sectionsIndex (moduleFamilyProj k) α).IsHomLift φ θ)
    (hu : IsUniversalOver (sectionsIndex (moduleFamilyProj k) α)
      (sectionsIndex (moduleFamilyProj k) β) (sectionsFunctor (moduleFamilyProj k) t ht) φ (𝟙 d) θ)
    {x' : SectionsHo (moduleFamilyProj k) α'} {y' : SectionsHo (moduleFamilyProj k) β'}
    (hx : x' = (sectionsFunctor (moduleFamilyProj k) r hr).obj x)
    (hy : y' = (sectionsFunctor (moduleFamilyProj k) s hs).obj y)
    {θ' : x' ⟶ (sectionsFunctor (moduleFamilyProj k) t' ht').obj y'}
    (hθ' : θ' ≍ (sectionsFunctor (moduleFamilyProj k) r hr).map θ)
    ⦃m : FinPtd.{u + 1}⦄ (ψ : d ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (sectionsIndex (moduleFamilyProj k) α') (sectionsIndex (moduleFamilyProj k) β')
      (sectionsFunctor (moduleFamilyProj k) t' ht') φ ψ θ' := by
  have := LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k) i hi
  have := LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso (moduleFamilyProj k) j' hj'
  have hi₁ := LanglandsTheory.Hecke.iso_inv_base i' hi'
  have hj₁ := LanglandsTheory.Hecke.iso_inv_base j hj
  have : (sectionsFunctor (moduleFamilyProj k) i'.inv hi₁).IsEquivalence :=
    LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso _ i'.symm hi₁
  have : (sectionsFunctor (moduleFamilyProj k) j.inv hj₁).IsEquivalence :=
    LanglandsTheory.Hecke.isEquivalence_sectionsFunctor_of_iso _ j.symm hj₁
  exact isUniversalOver_of_isomorphic_square (sectionsFunctor_index _ i.hom hi)
    (sectionsFunctor_index _ j.inv hj₁) (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ j hj)
    (LanglandsTheory.Hecke.sectionsFunctor_inv_hom _ j hj) (sectionsFunctor_index _ i'.inv hi₁)
    (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ i' hi') (sectionsFunctor_index _ j'.hom hj')
    (LanglandsTheory.Hecke.sectionsFunctor_hom_inv _ j' hj')
    (LanglandsTheory.Hecke.sectionsFunctor_inv_hom _ j' hj')
    (by simp only [sectionsFunctor_comp, hft]) (by simp only [sectionsFunctor_comp, hbt])
    (by simp only [sectionsFunctor_comp, har]) (by simp only [sectionsFunctor_comp, hgs])
    (by simp only [sectionsFunctor_comp, ← dgPointsMap_comp, w])
    (fun hθ hu _ hθ' => isUniversalOver_dgPointsMap_of_lift hf w hl hd hθ hu hθ' ψ hψ)
    hθ hu hx hy hθ'

end SatakeTheory

end
