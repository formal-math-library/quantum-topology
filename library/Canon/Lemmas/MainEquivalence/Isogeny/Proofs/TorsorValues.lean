import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralInvariance
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorCentre
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CentralOrbit
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FibreValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductLocalSystems
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TorusFunctions
import Canon.Lemmas.MainEquivalence.Torus.Reductive

/-!
# Maps from the vacuum object to the sheaf at a local system

Let `G` be a group whose dual is a product `A × T` with a torus, let `M ⟶ A × T` be a map of dual
groups, and let `M ⟶ A` be a torsor under a central torus that covers `T`.  Let `p` be a local
system of `M` that is trivial in `T`.  A map from the vacuum object of `G` to the image of the sheaf
at the local system under `p` is zero over `M` as soon as it is zero at `p`.

## Main result

* `SatakeTheory.MainEquivalence.comp_app_eq_zero_of_torsor`
-/

noncomputable section

universe u

open CategoryTheory Limits SSet AlgebraicGeometry DerivedGeometry LanglandsStatement TensorProduct
  WithConv SatakeTheory.CoarseFunctor RightComodule DerivedGeometry.Prestack ClassicalLanglands
  HopfAlgebra _root_.MainEquivalence Opposite LanglandsSpectral LanglandsTheory
open InfinityCat (AreNaturallyEquivalentOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- What is surjective on maps after a faithful functor is so before. -/
theorem surjective_map_of_faithful {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {G : D ⥤ E} [G.Faithful] {K : C ⥤ E} (i : F ⋙ G ≅ K) {A B : C}
    (h : Function.Surjective fun x : A ⟶ B => K.map x) :
    Function.Surjective fun x : A ⟶ B => F.map x := fun y => by
  obtain ⟨x, hx⟩ := h (i.inv.app A ≫ G.map y ≫ i.hom.app B)
  refine ⟨x, G.map_injective ?_⟩
  have hn := i.hom.naturality x
  dsimp at hn hx ⊢
  rw [← cancel_mono (i.hom.app B), hn, hx]
  simp

omit [IsAlgClosed k] in
/-- Inverse images of shifts of the structure sheaf. -/
theorem nonempty_inverseImage_structureSheaf_shift {Y Z : Prestack k} (f : Y ⟶ Z) (j : ℤ) :
    Nonempty ((inverseImage f).obj
      ((hoObj (structureSheaf Z) : StableHomotopy (isStableCategory_qcoh Z))⟦j⟧) ≅
        (hoObj (structureSheaf Y) : StableHomotopy (isStableCategory_qcoh Y))⟦j⟧) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := isStableCategory_qcoh Z)
    (hD := isStableCategory_qcoh Y) (preservesSmallColimits_underlyingPullback_field f)
  have h : (inverseImage f).obj (hoObj (structureSheaf Z)) = hoObj (structureSheaf Y) :=
    congrArg hoObj (underlyingPullback_structureSheaf f)
  exact ⟨((inverseImage f).commShiftIso j).app _ ≪≫ (shiftFunctor _ j).mapIso (eqToIso h)⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')]
  {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
  {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd'] [Algebra.FiniteType k Hd']
  [ConnectedSpace (PrimeSpectrum Hd')]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {P' : Pinning k H' Λ'} {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')}
  {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [ConnectedSpace (PrimeSpectrum A)]
  {Y Y₀ Y' : Type u} [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] [AddCommGroup Y₀]
  [Module.Free ℤ Y₀] [Module.Finite ℤ Y₀] [AddCommGroup Y'] [Module.Free ℤ Y'] [Module.Finite ℤ Y']
  {φ : A →ₐc[k] Hd} {ψ : AddMonoidAlgebra k Y →ₐc[k] Hd} {φd : Hd →ₐc[k] Hd'}
  {i₀ : Hd →ₐc[k] AddMonoidAlgebra k Y₀} {i : Hd' →ₐc[k] AddMonoidAlgebra k Y'} {g : Y →+ Y'}

/-- **Maps from the vacuum object to the sheaf at a local system** `p` of a group with a central
torus that covers a torus `T`, if `p` is trivial in `T`: what is zero at `p` is zero. -/
theorem comp_app_eq_zero_of_torsor (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (hdual : P.IsDual Pd) (hG' : IsReductive k H') (hGd' : IsReductive k Hd')
    (hdual' : P'.IsDual Pd') (D : LanglandsDatum X P Pd) (D' : LanglandsDatum X P' Pd')
    {r : D'.BG ⟶ D.BG} (hr : IsInducedClassifyingMap φd D'.η D.η r)
    (hA : IsReductive k A) (hφψ : ∀ R : CommAlgCat.{u} k, Function.Bijective
      fun p : HopfAlgebra.Points k Hd R => (pointsPrecomp φ R p, pointsPrecomp ψ R p))
    -- the central tori
    (hφ : Function.Injective φ)
    (h₀ : (isAlgebraCoaction_subgroupCoaction i₀).IsTorsor (φ : A →ₐ[k] Hd).range)
    (hc₀ : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k _ R) (g : HopfAlgebra.Points k Hd R),
      Commute (pointsPrecomp i₀ R z) g)
    (hφ' : Function.Injective (φd.comp φ))
    (h : (isAlgebraCoaction_subgroupCoaction i).IsTorsor (φd.comp φ : A →ₐ[k] Hd').range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k _ R) (g : HopfAlgebra.Points k Hd' R),
      Commute (pointsPrecomp i R z) g) (hfin : Finite (Y' ⧸ g.range))
    (hig : i.comp (φd.comp ψ) = AddMonoidAlgebra.mapDomainBialgHom k g)
    {f₂ : D'.Crystals ⥤ D.Crystals} (s : D.e ⟶ inverseImage (localSystemsMap X r) ⋙ D'.e ⋙ f₂)
    (hs : ∀ E, f₂.IsUniversalArrowTo (s.app E))
    {BT : Prestack k} {ηT : classifyingPoints k (AddMonoidAlgebra k Y) ⟶ BT.obj}
    (hBT : IsClassifyingStack k _ ηT) {κ κ₀ : D'.BG ⟶ BT}
    (hκ : IsInducedClassifyingMap (φd.comp ψ) D'.η ηT κ)
    (hκ₀ : IsInducedClassifyingMap
      ((Bialgebra.unitBialgHom k Hd').comp (Bialgebra.counitBialgHom k _)) D'.η ηT κ₀)
    {p : point k ⟶ D'.LS} (hp : InfinityCat.AreNaturallyEquivalentOver (localSystems X BT).proj
      (p ≫ localSystemsMap X κ).hom.left (p ≫ localSystemsMap X κ₀).hom.left)
    {W : D'.Sheaves} {w : (inverseImage p).obj W ⟶ hoObj (structureSheaf (point k))}
    (hW : ∀ V, Function.Bijective fun a : V ⟶ W => (inverseImage p).map a ≫ w)
    {N : D.Sheaves} {v : (inverseImage (localSystemsMap X r)).obj N ⟶ W}
    (hN : ∀ V, Function.Bijective fun a : V ⟶ N => (inverseImage (localSystemsMap X r)).map a ≫ v)
    {j : ℤ} (x : D.vacuum⟦j⟧ ⟶ D.e.obj N) (hx : x ≫ s.app N ≫ f₂.map (D'.e.map v) = 0) :
    x ≫ s.app N = 0 := by
  have := animatedAlgebras.quasicategory k
  -- the classifying stacks
  obtain ⟨BA, ηA, -, hBA, -⟩ := exists_classifyingStack_point k A (isEquivalence_toAnimated k)
  obtain ⟨BC, ηC, -, hBC, -⟩ := exists_classifyingStack_point k (AddMonoidAlgebra k Y')
    (isEquivalence_toAnimated k)
  obtain ⟨q₀, hq₀⟩ := exists_inducedMap D.isClassifyingStack hBA φ
  obtain ⟨κ₁, hκ₁⟩ := exists_inducedMap D.isClassifyingStack hBT ψ
  obtain ⟨π, hπ⟩ := exists_inducedMap hBC hBT (i.comp (φd.comp ψ))
  have hq := Tori.isInducedClassifyingMap_comp hr hq₀
  have hκ' := Tori.isInducedClassifyingMap_comp hr hκ₁
  have hY := isReductive_addMonoidAlgebra k Y
  have : Algebra.Smooth k (AddMonoidAlgebra k Y) := hY.1
  have : Algebra.Smooth k (AddMonoidAlgebra k Y') := (isReductive_addMonoidAlgebra k Y').1
  have : Algebra.Smooth k Hd' := hGd'.1
  have : Algebra.Smooth k A := hA.1
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  -- the fibre product
  let R := localSystemsMap X r
  let E := Prestack.prod.lift (localSystemsMap X q₀) (localSystemsMap X κ₁)
  let b := Prestack.prod.lift (toPoint (localSystems X BT) ≫ p ≫ localSystemsMap X (r ≫ q₀)) (𝟙 _)
  have hE : Prestack.prod.lift (localSystemsMap X (r ≫ q₀)) (localSystemsMap X (r ≫ κ₁)) =
      R ≫ E := by
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Prestack.prod.lift_fst, Category.assoc, Prestack.prod.lift_fst, localSystemsMap_comp]
    · rw [Prestack.prod.lift_snd, Category.assoc, Prestack.prod.lift_snd, localSystemsMap_comp]
  have hp' : AreNaturallyEquivalentOver (localSystems X BT).proj
      (p ≫ localSystemsMap X (r ≫ κ₁)).hom.left (p ≫ localSystemsMap X κ₀).hom.left :=
    InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans
      (leftFibrations.isCoCartesianFibration (localSystems X BT).property)
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left p.hom.left
        (areNaturallyEquivalentOver_localSystemsMap (X := X)
          (Tori.areNaturallyEquivalentOver_of_induced D'.isClassifyingStack hBT hκ' hκ))) hp
  have hF := exists_isEquivalence_orbit X hφ' h hc hBA D'.isClassifyingStack hBC hBT hq
    hκ' hκ₀ hπ hp'
  rw [hE] at hF
  obtain ⟨t, ht, ht'⟩ := hF
  obtain ⟨b₀, hb₀⟩ := exists_comp_lift_localSystemsMap X D.isClassifyingStack hBA hBT hφψ hq₀ hκ₁ b
  -- direct images
  have hM := isPerfectArtinStack_localSystems (X := X) hGd' D'.isClassifyingStack
  have := connectedSpace_addMonoidAlgebra k Y
  have hT := isPerfectArtinStack_localSystems (X := X) hY hBT
  have hL := isPerfectArtinStack_prod (isPerfectArtinStack_localSystems (X := X) hA hBA) hT
  have hid (Z : Prestack k) : IsAffineMorphism (Hom.points (𝟙 Z)) :=
    isAffineMorphism_of_isEquivalence (InfinityCat.isEquivalence_of_isIso (𝟙 _))
  have hF := fibreProduct.isPerfectArtinStack hm (R ≫ E) b hM hT hL
  have hpt := isPerfectArtinStack_pointPrestack k
  obtain ⟨b₁, ⟨adjb⟩, -⟩ := exists_push_of_isAffineMorphism (hid _) hT hL b
  obtain ⟨f₁, ⟨adjf⟩, -⟩ := exists_push_of_isAffineMorphism (hid _) hF hM
    (fibreProduct.fst (R ≫ E) b)
  obtain ⟨Γ, ⟨adj⟩, -⟩ := exists_push_of_isAffineMorphism (hid _) hT hpt (toPoint _)
  obtain ⟨Γ', ⟨adj'⟩, -⟩ := exists_push_of_isAffineMorphism (hid _) hF hpt (toPoint _)
  have : (inverseImage E).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_lift_localSystemsMap X D.isClassifyingStack hBA hBT hφψ hq₀
      hκ₁)
  -- values of the two functors
  have hb : b ≫ Prestack.prod.fst _ _ = toPoint _ ≫ p ≫ localSystemsMap X (r ≫ q₀) :=
    Prestack.prod.lift_fst _ _
  have hE₁ : E ≫ Prestack.prod.fst _ _ = localSystemsMap X q₀ := Prestack.prod.lift_fst _ _
  have h₁ := areNaturallyEquivalentOver_comp_fst hb (m := b₀) (m' := 𝟙 _) (e := E) (by
    rwa [Category.id_comp]) hE₁
  have h₂ := areNaturallyEquivalentOver_comp_fst hb (e := R ≫ E)
    (fibreProduct.areNaturallyEquivalentOver (R ≫ E) b) (q := localSystemsMap X (r ≫ q₀)) (by
      rw [Category.assoc, hE₁, localSystemsMap_comp])
  obtain ⟨b'⟩ := nonempty_inverseImage_iso hb₀
  have hb₁ : inverseImage (b₀ ≫ E) = inverseImage E ⋙ inverseImage b₀ := sheafPullback_comp _ _
  have adjb₀ : inverseImage b₀ ⊣ b₁ ⋙ inverseImage E :=
    ((inverseImage E).asEquivalence.symm.toAdjunction.comp adjb).ofNatIsoLeft
      (Functor.isoWhiskerLeft (inverseImage E).inv (b'.symm ≪≫ eqToIso hb₁) ≪≫
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (inverseImage E).asEquivalence.counitIso (inverseImage b₀) ≪≫
            Functor.leftUnitor _)
  obtain ⟨Φ, ⟨α⟩⟩ := exists_values_iso_sections hG hGd hdual D hφ h₀ hc₀ hBA hq₀ (p := p ≫ R)
    hT (by rwa [localSystemsMap_comp, ← Category.assoc p] at h₁) adjb₀ adj j
  obtain ⟨Φ', ⟨α'⟩⟩ := exists_values_iso_sections hG' hGd' hdual' D' hφ' h hc hBA hq hF h₂ adjf
    adj' j
  -- functions on the fibre product
  have : InnerFibration (moduleFamilyProj k) := hm.1.1
  have := quasicategory_moduleFamily k
  have : (inverseImage t).IsEquivalence := InfinityCat.isEquivalence_hoFunctor_map
    (isEquivalence_underlyingPullback_of_isEquivalence _ ht)
  obtain ⟨π'⟩ := nonempty_inverseImage_iso ht'
  have ht₁ : inverseImage (t ≫ fibreProduct.snd (R ≫ E) b) =
    inverseImage (fibreProduct.snd (R ≫ E) b) ⋙ inverseImage t := sheafPullback_comp _ _
  have hS (K) := surjective_map_of_faithful (eqToIso ht₁.symm ≪≫ π')
    (surjective_inverseImage_map_torus (X := X) hfin hBC hBT (hig ▸ hπ) K)
  obtain ⟨i₁⟩ := D.nonempty_shift_iso D.unit j
  obtain ⟨i₂⟩ := D'.nonempty_shift_iso D'.unit j
  obtain ⟨i₃⟩ := nonempty_inverseImage_structureSheaf_shift R j
  have hpp : p ≫ R ≫ E = (p ≫ localSystemsMap X (r ≫ κ₁)) ≫ b := by
    rw [← hE]
    refine Prestack.prod.hom_ext ?_ ?_
    · rw [Category.assoc, Prestack.prod.lift_fst, Category.assoc, hb,
        ← Category.assoc _ (toPoint _), toPoint_ext (_ ≫ toPoint _) (𝟙 _), Category.id_comp]
    · rw [Category.assoc, Prestack.prod.lift_snd, Category.assoc, Prestack.prod.lift_snd,
        Category.comp_id]
  have key := comp_app_eq_of_fibreProduct (R := R) (E := E) (b := b) hM hT hL adjb adjf adj adj' hpp
    hS s hs (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (coyoneda.mapIso i₁.op).symm) ≪≫ α)
    (Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _
      (coyoneda.mapIso (D'.e.mapIso i₃ ≪≫ i₂).op).symm) ≪≫ α') hW hN (x := i₁.hom ≫ x) (x' := 0)
      (by simp [hx])
  rwa [zero_comp, Category.assoc, ← cancel_epi i₁.inv, i₁.inv_hom_id_assoc, comp_zero] at key

end SatakeTheory.MainEquivalence

