import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.ValueBounds
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.CompactPullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialColour
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FamilySections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Bounds.Proofs.FramedCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.VanishingColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.PoleNilpotence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.RightAdjoints

/-!
# Bounds for the sheaves of half-twisted crystals

Let `x` be a point of a complete curve.  A compact half-twisted crystal makes sheaves on framed
bundles of all half-twisted crystals.  A power of the map from operators with zeros to operators
with poles kills these sheaves.  So they have bounds for a family of coordinates if this map is the
one between the largest and the smallest member of the family.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.poleProducts`: operators with poles, as framed sheaves.
* `SatakeTheory.CoarseFunctor.exists_tensorPowMap_poleProducts_eq_zero`: the power.
* `SatakeTheory.CoarseFunctor.exists_crystalBounds`: the bounds.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory BraidRep
  InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory
  DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (singleFunctor)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance low] ConditionallyCompletePartialOrderSup.toPartialOrder

/-- If a power of a map kills the maps to an object, then so does that of an isomorphic map. -/
theorem tensorPowMap_comp_eq_zero_of_iso {D : Type*} [Category* D] [MonoidalCategory D]
    [HasZeroMorphisms D] {P P' Q Q' Z Y : D} (a : P' ≅ P) (b : Q' ≅ Q) {r : P ⟶ Q} {r' : P' ⟶ Q'}
    (h : r' ≫ b.hom = a.hom ≫ r) {n : ℕ}
    (hr : ∀ f : tensorPow Q' n ⊗ Z ⟶ Y, tensorPowMap r' n ▷ Z ≫ f = 0)
    (f : tensorPow Q n ⊗ Z ⟶ Y) : tensorPowMap r n ▷ Z ≫ f = 0 := by
  rw [← Category.id_comp r, ← a.inv_hom_id, Category.assoc, ← h, tensorPowMap_comp,
    tensorPowMap_comp, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hr, comp_zero]

/-- The same for a composite functor, from the values of its parts. -/
theorem tensorPowMap_map_comp_eq_zero {A B C₁ C₂ C₃ D : Type*} [Category* A] [Category* B]
    [Category* C₁] [Category* C₂] [Category* C₃] [Category* D] [MonoidalCategory D]
    [HasZeroMorphisms D] {N : ℤ ⥤ A} {F : A ⥤ B} {E : B ⥤ C₁} {q : C₁ ⥤ C₂} {J : C₂ ⥤ C₃}
    {K : C₃ ⥤ D} {P : ℤ ⥤ D} (hP : P = N ⋙ F ⋙ E ⋙ q ⋙ J ⋙ K) {a b : ℤ} {h : a ≤ b} {n : ℕ}
    {Z Y : D} (H : ∀ f : tensorPow (K.obj (J.obj ((E ⋙ q).obj (F.obj (N.obj b))))) n ⊗ Z ⟶ Y,
      tensorPowMap (K.map (J.map ((E ⋙ q).map (F.map (N.map (homOfLE h)))))) n ▷ Z ≫ f = 0)
    (f : tensorPow (P.obj b) n ⊗ Z ⟶ Y) : tensorPowMap (P.map (homOfLE h)) n ▷ Z ≫ f = 0 := by
  subst hP
  exact H f

/-- The maps for operators with zeros and with poles are the maps for their inclusion. -/
theorem toIterate_unitMap_of_poleMap {A B C' C D : Type*} [Category* A] [Category* B]
    [Category* C'] [Category* C] [HasZeroMorphisms C] [Category* D] {T : D ⥤ C ⥤ C} {R : D → C ⥤ C}
    {adj : ∀ X, T.obj X ⊣ R X} {N : ℤ ⥤ A} {F : A ⥤ B} {E : B ⥤ C'} {J : C' ⥤ D} {n : ℕ} {y : C}
    (hn : toIterate (poleMap adj (N ⋙ F ⋙ E ⋙ J) n) y n = 0) (h : (-n : ℤ) ≤ n) :
    toIterate (unitMap adj (J.map (E.map (F.map (N.map (homOfLE h)))))) y n = 0 :=
  hn

section Products

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] [Smooth X.hom] [X.left.IsSeparated] (x : (Prestack.algebraPoints X).sections)
  {H : Type u} [CommRing H] [HopfAlgebra k H] {B : Prestack k} (η : classifyingPoints k H ⟶ B.obj)
  {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)}
  (hs : W₀ ⊓ W₁ ≤ X.left.basicOpen s) {T : Prestack k} (q : tuplesDeRham X (Labels.{u} 0) ⟶ T)
  [HasDerivedCategory.{w} (DModule X)]
  (E : DerivedCategory (DModule X) ⥤ StableHomotopy (isStableCategory_qcoh T)) (c : SheafClasses B)

/-- **Products of a sheaf with operators with poles** along the zeros of a function, as framed
sheaves. -/
abbrev poleProducts :
    ℤ ⥤ StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))) :=
  poleModules hs h₀ h₁ ⋙ singleFunctor _ 0 ⋙ E ⋙ framedProducts x _ (leftFibrations_frame η) q c

end Products

attribute [local instance] quasicategory_dgAlgebra
attribute [local instance high] CategoryTheory.instHasWeakSheafifyOfHasSheafify
  containsZero_isQuasicoherentDModule

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {G : Type u} [CommRing G]
  [HopfAlgebra k G] [Algebra.FiniteType k G] [ConnectedSpace (PrimeSpectrum G)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (x : (Prestack.algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k G Λ}
  {Pd : HopfAlgebra.BorelTorus k H (Module.Dual ℤ Λ)} {B : Prestack k}
  {η : classifyingPoints k H ⟶ B.obj}
  {S : representationFamily X B ⟶ (automorphicFamily k G X : SSet.{u + 1})}
  {L : StackLine (bunStack X (hopfGroup k G))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {t : newColours (representationFamily.proj X B) ⟶ representationFamily X B}
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌} (hG : HopfAlgebra.IsReductive k G)
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η) (hL : IsDetLine L)
  (hS : IsSatakeMap P Pd η S)
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
  (hA : SSet.IsCardinalCompact.{u} Cardinal.aleph0 A)
  (ht : t ≫ representationFamily.proj X B =
    pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
  (ht' : IsTransportOf (representationFamily.proj X B) LabelledOperator.coloursIso.hom
    (pullback.snd _ _) (pullback.fst _ _) t)
  (Y : OrbitEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X B)
    (pullback.fst _ _ ≫ pullback.snd _ S) (i.app _ A))
  {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X B)} (hμ : Y.HasColourSections ht i μ)
  [X.left.IsSeparated] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) (hW : W₀ ⊔ W₁ = ⊤)
  (hne : (W₀ ⊓ W₁ : X.left.Opens) ≠ ⊥) {s : Γ(X.left, W₁)} (hs : X.left.basicOpen s = W₀ ⊓ W₁)
  {r : Γ(X.left, W₀)} {m : ℕ} (hm : m ≠ 0) {v : Γ(X.left, W₁)} (hv : IsUnit v)
  (hr : restrictSections X inf_le_left r *
    restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) = restrictSections X inf_le_right v)
  {T : Prestack k} (q : tuplesDeRham X (Labels.{u} 0) ⟶ T) [IsIso q]
  [HasDerivedCategory.{w} (DModule X)]
  (E : DerivedCategory (DModule X) ⥤ StableHomotopy (isStableCategory_qcoh T)) [E.IsEquivalence]
  {c : SheafClasses B} (hc : c ∈ dualisableClasses B)

include hG hH hη hL hS hi hA ht' hμ hW hne hm hv hr hc

/-- **A power of the map from operators with zeros to operators with poles** kills the sheaves of
half-twisted crystals on framed bundles. -/
theorem exists_tensorPowMap_poleProducts_eq_zero : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : (-n : ℤ) ≤ n,
    ∀ Z, FramedConvolution.tuplePushes x _ _ Z → ∀ (F : HoHalfTwisted L)
      (f : tensorPow ((poleProducts x η h₀ h₁ hs.ge q E c).obj n) n ⊗ Z ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
          hoPull (framedToRan x η)).obj F),
      tensorPowMap ((poleProducts x η h₀ h₁ hs.ge q E c).map (homOfLE h)) n ▷ Z ≫ f = 0 := by
  obtain ⟨V, V', ⟨_⟩, rfl⟩ := hc
  obtain ⟨hL', hC⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := isPerfectArtinStack_localSystems (X := X) hH hη
  have := ClassicalLanglands.isNoetherian_left_of_smooth (X := X)
  have hone {s : ℕ} (e : Fin (0 + 1) → Fin s)
      {O : (QCoh (spreadPrestack X B (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌} (hO : sheafClass O = 1)
      (N) := isAction_of_sheafClass_eq_one (hC L χ hχ) hL' hG hS hF e N hO
  have hμ' := preservesSmallColimits_of_colourSections hG hH hη hB hS.1 hS.2.1 hi hA Y
    (fun e _ hO N => hone e hO N) ht ht' hμ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hC L χ hχ) hL' hF hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hC L χ hχ) hL' hF)
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 (hC L χ hχ) (L := L) hL' hF 0
  obtain ⟨T, τ, hT, hτ⟩ := exists_colourIntegral hG hb
  choose R adj using fun C => exists_rightAdjoint_map₂_obj hG hL (isStableCategory_qcoh _) hT C
  have := isEquivalence_hoPull_of_isIso q
  obtain ⟨n₀, hn⟩ := exists_toIterate_colour_eq_zero hG hH hL hη hS.2.1 hb hone hT hτ
    (fun C => (adj C).some) V V' h₀ h₁ hW hne hs hm hv hr (E ⋙ hoPull q) (y := hoObj A)
    ((StableHomotopy.isCardinalCompact_iff (isCocomplete_halfTwisted L) A).1 hA)
  have hD (a : ℤ) := factorsFiniteSums_spreadFunctor hη hH hB (X := X) (J := Labels.{u} 0)
    (v := fun _ => toSkeleton V) (fun _ => ⟨V, V', ⟨inferInstance⟩, rfl⟩)
    (A := (E ⋙ hoPull q).obj ((singleFunctor _ 0).obj ((poleModules hs.ge h₀ h₁).obj a)))
    (factorsFiniteSums_single (E ⋙ hoPull q) (isCoherentDModule_glued h₀ h₁ hW (Units.isUnit _)))
  refine ⟨n₀, fun n h h' Z hZ F f => ?_⟩
  have hP : poleProducts x η h₀ h₁ hs.ge q E (toSkeleton V) = poleModules hs.ge h₀ h₁ ⋙
    singleFunctor _ 0 ⋙ E ⋙ hoPull q ⋙ (spreadFunctor X fun _ => toSkeleton V) ⋙
      framedColours _ (pointSlice.leftFibrations_points B
        (η.left.app _ (trivialTorsor k H))) (Labels.{u} 0) := rfl
  refine tensorPowMap_map_comp_eq_zero hP (fun f => ?_) f
  exact tensorPowMap_colour_comp_eq_zero ht ht' hS.2.1
    hH hη hB hU hi Y hμ hμ' hb hτ (fun C => (adj C).some) hG (hD n) (hD (-n)) _ rfl
    (toIterate_unitMap_of_poleMap (hn n h) h') hZ f

/-- **Bounds for the sheaves of half-twisted crystals** on framed bundles. -/
theorem exists_crystalBounds
    [MonoidalClosed (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x))))] :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ h : (-n : ℤ) ≤ n, ∀ {ι : Type} [DecidableEq ι] [Fintype ι]
      (C : CoordinateFamily
        (StableHomotopy (isStableCategory_qcoh ((framedBundles x η).obj (.all x)))) ι)
      (_ : ∀ a b, NoNegativeMaps (tensorPow (C.obj Finset.univ) a) (tensorPow (C.obj ∅) b))
      (_ : ∀ I, C.res (Finset.Subset.refl I) = 𝟙 _ ∧ ∀ J K (h : I ⊆ J) (h' : J ⊆ K),
        C.res h' ≫ C.res h = C.res (h.trans h'))
      (_ : ∀ I, FramedConvolution.tuplePushes x _ _ (C.obj I))
      (a : (poleProducts x η h₀ h₁ hs.ge q E c).obj (-n) ≅ C.obj Finset.univ)
      (a' : (poleProducts x η h₀ h₁ hs.ge q E c).obj n ≅ C.obj ∅)
      (_ : (poleProducts x η h₀ h₁ hs.ge q E c).map (homOfLE h) ≫ a'.hom =
        a.hom ≫ C.res (Finset.empty_subset _)),
      ∃ r s, ∀ F : HoHalfTwisted L,
        IsZero ((ihom (altPow (C.obj Finset.univ) (r + 1))).obj
          ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
            hoPull (framedToRan x η)).obj F)) ∧
        IsZero ((ihom (symPow (C.obj ∅) (s + 1))).obj
          ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ ⋙
            hoPull (framedToRan x η)).obj F)) := by
  obtain ⟨n₀, h₂⟩ := exists_tensorPowMap_poleProducts_eq_zero x hG hH hη hL hS hi hA ht ht' Y hμ h₀
    h₁ hW hne hs hm hv hr q E hc
  refine ⟨max n₀ 1, fun n hn h ι _ _ C hN hres hC a b hab => ?_⟩
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 ((le_max_right n₀ 1).trans hn)
  obtain ⟨hL', hC'⟩ := leftFibrations_chains (X := X) hG
  have hF := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hB := isPerfectArtinStack_localSystems (X := X) hH hη
  have hμ' := preservesSmallColimits_of_colourSections hG hH hη hB hS.1 hS.2.1 hi hA Y
    (fun e _ hO N => isAction_of_sheafClass_eq_one (hC' L χ hχ) hL' hG hS hF e N hO) ht ht' hμ
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_qcoh (ranSpread X B)) hμ'
  obtain ⟨_, _⟩ := FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (ranSpread X B))
    (hD := isStableCategory_qcoh ((framedBundles x η).obj (.all x)))
    (preservesSmallColimits_underlyingPullback_field (framedToRan x η))
  exact C.exists_bounds_obj (fun I => (hres I).1) (fun {I J K} => (hres I).2 J K) hN
    (fun hi _ hK => C.isZero_of_hasSection hη hH hB hN hi hK) hC
    (fun _ => FramedConvolution.isZero_of_tuplePushes) fun Z hZ F f =>
      tensorPowMap_comp_eq_zero_of_iso a b hab (h₂ _ ((le_max_left n₀ 1).trans hn) h Z hZ F) f

end SatakeTheory.CoarseFunctor

end
