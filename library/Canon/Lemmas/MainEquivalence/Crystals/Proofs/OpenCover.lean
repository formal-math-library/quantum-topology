import Canon.Lemmas.CategoryTheory.Triangulated.FamilyLocalObjects
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.PushedSupport
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.OpenPush

/-!
# Compactness of crystals is local on finite open covers

Crystals on an open part of a prestack in groupoids extend to the whole, and the extension preserves
coproducts.  So a crystal is compact if its restrictions to finitely many open parts are, as soon as
every point over a field lies in one of them.

## Main results

* `SatakeTheory.MainEquivalence.exists_rightAdjoint_restrictCrystals`: extension from an open part.
* `SatakeTheory.MainEquivalence.isZero_of_openCover`: zero crystals are seen on open covers.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_of_openCover`: compact crystals are seen on finite
  open covers.
-/

universe u

open CategoryTheory Limits SSet DerivedGeometry DerivedGeometry.ClassicalPrestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.Prestack (dgPoints.algebra dgPointsMap underlyingPullback isStableCategory_qcoh
  isCocomplete_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.OneLabel (ZeroOver)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **Push-forward along a map with compact units** preserves coproducts. -/
theorem exists_rightAdjoint_of_hasCompactUnits [Quasicategory (DGAlgebra k)] {U V : Prestack k}
    (φ : U ⟶ V) (hφ : leftFibrations (dgPointsMap φ))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V) (dgPointsMap φ)) :
    ∃ R : StableHomotopy (isStableCategory_qcoh U) ⥤ StableHomotopy (isStableCategory_qcoh V),
      Nonempty (StableHomotopy.map _ _ (underlyingPullback φ) ⊣ R) ∧
        ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have := fun V : Prestack k => (isStableCategory_qcoh V).quasicategory
  obtain ⟨R, adj, hR⟩ : ∃ (R : (⟨_, (isStableCategory_qcoh U).quasicategory⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨_, (isStableCategory_qcoh V).quasicategory⟩)
      (_ : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback φ)) R),
      SSet.PreservesSmallColimits.{u} R.hom := by
    obtain ⟨-, R, adj, hR, -⟩ := exists_pushforward_of_hasCompactUnits φ hφ h
    exact ⟨R, adj, hR⟩
  exact ⟨StableHomotopy.map _ _ R.hom, ⟨adj.homotopyCategoryAdjunction⟩,
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _) hR⟩

variable {X : ClassicalPrestack k}

section Part

variable {O : ObjectProperty X.obj} (hO : ∀ {a b : X.obj}, (a ⟶ b) → O a → O b) {S : Set X.obj}
  (hS : CutOut X S {a | O a})

include hS in
/-- The inclusion of an open part is a left fibration with compact units. -/
theorem hasCompactUnits_restrictPointsι [Quasicategory (DGAlgebra k)] :
    leftFibrations (dgPointsMap (deRhamMap (restrictPointsι X O hO))) ∧
      HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra X.deRham)
        (dgPointsMap (deRhamMap (restrictPointsι X O hO))) := by
  have := mono_dgPointsMap_restrictPointsι O hO
  have hΛ := isFunctionLocus_of_cutOut hS
  have hG := range_dgPointsMap_restrictPointsι O hO
  exact ⟨leftFibrations_of_range_eq _ hG fun _ _ e hx => not_not.1
    (hΛ.notMem_of_edge e (not_not.2 hx)),
    hΛ.hasCompactUnits (Prestack.leftFibrations_dgPointsAlgebra _) (by rw [compl_compl, hG]; rfl)⟩

include hS in
/-- **Crystals extend from open parts**, and the extension preserves coproducts. -/
theorem exists_rightAdjoint_restrictCrystals :
    ∃ (R : StableHomotopy (isStableCategory_qcoh (restrictPoints X O hO).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh X.deRham)) (_ : restrictCrystals O hO ⊣ R),
      R.Full ∧ R.Faithful ∧ ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R := by
  have := quasicategory_dgAlgebra k
  have := mono_dgPointsMap_restrictPointsι O hO
  obtain ⟨R, adj, hR, hR'⟩ := exists_rightAdjoint_of_cutOut (restrictPointsι X O hO) hS
    (range_dgPointsMap_restrictPointsι O hO)
  obtain ⟨hφ, hc⟩ := hasCompactUnits_restrictPointsι hO hS
  obtain ⟨R', ⟨adj'⟩, hR₁⟩ := exists_rightAdjoint_of_hasCompactUnits _ hφ hc
  exact ⟨R, adj, hR, hR', fun J => preservesColimitsOfShape_of_natIso (adj'.rightAdjointUniq adj)⟩

/-- The restriction of a crystal to a class of points is zero exactly when the crystal vanishes over
the class. -/
theorem isZero_restrictCrystals_iff {M : StableHomotopy (isStableCategory_qcoh X.deRham)} :
    IsZero ((restrictCrystals O hO).obj M) ↔ ZeroOver {a | O a} M := by
  rw [isZero_pullback_iff]
  exact Iff.of_eq (congrArg (ZeroOver · M) (Set.ext fun a =>
    ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩))

end Part

section Cover

variable {ι : Type*} {O : ι → ObjectProperty X.obj}
  (hO : ∀ i {a b : X.obj}, (a ⟶ b) → O i a → O i b) {S : ι → Set X.obj}
  (hS : ∀ i, CutOut X (S i) {a | O i a}) (hcov : ∀ a : X.obj, IsField (X.p.obj a) → ∃ i, O i a)

include hO hS hcov in
/-- **A crystal is zero if it vanishes over the members of an open cover.** -/
theorem isZero_of_openCover {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ∀ i, ZeroOver {a | O i a} M) : IsZero M := by
  let J := {a : X.obj // ∃ i, O i a}
  refine isZero_of_forall_zeroOver (fun a : J => restrictPointsι X (O a.2.choose) (hO _))
    (fun x hx p => ?_) fun a => (isZero_pullback_iff _ _).1
      ((isZero_restrictCrystals_iff _).2 (hM a.2.choose))
  -- the residue field of a prime lies in a member, and so does a localisation
  obtain ⟨y, f, e, hf⟩ := X.exists_lift_iso x
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj x) p.asIdeal.ResidueField))
  have hy : IsField (X.p.obj y) :=
    (CommAlgCat.algEquivOfIso e).symm.toMulEquiv.isField (Field.toIsField _)
  let _ := hy.toField
  obtain ⟨i, hi⟩ := hcov y hy
  obtain ⟨t, ht⟩ := hS i x hx
  obtain ⟨r, hrt, hr⟩ : ∃ r ∈ t, (X.p.map f).hom r ≠ 0 := by
    by_contra! h
    have h₁ := (ht y f inferInstance).2.1 hi
    rw [Ideal.span_eq_bot.2 (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)] at h₁
    exact bot_ne_top h₁
  obtain ⟨b, m, e', hm, hms, hmp⟩ := CoarseFunctor.Joint.exists_away x (q := p) (g := r)
    fun hrp => hr (by
      rw [hf]
      exact (congrArg e.hom.hom (Ideal.algebraMap_residueField_eq_zero.2 hrp)).trans (map_zero _))
  have hb : IsReduced (X.p.obj b) :=
    have := isReduced_localizationPreserves (Submonoid.powers r) (Localization.Away r) hx
    isReduced_of_injective _ (CommAlgCat.algEquivOfIso e').symm.injective
  have hOb : O i b := (ht b m hb).2.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span
    ⟨r, hrt, rfl⟩) (by
      rw [hm]
      exact (IsLocalization.Away.algebraMap_isUnit r).map e'.hom.hom))
  let j : J := ⟨b, i, hOb⟩
  exact ⟨j, ⟨b, j.2.choose_spec⟩, b, m, ⟨𝟙 b⟩, hms, hmp⟩

include hS hcov in
/-- **Compactness of crystals is local on finite open covers.** -/
theorem factorsFiniteSums_of_openCover [Finite ι]
    {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hF : ∀ i, factorsFiniteSums.{u} _ ((restrictCrystals (O i) (hO i)).obj F)) :
    factorsFiniteSums.{u} _ F := by
  have := quasicategory_dgAlgebra k
  have hT (i : ι) : ∃ _ : (restrictCrystals (O i) (hO i)).CommShift ℤ,
      (restrictCrystals (O i) (hO i)).IsTriangulated :=
    FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (Prestack.preservesSmallColimits_underlyingPullback_field _)
  choose _ _ using hT
  choose R adj _ _ hR using fun i => exists_rightAdjoint_restrictCrystals (hO i) (hS i)
  let _ (i : ι) : (R i).CommShift ℤ := (adj i).rightAdjointCommShift ℤ
  have (i : ι) : (adj i).CommShift ℤ := (adj i).commShift_of_leftAdjoint ℤ
  have (i : ι) : (R i).IsTriangulated := (adj i).isTriangulated_rightAdjoint
  have : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh X.deRham)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have (i : ι) : HasCoproducts.{u}
      (StableHomotopy (isStableCategory_qcoh (restrictPoints X (O i) (hO i)).deRham)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  refine Triangulated.factorsFiniteSums_of_family adj (fun M hM => isZero_of_openCover hO hS hcov
    fun i => (isZero_restrictCrystals_iff _).1 (hM i)) (fun i j M hM => ?_) hF
  have := mono_pointsMap_restrictPointsι (X := X) (P := O i) (hP := hO i)
  refine isZero_restrictCrystals_of_couniversal
    (leftFibrations_of_range_eq _ range_pointsMap_restrictPointsι fun a b e ha =>
      hO i (nerve.homEquiv e) ha)
    (exists_pushforward_of_hasCompactUnits _ (hasCompactUnits_restrictPointsι (hO i) (hS i)).1
      (hasCompactUnits_restrictPointsι (hO i) (hS i)).2).1 (hO j)
    ((isZero_restrictCrystals_iff _).2 (zeroOver_pullback_iff.2 fun y hy =>
      (isZero_restrictCrystals_iff _).1 hM y hy.1)) (ε := (adj i).counit.app _)
      fun N => ((adj i).homEquiv N _).symm.bijective

end Cover

end SatakeTheory.MainEquivalence

end
