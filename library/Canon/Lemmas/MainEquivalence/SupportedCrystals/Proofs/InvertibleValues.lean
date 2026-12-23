import Canon.Lemmas.MainEquivalence.Hecke.Proofs.PointsAlong
import Canon.Lemmas.MainEquivalence.LinearFunctions.InvertibleSummands
import Canon.Lemmas.MainEquivalence.Separated.ReducedExtension
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.VanishingImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CutTransport

/-!
# Maps of crystals with invertible values

A map of crystals is an isomorphism at a point of finite type if it is one generically on all points
under it over domains.  A map between invertible sheaves that splits is an isomorphism.  So a map of
crystals that splits generically gives equal classes at a point, if the values are invertible.

## Main results

* `MainEquivalence.isIso_sheafPullback_pointsTo`: isomorphisms at a point.
* `MainEquivalence.isIso_of_isUnit_sheafClass`: maps of invertible sheaves that split.
* `MainEquivalence.pullbackClass_pointsTo_eq_of_isSplitEpi`: equal classes at a point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  InfinityCat LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.MainEquivalence
  SatakeTheory.Tori
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack hiding deRhamMap
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.OneLabel (ZeroOver crystalPullback)

namespace MainEquivalence

variable {k : Type u} [Field k] {P : ClassicalPrestack k}

open TensorProduct in
/-- A field and an algebra over a domain that contain it map to one field. -/
theorem exists_common_field {D K C : CommAlgCat.{u} k} (hK : IsField K) {i : D ⟶ K} {m : D ⟶ C}
    (hi : Function.Injective i.hom) (hm : Function.Injective m.hom) :
    ∃ (T : CommAlgCat.{u} k) (u : K ⟶ T) (v : C ⟶ T), IsField T ∧ i ≫ u = m ≫ v := by
  let _ := hK.toField
  have : IsDomain D := hi.isDomain i.hom
  let _ : Algebra D K := i.hom.toRingHom.toAlgebra
  let _ : Algebra D C := m.hom.toRingHom.toAlgebra
  have : IsScalarTower k D K := .of_algebraMap_eq fun x => (i.hom.commutes x).symm
  have : IsScalarTower k D C := .of_algebraMap_eq fun x => (m.hom.commutes x).symm
  have : FaithfulSMul D K := (faithfulSMul_iff_algebraMap_injective D K).2 hi
  let _ : Algebra (FractionRing D) K := FractionRing.liftAlgebra D K
  have : Module.Flat D K := .trans D (FractionRing D) K
  have : Nontrivial (K ⊗[D] C) :=
    (Algebra.TensorProduct.includeLeft_injective (S := D) (A := K) hm).nontrivial
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (K ⊗[D] C)
  refine ⟨.of k ((K ⊗[D] C) ⧸ J), CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k J).comp
    Algebra.TensorProduct.includeLeft), CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k J).comp
      (Algebra.TensorProduct.includeRight.restrictScalars k)),
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient J).1 hJ, ?_⟩
  ext x
  exact congrArg (Ideal.Quotient.mk J)
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := K) (B := C) x)

/-- The points of the algebra of a point reach the points under it. -/
theorem reached_pointsTo {a b : P.obj} (f : a ⟶ b) : Tori.reached (pointsTo a) b := by
  let z : (coyoneda.obj (op (P.p.obj a))).Elements := ⟨P.p.obj b, P.p.map f⟩
  exact ⟨z, (P.existsUnique_factor (pointLiftHom a z) f (eqToHom (obj_pointLift a z))
    ((congrArg (· ≫ eqToHom _) (map_pointLiftHom a z)).trans
      ((Category.assoc _ _ _).trans (by simp [z])))).exists.nonempty⟩

variable [CharZero k]

/-- **Points over a domain** of finite type are smooth over a localisation. -/
theorem exists_hom_smooth {a : P.obj} (ha : IsDomain (P.p.obj a))
    (ha' : Algebra.FiniteType k (P.p.obj a)) :
    ∃ (b : P.obj) (m : a ⟶ b), Algebra.Smooth k (P.p.obj b) ∧ IsDomain (P.p.obj b) ∧
      Function.Injective (P.p.map m).hom := by
  obtain ⟨L, g, h⟩ : ∃ (L : CommAlgCat.{u} k) (g : P.p.obj a ⟶ L), Algebra.Smooth k L ∧
      IsDomain L ∧ Function.Injective g.hom := by
    obtain ⟨f, hf, hs⟩ := exists_smooth_localizationAway k (P.p.obj a)
    have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hf
    exact ⟨.of k (Localization.Away f), CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj a)
      (Localization.Away f)), hs, IsLocalization.isDomain_localization hle,
      IsLocalization.injective _ hle⟩
  obtain ⟨b, m, hm⟩ := P.exists_lift a g
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ m hm
  obtain rfl : g = P.p.map m := @IsHomLift.eq_of_isHomLift _ _ _ _ P.p _ _ g m hm
  exact ⟨b, m, h⟩

/-- **A map of crystals is an isomorphism at a point** of finite type if every point under it over
a domain has an extension at which the map is one. -/
theorem isIso_sheafPullback_pointsTo {M N : qcohHo.obj (op P.deRham)} {f : M ⟶ N} {a : P.obj}
    [Algebra.FiniteType k (P.p.obj a)]
    (h : ∀ {b : P.obj}, (a ⟶ b) → IsDomain (P.p.obj b) → Algebra.FiniteType k (P.p.obj b) →
      ∃ (c : P.obj) (m : b ⟶ c), Function.Injective (P.p.map m).hom ∧
        IsIso ((sheafPullback (deRhamMap (pointsTo c))).map f)) :
    IsIso ((sheafPullback (deRhamMap (pointsTo a))).map f) := by
  obtain ⟨C, i, δ, hT⟩ := distinguished_cocone_triangle
    (C := StableHomotopy (isStableCategory_qcoh P.deRham)) f
  have hI {Q : ClassicalPrestack k} (x : Q.toBasedCategory ⥤ᵇ P.toBasedCategory) :
      IsZero ((crystalPullback x).obj C) ↔ IsIso ((crystalPullback x).map f) := by
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
      (hD := isStableCategory_qcoh _)
      (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap x))
    exact Triangle.isZero₃_iff_isIso₁ _ ((hoPull (deRhamMap x)).map_distinguished _ hT)
  let Q := ClassicalPrestack.ofFunctor (coyoneda.obj (op (P.p.obj a)))
  have hQ : IsSeenAtFields Q := isSeenAtFields_of_exists_hom fun z _ =>
    ⟨(⟨P.p.obj a, 𝟙 (P.p.obj a)⟩ : (coyoneda.obj (op (P.p.obj a))).Elements),
      ⟨⟨z.2, Category.id_comp (X := P.p.obj a) (Y := z.1) z.2⟩⟩,
      inferInstanceAs (Algebra.FiniteType k (P.p.obj a))⟩
  have key {b : P.obj} (g : a ⟶ b) (hb : IsField (P.p.obj b)) :
      VanishesAt (sheafClass C.as.as) b := by
    obtain ⟨D, π, ι, hπ, hι, e⟩ : ∃ (D : CommAlgCat.{u} k) (π : P.p.obj a ⟶ D)
        (ι : D ⟶ P.p.obj b), Function.Surjective π.hom ∧ Function.Injective ι.hom ∧
          π ≫ ι = P.p.map g :=
      ⟨.of k (P.p.map g).hom.range, CommAlgCat.ofHom (P.p.map g).hom.rangeRestrict,
        CommAlgCat.ofHom (P.p.map g).hom.range.val, (P.p.map g).hom.rangeRestrict_surjective,
        Subtype.val_injective, rfl⟩
    obtain ⟨b', μ, hμ⟩ := P.exists_lift a π
    obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ μ hμ
    obtain rfl : π = P.p.map μ := @IsHomLift.eq_of_isHomLift _ _ _ _ P.p _ _ π μ hμ
    let _ := hb.toField
    obtain ⟨c, m, hm, hi⟩ := h μ (hι.isDomain ι.hom) (.of_surjective _ hπ)
    obtain ⟨T, u, v, hT, e'⟩ := exists_common_field hb hι hm
    obtain ⟨d, φ, hφ⟩ := P.exists_lift b u
    obtain rfl := @IsHomLift.codomain_eq _ _ _ _ P.p _ _ _ _ _ φ hφ
    obtain rfl : u = P.p.map φ := @IsHomLift.eq_of_isHomLift _ _ _ _ P.p _ _ u φ hφ
    obtain ⟨χ, -⟩ := (P.existsUnique_factor (μ ≫ m) (g ≫ φ) v (by
      rw [P.p.map_comp, P.p.map_comp, Category.assoc, ← e', reassoc_of% e])).exists
    refine ⟨d, hT, ⟨φ⟩, fun M hM => ?_⟩
    obtain ⟨j⟩ := sheafClass_eq_iff.1 hM.symm
    exact ZeroOver.of_iso (fun y ⟨l⟩ =>
      SatakeTheory.OneLabel.zeroOver_reached ((hI _).2 hi) y (reached_pointsTo (χ ≫ l))) j
  have hC : IsZeroAtFields Set.univ ((crystalPullback (pointsTo a)).obj C).as.as := by
    refine isZeroAtFields_iff_vanishesAt.2 fun z _ hz => ?_
    have e : sheafClass ((crystalPullback (pointsTo a)).obj C).as.as =
        pullbackClass (deRhamMap (pointsTo a)) (sheafClass C.as.as) :=
      (pullbackClass_sheafClass _ _).symm
    rw [e, vanishesAt_pullbackClass_iff]
    exact key (pointLiftHom a z) (((pointsTo a).w_obj z).symm ▸ hz)
  exact (hI _).1 (hQ _ fun z hz => hC z trivial hz)

/-- Classes that are invertible at a point are so at the points under it. -/
theorem isUnit_pullbackClass_pointsTo_of_hom {s : SheafClasses P.deRham} {a b : P.obj} (f : a ⟶ b)
    (h : IsUnit (pullbackClass (deRhamMap (pointsTo a)) s)) :
    IsUnit (pullbackClass (deRhamMap (pointsTo b)) s) := by
  obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := .id P.toBasedCategory)
    (G' := .id P.toBasedCategory) (f := P.p.map f) (m := f) (.map f)
  let r := ClassicalPrestack.ofFunctorMap (coyoneda.map (P.p.map f).op)
  have e : pullbackClass (deRhamMap (r.comp (pointsTo a))) s =
      pullbackClass (deRhamMap r) (pullbackClass (deRhamMap (pointsTo a)) s) := by
    rw [LanglandsTheory.Hecke.deRhamMap_comp, ← Prestack.pullbackClass_pullbackClass]
  exact (congrArg IsUnit ((DFunLike.congr_fun (pullbackClass_eq_of_natTrans α) s).symm.trans e)).mpr
    (h.map _)

/-- **Maps of invertible sheaves** that split are isomorphisms. -/
theorem isIso_of_isUnit_sheafClass {Y : Prestack k} {M N : qcohHo.obj (op Y)} (f : M ⟶ N)
    [IsSplitEpi f] (hM : IsUnit (sheafClass M.as.as)) (hN : IsUnit (sheafClass N.as.as)) :
    IsIso f := by
  have : (toSheafColours Y).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor Y)
  obtain ⟨M', ⟨i⟩, -⟩ := (isUnit_toSkeleton_iff ((toSheafColours Y).obj M)).1 hM
  obtain ⟨N', ⟨j⟩, -⟩ := (isUnit_toSkeleton_iff ((toSheafColours Y).obj N)).1 hN
  have := isIso_of_isSplitEpi_of_invertible i j ((toSheafColours Y).map f)
  exact isIso_of_reflects_iso f (toSheafColours Y)

/-- **A map of crystals with invertible values** at a point gives equal classes there, if it splits
generically on the points over domains and the second value is invertible there. -/
theorem pullbackClass_pointsTo_eq_of_isSplitEpi {M N : qcohHo.obj (op P.deRham)} (f : M ⟶ N)
    {a : P.obj} [Algebra.FiniteType k (P.p.obj a)]
    (hM : IsUnit (pullbackClass (deRhamMap (pointsTo a)) (sheafClass M.as.as)))
    (h : ∀ {b : P.obj}, (a ⟶ b) → IsDomain (P.p.obj b) → Algebra.FiniteType k (P.p.obj b) →
      ∃ (c : P.obj) (m : b ⟶ c), Function.Injective (P.p.map m).hom ∧
        IsSplitEpi ((sheafPullback (deRhamMap (pointsTo c))).map f) ∧
          IsUnit (pullbackClass (deRhamMap (pointsTo c)) (sheafClass N.as.as))) :
    pullbackClass (deRhamMap (pointsTo a)) (sheafClass M.as.as) =
      pullbackClass (deRhamMap (pointsTo a)) (sheafClass N.as.as) := by
  have e (K : qcohHo.obj (op P.deRham)) (c : P.obj) :
      pullbackClass (deRhamMap (pointsTo c)) (sheafClass K.as.as) =
        sheafClass ((sheafPullback (deRhamMap (pointsTo c))).obj K).as.as :=
    pullbackClass_sheafClass _ _
  have := isIso_sheafPullback_pointsTo (f := f) (a := a) fun g hb hb' => by
    obtain ⟨c, m, hm, _, hc⟩ := h g hb hb'
    exact ⟨c, m, hm, isIso_of_isUnit_sheafClass _
      ((congrArg IsUnit (e M c)).mp (isUnit_pullbackClass_pointsTo_of_hom (g ≫ m) hM))
        ((congrArg IsUnit (e N c)).mp hc)⟩
  exact (e M a).trans ((sheafClass_eq_iff.2
    ⟨@asIso _ _ _ _ _ this⟩).trans (e N a).symm)

end MainEquivalence

end
