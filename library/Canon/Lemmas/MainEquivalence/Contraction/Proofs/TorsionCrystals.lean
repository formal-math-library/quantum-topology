import Canon.Lemmas.MainEquivalence.Contraction.HomologyElements
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearSmoothChart

/-!
# Crystals on which functions are locally nilpotent

On a smooth chart of a prestack in groupoids let functions act locally nilpotently on the complex of
a crystal. Then the pullback of the crystal along a map that misses their common zeros is zero.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_pullback_of_powerTorsion`
-/

noncomputable section

universe u

open CategoryTheory DerivedCategory DerivedGeometry Limits Opposite TensorProduct
open AlgebraicGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.Prestack (isStableCategory_qcoh preservesSmallColimits_underlyingPullback_field
  underlyingPullback)
open SatakeTheory.CoarseFunctor.Frame

instance DerivedCategory.isClosedUnderIsomorphisms_powerTorsion {A : Type u} [Ring A]
    [HasDerivedCategory.{u} (ModuleCat.{u} A)] (a : A) :
    (powerTorsion a).IsClosedUnderIsomorphisms where
  of_iso e hX j f := by
    obtain ⟨c, hc⟩ := hX j (f ≫ (shiftFunctor _ j).map e.inv)
    refine ⟨c, ?_⟩
    rw [← cancel_mono ((shiftFunctor _ j).map e.inv), Category.assoc, hc, zero_comp]

namespace SatakeTheory.CoarseFunctor.Joint

section Modules

attribute [local instance] SmoothCrystals.functionsModule

/-- The inverse image of a module to a localisation is zero if the function that is inverted acts
locally nilpotently. -/
theorem isZero_inverseImage {k R S : Type u} [Field k] [CommRing R] [Algebra k R]
    [∀ n, Module.Finite R (SmoothCrystals.PrincipalParts k R n)]
    [∀ n, Module.Projective R (SmoothCrystals.PrincipalParts k R n)]
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] (g : R)
    [IsLocalization.Away g S] {M : ModuleCat.{u} (differentialOperators k R)}
    (h : ∀ m : M, ∃ c : ℕ, (mulOperator g : differentialOperators k R) ^ c • m = 0) :
    IsZero ((SmoothCrystals.inverseImage k R S).obj M) := by
  have : Subsingleton (S ⊗[R] M) := by
    refine subsingleton_of_forall_eq 0 fun t => ?_
    induction t with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul s m =>
      obtain ⟨c, hc⟩ := h m
      obtain ⟨v, hv⟩ := ((IsLocalization.Away.algebraMap_isUnit (S := S) g).pow c).exists_left_inv
      have hm : g ^ c • m = 0 := by
        rw [← hc, ← map_pow]
        rfl
      have hs : s = g ^ c • (v * s) := by
        rw [Algebra.smul_def, map_pow, ← mul_assoc, mul_comm _ v, hv, one_mul]
      rw [hs, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]
  have : Subsingleton ((SmoothCrystals.inverseImage k R S).obj M) :=
    (SmoothCrystals.inverseImageFunctions M).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Modules

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)]

/-- The restriction of a crystal to a principal open part is zero if the function that is inverted
acts locally nilpotently. -/
theorem isZero_chartRestriction {y : X.obj} (g : w ⟶ y) {x : X.p.obj w}
    (hx : letI := (X.p.map g).hom.toRingHom.toAlgebra; IsLocalization.Away x (X.p.obj y))
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : powerTorsion (mulOperator x : differentialOperators k (X.p.obj w))
      ((chartComplex w).obj M)) : IsZero ((chartRestriction y).obj M) := by
  let := (X.p.map g).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj w) (X.p.obj y) :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
  have : IsLocalization.Away x (X.p.obj y) := hx
  have hg : Algebra.Smooth (X.p.obj w) (X.p.obj y) := .of_isLocalization_Away x
  have : Algebra.Smooth k (X.p.obj y) := Algebra.Smooth.comp k (X.p.obj w) _
  have h : IsZero ((chartComplex y).obj M) := by
    refine isZero_of_homology fun n => ?_
    obtain ⟨e⟩ := nonempty_chartModule_shift_iso w M n
    obtain ⟨e'⟩ := nonempty_chartModule_shift_iso y M n
    obtain ⟨i⟩ := nonempty_chartModule_iso g hg
    refine (isZero_inverseImage x fun m => ?_).of_iso (e'.symm ≪≫ (i.app (M⟦n⟧)).symm)
    obtain ⟨c, hc⟩ := powerTorsion_iff.1 hM n (e.toLinearEquiv m)
    exact ⟨c, e.toLinearEquiv.injective (by rw [map_smul, hc, map_zero])⟩
  exact IsZero.of_full_of_faithful_of_isZero (toComplex y) _ h

/-- The restriction of a crystal to a point is zero if a function that is invertible there acts
locally nilpotently on a chart. -/
theorem isZero_pointFunctor {y : X.obj} (f : w ⟶ y) {x : X.p.obj w}
    (hx : IsUnit ((X.p.map f).hom x)) {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : powerTorsion (mulOperator x : differentialOperators k (X.p.obj w))
      ((chartComplex w).obj M)) {T : Over (Spec (CommRingCat.of k))}
    (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj y)) ⟶ T) [IsIso e] :
    IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap (pointFunctor X e)))).obj M) := by
  obtain ⟨b, g, hg⟩ := X.exists_isLocalization_away w x
  obtain ⟨t, -⟩ : ∃ t : b ⟶ y, g ≫ t = f := by
    let := (X.p.map g).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj w) (X.p.obj b) :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map g).hom.commutes c).symm
    have : IsLocalization.Away x (X.p.obj b) := hg
    let φ : X.p.obj b →ₐ[k] X.p.obj y :=
      IsLocalization.liftAlgHom (M := .powers x) (f := (X.p.map f).hom) (by
        rintro ⟨_, c, rfl⟩
        simpa using hx.pow c)
    obtain ⟨t, -, ht⟩ := X.exists_factor g f (CommAlgCat.ofHom φ) (by
      ext a
      exact (IsLocalization.lift_eq _ a).symm)
    exact ⟨t, ht⟩
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham T))
    (areNaturallyEquivalent_pointFunctor t (𝟙 (pointSpec b)) e
      (inv e ≫ (algSpec (CommRingCat.of k)).map (X.p.map t).op) (by simp))
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  let P := StableHomotopy.map (isStableCategory_qcoh (schemeDeRham (pointSpec b)))
    (isStableCategory_qcoh (schemeDeRham T)) (underlyingPullback (schemeDeRhamPrestackMap
      (inv e ≫ (algSpec (CommRingCat.of k)).map (X.p.map t).op)))
  obtain ⟨_, _⟩ : ∃ _ : P.CommShift ℤ, P.IsTriangulated :=
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field _)
  exact (P.map_isZero (isZero_chartRestriction g hg hM)).of_iso (i.app M).symm

/-- **A crystal vanishes along maps that miss the zeros** of functions that act locally nilpotently
on it on a smooth chart. -/
theorem isZero_pullback_of_powerTorsion {W : ClassicalPrestack k}
    (G : W.toBasedCategory ⥤ᵇ X.toBasedCategory) {ι : Type*} {x : ι → X.p.obj w}
    (hG : ∀ a : W.obj, ∃ f : w ⟶ G.obj a, (Ideal.span (Set.range x)).map (X.p.map f).hom = ⊤)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : ∀ j, powerTorsion (mulOperator (x j) : differentialOperators k (X.p.obj w))
      ((chartComplex w).obj M)) :
    IsZero ((StableHomotopy.map _ (isStableCategory_qcoh W.deRham)
      (underlyingPullback (deRhamMap G))).obj M) := by
  let C : Type (u + 1) := {a : W.obj // ∃ (f : w ⟶ G.obj a) (j : ι), IsUnit ((X.p.map f).hom (x j))}
  refine (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh W.deRham)).1
    (isZeroVertex_of_pointRestriction (fun a : C => a.1) (fun z _ p => ?_) fun a => ?_)
  · obtain ⟨f, hf⟩ := hG z
    let θ : X.p.obj (G.obj z) ⟶ W.p.obj z := eqToHom (G.w_obj z)
    obtain ⟨j, hj⟩ : ∃ j, θ.hom ((X.p.map f).hom (x j)) ∉ p.asIdeal := by
      by_contra! h
      have h' : (Ideal.span (Set.range x)).map (X.p.map f).hom ≤ p.asIdeal.comap θ.hom :=
        Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j))
      rw [hf, top_le_iff] at h'
      exact Ideal.comap_ne_top θ.hom p.2.ne_top h'
    have hθ (b) (m : z ⟶ b) : X.p.map (G.map m) = θ ≫ W.p.map m ≫ eqToHom (G.w_obj b).symm :=
      Functor.congr_hom G.w m
    generalize hs : θ.hom ((X.p.map f).hom (x j)) = s at hj
    obtain ⟨b, m, hm⟩ := W.exists_isLocalization_away z s
    let := (W.p.map m).hom.toRingHom.toAlgebra
    have : IsLocalization.Away s (W.p.obj b) := hm
    refine ⟨⟨b, f ≫ G.map m, j, ?_⟩, b, m, ⟨𝟙 b⟩,
      Algebra.Smooth.of_isLocalization_Away (A := W.p.obj b) s,
      (PrimeSpectrum.localization_away_comap_range (W.p.obj b) s).symm ▸ hj⟩
    have hu : IsUnit ((W.p.map m).hom s) := IsLocalization.Away.algebraMap_isUnit s
    rw [X.p.map_comp, hθ]
    exact (hs ▸ hu).map (eqToHom (G.w_obj b).symm : W.p.obj b ⟶ X.p.obj (G.obj b)).hom
  · obtain ⟨f, j, hj⟩ := a.2
    let e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj (G.obj a.1))) ⟶ pointSpec a.1 :=
      (algSpec (CommRingCat.of k)).map (eqToHom (G.w_obj a.1).symm).op
    have h : AreNaturallyEquivalent (underlyingPullback (deRhamMap G) ≫ pointRestriction W a.1)
        (underlyingPullback (deRhamMap (pointFunctor X e))) :=
      areNaturallyEquivalent_pointFunctor_comp G (𝟙 (pointSpec a.1)) e (by
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
        exact (algSpec (CommRingCat.of k)).map_id _)
    replace h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
      (hD := isStableCategory_qcoh (schemeDeRham (pointSpec a.1))) h
    rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh W.deRham)] at h
    obtain ⟨i⟩ := h
    exact (FurtherTheory.isZeroVertex_iff_isZero (isStableCategory_qcoh _)).2
      ((isZero_pointFunctor f hj (hM j) e).of_iso (i.app M))

end SatakeTheory.CoarseFunctor.Joint

end
