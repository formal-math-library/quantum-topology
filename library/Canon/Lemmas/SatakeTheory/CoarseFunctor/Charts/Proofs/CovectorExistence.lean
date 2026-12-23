import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.Covectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.BunHomology
import Mathlib.RingTheory.LocalProperties.Submodule

/-!
# Characteristic covectors of triangles, and their existence

The characteristic covectors of crystals on a prestack behave like those of modules: one of the
middle term of a triangle is one of another term, and a crystal that is not zero has one, if smooth
charts reach all points.  This holds on the stack of bundles.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_of_distinguished`: triangles.
* `SatakeTheory.CoarseFunctor.Joint.exists_isCharacteristic_of_not_isZero`: existence.
* `SatakeTheory.CoarseFunctor.Joint.exists_isCharacteristic_squareRootGerbe`: the stack of bundles.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack Limits TensorProduct
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- Triangles of crystals give exact sequences of cohomology modules. -/
instance isHomological_chartCohomology (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ) :
    (chartCohomology w i).IsHomological := by
  obtain ⟨h, h'⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham) (hD := isStableCategory_qcoh
      (LanglandsStatement.schemeDeRham (pointSpec w))) (F := pointRestriction X w)
    (preservesSmallColimits_underlyingPullback_field _)
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj w))) 0
  have := DerivedCategory.isHomological_comp_homologyFunctor (toComplex w ⋙ shiftFunctor _ i)
  let e : (toComplex w ⋙ shiftFunctor _ i) ⋙ H ≅
      toComplex w ⋙ DerivedCategory.homologyFunctor _ i :=
    Functor.isoWhiskerLeft (toComplex w) (H.shiftIso i 0 i (add_zero i))
  have := Functor.IsHomological.of_iso e
  exact inferInstanceAs
    (chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ i).IsHomological

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {x : X.obj}
  [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

section Triangles

open Pretriangulated

/-- **Triangles**: a characteristic covector of the middle term is one of another term. -/
theorem isCharacteristic_of_distinguished
    {T : Triangle (StableHomotopy (isStableCategory_qcoh X.deRham))} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End T.obj₁} {α₂ : A →ₐ[k] End T.obj₂} {α₃ : A →ₐ[k] End T.obj₃}
    (h₁ : ∀ a, α₁ a ≫ T.mor₁ = T.mor₁ ≫ α₂ a) (h₂ : ∀ a, α₂ a ≫ T.mor₂ = T.mor₂ ≫ α₃ a)
    (h : IsCharacteristic α₂ χ ξ) : IsCharacteristic α₁ χ ξ ∨ IsCharacteristic α₃ χ ξ := by
  obtain ⟨w, hw, n, c, g, _, i, h⟩ := h
  let G := chartCohomology w i
  have hS := G.map_distinguished_exact T hT
  refine (c.isCharacteristic_of_exact hS (α₁ := chartAction α₁ c i) (α₂ := chartAction α₂ c i)
    (α₃ := chartAction α₃ c i) (fun a => ?_) (fun a => ?_) h).imp
      (fun h => ⟨w, hw, n, c, g, ‹_›, i, h⟩) fun h => ⟨w, hw, n, c, g, ‹_›, i, h⟩
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map (h₁ a)).trans (G.map_comp _ _))
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map (h₂ a)).trans (G.map_comp _ _))

/-- Isomorphic crystals have the same characteristic covectors. -/
theorem isCharacteristic_congr {F F' : StableHomotopy (isStableCategory_qcoh X.deRham)}
    {α : A →ₐ[k] End F} {β : A →ₐ[k] End F'} (e : F ≅ F') (he : ∀ a, α a ≫ e.hom = e.hom ≫ β a) :
    IsCharacteristic α χ ξ ↔ IsCharacteristic β χ ξ := by
  refine exists_congr fun w => exists_congr fun hw => exists_congr fun n => exists_congr fun c =>
    exists_congr fun g => exists_congr fun _ => exists_congr fun i => ?_
  let G := chartCohomology w i
  exact c.isCharacteristic_congr (α := chartAction α c i) (β := chartAction β c i) (G.mapIso e)
    fun a => (G.map_comp _ _).symm.trans ((congrArg G.map (he a)).trans (G.map_comp _ _))

end Triangles

open SmoothCrystals (inverseImage functionsModule)

attribute [local instance] functionsModule

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] in
/-- A module over the operators that is not zero is not zero on an open set with coordinates. -/
theorem exists_away_inverseImage_nontrivial {R : Type u} [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] (M : ModuleCat.{u} (differentialOperators k R)) [Nontrivial M] :
    ∃ f : R, ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
      [IsLocalization.Away f B], (∃ n : ℕ, Nonempty (CoordinateSystem k B (Fin n))) ∧
        Nontrivial ((inverseImage k R B).obj M) := by
  obtain ⟨s, hs, h⟩ := Presentation.exists_finset_coordinates (k := k) (A := R) R
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  by_contra! hM
  choose B _ _ _ _ hB hM using fun f : (s : Set R) => hM f.1
  have (f : (s : Set R)) : IsLocalizedModule.Away f.1 (TensorProduct.mk R (B f) M 1) :=
    (isLocalizedModule_iff_isBaseChange (.powers f.1) (B f) _).2 (TensorProduct.isBaseChange R M _)
  refine hx (Module.eq_zero_of_isLocalized_span (s : Set R) hs (fun f => B f ⊗[R] M)
    (fun f => TensorProduct.mk R (B f) M 1) x fun f => ?_)
  have := hM f (h f.1 f.2 (B f)).1
  exact Subsingleton.elim (α := (inverseImage k R (B f)).obj M) _ _

/-- **A crystal that is not zero has a characteristic covector** with values in a field. -/
theorem exists_isCharacteristic_of_nontrivial {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (α : A →ₐ[k] End F) (hX : X.HasFibreProducts) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    (hw : X.HasInfinitesimalLifting w) {i : ℤ} [Nontrivial ((chartCohomology w i).obj F)] :
    ∃ (x : X.obj) (_ : IsField (X.p.obj x)) (_ : IsDomain (X.p.obj x)) (χ : A →ₐ[k] X.p.obj x)
      (ξ : Covector x), IsCharacteristic α χ ξ := by
  obtain ⟨f, hf⟩ := exists_away_inverseImage_nontrivial ((chartCohomology w i).obj F)
  let R := X.p.obj w
  obtain ⟨w', m, e, hm⟩ := X.exists_lift_iso w
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)))
  have hw' := hw.away m f e hm
  have he : (X.p.map m).hom.toRingHom = (CommAlgCat.algEquivOfIso e).toRingEquiv.toRingHom.comp
      (algebraMap R (Localization.Away f)) := by
    rw [hm]
    rfl
  have hsm : (X.p.map m).hom.toRingHom.Smooth := by
    rw [he]
    exact (RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)).comp
      (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso e).bijective)
  have : Algebra.Smooth k (X.p.obj w') := smooth_of_smooth_map hsm
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k R (X.p.obj w') :=
    IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
  have : IsLocalization.Away f (X.p.obj w') := by
    let e' : Localization.Away f ≃ₐ[R] X.p.obj w' :=
      AlgEquiv.ofRingEquiv (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
        (RingHom.congr_fun he r).symm
    exact IsLocalization.isLocalization_of_algEquiv _ e'
  obtain ⟨⟨n, ⟨c⟩⟩, hN⟩ := hf (X.p.obj w')
  obtain ⟨θ⟩ := nonempty_chartCohomology_iso i m hsm
  have : Nontrivial ((chartCohomology w' i).obj F) :=
    @Equiv.nontrivial _ _ (θ.app F).toLinearEquiv.symm.toEquiv hN
  obtain ⟨K, _, q, η, h⟩ := c.exists_isCharacteristic (chartAction α c i)
  let _ : Algebra k K := (q.comp (algebraMap k (A ⊗[k] X.p.obj w'))).toAlgebra
  let q' : A ⊗[k] X.p.obj w' →ₐ[k] K := { q with commutes' := fun _ => rfl }
  obtain ⟨x, g, τ, hg⟩ := X.exists_lift_iso w'
    (CommAlgCat.ofHom (q'.comp Algebra.TensorProduct.includeRight))
  let τ' : K ≃ₐ[k] X.p.obj x := CommAlgCat.algEquivOfIso τ
  have hx : IsField (X.p.obj x) := MulEquiv.isField (Field.toIsField K) τ'.symm.toMulEquiv
  have hx' : IsDomain (X.p.obj x) := hx.isDomain
  let χ : A →ₐ[k] X.p.obj x := τ'.toAlgHom.comp (q'.comp Algebra.TensorProduct.includeLeft)
  have hq : Algebra.TensorProduct.productMap χ (X.p.map g).hom = τ'.toAlgHom.comp q' := by
    refine Algebra.TensorProduct.ext' fun a r => ?_
    refine (Algebra.TensorProduct.productMap_apply_tmul _ _ a r).trans ?_
    rw [hg]
    change τ' (q' (a ⊗ₜ 1)) * τ' (q' (1 ⊗ₜ r)) = τ' (q' (a ⊗ₜ r))
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h' : IsChartCharacteristic α χ c g (τ' ∘ η) := by
    refine ⟨inferInstance, i, ?_⟩
    rw [hq]
    exact (c.isCharacteristic_comp_iff (chartAction α c i) τ'.injective q η).2 h
  obtain ⟨ξ, hξ, -⟩ := exists_isCharacteristic hX hx hw' c g h'
  exact ⟨x, hx, hx', χ, ξ, hξ⟩

/-- **A crystal that is not zero has a characteristic covector**, if the charts reach all points. -/
theorem exists_isCharacteristic_of_not_isZero {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (α : A →ₐ[k] End F) (hX : X.HasFibreProducts) {ι : Type (u + 1)} (a : ι → X.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))] (hlift : ∀ i, X.HasInfinitesimalLifting (a i))
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : ι) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) (hF : ¬ IsZero F) :
    ∃ (x : X.obj) (_ : IsField (X.p.obj x)) (_ : IsDomain (X.p.obj x)) (χ : A →ₐ[k] X.p.obj x)
      (ξ : Covector x), IsCharacteristic α χ ξ := by
  by_contra! h
  refine hF (isZero_of_chartModule a ha fun i n => ?_)
  obtain ⟨e⟩ := nonempty_chartModule_shift_iso (a i) F n
  refine IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.2 (not_nontrivial_iff_subsingleton.1
    fun hn => ?_)) e
  have : Nontrivial ((chartCohomology (a i) n).obj F) := hn
  obtain ⟨x, hx, hx', χ, ξ, hξ⟩ := exists_isCharacteristic_of_nontrivial (i := n) α hX (hlift i)
  exact h x hx hx' χ ξ hξ

section Bundles

open AlgebraicGeometry ClassicalLanglands LanglandsStatement

/-- **A crystal on the stack of bundles that is not zero has a characteristic covector.** -/
theorem exists_isCharacteristic_squareRootGerbe [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {C : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve C.hom]
    (L : StackLine (bunStack C ((Spec (.of H)).asOver (Spec (.of k)))))
    {F : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} (hF : ¬ IsZero F)
    (α : A →ₐ[k] End F) :
    ∃ (x : (squareRootGerbe L).obj) (_ : IsField ((squareRootGerbe L).p.obj x))
      (_ : IsDomain ((squareRootGerbe L).p.obj x)) (χ : A →ₐ[k] (squareRootGerbe L).p.obj x)
      (ξ : Covector x), IsCharacteristic α χ ξ := by
  obtain ⟨Λ, t, h, ht⟩ := Vanishing.exists_coordinateAtlas hG L
  have (l : Λ) := (h l).2.1
  refine exists_isCharacteristic_of_not_isZero α (hasFibreProducts_squareRootGerbe_bunStack L) t
    (fun l => (h l).1) (fun x _ p => ?_) hF
  obtain ⟨b, m, hm, hp, l, hl⟩ := ht x p
  exact ⟨l, b, m, hl, hm, hp⟩

end Bundles

end SatakeTheory.CoarseFunctor.Joint

end
