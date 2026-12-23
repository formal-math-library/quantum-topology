import Canon.Lemmas.AlgebraicGeometry.RationalPoints.HomogeneousSubset
import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Canon.MainEquivalence.TransversalPair
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Transversal subvarieties in charts

If the closed points of a chart of a smooth scheme show near the origin that `C` is the product of
an affine space and a subvariety `C'` of another one, then `C` is transversal to `C'` near all
points that specialise to the origin.

## Main definition

* `MainEquivalence.productChart`: the product of an affine space and an open part of another one.

## Main results

* `MainEquivalence.comap_pointToPoint`: homomorphisms of polynomial algebras on points.
* `MainEquivalence.exists_transversal_of_chart`: the local form of a transversal pair.
* `MainEquivalence.exists_transversal_of_translation`: the same near the translate of a point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MvPolynomial ClassicalLanglands DerivedGeometry Opposite

namespace MainEquivalence

variable {k : Type u} [Field k]

/-- Homomorphisms of polynomial algebras on points. -/
theorem comap_pointToPoint {ι κ : Type*} (θ : MvPolynomial ι k →ₐ[k] MvPolynomial κ k) (y : κ → k) :
    PrimeSpectrum.comap (θ : MvPolynomial ι k →+* MvPolynomial κ k) (pointToPoint y) =
      pointToPoint fun i ↦ eval y (θ (X i)) := by
  refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
  have h : aeval y (θ x) = aeval (fun i ↦ eval y (θ (X i))) x :=
    DFunLike.congr_fun (algHom_ext (f := (aeval y).comp θ) (g := aeval fun i ↦ eval y (θ (X i)))
      fun i ↦ by simp [aeval_eq_eval]) x
  change θ x ∈ vanishingIdeal k {y} ↔ x ∈ vanishingIdeal k {fun i ↦ eval y (θ (X i))}
  simp only [mem_vanishingIdeal_iff, Set.mem_singleton_iff, forall_eq, h]

section Product

variable (k) (a p : ℕ) (A : Type u) [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin p) k) A]

/-- The functions on an affine space as functions on the product of an affine space and an open
part of another one. -/
def productChart : MvPolynomial (Fin a ⊕ Fin p) k →ₐ[k] MvPolynomial (Fin a) A :=
  aeval (Sum.elim X fun j ↦ C (algebraMap (MvPolynomial (Fin p) k) A (X j)))

variable {k p} [IsScalarTower k (MvPolynomial (Fin p) k) A]

/-- Functions on the second factor. -/
theorem productChart_rename (q : MvPolynomial (Fin p) k) :
    productChart k a p A (rename Sum.inr q) = C (algebraMap (MvPolynomial (Fin p) k) A q) := by
  have h : ((productChart k a p A).comp (rename Sum.inr)).toRingHom =
      C.comp (algebraMap (MvPolynomial (Fin p) k) A) :=
    ringHom_ext (fun r ↦ by simp [productChart,
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin p) k) A]) fun j ↦ by simp [productChart]
  exact RingHom.congr_fun h q

variable (g : MvPolynomial (Fin p) k) [IsLocalization.Away g A]

attribute [local instance] algebraMvPolynomial in
include g in
/-- The product is an open part. -/
theorem isOpenImmersion_productChart :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (productChart k a p A).toRingHom)) := by
  have : IsLocalization.Away (C (σ := Fin a) g) (MvPolynomial (Fin a) A) := by
    have := isLocalization (σ := Fin a) (Submonoid.powers g) A
    rwa [Submonoid.map_powers] at this
  have h : (productChart k a p A).toRingHom =
      (map (σ := Fin a) (algebraMap (MvPolynomial (Fin p) k) A)).comp
        (sumAlgEquiv k (Fin a) (Fin p)).toRingEquiv.toRingHom := by
    refine ringHom_ext (fun r ↦ ?_) (Sum.rec (fun i ↦ ?_) fun j ↦ ?_)
    · simp [productChart, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin p) k) A]
    · simp [productChart]
    · simp [productChart]
  rw [h, CommRingCat.ofHom_comp, Spec.map_comp]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (map (σ := Fin a)
      (algebraMap (MvPolynomial (Fin p) k) A)))) :=
    IsOpenImmersion.of_isLocalization (C (σ := Fin a) g)
  have : IsIso (CommRingCat.ofHom (sumAlgEquiv k (Fin a) (Fin p)).toRingEquiv.toRingHom) :=
    (sumAlgEquiv k (Fin a) (Fin p)).toRingEquiv.toCommRingCatIso.isIso_hom
  infer_instance

/-- The product contains the origin if the open part does. -/
theorem exists_comap_productChart (hg : constantCoeff g ≠ 0) :
    ∃ x : PrimeSpectrum (MvPolynomial (Fin a) A),
      PrimeSpectrum.comap (productChart k a p A).toRingHom x = pointToPoint fun _ ↦ (0 : k) := by
  have hg' : IsUnit ((aeval fun _ ↦ (0 : k) : MvPolynomial (Fin p) k →ₐ[k] k).toRingHom g) := by
    simpa using hg
  let χ : MvPolynomial (Fin a) A →+* k :=
    (IsLocalization.Away.lift (S := A) g hg').comp constantCoeff
  have hχ : χ.comp (productChart k a p A).toRingHom = (aeval fun _ ↦ (0 : k) :
      MvPolynomial (Fin a ⊕ Fin p) k →ₐ[k] k).toRingHom := by
    refine ringHom_ext (fun r ↦ ?_) (Sum.rec (fun i ↦ ?_) fun j ↦ ?_)
    · simp [χ, productChart, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin p) k) A]
    · simp [χ, productChart]
    · simp [χ, productChart]
  refine ⟨PrimeSpectrum.comap χ ⊥, PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)⟩
  change χ (productChart k a p A x) = 0 ↔
    ∀ y ∈ ({fun _ ↦ 0} : Set (Fin a ⊕ Fin p → k)), aeval y x = 0
  rw [show χ (productChart k a p A x) = aeval (fun _ ↦ (0 : k)) x from RingHom.congr_fun hχ x]
  simp

omit [IsLocalization.Away g A] in
/-- The projection to the zero section. -/
theorem comap_comap_productChart (x : PrimeSpectrum (MvPolynomial (Fin a) A)) :
    PrimeSpectrum.comap (productChart k a p A).toRingHom (PrimeSpectrum.comap constantCoeff
        (PrimeSpectrum.comap (C : A →+* MvPolynomial (Fin a) A) x)) =
      PrimeSpectrum.comap (aeval (Sum.elim (fun _ ↦ 0) fun j ↦ X (Sum.inr j)) :
        MvPolynomial (Fin a ⊕ Fin p) k →ₐ[k] MvPolynomial (Fin a ⊕ Fin p) k).toRingHom
          (PrimeSpectrum.comap (productChart k a p A).toRingHom x) := by
  have h : (C.comp constantCoeff).comp (productChart k a p A).toRingHom =
      (productChart k a p A).toRingHom.comp (aeval (Sum.elim (fun _ ↦ 0) fun j ↦ X (Sum.inr j)) :
        MvPolynomial (Fin a ⊕ Fin p) k →ₐ[k] MvPolynomial (Fin a ⊕ Fin p) k).toRingHom := by
    refine ringHom_ext (fun r ↦ ?_) (Sum.rec (fun i ↦ ?_) fun j ↦ ?_)
    · simp [productChart, IsScalarTower.algebraMap_apply k (MvPolynomial (Fin p) k) A]
    · simp [productChart]
    · simp [productChart]
  exact congrArg (fun θ : _ →+* _ ↦ PrimeSpectrum.comap θ x) h

/-- The closed points of the product. -/
theorem exists_eq_of_mem_closedPoints [IsAlgClosed k]
    {x : PrimeSpectrum (MvPolynomial (Fin a) A)} (hx : x ∈ closedPoints _) :
    ∃ (z : Fin a → k) (s : Fin p → k), eval s g ≠ 0 ∧
      PrimeSpectrum.comap (productChart k a p A).toRingHom x = pointToPoint (Sum.elim z s) ∧
      PrimeSpectrum.comap (productChart k a p A).toRingHom (PrimeSpectrum.comap constantCoeff
        (PrimeSpectrum.comap (C : A →+* MvPolynomial (Fin a) A) x)) =
          pointToPoint (Sum.elim 0 s) := by
  have := isOpenImmersion_productChart a A g
  have : JacobsonSpace (Spec (CommRingCat.of (MvPolynomial (Fin a ⊕ Fin p) k))) :=
    inferInstanceAs (JacobsonSpace (PrimeSpectrum (MvPolynomial (Fin a ⊕ Fin p) k)))
  have hx' := (Spec.map (CommRingCat.ofHom
    (productChart k a p A).toRingHom)).isOpenEmbedding.preimage_closedPoints.ge hx
  obtain ⟨y, hy⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 hx')
  have hy' : PrimeSpectrum.comap (productChart k a p A).toRingHom x =
      pointToPoint (Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr)) := by
    rw [Sum.elim_comp_inl_inr]
    exact PrimeSpectrum.ext hy
  refine ⟨y ∘ Sum.inl, y ∘ Sum.inr, fun h0 ↦ ?_, hy', ?_⟩
  · have hx' : rename Sum.inr g ∈
        (PrimeSpectrum.comap (productChart k a p A).toRingHom x).asIdeal := by
      rw [hy']
      intro x hx
      rw [Set.mem_singleton_iff.1 hx, aeval_rename]
      exact h0
    refine x.2.ne_top (Ideal.eq_top_of_isUnit_mem _
      (show productChart k a p A (rename Sum.inr g) ∈ _ from hx') ?_)
    rw [productChart_rename]
    exact (IsLocalization.Away.algebraMap_isUnit g).map C
  · rw [comap_comap_productChart, hy']
    refine (comap_pointToPoint
      (aeval (R := k) (Sum.elim (fun _ ↦ 0) fun j ↦ X (Sum.inr j))) _).trans
        (congrArg _ (funext (Sum.rec (fun i ↦ ?_) fun j ↦ ?_)))
    · simp
    · simp

end Product

/-- The spectrum of a standard smooth algebra has its relative dimension. -/
theorem dimensionLocus_algSpec {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    [Algebra.IsStandardSmoothOfRelativeDimension n k A] :
    dimensionLocus ((algSpec (CommRingCat.of k)).obj (op (.of k A))) n = ⊤ := by
  have h : SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
    exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 inferInstance)
  have := @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _
    (smoothOfRelativeDimension_isStableUnderBaseChange.{u} n)
  have : IsIso (⊤ : (Spec (CommRingCat.of A)).Opens).ι :=
    inferInstanceAs (IsIso (Scheme.topIso (Spec (CommRingCat.of A))).hom)
  exact top_le_iff.1 (le_sSup (α := TopologicalSpace.Opens _)
    ((MorphismProperty.cancel_left_of_respectsIso (P := @SmoothOfRelativeDimension.{u} n)
      (⊤ : (Spec (CommRingCat.of A)).Opens).ι _).2 h))

/-- The spectrum of a smooth algebra is smooth, separated and of finite type. -/
theorem smoothSeparatedFiniteType_algSpec (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] :
    smoothSeparatedFiniteType k ((algSpec (CommRingCat.of k)).obj (op (.of k A))) :=
  ⟨HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A)))),
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A))))⟩

/-- **A transversal pair near a point, from the closed points of a chart.** -/
theorem exists_transversal_of_chart [IsAlgClosed k]
    {Y : (smoothSeparatedFiniteType k).FullSubcategory} {a p : ℕ}
    (c : Spec (.of (MvPolynomial (Fin a ⊕ Fin p) k)) ⟶ Y.obj.left) [IsOpenImmersion c]
    (hc : c ≫ Y.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap k _)))
    {S S' : Set Y.obj.left} (hS : IsLocallyClosed S) (hS' : IsLocallyClosed S')
    {g : MvPolynomial (Fin p) k} (hg : constantCoeff g ≠ 0)
    (h : ∀ (z : Fin a → k) (s : Fin p → k), eval s g ≠ 0 →
      (c (pointToPoint (Sum.elim z s)) ∈ S ↔ c (pointToPoint (Sum.elim 0 s)) ∈ S') ∧
        (c (pointToPoint (Sum.elim z s)) ∈ S' → z = 0))
    {y : Y.obj.left} (hy : y ⤳ c (pointToPoint fun _ ↦ (0 : k))) :
    ∃ (U V : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y)
      (f : U ⟶ V) (s : V ⟶ U), IsOpenImmersion j.hom.left ∧ Smooth f.hom.left ∧
        IsClosedImmersion s.hom.left ∧ s ≫ f = 𝟙 V ∧ y ∈ Set.range j.hom.left ∧
        (∀ p : ℕ × ℕ, dimensionPairLocus s.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -a) ∧
        (∀ u, j.hom.left u ∈ S ↔ j.hom.left (s.hom.left (f.hom.left u)) ∈ S') ∧
        ∀ u, j.hom.left u ∈ S' → u ∈ Set.range s.hom.left := by
  let A := Localization.Away g
  let B := MvPolynomial (Fin a) A
  have h₁ : Algebra.IsStandardSmoothOfRelativeDimension p k (MvPolynomial (Fin p) k) := by
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin p)
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin p) k) A :=
    .localization_away g
  have hA : Algebra.IsStandardSmoothOfRelativeDimension p k A := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans p 0 k (MvPolynomial (Fin p) k) A
  have h₂ : Algebra.IsStandardSmoothOfRelativeDimension a A B := by
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial A (Fin a)
  have hB : Algebra.IsStandardSmoothOfRelativeDimension (a + p) k B := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans p a k A B
  have : Algebra.IsStandardSmooth k A := hA.isStandardSmooth
  have : Algebra.IsStandardSmooth A B := h₂.isStandardSmooth
  have : Algebra.IsStandardSmooth k B := hB.isStandardSmooth
  let V : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨(algSpec (CommRingCat.of k)).obj (op (.of k A)), smoothSeparatedFiniteType_algSpec A⟩
  let U : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨(algSpec (CommRingCat.of k)).obj (op (.of k B)), smoothSeparatedFiniteType_algSpec B⟩
  let j₀ := Spec.map (CommRingCat.ofHom (productChart k a p A).toRingHom)
  have hj₀ : IsOpenImmersion j₀ := isOpenImmersion_productChart a A g
  let f : U ⟶ V := ObjectProperty.homMk
    ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)).op)
  let s : V ⟶ U := ObjectProperty.homMk ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    { constantCoeff with commutes' := fun r ↦ constantCoeff_C _ _ : B →ₐ[k] A }).op)
  let j : U ⟶ Y := ObjectProperty.homMk (Over.homMk (j₀ ≫ c) ((Category.assoc _ _ _).trans
    ((congrArg (j₀ ≫ ·) hc).trans ((Spec.map_comp _ _).symm.trans (congrArg Spec.map
      (CommRingCat.hom_ext (productChart k a p A).comp_algebraMap))))))
  have hj : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion (j₀ ≫ c))
  have hcl {u : U.obj.left} (hu : u ∈ closedPoints U.obj.left) :=
    exists_eq_of_mem_closedPoints (x := u) a A g hu
  have : JacobsonSpace (Spec (CommRingCat.of (MvPolynomial (Fin a ⊕ Fin p) k))) :=
    inferInstanceAs (JacobsonSpace (PrimeSpectrum (MvPolynomial (Fin a ⊕ Fin p) k)))
  have : JacobsonSpace U.obj.left := .of_isOpenEmbedding j₀.isOpenEmbedding
  have hSj := hS.preimage j.hom.left.continuous
  have hSj' := hS'.preimage j.hom.left.continuous
  have hs : IsClosedImmersion s.hom.left :=
    IsClosedImmersion.spec_of_surjective _ fun x ↦ ⟨C x, constantCoeff_C _ x⟩
  refine ⟨U, V, j, f, s, hj, HasRingHomProperty.Spec_iff.2
    ((RingHom.smooth_algebraMap (R := A) (S := B)).2 inferInstance), hs, ?_, ?_, ?_, fun u ↦ ?_, ?_⟩
  · refine ObjectProperty.hom_ext _ (((algSpec (CommRingCat.of k)).map_comp _ _).symm.trans
      (Eq.trans (congrArg (algSpec (CommRingCat.of k)).map ?_) ((algSpec _).map_id _)))
    exact op_comp.symm.trans (congrArg Quiver.Hom.op (CommAlgCat.hom_ext (AlgHom.ext fun x ↦
      constantCoeff_C _ x)))
  · refine hy.mem_open j.hom.left.isOpenEmbedding.isOpen_range ?_
    obtain ⟨x, hx⟩ := exists_comap_productChart a A g hg
    exact ⟨x, congrArg c hx⟩
  · rintro ⟨m, n⟩ hmn
    obtain ⟨v, hv, hv'⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 hmn
    have h₁ : m = p := by
      by_contra hne
      exact (pairwise_disjoint_dimensionLocus V.obj hne).le ⟨hv, by
        rw [dimensionLocus_algSpec]; trivial⟩
    have h₂ : n = a + p := by
      by_contra hne
      exact (pairwise_disjoint_dimensionLocus U.obj hne).le ⟨hv', by
        rw [dimensionLocus_algSpec]; trivial⟩
    subst h₁ h₂
    push_cast
    ring
  · have hfs := hS'.preimage (f.hom.left ≫ s.hom.left ≫ j.hom.left).continuous
    have hiff {u : U.obj.left} (hu : u ∈ closedPoints U.obj.left) : j.hom.left u ∈ S ↔
        (f.hom.left ≫ s.hom.left ≫ j.hom.left) u ∈ S' := by
      obtain ⟨z, s₀, h0, h1, h2⟩ := hcl hu
      have h3 := (h z s₀ h0).1
      rwa [← h1, ← h2] at h3
    exact ⟨fun hu ↦ hSj.subset_of_inter_closedPoints_subset hfs (fun u hu ↦ (hiff hu.2).1 hu.1) hu,
      fun hu ↦ hfs.subset_of_inter_closedPoints_subset hSj (fun u hu ↦ (hiff hu.2).2 hu.1) hu⟩
  · refine hSj'.subset_of_inter_closedPoints_subset
      s.hom.left.isClosedEmbedding.isClosed_range.isLocallyClosed fun u hu ↦ ?_
    obtain ⟨z, s₀, h0, h1, h2⟩ := hcl hu.2
    refine ⟨f.hom.left u, j₀.isOpenEmbedding.injective ?_⟩
    have hz : z = 0 := (h z s₀ h0).2 (h1 ▸ hu.1)
    exact h2.trans ((h1.trans (by rw [hz])).symm)

/-- **A transversal pair near the translate of a point**, from the closed points of a chart in other
coordinates, if the translation keeps both parts. -/
theorem exists_transversal_of_translation [IsAlgClosed k]
    {Y : (smoothSeparatedFiniteType k).FullSubcategory} {a p : ℕ} {V : Type u}
    (c : Spec (.of (MvPolynomial V k)) ⟶ Y.obj.left) [IsOpenImmersion c]
    (hc : c ≫ Y.obj.hom = Spec.map (CommRingCat.ofHom (algebraMap k _))) (τ : Y.obj ≅ Y.obj)
    {S S' : Set Y.obj.left} (hS : IsLocallyClosed S) (hS' : IsLocallyClosed S')
    (hτ : τ.hom.left ⁻¹' S = S) (hτ' : τ.hom.left ⁻¹' S' = S')
    {e : MvPolynomial (Fin a ⊕ Fin p) k ≃ₐ[k] MvPolynomial V k}
    (he : ∀ i, constantCoeff (e (X i)) = 0) {g : MvPolynomial (Fin p) k}
    (hg : constantCoeff g ≠ 0) (h : ∀ (z : Fin a → k) (s : Fin p → k), eval s g ≠ 0 →
      (c (pointToPoint fun i ↦ eval (Sum.elim z s) (e.symm (X i))) ∈ S ↔
          c (pointToPoint fun i ↦ eval (Sum.elim 0 s) (e.symm (X i))) ∈ S') ∧
        (c (pointToPoint fun i ↦ eval (Sum.elim z s) (e.symm (X i))) ∈ S' → z = 0))
    {y : Y.obj.left} (hy : y ⤳ τ.hom.left (c (pointToPoint fun _ ↦ (0 : k)))) :
    ∃ (U V : (smoothSeparatedFiniteType k).FullSubcategory) (j : U ⟶ Y)
      (f : U ⟶ V) (s : V ⟶ U), IsOpenImmersion j.hom.left ∧ Smooth f.hom.left ∧
        IsClosedImmersion s.hom.left ∧ s ≫ f = 𝟙 V ∧ y ∈ Set.range j.hom.left ∧
        (∀ p : ℕ × ℕ, dimensionPairLocus s.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = -a) ∧
        (∀ u, j.hom.left u ∈ S ↔ j.hom.left (s.hom.left (f.hom.left u)) ∈ S') ∧
        ∀ u, j.hom.left u ∈ S' → u ∈ Set.range s.hom.left := by
  let e₀ : Spec (CommRingCat.of (MvPolynomial (Fin a ⊕ Fin p) k)) ⟶
      Spec (CommRingCat.of (MvPolynomial V k)) :=
    Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom)
  have : IsIso (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) :=
    e.symm.toRingEquiv.toCommRingCatIso.isIso_hom
  have : IsIso τ.hom.left := inferInstanceAs (IsIso ((Over.forget _).map τ.hom))
  have hv (y : Fin a ⊕ Fin p → k) : (e₀ ≫ c ≫ τ.hom.left) (pointToPoint y) =
      τ.hom.left (c (pointToPoint fun i ↦ eval y (e.symm (X i)))) :=
    congrArg (fun x ↦ τ.hom.left (c x)) (comap_pointToPoint e.symm.toAlgHom y)
  have hmem {T : Set Y.obj.left} (hT : τ.hom.left ⁻¹' T = T) (y : Fin a ⊕ Fin p → k) :
      (e₀ ≫ c ≫ τ.hom.left) (pointToPoint y) ∈ T ↔
        c (pointToPoint fun i ↦ eval y (e.symm (X i))) ∈ T := by
    rw [hv]
    exact Set.ext_iff.1 hT _
  refine exists_transversal_of_chart (e₀ ≫ c ≫ τ.hom.left) ?_ hS hS' hg (fun z s hs ↦ ?_) ?_
  · rw [Category.assoc, Category.assoc, Over.w, hc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun θ ↦ Spec.map (CommRingCat.ofHom θ)) e.symm.toAlgHom.comp_algebraMap
  · rw [hmem hτ, hmem hτ', hmem hτ']
    exact h z s hs
  · have h₀ : (aeval fun _ ↦ (0 : k)).comp e.toAlgHom = aeval fun _ ↦ (0 : k) :=
      algHom_ext fun i ↦ by simpa using he i
    rw [hv]
    refine (congrArg (fun x ↦ y ⤳ τ.hom.left (c (pointToPoint x))) (funext fun i ↦ ?_)).mp hy
    simpa using DFunLike.congr_fun h₀ (e.symm (X i))

end MainEquivalence

end
