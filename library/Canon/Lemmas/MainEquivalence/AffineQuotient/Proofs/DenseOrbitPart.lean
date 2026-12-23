import Canon.Lemmas.MainEquivalence.AffineQuotient.DenseOrbits
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.InvertiblePart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PoleCrystals

/-!
# Open orbits are dense

An open orbit in an integral affine scheme, the complement of the zeros of one semi-invariant
function, is a dense part of the quotient stack: sections of vector bundles are determined there.
It is the classifying stack of the stabiliser.  Functions there are constant, so the semi-invariant
function is the only section of its line up to scalars.

## Main results

* `MainEquivalence.exists_eq_smul_id_of_isClassifyingStack`: functions on a classifying stack.
* `MainEquivalence.IsOpenOrbit.exists_densePart`: the orbit is dense.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack FDComod HopfAlgebra
open LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.DerivedFoundations SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {B Z : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ B.obj}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftPullback isTriangulated_pullbackColourMap
  linearColours

/-- **Functions on a classifying stack** are constant. -/
theorem exists_eq_smul_id_of_isClassifyingStack (hη : IsClassifyingStack k H η)
    (φ : 𝟙_ (ColoursQCoh hm B) ⟶ 𝟙_ _) : ∃ a : k, φ = a • 𝟙 _ := by
  obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated k) η
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  have h₀ := isRepresentationClass_tensorPow hη (hc (degreeZero (𝟙_ _))) 0
  rw [pow_zero] at h₀
  let F := pullbackColourMap hm s
  let e := Functor.Monoidal.εIso F
  have := linear_pullbackColourMap hm s
  obtain ⟨a, ha⟩ := exists_eq_smul_unit hm (e.hom ≫ F.map φ ≫ e.inv)
  refine ⟨a, by_contra fun h => id_tensorUnit_ne_zero (hm := hm) ?_⟩
  have := isIso_of_simple hη (V := 𝟙_ _) (W := 𝟙_ _) (M := 𝟙_ _) (N := 𝟙_ _) h₀ h₀ (sub_ne_zero.2 h)
  have h₁ : F.map (φ - a • 𝟙 _) = 0 := by
    rw [Functor.map_sub, Functor.map_smul, CategoryTheory.Functor.map_id, sub_eq_zero,
      ← cancel_epi e.hom, ← cancel_mono e.inv, Category.assoc, ha]
    simp
  exact IsZero.eq_of_src ((IsZero.of_mono_eq_zero _ h₁).of_iso e) _ _

/-- **An open orbit in an integral scheme is dense** in the quotient stack, and every section
of the line of its equation that is not zero splits exactly there. -/
theorem IsOpenOrbit.exists_densePart [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    {P : Type u} [CommRing P] [HopfAlgebra k P] [Algebra.Smooth k P] {BP : Prestack k}
    {ηP : classifyingPoints k P ⟶ BP.obj} {π : H →ₐc[k] P} {f : Z ⟶ B} {d : BP ⟶ B}
    (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    (hP : IsClassifyingStack k P ηP) {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    {c : AffineCoaction k H R} {v : R →ₐ[k] k} {r : R} (hv : IsOpenOrbit c v π (Ideal.span {r}))
    {χ : H} (hχ : IsGroupLikeElem k χ) (hr : c.coact r = χ ⊗ₜ r) {ν : P →ₗ[k] k}
    (hν : RightComodule.IsNormalizedIntegral ν) (hd : IsInducedClassifyingMap π ηP η d)
    {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj}
    (h : IsAffineQuotient η c ζ f) :
    ∃ (J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z))
      (S : Set (Z.points _⦋0⦌)) (hS : ∀ y z, SSet.Edge y z → y ∈ S → z ∈ S)
      (t : BP ⟶ subprestack Z hS),
      (∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z') ∧
      (∀ z, z ∈ S ↔ J z = ⊤) ∧ InfinityCat.IsEquivalence (Hom.points t) ∧
      t ≫ subprestackMap Z hS ≫ f = d ∧
      IsAffineMorphism (Hom.points (t ≫ subprestackMap Z hS)) ∧
      (∀ {V : FDComod.{u, u} k H} {E : ColoursQCoh hm B},
        IsRepresentationClass η (degreeZero V) (toSkeleton E) →
        ∀ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E,
          (pullbackColourMap hm (t ≫ subprestackMap Z hS)).map κ = 0 → κ = 0) ∧
      ∀ {O : ColoursQCoh hm B},
        IsRepresentationClass η (degreeZero (characterComodule χ hχ)) (toSkeleton O) →
        ∀ κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O, κ ≠ 0 →
          ∀ z, z ∈ S ↔ IsSplitMono ((pullbackColourMap hm (pointSlice.toBase Z z)).map κ) := by
  have : Algebra.FiniteType k P := .of_surjective (π : H →ₐ[k] P) hv.surjective
  have hinj : Function.Injective (orbitMap c v) := hv.injective_orbitMap fun h₀ =>
    bot_ne_top (Ideal.map_bot.symm.trans (h₀ ▸ hv.map_eq_top))
  obtain ⟨t, ht, htf⟩ := hv.exists_isEquivalence hη h hP hd
  let g := t ≫ orbitPartι ζ _
  have hg : g ≫ f = d := (Category.assoc _ _ _).trans htf
  have hga : IsAffineMorphism (Hom.points g) :=
    isAffineMorphism_of_comp_affine g (h.isAffineMorphism hη)
      (hg ▸ isAffineMorphism_of_isNormalizedIntegral hη hP hv.surjective hν hd)
  -- the ideals of a line
  obtain ⟨ρ, hρ, -⟩ := exists_isRepresentationClass hη
  obtain ⟨O₀, hO₀⟩ : ∃ O₀ : ColoursQCoh hm B, toSkeleton O₀ = ρ (degreeZero
    (characterComodule χ hχ)) := Quotient.exists_rep _
  obtain ⟨-, J₀, hJ₀, -, hJI₀⟩ := h.exists_semiInvariantSection (hm := hm) hχ
    (O := O₀) (hO₀ ▸ hρ _) hη hr
  have hSJ {J : ∀ z : Z.points _⦋0⦌, Ideal (pointRing (animatedAlgebras.piZero k) Z.proj z)}
      (hJ : ∀ ⦃z z' : Z.points _⦋0⦌⦄ (e : Edge z z'),
        (J z).map (pointMap (animatedAlgebras.piZero k) Z.proj e).hom = J z')
      (hJI : ∀ (A : CommAlgCat.{u} k) (τ : _ →ₐ[k] A),
        J (imagePoint ζ (quotientPoint c A τ)) = ⊤ ↔ (Ideal.span {r}).map τ = ⊤) :=
    hv.mem_coveredPoints_iff h (J := J) hJ ((hJI (.of k k) _).2 hv.map_eq_top) fun A τ =>
      (hJI A τ).1
  obtain ⟨s, -⟩ := exists_isTrivialTorsorPoint k P (isEquivalence_toAnimated k) ηP
  have hs := (vertex_mem_fullSubcomplex_iff _).1 ((Hom.points (s ≫ t)).app _ (groundPoint k).1.1).2
  have hdense {V : FDComod.{u, u} k H} {E : ColoursQCoh hm B}
      (hE : IsRepresentationClass η (degreeZero V) (toSkeleton E))
      (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj E) (hκ : (pullbackColourMap hm g).map κ = 0) :
      κ = 0 := by
    obtain ⟨J, hJ, hJκ, hJ₁⟩ :=
      exists_pointIdeals_of_section (toSkeleton_pullback_mem_bundleClasses f
        (mem_bundleClasses_of_isRepresentationClass hη hE)) κ
    refine h.eq_zero_of_orbitMap hη hH hinj hJ (fun z => (hJκ z).1) hJ₁ (hJ₁ _
      (eq_bot_of_isField (discreteImage ζ (quotientPoint c (.of k k) _))
        (Field.toIsField k) fun h₁ => map_ne_zero_of_isSplitMono s g ((hJκ _).1 ?_) hκ))
    have h₂ := (hv.mem_coveredPoints_iff h (J := fun z => J z * J₀ z) (fun z z' e => by
      rw [Ideal.map_mul, hJ, hJ₀]) (by rw [h₁, (hJI₀ (.of k k) _).2 hv.map_eq_top, Ideal.top_mul])
      (fun A τ h₂ => (hJI₀ A τ).1 (top_le_iff.1 (h₂ ▸ Ideal.mul_le_right))) _).1 hs
    exact top_le_iff.1 (h₂ ▸ Ideal.mul_le_left)
  refine ⟨J₀, _, coveredPoints_forward _ _, t, hJ₀, hSJ hJ₀ hJI₀, ht, htf, hga, hdense,
    fun {O} hO κ hκ z => ?_⟩
  obtain ⟨κ₀, J, hJ, hJκ, hJI⟩ := h.exists_semiInvariantSection hχ hO hη hr
  have hκ₀ := isIso_map_of_ne_zero hχ hO hP hd hg
    (map_ne_zero_of_isSplitMono s g ((hJκ _).1 ((hSJ hJ hJI _).1 hs)))
  let e := Functor.Monoidal.εIso (pullbackColourMap hm g)
  obtain ⟨a, ha⟩ := exists_eq_smul_id_of_isClassifyingStack hP
    (e.hom ≫ (pullbackColourMap hm g).map κ ≫ inv ((pullbackColourMap hm g).map κ₀) ≫ e.inv)
  have := linear_pullbackColourMap hm g
  have h₁ : κ = a • κ₀ := sub_eq_zero.1 (hdense hO _ (by
    rw [Functor.map_sub, Functor.map_smul, sub_eq_zero, ← cancel_epi e.hom,
      ← cancel_mono (inv ((pullbackColourMap hm g).map κ₀)), ← cancel_mono e.inv]
    simpa using ha))
  have ha₀ : a ≠ 0 := fun h₂ => hκ (by rw [h₁, h₂, zero_smul])
  have := linear_pullbackColourMap hm (pointSlice.toBase Z z)
  rw [hSJ hJ hJI, hJκ, h₁, Functor.map_smul]
  exact ⟨fun ⟨⟨r, hr⟩⟩ => ⟨⟨a⁻¹ • r, by
      rw [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ ha₀, one_smul, hr]⟩⟩,
    fun ⟨⟨r, hr⟩⟩ => ⟨⟨a • r, by rw [Linear.comp_smul, ← Linear.smul_comp, hr]⟩⟩⟩

end MainEquivalence
