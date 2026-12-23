import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionSquare

/-!
# The geometry of the map to pairs on a section chart

Let `U = Spec R` be open in the lattice ambient of level `b`, `κ : U × J → q⁻¹U` a closed
immersion over `U` into the graphs, `J = Spec K`, and `g` a closed immersion of the ambient of
level `a` into that of level `b`, over `R`, with `κ(u, j) V = g (u, j V)`. Over `W = U × Amb b` the
map to pairs restricts on `γ = κ × 1` to `ι h`, where `h` is the shear `(u, j, V) ↦ (u, j V)` and
`ι = (fst, g)`, and both `γ` and `ι` are closed immersions. These are the data of the local form
of a twisted exterior product.

## Main results

* `LanglandsSatake.smoothSeparated_graphAmbient`, `LanglandsSatake.smoothSeparated_familySource`
* `LanglandsSatake.exists_sectionGeometry`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands
  ClassicalLanglands.ProperComparison

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The lattice ambient is a variety. -/
theorem smoothSeparated_latticeAmbient (N : ℕ) : smoothSeparated k (ρ.latticeAmbient N k) := by
  have := ρ.isProper_latticeAmbient N k
  exact ⟨ρ.smooth_latticeAmbient N k, inferInstance, inferInstance⟩

/-- The graph ambient is a variety. -/
theorem smoothSeparated_graphAmbient (a b : ℕ) : smoothSeparated k (graphAmbient ρ a b) := by
  refine ⟨smooth_graphAmbient ρ a b, ?_, quasiCompact_graphAmbient ρ a b⟩
  have := isClosedUnderFiniteProducts_overObj (S := Spec (CommRingCat.of k)) @IsSeparated.{u}
  refine ObjectProperty.prop_product (P := MorphismProperty.overObj @IsSeparated.{u}) fun j => ?_
  have : IsProper (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom :=
    isProper_sigmaDesc _ _ fun d => Grassmannian.isProper_toBase k _ d
  exact inferInstanceAs (IsSeparated ((graphOpens k (ρ.Slots j a) (ρ.Slots j b)).ι ≫
    (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).hom))

/-- The ambient over a smooth algebra is a variety. -/
theorem smoothSeparated_familySource (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (N : ℕ) : smoothSeparated k (familySource ρ R N) := by
  have hA := smoothSeparated_latticeAmbient ρ N
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
    exact RingHom.smooth_algebraMap.2 inferInstance
  have hp := isPullback_ambientProjection ρ N R
  have : Smooth (ρ.ambientProjection N R).left := ρ.smooth_projection N R
  have := hA.1
  have := hA.2.1
  have := hA.2.2
  have : IsSeparated (ρ.latticeAmbient N R).hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) hp hA.2.1
  have : QuasiCompact (ρ.latticeAmbient N R).hom :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hp hA.2.2
  have : IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k R))) := inferInstance
  refine ⟨?_, inferInstanceAs (IsSeparated ((ρ.latticeAmbient N R).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R)))),
    inferInstanceAs (QuasiCompact ((ρ.latticeAmbient N R).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩
  rw [← Over.w (ρ.ambientProjection N R)]
  infer_instance

variable {a : ℕ} {S : Type u} [CommRing S] [Algebra k S]

/-- The pair of a point closed in an open with the projection is closed over that open. -/
theorem exists_isClosedImmersion_pairPoint {X : Over (Spec (CommRingCat.of k))}
    (f : parameterSpace (k := k) S ⟶ X) (U : X.left.Opens)
    (f' : Spec (CommRingCat.of S) ⟶ U.toScheme) (hf : f' ≫ U.ι = f.left) [IsClosedImmersion f']
    (V : (X ⨯ ρ.latticeAmbient a k).left.Opens)
    (hV : V = (prod.fst : X ⨯ ρ.latticeAmbient a k ⟶ X).left ⁻¹ᵁ U) :
    ∃ g : (familySource ρ S a).left ⟶ V.toScheme, IsClosedImmersion g ∧
      g ≫ V.ι = (prod.lift (familyParameter ρ S a ≫ f) (ρ.ambientProjection a S)).left := by
  subst hV
  obtain ⟨g, hg, hp⟩ := exists_isPullback_pairPoint ρ a f U f' hf
  exact ⟨g, MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp.flip inferInstance, hg⟩

variable {R K : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] [CommRing K] [Algebra k K]
  [Algebra.Smooth k (R ⊗[k] K)] {b : ℕ}
  (C : ∀ j, Matrix (ρ.Slots j a) (ρ.Slots j a) (R ⊗[k] K)) (hC : ∀ j, ∃ D, C j * D = 1)
  (u : parameterSpace (k := k) R ⟶ ρ.latticeAmbient b k) [IsOpenImmersion u.left]
  (p : parameterSpace (k := k) (R ⊗[k] K) ⟶ graphAmbient ρ a b)
  (hq : p.left ≫ (graphLattice ρ a b).left = Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K).toRingHom) ≫ u.left)
  (p' : Spec (CommRingCat.of (R ⊗[k] K)) ⟶
    ((graphLattice ρ a b).left ⁻¹ᵁ u.left.opensRange).toScheme)
  (hp : p' ≫ Scheme.Opens.ι _ = p.left) [IsClosedImmersion p']
  (g : familySource ρ R a ⟶ familySource ρ R b) [IsClosedImmersion g.left]
  (hg : g ≫ familyParameter ρ R b = familyParameter ρ R a)
  (hact : prod.lift (familyParameter ρ (R ⊗[k] K) a ≫ p)
      (ρ.ambientProjection a (R ⊗[k] K)) ≫ graphAct ρ a b =
    familyMap ρ a (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) C hC ≫ g ≫
      ρ.ambientProjection b R)

/-- The ambient over a smooth algebra, as a variety. -/
abbrev familyVariety (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] (N : ℕ) :
    SmoothVariety k :=
  ⟨familySource ρ R N, smoothSeparated_familySource ρ R N⟩

/-- The pairs of a graph and a lattice, as a variety. -/
abbrev graphPairs (a b : ℕ) : SmoothVariety k :=
  ⟨graphAmbient ρ a b ⨯ ρ.latticeAmbient a k, smoothSeparated_prod
    (smoothSeparated_graphAmbient ρ a b) (smoothSeparated_latticeAmbient ρ a)⟩

/-- The pairs of lattices, as a variety. -/
abbrev latticePairs (b : ℕ) : SmoothVariety k :=
  ⟨ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k, smoothSeparated_prod
    (smoothSeparated_latticeAmbient ρ b) (smoothSeparated_latticeAmbient ρ b)⟩

/-- The map to pairs as a map of varieties. -/
abbrev pairVarietyHom (a b : ℕ) : graphPairs ρ a b ⟶ latticePairs ρ b :=
  ObjectProperty.homMk (graphPair ρ a b)

/-- The pairs of lattices whose first one lies in an open piece. -/
abbrev pairBase : (latticePairs ρ b).obj.left.Opens :=
  (prod.fst : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _).left ⁻¹ᵁ u.left.opensRange

/-- Maps of varieties agreeing after a map whose underlying map is a monomorphism agree. -/
theorem hom_eq_of_comp_mono {A B D : SmoothVariety k} {f f' : A ⟶ B} (m : B ⟶ D)
    [Mono (toSchemeHom m)] (h : f ≫ m = f' ≫ m) : f = f' :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (toSchemeHom m)).1 (congrArg (fun t : A ⟶ D => toSchemeHom t) h)))

include hq p' hp hg hact in
/-- **The geometry of a section chart.** Over `W = fst⁻¹ U` the pair of the section and the
projection, and the pair of the inclusion of `U` and `g`, are closed immersions carrying the map
to pairs to the shear. -/
theorem exists_sectionGeometry :
    ∃ (γ : familyVariety ρ (R ⊗[k] K) a ⟶ restrictOpen (graphPairs ρ a b)
        (toSchemeHom (pairVarietyHom ρ a b) ⁻¹ᵁ pairBase ρ u))
      (ι : familyVariety ρ R a ⟶ restrictOpen (latticePairs ρ b) (pairBase ρ u)),
      IsClosedImmersion (toSchemeHom γ) ∧ IsClosedImmersion (toSchemeHom ι) ∧
      γ ≫ openInclusion (graphPairs ρ a b) (toSchemeHom (pairVarietyHom ρ a b) ⁻¹ᵁ pairBase ρ u) =
        ObjectProperty.homMk (prod.lift (familyParameter ρ (R ⊗[k] K) a ≫ p)
          (ρ.ambientProjection a (R ⊗[k] K))) ∧
      ι ≫ openInclusion (latticePairs ρ b) (pairBase ρ u) = ObjectProperty.homMk
        (prod.lift (familyParameter ρ R a ≫ u) (g ≫ ρ.ambientProjection b R)) ∧
      γ ≫ restrictHom (pairVarietyHom ρ a b) (pairBase ρ u) _ le_rfl =
        (ObjectProperty.homMk (familyMap ρ a
          (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] K) C hC) :
            familyVariety ρ (R ⊗[k] K) a ⟶ familyVariety ρ R a) ≫ ι := by
  let π := pairVarietyHom ρ a b
  let W := pairBase ρ u
  have hpair : graphPair ρ a b ≫ prod.fst = prod.fst ≫ graphLattice ρ a b := prod.lift_fst _ _
  obtain ⟨γ', hγc, hγ⟩ := exists_isClosedImmersion_pairPoint ρ p _ p' hp
    (toSchemeHom π ⁻¹ᵁ W) (by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ?_)
      exact iff_of_eq (congrArg (fun f : _ ⟶ ρ.latticeAmbient b k =>
        f.left x ∈ u.left.opensRange) hpair))
  let e := u.left.isoOpensRange
  obtain ⟨ι', hιc, hι⟩ := exists_isClosedImmersion_pairPoint ρ u _ e.hom
    u.left.isoOpensRange_hom_ι W rfl
  let γ : familyVariety ρ (R ⊗[k] K) a ⟶ restrictOpen (graphPairs ρ a b) (toSchemeHom π ⁻¹ᵁ W) :=
    ObjectProperty.homMk (Over.homMk γ' (by
      show γ' ≫ Scheme.Opens.ι _ ≫ _ = _
      rw [reassoc_of% hγ]
      exact Over.w _))
  let ι : familyVariety ρ R a ⟶ restrictOpen (latticePairs ρ b) W :=
    ObjectProperty.homMk (Over.homMk (g.left ≫ ι') (by
      show (g.left ≫ ι') ≫ W.ι ≫ _ = _
      rw [Category.assoc, reassoc_of% hι, Over.w, Over.w]))
  have hγ' : γ ≫ openInclusion (graphPairs ρ a b) (toSchemeHom π ⁻¹ᵁ W) = ObjectProperty.homMk
      (prod.lift (familyParameter ρ (R ⊗[k] K) a ≫ p) (ρ.ambientProjection a (R ⊗[k] K))) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext hγ)
  have hι' : ι ≫ openInclusion (latticePairs ρ b) W = ObjectProperty.homMk
      (prod.lift (familyParameter ρ R a ≫ u) (g ≫ ρ.ambientProjection b R)) := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    show (g.left ≫ ι') ≫ W.ι = _
    rw [Category.assoc, hι, ← Over.comp_left, prod.comp_lift, reassoc_of% hg]
    rfl
  refine ⟨γ, ι, hγc, inferInstanceAs (IsClosedImmersion (g.left ≫ ι')), hγ', hι', ?_⟩
  have : Mono (toSchemeHom (openInclusion (latticePairs ρ b) W)) := inferInstanceAs (Mono W.ι)
  refine hom_eq_of_comp_mono (openInclusion (latticePairs ρ b) W) ?_
  rw [Category.assoc, Category.assoc]
  rw [restrictHom_comp, reassoc_of% hγ', hι']
  refine ObjectProperty.hom_ext _ ?_
  show prod.lift _ _ ≫ graphPair ρ a b = familyMap ρ a _ C hC ≫ prod.lift _ _
  apply Limits.prod.hom_ext
  · rw [Category.assoc, Category.assoc, hpair, prod.lift_fst_assoc, prod.lift_fst]
    refine Over.OverMorphism.ext ?_
    simp only [Over.comp_left, Over.homMk_left, Category.assoc]
    rw [hq]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u.left) (familyMap_parameter ρ a _ C hC).symm).trans (Category.assoc _ _ _))
  · rw [Category.assoc, Category.assoc, show graphPair ρ a b ≫ prod.snd = graphAct ρ a b from
      prod.lift_snd _ _, prod.lift_snd, hact]

end SatakePackage.LanglandsSatake

end
