import Canon.Lemmas.SatakeTheory.Existence.AgreementLocus
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.AffineLifts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.ColourTuples
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.DiagonalCharts
import Mathlib.AlgebraicGeometry.Morphisms.LocalIso

/-!
# Charts of the tuples of a colour

The tuples of points of a smooth projective curve with the labels of a colour are the points of an
open part of a power of the curve.  One smooth affine scheme covers them.

## Main definitions

* `SatakeTheory.IsTupleChart`: the tuple of a smooth affine scheme covers all tuples.

## Main results

* `SatakeTheory.exists_tupleChart`: there is such a chart;
* `SatakeTheory.exists_tupleChart_derivation`: one with a function that is invertible only where two
  given points are disjoint.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement
  TopologicalSpace
open AlgebraicGeometry.BeilinsonDrinfeld (power coord tuple)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A smooth affine chart of the tuples of a colour: it covers them smooth locally, pairs of maps to
it with one tuple are the points of a smooth affine scheme over it, and it is locally an open part
of the power of the curve. -/
structure IsTupleChart (c : FactorisationColour.{u + 1}) {A : Type u} [CommRing A] [Algebra k A]
    (x : (colourTuples X c).obj (CommAlgCat.of k A)) : Prop where
  exists_lift {R : CommAlgCat.{u} k} (y : (colourTuples X c).obj R) :
    ∃ (R' : CommAlgCat.{u} k) (f : R ⟶ R') (s : CommAlgCat.of k A ⟶ R'),
      f.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap f.hom.toRingHom) ∧
        (colourTuples X c).map s x = (colourTuples X c).map f y
  exists_pairs : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra A B)
    (_ : IsScalarTower k A B) (_ : Algebra.Smooth A B) (t : CommAlgCat.of k A ⟶ CommAlgCat.of k B),
    (∀ {R : CommAlgCat.{u} k} (β : CommAlgCat.of k B ⟶ R), (colourTuples X c).map (t ≫ β) x =
      (colourTuples X c).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β) x) ∧
    ∀ {R : CommAlgCat.{u} k} (f g : CommAlgCat.of k A ⟶ R),
      (colourTuples X c).map f x = (colourTuples X c).map g x → ∃! β : CommAlgCat.of k B ⟶ R,
        CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B) ≫ β = g ∧ t ≫ β = f
  exists_isOpenImmersion (p : PrimeSpectrum A) : ∃ f : A, p ∈ PrimeSpectrum.basicOpen f ∧
    IsOpenImmersion (testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f))) ≫
      tuple fun i : ULift.{u} c.Label => x.1 i.down).left

namespace IsTupleChart

section Local

variable {Y : Over (Spec (CommRingCat.of k))} {A : Type u} [CommRing A] [Algebra k A]
  (x : testScheme (CommAlgCat.of k A) ⟶ Y)

/-- A local isomorphism from an affine scheme is an open immersion on small basic opens. -/
theorem isLocalIso_iff : IsLocalIso x.left ↔ ∀ p : PrimeSpectrum A, ∃ f : A,
    p ∈ PrimeSpectrum.basicOpen f ∧ IsOpenImmersion
      (testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f))) ≫ x).left := by
  have hopen (f : A) : IsOpenImmersion
      (testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f)))).left :=
    IsOpenImmersion.of_isLocalization (R := A) (S := Localization.Away f) f
  have hrange (f : A) : Set.range
      (testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (Localization.Away f)))).left =
        (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  refine ⟨fun h p => ?_, fun h => ⟨fun p => ?_⟩⟩
  · obtain ⟨U, hpU, hU⟩ := h.exists_isOpenImmersion p
    obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hf⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU U.isOpen
    refine ⟨f, hpf, ?_⟩
    have hr := (hrange f).trans_subset (hf.trans U.range_ι.ge)
    have : IsOpenImmersion (IsOpenImmersion.lift U.ι _ hr ≫ U.ι) :=
      (IsOpenImmersion.lift_fac U.ι _ hr).symm ▸ hopen f
    have := IsOpenImmersion.of_comp (IsOpenImmersion.lift U.ι _ hr) U.ι
    rw [Over.comp_left, ← IsOpenImmersion.lift_fac U.ι _ hr, Category.assoc]
    infer_instance
  · obtain ⟨f, hpf, hf⟩ := h p
    have := hopen f
    refine ⟨(testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A
      (Localization.Away f)))).left.opensRange, (hrange f).ge hpf, ?_⟩
    rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc]
    exact inferInstanceAs (IsOpenImmersion (_ ≫ (_ ≫ x : testScheme _ ⟶ Y).left))

/-- An open immersion is a local isomorphism. -/
theorem isLocalIso_of_isOpenImmersion {S T : Scheme.{u}} (f : S ⟶ T) [IsOpenImmersion f] :
    IsLocalIso f :=
  ⟨fun _ => ⟨⊤, trivial, inferInstance⟩⟩

/-- A local isomorphism is smooth. -/
theorem smooth_of_isLocalIso {S T : Scheme.{u}} (f : S ⟶ T) [IsLocalIso f] : Smooth f := by
  have : IsZariskiLocalAtSource (@Smooth.{u}) := HasRingHomProperty.instIsZariskiLocalAtSource
  have : MorphismProperty.ContainsIdentities (@Smooth.{u}) := ⟨fun _ => inferInstance⟩
  exact IsLocalIso.le_of_isZariskiLocalAtSource @Smooth _ _ f ‹_›

/-- **A quasi-compact open part of a smooth scheme is covered by one smooth affine scheme.** -/
theorem exists_openChart [Smooth Y.hom] {U : Y.left.Opens} (hU : IsCompact (U : Set Y.left)) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Smooth k A)
      (x : testScheme (CommAlgCat.of k A) ⟶ Y), Set.range x.left = U ∧ IsLocalIso x.left := by
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 hU
  let 𝒰 : U.toScheme.OpenCover := U.toScheme.affineCover.finiteSubcover
  let f (j) : 𝒰.X j ⟶ Y.left := 𝒰.f j ≫ U.ι
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (Sigma.desc f ≫ Y.hom)
  have : IsAffine T.left := inferInstanceAs (IsAffine (∐ 𝒰.X))
  obtain ⟨A, ⟨i⟩⟩ := LanglandsTheory.UnitLocus.exists_iso_testScheme T
  let x : testScheme A ⟶ Y := i.inv ≫ Over.homMk (Sigma.desc f)
  have : IsIso i.inv.left := inferInstanceAs (IsIso ((Over.forget _).map i.inv))
  have hx : IsLocalIso x.left := IsZariskiLocalAtSource.comp (IsZariskiLocalAtSource.sigmaDesc
    fun j => isLocalIso_of_isOpenImmersion (f j)) i.inv.left
  have hr : Set.range x.left = U := by
    have h : x.left = (i.inv.left ≫ Sigma.desc 𝒰.f) ≫ U.ι := (congrArg (i.inv.left ≫ ·)
      (Sigma.hom_ext _ _ fun j => by simp [f])).trans (Category.assoc _ _ _).symm
    rw [h, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (Scheme.Hom.surjective _), Set.image_univ, U.range_ι]
  have : Smooth (testScheme A).hom := by
    have := smooth_of_isLocalIso x.left
    rw [← Over.w x]
    infer_instance
  have h : (algebraMap k A).Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)).1 this
  exact ⟨A, inferInstance, inferInstance, RingHom.smooth_algebraMap.1 h, x, hr, hx⟩

end Local

section Open

variable (X) [IsSeparated X.hom] (c : FactorisationColour.{u + 1})

/-- Two coordinates of the power of a scheme. -/
def coordPair (i j : ULift.{u} c.Label) :
    (power X (ULift.{u} c.Label)).left ⟶ pullback X.hom X.hom :=
  pullback.lift (coord (𝟙 (power X _)) i).left (coord (𝟙 _) j).left
    ((Over.w _).trans (Over.w _).symm)

/-- The open part of the power of a separated scheme where points of different clusters are
disjoint. -/
def clusterOpen : (power X (ULift.{u} c.Label)).left.Opens where
  carrier := ⋂ (i) (j) (_ : ¬ c.cluster i.down j.down),
    coordPair X c i j ⁻¹' (Set.range (pullback.diagonal X.hom))ᶜ
  is_open' := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => (pullback.diagonal X.hom).isClosedEmbedding.isClosed_range
      |>.isOpen_compl.preimage (coordPair X c i j).continuous

variable {X c}

/-- Points of different clusters are disjoint when the tuple lies in the open part. -/
theorem isClusterDisjoint_iff {R : CommAlgCat.{u} k} {x : c.Label → (testScheme R ⟶ X)} :
    IsClusterDisjoint X c x ↔
      Set.range (tuple fun i : ULift.{u} c.Label => x i.down).left ⊆ clusterOpen X c := by
  let y := tuple fun i : ULift.{u} c.Label => x i.down
  have key (i j : ULift.{u} c.Label) :
      LiesOffGraphs (fun _ : PUnit.{1} => (x i.down).left) (𝟙 _) (x j.down).left ↔
        Set.range y.left ⊆ coordPair X c i j ⁻¹' (Set.range (pullback.diagonal X.hom))ᶜ := by
    have hw : (x i.down).left ≫ X.hom = (x j.down).left ≫ X.hom := (Over.w _).trans (Over.w _).symm
    have hc (i : ULift.{u} c.Label) : y.left ≫ (coord (𝟙 (power X _)) i).left = (x i.down).left :=
      congrArg CommaMorphism.left ((BeilinsonDrinfeld.coord_comp y (𝟙 _) i).symm.trans
        ((congrArg (coord · i) (Category.comp_id y)).trans (BeilinsonDrinfeld.coord_tuple _ i)))
    have he : y.left ≫ coordPair X c i j = pullback.lift _ _ hw := pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((hc i).trans (pullback.lift_fst _ _ _).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((hc j).trans (pullback.lift_snd _ _ _).symm)))
    rw [liesOffGraphs_iff_range_subset X.hom hw, ← he, ← Set.image_subset_iff, ← Set.range_comp]
    rfl
  exact ⟨fun h => Set.subset_iInter₂ fun i j => Set.subset_iInter fun hij =>
    (key i j).1 (h _ _ hij), fun h i j hij => (key ⟨i⟩ ⟨j⟩).2
      (Set.subset_iInter_iff.1 (Set.subset_iInter₂_iff.1 h ⟨i⟩ ⟨j⟩) hij)⟩

/-- A local isomorphism from an affine scheme to the open part is a chart of the tuples. -/
theorem of_isLocalIso {A : Type u} [CommRing A] [Algebra k A]
    {x : testScheme (CommAlgCat.of k A) ⟶ power X (ULift.{u} c.Label)} [IsLocalIso x.left]
    (hx : Set.range x.left = clusterOpen X c) :
    ∃ hd : IsClusterDisjoint X c fun i => coord x ⟨i⟩, IsTupleChart c ⟨_, hd⟩ := by
  have ht : (tuple fun i : ULift.{u} c.Label => coord x i) = x :=
    BeilinsonDrinfeld.power_hom_ext fun i => BeilinsonDrinfeld.coord_tuple _ i
  have := smooth_of_isLocalIso x.left
  have : IsSeparated (power X (ULift.{u} c.Label)).hom :=
    BeilinsonDrinfeld.property_power_hom @IsSeparated ‹_› _
  refine ⟨isClusterDisjoint_iff.2 (ht.symm ▸ hx.le), ⟨fun {R} y => ?_, ?_, ?_⟩⟩
  · let y' := tuple fun i : ULift.{u} c.Label => y.1 i.down
    obtain ⟨E, a, b, hp⟩ := exists_isPullback_testHom x y'
    have hp' := hp.map (Over.forget _)
    have : Smooth (testHom b).left := MorphismProperty.of_isPullback (P := @Smooth) hp' ‹_›
    refine ⟨E, b, a, smooth_of_testHom b, ?_, Subtype.ext (funext fun i => ?_)⟩
    · have hr : Set.range (testHom b).left = Set.univ := by
        change Set.range ((Over.forget _).map (testHom b)) = _
        rw [← hp'.isoPullback_hom_snd, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
          Set.range_eq_univ.2 (Scheme.Hom.surjective _), Set.image_univ,
          Scheme.Pullback.range_snd]
        exact Set.preimage_eq_univ_iff.2 ((isClusterDisjoint_iff.1 y.2).trans hx.ge)
      exact Set.range_eq_univ.1 hr
    · have := congrArg (coord · ⟨i⟩) hp.w
      simp only [BeilinsonDrinfeld.coord_comp, y', BeilinsonDrinfeld.coord_tuple] at this
      exact this
  · obtain ⟨B, _, _, _, _, _, t, h⟩ := exists_affineLifts x
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      CommAlgCat.ofHom t, fun {R} β => ?_, fun {R} f g hfg => ?_⟩
    · refine Subtype.ext (funext fun i => ?_)
      have h' := congrArg (coord · (⟨i⟩ : ULift.{u} c.Label)) ((h R).mapsTo (Set.mem_univ β.hom))
      simp only [BeilinsonDrinfeld.coord_comp] at h'
      exact h'.symm
    · have h' : (g.hom, f.hom) ∈ {f : (A →ₐ[k] R) × (A →ₐ[k] R) |
          testHom (CommAlgCat.ofHom f.1) ≫ x = testHom (CommAlgCat.ofHom f.2) ≫ x} :=
        BeilinsonDrinfeld.power_hom_ext fun i => (BeilinsonDrinfeld.coord_comp _ x i).trans
          ((congrFun (congrArg Subtype.val hfg.symm) i.down).trans
            (BeilinsonDrinfeld.coord_comp _ x i).symm)
      obtain ⟨β, -, hβ⟩ := (h R).surjOn h'
      exact ⟨CommAlgCat.ofHom β, ⟨CommAlgCat.hom_ext (congrArg Prod.fst hβ),
        CommAlgCat.hom_ext (congrArg Prod.snd hβ)⟩, fun β' hβ' => CommAlgCat.hom_ext
          ((h R).injOn (Set.mem_univ _) (Set.mem_univ _) (Eq.trans (Prod.ext
            (congrArg CommAlgCat.Hom.hom hβ'.1) (congrArg CommAlgCat.Hom.hom hβ'.2)) hβ.symm))⟩
  · simpa only [ht] using (isLocalIso_iff x).1 ‹_›

end Open

end IsTupleChart

variable (X) [IsSmoothProjectiveCurve X.hom] (c : FactorisationColour.{u + 1})

/-- **The tuples of a colour have a smooth affine chart.** -/
theorem exists_tupleChart : ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A)
    (_ : Algebra.Smooth k A) (x : (colourTuples X c).obj (CommAlgCat.of k A)),
      IsTupleChart c x := by
  let P := power X (ULift.{u} c.Label)
  have : CompactSpace P.left := QuasiCompact.compactSpace_of_compactSpace P.hom
  have : AlgebraicGeometry.IsNoetherian P.left :=
    { LocallyOfFiniteType.isLocallyNoetherian P.hom with }
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  have : Smooth P.hom := BeilinsonDrinfeld.property_power_hom @Smooth
    (SmoothOfRelativeDimension.smooth (n := 1) X.hom) _
  obtain ⟨A, _, _, _, x, hx, _⟩ := IsTupleChart.exists_openChart
    (NoetherianSpace.isCompact (IsTupleChart.clusterOpen X c : Set P.left))
  obtain ⟨hd, h⟩ := IsTupleChart.of_isLocalIso hx
  exact ⟨A, _, _, ‹_›, _, h⟩

variable {c} in
/-- **A chart with a function** that has derivative one along a vector field and is invertible only
where two given points are disjoint. -/
theorem exists_tupleChart_derivation {a b : c.Label} (hab : a ≠ b) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (_ : Algebra.Smooth k A)
      (x : (colourTuples X c).obj (CommAlgCat.of k A)) (D : Derivation k A A) (τ : A),
      IsTupleChart c x ∧ D τ = 1 ∧ ∀ {R : CommAlgCat.{u} k} (f : CommAlgCat.of k A ⟶ R),
        IsUnit (f.hom τ) →
          LiesOffGraphs (fun _ : PUnit.{1} => (((colourTuples X c).map f x).1 a).left) (𝟙 _)
            (((colourTuples X c).map f x).1 b).left := by
  obtain ⟨A, _, _, _, x, D, τ, hx, hloc, hD, hτ⟩ := exists_diagonalChart X
    (ULift.up_injective.ne hab) (IsTupleChart.clusterOpen X c)
  have := (IsTupleChart.isLocalIso_iff x).2 hloc
  obtain ⟨hd, h⟩ := IsTupleChart.of_isLocalIso hx
  exact ⟨A, _, _, ‹_›, _, D, τ, h, hD, hτ⟩

end SatakeTheory

end
