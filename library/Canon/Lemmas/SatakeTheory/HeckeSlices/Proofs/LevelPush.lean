import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Proofs.BunExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.OpenParts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Characteristic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FieldPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SamePullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SupportedPush
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceTypes
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.SliceWindow
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.ProductFlat

/-!
# Crystals on modifications as crystals on lattices

A crystal on the modifications of a family of bundles at one point that vanishes off a level is one
on the product of the parameters with the ambient scheme of the lattices of the level, with the same
direct image.  If it vanishes off a closed part of the lattices, it is one on the product with this
part.

## Main results

* `SatakeTheory.HeckeSlices.exists_isPushed_level`: crystals on the lattices of a level.
* `SatakeTheory.HeckeSlices.exists_isPushed_types`: crystals on a closed part of the lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open DerivedGeometry.ClassicalPrestack
open LanglandsTheory (Kashiwara.avoiding)
open SatakePackage.LanglandsSatake (isPullback_prod_left)
open SatakeTheory.OneLabel hiding Crystals
open SatakeTheory.CoarseFunctor SatakeTheory.Transforms

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V}
  {hs : IsCoordinate X.hom s} {b : BunPoint X (hopfGroup k H)} {x : specOver b.algebra ⟶ X}
  {hx : ⊤ ≤ x.left ⁻¹ᵁ V} (σ : DiscFrame hV hs hx b.torsor) {ρ : MatrixRealisation k H} {N : ℕ}

/-- The modifications by loops of a level. -/
abbrev levelι : ((loopSliceClass σ).levelPart ρ N).toBasedCategory ⥤ᵇ
    (Hecke.targetSlice b (oneTuple x)).toBasedCategory :=
  (restrictPointsι _ _ _).comp (restrictPointsι _ _ _)

section Types

variable {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k)
  [IsClosedImmersion i.left] (U : Γ.left.Opens)

/-- The lattices that are not in a closed part. -/
abbrev offTypes : (ρ.latticeAmbient N k).left.Opens :=
  ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The modifications with a lattice in a closed part as modifications by loops of the level. -/
abbrev typedLevel : (typedSlice σ i U).toBasedCategory ⥤ᵇ
    ((loopSliceClass σ).levelPart ρ N).toBasedCategory :=
  restrictPointsLift (restrictPointsLift (typedι σ i U)
    fun z => z.property.choose.imp fun _ h => h.2) fun z => z.property.choose

/-- The parameters and the lattice of such a modification. -/
theorem typedLevel_comp_sliceWindow : (typedLevel σ i U).comp (sliceWindow σ ρ N) =
    ((typedForget σ i U).comp (schemeMap (prod.map (𝟙 _) (openPartι U)))).comp
      (schemeMap (prod.map (𝟙 (testScheme b.algebra)) i)) := by
  refine ext_of_valueAt fun z => congrArg
    (((Scheme.schemePoints (.of k)).obj (sliceAmbient b ρ N)).map (eqToHom _)) ?_
  change prod.lift (testHom (Hecke.paramHom z.obj)) (classWindow _) = (prod.lift
    (testHom (Hecke.paramHom z.obj)) (latticePoint σ i U z) ≫ prod.map (𝟙 _) (openPartι U)) ≫ _
  rw [prod.lift_map, prod.lift_map, Category.comp_id, Category.comp_id, Category.assoc,
    latticePoint_comp]
  rfl

end Types

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

include hH T

/-- Lattices over algebraically closed fields that are limits of those of loops are those of
modifications. -/
theorem exists_hom_schemeMap {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    {C : CommAlgCat.{u} k} (hC : C = .of k K) (w : testScheme C ⟶ sliceAmbient b ρ N)
    (hw : ¬ Set.range w.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)) :
    ∃ z : ((loopSliceClass σ).levelPart ρ N).obj, (Hecke.heckePt z.obj.obj).algebra = .of k K ∧
      Nonempty ((sliceWindow σ ρ N).obj z ⟶ (schemeMap w).obj (universalPoint C)) := by
  obtain ⟨hred, ⟨p, hp⟩, hr⟩ : _root_.IsReduced C ∧ (∃ p : PrimeSpectrum C, ∀ q, q = p) ∧
      ∀ {B : CommAlgCat.{u} k} [Nontrivial B] (m : C ⟶ B), m.hom.toRingHom.Smooth →
        ∃ r : B ⟶ C, m ≫ r = 𝟙 C := by
    subst hC
    exact ⟨inferInstanceAs (_root_.IsReduced K), ⟨(⊥ : PrimeSpectrum K), fun q =>
      Subsingleton.elim (α := PrimeSpectrum K) _ _⟩, fun m hm => exists_retraction hm⟩
  have hw' : Set.range w.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)ᶜ := by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := Set.not_subset.1 hw
    rintro _ ⟨q', rfl⟩
    rwa [show q' = q from (hp q').trans (hp q).symm]
  obtain ⟨z₀, m, hm, hs, q, -⟩ := exists_eq_sliceWindowPoint σ hH T hred w hw' p
  have : Nontrivial (Hecke.heckePt z₀.obj.obj).algebra := q.nontrivial
  obtain ⟨r, hr⟩ := hr m hs
  obtain ⟨z, φ, hφ⟩ := ((loopSliceClass σ).levelPart ρ N).exists_lift z₀ r
  obtain rfl := @IsHomLift.codomain_eq _ _ _ _ ((loopSliceClass σ).levelPart ρ N).p _ _ _ _ r φ hφ
  obtain rfl := @IsHomLift.eq_of_isHomLift _ _ _ _ ((loopSliceClass σ).levelPart ρ N).p _ _ r φ hφ
  have e : sliceWindowPoint σ z = 𝟙 _ ≫ w := (testHom_sliceWindowPoint σ φ).symm.trans
    ((congrArg (testHom _ ≫ ·) hm.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ w) ((testHom_comp _ _).symm.trans ((congrArg testHom hr).trans
        ((algSpec (.of k)).map_id _))))))
  exact ⟨z, hC, ⟨⟨𝟙 _, (Functor.map_id_apply _ _ _).trans e⟩⟩⟩

variable (hb : Algebra.Smooth k b.algebra) {A : Type u} [CommRing A] [Algebra k A]
  {P : Crystals (Hecke.targetSlice b (oneTuple x))} {π : A →ₐ[k] End P}
  {B : Crystals (schemePoints (testScheme b.algebra))} {β : A →ₐ[k] End B}

include hb

/-- **Crystals on the modifications of a level** are crystals on its lattices. -/
theorem exists_isPushed_level
    (hP : ZeroOver (Kashiwara.avoiding _ {z | (sliceClass σ).level ρ N z})
      ((Crystals.toStable _).obj P)) (h : IsPushed (sliceBase b x) π β) :
    ∃ (P' : Crystals (schemePoints (sliceAmbient b ρ N))) (π' : A →ₐ[k] End P'),
      ZeroOver {a : (schemePoints (sliceAmbient b ρ N)).obj |
        Set.range a.2.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)}
          ((Crystals.toStable _).obj P') ∧
      IsPushed (schemeMap (prod.fst : sliceAmbient b ρ N ⟶ _)) π' β ∧
      ∃ i : (Crystals.pull (levelι σ)).obj P ≅ (Crystals.pull (sliceWindow σ ρ N)).obj P',
        ∀ a, mapAction (Crystals.pull (levelι σ)) π a ≫ i.hom =
          i.hom ≫ mapAction (Crystals.pull (sliceWindow σ ρ N)) π' a := by
  let I := restrictPointsι (Hecke.targetSlice b (oneTuple x)) (IsLoopModification σ)
    IsLoopModification.map
  have h₁ : IsPushed (I.comp (sliceBase b x)) (mapAction (Crystals.pull I) π) β :=
    (isPushed_of_bijective (Crystals.bijective_pull_map
      ((isLocusCover_loopSlice σ).bijective_crystalPullback_map fun y hy n =>
        hP y (fun c f hc _ => hy c f hc trivial) n)) (Iso.refl _)
          fun a => (Category.comp_id _).trans (Category.id_comp _).symm).comp h
  obtain ⟨e⟩ := nonempty_pull_toStable I
  have hI : ZeroOver (Kashiwara.avoiding _ {z | (loopSliceClass σ).level ρ N z})
      ((Crystals.toStable _).obj ((Crystals.pull I).obj P)) :=
    (ZeroOver.pullback I (sliceClass σ).level_of_hom hP).of_iso (e.app P)
  have hw : (restrictPointsι _ _ (loopSliceClass σ).level_of_hom).comp (I.comp (sliceBase b x)) =
      (sliceWindow σ ρ N).comp (schemeMap (prod.fst : sliceAmbient b ρ N ⟶ _)) :=
    ext_of_valueAt fun _ => congrArg (((Scheme.schemePoints (.of k)).obj
      (testScheme b.algebra)).map (eqToHom _)) (prod.lift_fst _ _).symm
  obtain ⟨P', π', hP', h', i⟩ := h₁.exists_of_covers hw (isLocusCover_restrictPointsι
    (loopSliceClass σ).level_of_hom ((loopSliceClass σ).cutOut fun a => a.property))
      (isLocusCover_sliceWindow σ hH T hb) hI
  refine ⟨P', π', hP', h', ?_⟩
  change ∃ i : (Crystals.pull (levelι σ)).obj P ≅ _, ∀ a,
    (Crystals.pull (levelι σ)).map (π a) ≫ _ = _
  rw [levelι, Crystals.pull_comp]
  exact i

variable {Γ : Over (Spec (CommRingCat.of k))} (i : Γ ⟶ ρ.latticeAmbient N k)
  [IsClosedImmersion i.left]

/-- The crystal on the lattices of a level vanishes off a closed part if that on the modifications
does. -/
theorem isZero_pull_offTypes {P' : Crystals (schemePoints (sliceAmbient b ρ N))}
    (hP : ZeroOver {a : (schemePoints (sliceAmbient b ρ N)).obj |
      Set.range a.2.left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)}
        ((Crystals.toStable _).obj P'))
    (hΓ : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (Hecke.targetSlice b (oneTuple x)).obj), (Hecke.heckePt z).algebra = .of k K →
        (sliceClass σ).level ρ N z → ¬ IsTypeIn σ i ⊤ z →
          IsZero ((atPoint (BasedFunctor.id _) z).obj P))
    (e : (Crystals.pull (levelι σ)).obj P ≅ (Crystals.pull (sliceWindow σ ρ N)).obj P') :
    IsZero ((Crystals.pull (schemeMap
      (prod.map (𝟙 (testScheme b.algebra)) (openPartι (offTypes i))))).obj P') := by
  let R := testScheme b.algebra
  let O := offTypes i
  let j : R ⨯ openPart O ⟶ sliceAmbient b ρ N := prod.map (𝟙 R) (openPartι O)
  have : LocallyOfFiniteType (R ⨯ openPart O).hom := by
    obtain ⟨_, -, -⟩ := smoothSeparatedFiniteType_latticeAmbient (k := k) ρ N
    have h : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k b.algebra))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hb)
    have : Smooth R.hom := h
    have : LocallyOfFiniteType (prod.fst : R ⨯ openPart O ⟶ R).left :=
      MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
        (isPullback_prod_left R (openPart O)).flip
          (inferInstanceAs (LocallyOfFiniteType (O.ι ≫ (ρ.latticeAmbient N k).hom)))
    rw [← Over.w (prod.fst : R ⨯ openPart O ⟶ R)]
    infer_instance
  refine isZero_of_forall_field fun K _ _ y => ⟨AlgebraicClosure K, inferInstance, inferInstance,
    IsScalarTower.toAlgHom k K (AlgebraicClosure K), ?_⟩
  let v : testScheme (.of k (AlgebraicClosure K)) ⟶ R ⨯ openPart O :=
    testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k K (AlgebraicClosure K))) ≫ y
  suffices h : IsZero ((Crystals.pull (schemeMap (v ≫ j))).obj P') by
    rw [← schemeMap_comp, Crystals.pull_comp] at h
    exact h
  by_cases hw : Set.range (v ≫ j).left ⊆ (sliceCompl b ρ N : Set (sliceAmbient b ρ N).left)
  · refine Crystals.isZero_pull_iff.2 fun y hy => hP y ?_
    obtain ⟨a, ha⟩ := hy
    rw [← ha]
    rintro _ ⟨p, rfl⟩
    exact hw ⟨a.2.left p, rfl⟩
  · obtain ⟨z, hz, ⟨n⟩⟩ := exists_hom_schemeMap σ hH T rfl (v ≫ j) hw
    refine isZero_pull_of_hom (isZero_atPoint_of_iso e
      (hΓ _ _ hz z.property fun ⟨h, u, hu⟩ => ?_)) (schemeMap (v ≫ j)) n
    have e' : testHom n.1 ≫ u ≫ openPartι ⊤ ≫ i = (v ≫ prod.snd) ≫ openPartι O :=
      (congrArg (testHom n.1 ≫ ·) (hu.trans (prod.lift_snd _ _).symm)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.snd) n.2).trans
          ((congrArg (· ≫ prod.snd) (Category.id_comp (v ≫ j))).trans ((Category.assoc v j _).trans
            ((congrArg (v ≫ ·) (prod.map_snd _ _)).trans (Category.assoc _ _ _).symm)))))
    exact ((v ≫ prod.snd).left (⊥ : PrimeSpectrum (AlgebraicClosure K))).property
      ⟨_, congrArg (fun f => f.left (⊥ : PrimeSpectrum (AlgebraicClosure K))) e'⟩

/-- **Crystals on the modifications with lattices in a closed part** are crystals on this part. -/
theorem exists_isPushed_types
    (hP : ZeroOver (Kashiwara.avoiding _ {z | (sliceClass σ).level ρ N z})
      ((Crystals.toStable _).obj P))
    (hΓ : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (Hecke.targetSlice b (oneTuple x)).obj), (Hecke.heckePt z).algebra = .of k K →
        (sliceClass σ).level ρ N z → ¬ IsTypeIn σ i ⊤ z →
          IsZero ((atPoint (BasedFunctor.id _) z).obj P)) (h : IsPushed (sliceBase b x) π β) :
    ∃ (P' : Crystals (schemePoints (testScheme b.algebra ⨯ Γ))) (π' : A →ₐ[k] End P'),
      IsPushed (schemeMap (prod.fst : testScheme b.algebra ⨯ Γ ⟶ _)) π' β ∧
      ∀ U : Γ.left.Opens, ∃ j : (Crystals.pull (typedι σ i U)).obj P ≅ (Crystals.pull
          ((typedForget σ i U).comp (schemeMap (prod.map (𝟙 _) (openPartι U))))).obj P',
        ∀ a, mapAction (Crystals.pull (typedι σ i U)) π a ≫ j.hom = j.hom ≫ mapAction (Crystals.pull
          ((typedForget σ i U).comp (schemeMap (prod.map (𝟙 _) (openPartι U))))) π' a := by
  obtain ⟨P₁, π₁, hP₁, h₁, e, he⟩ := exists_isPushed_level σ hH T hb hP h
  let R := testScheme b.algebra
  let f : R ⨯ Γ ⟶ sliceAmbient b ρ N := prod.map (𝟙 R) i
  obtain ⟨_, _, _⟩ := smoothSeparatedFiniteType_latticeAmbient (k := k) ρ N
  have h₂ : IsPushed (schemeMap f) (mapAction (Crystals.pull (schemeMap f)) π₁) π₁ :=
    isPushed_of_isZero (isProduct_schemeMap (isPullback_prod_left R (ρ.latticeAmbient N k)))
      (isProduct_schemeMap (isPullback_prod_left R Γ)) i (U := offTypes i)
      (t'' := schemeMap prod.snd) (by rw [schemeMap_comp, prod.map_fst, Category.comp_id])
      (by rw [schemeMap_comp, schemeMap_comp, prod.map_snd]) rfl
      (by
        rw [schemeMap_comp, prod.map_fst, Category.comp_id]
        exact isProduct_schemeMap (isPullback_prod_left R _))
      (by rw [schemeMap_comp, schemeMap_comp, prod.map_snd])
      (isZero_pull_offTypes σ hH T hb i hP₁ hΓ e) π₁
  refine ⟨(Crystals.pull (schemeMap f)).obj P₁, mapAction _ π₁, ?_, fun U => ?_⟩
  · have h₃ := h₂.comp h₁
    rwa [schemeMap_comp, prod.map_fst, Category.comp_id] at h₃
  · have h₃ := exists_iso_pull (typedLevel σ i U) ⟨e, he⟩
    rw [typedLevel_comp_sliceWindow, Crystals.pull_comp _ (schemeMap f)] at h₃
    exact h₃

end SatakeTheory.HeckeSlices

end
