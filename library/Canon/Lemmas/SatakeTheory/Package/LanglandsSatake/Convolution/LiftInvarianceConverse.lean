import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.InvariantLocalForm
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftFullFaithful
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.LiftInvariance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.LocalProjectionImage

/-!
# A module with an invariant lift is invariant

Let the lift to graphs of a holonomic module `T` of level `N` be invariant under the jets on the
left. Over the open of a chart the lattice of a graph has a section into the locus, so there the
inverse images of `T` along the action and along the projection agree; as the inverse image along
the projection is fully faithful, they agree everywhere, and `T` is an object of the Satake
category at its level.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_iso_of_supportedSections`
* `LanglandsSatake.exists_graphSection`
* `LanglandsSatake.isInvariantAlong_of_isInvariantAlong_graphLift`
* `LanglandsSatake.isSatakeModule_of_isInvariantAlong_graphLift`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated Topology TopologicalSpace Opposite
  DerivedGeometry DerivedCategory ClassicalLanglands SatakePackage.ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- An equality of composites in a category gives it in a full subcategory. -/
theorem homMk_comp_eq_of_eq {C : Type*} [Category C] {P : ObjectProperty C}
    {A : P.FullSubcategory} {X₂ X₃ X₄ X₅ : C} {p₂ : P X₂} {p₃ : P X₃} {p₄ : P X₄} {p₅ : P X₅}
    (f : A.obj ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₄) (y : A.obj ⟶ X₅) (a : X₅ ⟶ X₄)
    (e : f ≫ g ≫ h = y ≫ a) :
    ((ObjectProperty.homMk f : A ⟶ ⟨X₂, p₂⟩) ≫ (ObjectProperty.homMk g : _ ⟶ ⟨X₃, p₃⟩)) ≫
      (ObjectProperty.homMk h : _ ⟶ ⟨X₄, p₄⟩) =
        (ObjectProperty.homMk y : A ⟶ ⟨X₅, p₅⟩) ≫ ObjectProperty.homMk a :=
  ObjectProperty.hom_ext _ ((Category.assoc f g h).trans e)

/-- An isomorphism of composites on a full subcategory, at one of its objects, for categories and
functors equal to the given ones. -/
theorem nonempty_obj_iso_of_iso_comp {C D E F : Type*} {D' D'' : Type (u + 1)} [Category C]
    [Category D] {i : Category.{u} D'} {j : Category.{u} D''} [Category E] [Category F]
    {Q : ObjectProperty C}
    {G₁ G₁' : C ⥤ D} {G₂ G₂' : D ⥤ E} {G₃ G₃' : E ⥤ F} {L : C ⥤ D'} {G : D' ⥤ F}
    (h₁ : G₁ = G₁') (h₂ : G₂ = G₂') (h₃ : G₃ = G₃') {A : C} (hA : Q A)
    (c : Q.ι ⋙ G₁ ⋙ G₂ ⋙ G₃ ≅ Q.ι ⋙ L ⋙ G) (hD : D' = D'') (hi : HEq i j) {G' : D'' ⥤ F}
    (hG : HEq G G') {B : D''} (hB : HEq (L.obj A) B) :
    Nonempty (G₃'.obj (G₂'.obj (G₁'.obj A)) ≅ G'.obj B) := by
  subst h₁ h₂ h₃ hD
  cases hi
  cases hG
  cases hB
  exact ⟨c.app ⟨A, hA⟩⟩

section General

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

include I in
/-- **Equal inverse images from the sections with support.** Let `K` be the sections of `q^! M`
with support on `E`. If `K` has one inverse image along `f` and `f'`, the preimages of `E` agree
and `f q`, `f' q` send their complement to an open where `M` vanishes, then `M` has one inverse
image along `f q` and `f' q`. -/
theorem nonempty_shriekPullback_iso_of_supportedSections {S Z B : SmoothVariety k} (q : Z ⟶ B)
    (E : Closeds Z.obj.left.toTopCat) {W : B.obj.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hM : haveI := B.property.1; IsHolonomicDModule M) (hW : IsZeroOn M W)
    (K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj)))
    (hK : Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M)) ≅ K))
    (f f' : S ⟶ Z) (hE : ∀ p, toSchemeHom f' p ∈ E ↔ toSchemeHom f p ∈ E)
    (hf : ∀ p, toSchemeHom f p ∉ E → toSchemeHom (f ≫ q) p ∈ W)
    (hf' : ∀ p, toSchemeHom f p ∉ E → toSchemeHom (f' ≫ q) p ∈ W)
    (hiso : Nonempty ((shriekPullback f.hom).obj K ≅ (shriekPullback f'.hom).obj K)) :
    Nonempty ((shriekPullback (f ≫ q).hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback (f' ≫ q).hom).obj ((singleFunctor _ 0).obj M)) := by
  have := B.property.1
  let E' : Closeds S.obj.left.toTopCat :=
    ⟨(fun x => toSchemeHom f x) ⁻¹' SetLike.coe E,
      E.isClosed.preimage (toSchemeHom f).continuous⟩
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
      (restrictSheafRing E'.compl (differentialOperatorSheaf S.obj))) :=
    HasDerivedCategory.standard _
  let M₀ : Hol.{w} B := ⟨_, holonomicComplexes_single B.obj hM⟩
  let N : Hol.{w} Z := (P.holPull q).obj M₀
  have hM₀ : I.operations.vanishesOn B W M₀ :=
    (vanishesOn_single_iff I W M₀ hM.isQuasicoherent (Iso.refl _)).2 hW
  have key : ∀ (g : S ⟶ Z), (∀ p, p ∈ E' ↔ toSchemeHom g p ∈ E) →
      (∀ p, toSchemeHom f p ∉ E → toSchemeHom (g ≫ q) p ∈ W) →
      Nonempty ((shriekPullback g.hom).obj K ≅
        (shriekPullback (g ≫ q).hom).obj ((singleFunctor _ 0).obj M)) := fun g hg hgW => by
    obtain ⟨a⟩ := nonempty_shriekPullback_supportedSections_iso P I g E E' hg N.property
    obtain ⟨c⟩ := I.operations.pullComp g q
    let D : S.obj.left.Opens := E'.compl
    let : HasDerivedCategory.{u + 1} (SheafOfModules.{u}
        (restrictSheafRing D (differentialOperatorSheaf S.obj))) := by assumption
    have hD : D ≤ toSchemeHom (g ≫ q) ⁻¹ᵁ W := fun p hp => hgW p hp
    have hvan : I.operations.vanishesOn S D ((P.holPull (g ≫ q)).obj M₀) :=
      I.operations.vanishesOn_mono hD (I.operations.vanishesOn_pull (g ≫ q) hM₀)
    have hsupp : supportOutside E'.compl (differentialOperatorSheaf S.obj)
        ((shriekPullback (g ≫ q).hom).obj ((singleFunctor _ 0).obj M)) :=
      (isZero_shriekPullback_openInclusion_iff S D ((P.holPull (g ≫ q)).obj M₀).property).1
        ((holonomicComplexes _).ι.map_isZero hvan)
    have hι := isIso_derivedSupportedSectionsι_app hsupp
    obtain ⟨e⟩ := hK
    exact ⟨(shriekPullback g.hom).mapIso e.symm ≪≫ a ≪≫
      (derivedSupportedSections E' (differentialOperatorSheaf S.obj)).mapIso
        ((holonomicComplexes _).ι.mapIso (c.app M₀)) ≪≫
      @asIso _ _ _ _ ((derivedSupportedSectionsι E' (differentialOperatorSheaf S.obj)).app
        ((shriekPullback (g ≫ q).hom).obj ((singleFunctor _ 0).obj M))) hι⟩
  obtain ⟨a⟩ := key f (fun _ => Iff.rfl) hf
  obtain ⟨a'⟩ := key f' (fun p => (hE p).symm) hf'
  obtain ⟨e⟩ := hiso
  exact ⟨a.symm ≪≫ e ≪≫ a'⟩

include I in
/-- Under the hypotheses of `nonempty_shriekPullback_iso_of_supportedSections`, `f` and `f'` may be
two translations after one map: it is then enough that the translations give one inverse image. -/
theorem nonempty_shriekPullback_iso_of_translations {S Z' Z B : SmoothVariety k} (q : Z ⟶ B)
    (g₁ g₂ : Z' ⟶ Z) (l : S ⟶ Z') (E : Closeds Z.obj.left.toTopCat) {W : B.obj.left.Opens}
    {M : SheafOfModules.{u} (differentialOperatorSheaf B.obj)}
    (hM : haveI := B.property.1; IsHolonomicDModule M) (hW : IsZeroOn M W)
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))}
    (hK : Nonempty ((derivedSupportedSections E (differentialOperatorSheaf Z.obj)).obj
      ((shriekPullback q.hom).obj ((singleFunctor _ 0).obj M)) ≅ K))
    (hiso : Nonempty ((shriekPullback g₁.hom).obj K ≅ (shriekPullback g₂.hom).obj K))
    (hE : ∀ p, toSchemeHom (l ≫ g₂) p ∈ E ↔ toSchemeHom (l ≫ g₁) p ∈ E)
    (hf : ∀ p, toSchemeHom (l ≫ g₁) p ∉ E → toSchemeHom ((l ≫ g₁) ≫ q) p ∈ W)
    (hf' : ∀ p, toSchemeHom (l ≫ g₁) p ∉ E → toSchemeHom ((l ≫ g₂) ≫ q) p ∈ W) :
    Nonempty ((shriekPullback ((l ≫ g₁) ≫ q).hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback ((l ≫ g₂) ≫ q).hom).obj ((singleFunctor _ 0).obj M)) := by
  have := B.property.1
  have := Z.property.1
  have := Z.property.2.2
  refine nonempty_shriekPullback_iso_of_supportedSections I q E hM hW K hK _ _ hE hf hf' ?_
  obtain ⟨e⟩ := hiso
  obtain ⟨c⟩ := hK
  obtain ⟨c₁⟩ := I.operations.pullComp l g₁
  obtain ⟨c₂⟩ := I.operations.pullComp l g₂
  let K₀ : Hol.{w} Z := ⟨K, (holonomicComplexes _).prop_of_iso c
    (holonomicComplexes_derivedSupportedSections _
      ((P.holPull q).obj ⟨_, holonomicComplexes_single B.obj hM⟩).property)⟩
  exact ⟨(holonomicComplexes _).ι.mapIso (c₁.app K₀).symm ≪≫
    (shriekPullback l.hom).mapIso e ≪≫ (holonomicComplexes _).ι.mapIso (c₂.app K₀)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- If a module has isomorphic inverse images along two maps, so has it in every degree. -/
private theorem nonempty_shriekPullback_single_neg_iso {Z Z' : SmoothVariety k} (r p : Z' ⟶ Z)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
    (w : (shriekPullback r.hom).obj ((singleFunctor _ 0).obj M) ≅
      (shriekPullback p.hom).obj ((singleFunctor _ 0).obj M)) (n : ℕ) :
    Nonempty ((shriekPullback p.hom).obj ((singleFunctor _ (-(n : ℤ))).obj M) ≅
      (shriekPullback r.hom).obj ((singleFunctor _ (-(n : ℤ))).obj M)) :=
  let δ := ((singleFunctors (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))).shiftIso (n : ℤ)
    (-(n : ℤ)) 0 (by omega)).app M
  ⟨(shriekPullback p.hom).mapIso δ.symm ≪≫ ((shriekPullback p.hom).commShiftIso _).app _ ≪≫
    (shiftFunctor _ _).mapIso w.symm ≪≫ (((shriekPullback r.hom).commShiftIso _).app _).symm ≪≫
    (shriekPullback r.hom).mapIso δ⟩

end General

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {M N : ℕ}

include hG P in
/-- **Sections of the lattice of a graph**: round the point of a bounded loop there is an open
with a section of graphs that lands in the locus over the closure of the bounded points. -/
theorem exists_graphSection {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (U : (ambientVariety ρ (M + N)).obj.left.Opens)
      (σ : restrictOpen (ambientVariety ρ (M + N)) U ⟶ graphVariety ρ M (M + N)),
      ρ.loopClosedPoint (M + N) g ∈ U ∧
      σ.hom ≫ graphLattice ρ M (M + N) = (openInclusion (ambientVariety ρ (M + N)) U).hom ∧
      ∀ x, toSchemeHom (openInclusion (ambientVariety ρ (M + N)) U) x ∈
          closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
        toSchemeHom σ x ∈ loopGraphLocus ρ M N := by
  obtain ⟨U, hgU, hchart⟩ := exists_productChart hG P ρ (M := M) hg
  obtain ⟨Y, i, p, r, -, hp, hpb, -, hover⟩ := hchart U le_rfl
  let ε : JetAlgebra k H (2 * M) →ₐ[k] k := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * M)
  let BU := restrictOpen (ambientVariety ρ (M + N)) U
  let s := hpb.lift (𝟙 BU.obj.left) (BU.obj.hom ≫ Spec.map (CommRingCat.ofHom ε.toRingHom)) (by
    rw [Category.id_comp, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show ε.toRingHom.comp (algebraMap k _) = RingHom.id k from ε.comp_algebraMap]
    exact ((congrArg (BU.obj.hom ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)).symm)
  have hs : s ≫ p.hom.left = 𝟙 _ := hpb.lift_fst _ _ _
  let s' : BU ⟶ Y := ObjectProperty.homMk (Over.homMk s (by
    rw [← Over.w p.hom, ← Category.assoc, hs]
    exact Category.id_comp _))
  have hsp : s'.hom ≫ p.hom = 𝟙 _ := Over.OverMorphism.ext hs
  let σ := s' ≫ i ≫ openInclusion (graphVariety ρ M (M + N))
    ((graphLattice ρ M (M + N)).left ⁻¹ᵁ U)
  have hσ : σ.hom ≫ graphLattice ρ M (M + N) =
      (openInclusion (ambientVariety ρ (M + N)) U).hom := by
    refine (Category.assoc s'.hom _ _).trans ((congrArg (s'.hom ≫ ·) hp.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hsp).trans (Category.id_comp _))
  refine ⟨U, σ, hgU, hσ, fun x hx => by_contra fun h => hover (s x) h ?_⟩
  change (σ.hom ≫ graphLattice ρ M (M + N)).left x ∈ _
  rw [hσ]
  exact hx

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A translated graph lies over the translated lattice. -/
theorem lift_translation_graphLattice {a b : ℕ} {T : Over (Spec (CommRingCat.of k))}
    (y : T ⟶ familySource ρ (JetAlgebra k H (2 * b)) b) (φ : T ⟶ graphAmbient ρ a b)
    (hy : φ ≫ graphLattice ρ a b = y ≫ ρ.ambientProjection b (JetAlgebra k H (2 * b))) :
    prod.lift φ (y ≫ familyParameter ρ (JetAlgebra k H (2 * b)) b :
        T ⟶ affineJetScheme k H (2 * b)) ≫
      (prod.lift (prod.snd ≫ jetGraph ρ b) prod.fst ≫ graphComp ρ a b b) ≫ graphLattice ρ a b =
        y ≫ ρ.ambientAction b := by
  let K := JetAlgebra k H (2 * b)
  let Φ := prod.lift (ρ.ambientProjection b K) (familyParameter ρ K b)
  have : IsIso Φ := isIso_familySource_lift ρ K b
  have hy' : prod.lift (φ ≫ graphLattice ρ a b) (y ≫ familyParameter ρ K b) ≫ inv Φ = y := by
    rw [IsIso.comp_inv_eq, prod.comp_lift, hy]
  conv_rhs => rw [← hy', Category.assoc, show ρ.ambientAction b = ρ.familyAction b
      (fun j => ρ.jetMatrix j b) (fun j => ρ.jetMatrix_rightInverse j b) from rfl,
    inv_familySource_lift_familyAction]
  rw [Category.assoc, graphComp_lattice, prod.lift_map_assoc, Category.comp_id,
    prod.comp_lift_assoc, prod.comp_lift_assoc]
  erw [prod.lift_snd_assoc, prod.lift_snd_assoc, prod.lift_fst, prod.lift_fst_assoc]
  rfl

include hG P in
/-- **A module with an invariant lift is invariant.** -/
theorem isInvariantAlong_of_isInvariantAlong_graphLift
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hT : IsHolonomicDModule T)
    (hTW : IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    (hinv : IsInvariantAlong
      (prod.lift (prod.snd ≫ jetGraph ρ (M + N)) prod.fst ≫ graphComp ρ M (M + N) (M + N))
      (prod.fst : graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * (M + N)) ⟶ _)
      ((graphLift ρ M (M + N)).obj T))
    (hL : haveI := smooth_graphAmbient ρ M (M + N)
      isQuasicoherentDModule _ ((graphLift ρ M (M + N)).obj T)) :
    IsInvariantAlong (ρ.ambientAction (M + N))
      (ρ.ambientProjection (M + N) (JetAlgebra k H (2 * (M + N)))) T := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let K := JetAlgebra k H (2 * (M + N))
  have : Algebra.Smooth k K := JetAlgebra.smooth k H (2 * (M + N))
  have : IsDomain K := JetAlgebra.isDomain_of_smooth k H (2 * (M + N))
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs hP
  let B := ambientVariety ρ (M + N)
  let Z := graphVariety ρ M (M + N)
  let J := parameterVariety k K
  let S : SmoothVariety k := ⟨familySource ρ K (M + N), smoothSeparated_familySource ρ K (M + N)⟩
  let Z' : SmoothVariety k := ⟨_, smoothSeparated_prod Z.property J.property⟩
  have := S.property.1
  have := S.property.2.2
  have := Z'.property.1
  have := Z'.property.2.2
  have := Z.property.1
  let d := jetsDimension k H (2 * (M + N))
  have hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    smoothOfRelativeDimension_jets hG (2 * (M + N))
  let q : Z ⟶ B := ObjectProperty.homMk (graphLattice ρ M (M + N))
  let a₁ : S ⟶ B := ObjectProperty.homMk (ρ.ambientProjection (M + N) K)
  let a₂ : S ⟶ B := ObjectProperty.homMk (ρ.ambientAction (M + N))
  let g₁ : Z' ⟶ Z := ObjectProperty.homMk prod.fst
  let g₂ : Z' ⟶ Z :=
    ObjectProperty.homMk (prod.lift (prod.snd ≫ jetGraph ρ (M + N)) prod.fst ≫
      graphComp ρ M (M + N) (M + N))
  obtain ⟨hg₁, hg₂⟩ := smoothOfRelativeDimension_translation ρ (a := M)
    (fun j => ρ.jetMatrix_rightInverse j (M + N)) (C := fun j => ρ.jetMatrix j (M + N)) hd
  have : SmoothOfRelativeDimension d (toSchemeHom g₁) := hg₁
  have : SmoothOfRelativeDimension d (toSchemeHom g₂) := hg₂
  have ha₁ : SmoothOfRelativeDimension d a₁.hom.left :=
    smoothOfRelativeDimension_projection ρ (M + N) K hd
  have ha₂ : SmoothOfRelativeDimension d a₂.hom.left :=
    smoothOfRelativeDimension_familyAction ρ (M + N) hd (fun j => ρ.jetMatrix j (M + N)) _
  -- the lift, placed in its degree, is the sections with support
  let W : B.obj.left.Opens :=
    ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩
  obtain ⟨c⟩ := nonempty_graphLift_singleFunctor_iso hG P ρ
    (Q := fun A => IsHolonomicDModule A ∧ IsZeroOn A
      ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
        isClosed_closure.isOpen_compl⟩) fun _ h => h
  let L : SheafOfModules.{u} (differentialOperatorSheaf Z.obj) := (graphLift ρ M (M + N)).obj T
  let Kc := (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf Z.obj))
    (-(jetsDimension k H (2 * M) : ℤ))).obj L
  obtain ⟨w⟩ := nonempty_shriekPullback_iso_of_isInvariantAlong g₂ g₁ d (M := L) hL hinv
  have hinvK := nonempty_shriekPullback_single_neg_iso g₂ g₁ w (jetsDimension k H (2 * M))
  have hC : ∀ x, a₂.hom.left x ∈ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) ↔
      a₁.hom.left x ∈ closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) := fun x =>
    Set.ext_iff.1 (preimage_ambientAction_closure_boundedPoints hG P ρ (N := N) (L := (M + N))
      (Nat.le_add_left N M)) x
  -- the inverse images agree over the projection of a chart
  have hloc : ∀ x : B.obj.left, ∃ (U : B.obj.left.Opens)
      (M' : SheafOfModules.{u} (differentialOperatorSheaf B.obj)),
      x ∈ U ∧ IsHolonomicDModule M' ∧
      Nonempty ((restrictDModules (openInclusion S (toSchemeHom a₁ ⁻¹ᵁ U)).hom).obj
          ((transferBimodule a₁.hom).sheafTensorOnSheaves.obj M') ≅
        (restrictDModules (openInclusion S (toSchemeHom a₁ ⁻¹ᵁ U)).hom).obj
          (transferPullback a₂.hom T)) := by
    intro x
    by_cases hx : x ∈ W
    · refine ⟨W, T, hx, hT, ⟨IsZero.iso ?_ ?_⟩⟩
      all_goals
        refine (isZero_restrictDModules_iff _ _).2 fun O hO s => ?_
        have hO' : O ≤ toSchemeHom a₁ ⁻¹ᵁ W := hO.trans (Scheme.Opens.opensRange_ι _).le
      · exact (isZeroOn_transferPullback a₁.hom hT.isQuasicoherent hTW O hO').elim s 0
      · exact (isZeroOn_transferPullback a₂.hom hT.isQuasicoherent hTW O
          fun z hz h => hO' hz ((hC z).1 h)).elim s 0
    obtain ⟨g, hg, hgx⟩ : ∃ g, ρ.IsBounded N g ∧ ∃ (U : B.obj.left.Opens)
        (σ : restrictOpen B U ⟶ Z), x ∈ U ∧
          σ.hom ≫ graphLattice ρ M (M + N) = (openInclusion B U).hom ∧
          ∀ y, toSchemeHom (openInclusion B U) y ∈
              closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}) →
            toSchemeHom σ y ∈ loopGraphLocus ρ M N := by
      choose U σ hgU hσ hover using fun g : {g : LoopGroup k H k // ρ.IsBounded N g} =>
        exists_graphSection hG P ρ (M := M) g.2
      obtain ⟨g, hg⟩ := Opens.mem_iSup.1 (closure_boundedPoints_subset hG P ρ (S := ⨆ g, U g)
        (fun g hg => Opens.mem_iSup.2 ⟨⟨g, hg⟩, hgU ⟨g, hg⟩⟩) (not_not.1 hx))
      exact ⟨g.1, g.2, U g, σ g, hg, hσ g, hover g⟩
    obtain ⟨U, σ, hxU, hσ, hover⟩ := hgx
    refine ⟨U, T, hxU, hT, ?_⟩
    let O := toSchemeHom a₁ ⁻¹ᵁ U
    let SU := restrictOpen S O
    let j := openInclusion S O
    have hjO : IsOpenImmersion j.hom.left := inferInstanceAs (IsOpenImmersion O.ι)
    have := SU.property.1
    have := SU.property.2.2
    let φ : SU.obj ⟶ graphAmbient ρ M (M + N) := (restrictHom a₁ U O le_rfl).hom ≫ σ.hom
    have hφ : φ ≫ graphLattice ρ M (M + N) = j.hom ≫ ρ.ambientProjection (M + N) K := by
      exact (Category.assoc _ _ _).trans ((congrArg ((restrictHom a₁ U O le_rfl).hom ≫ ·) hσ).trans
        (congrArg (fun f => f.hom) (restrictHom_comp a₁ U O le_rfl)))
    let y : SU.obj ⟶ familySource ρ (JetAlgebra k H (2 * (M + N))) (M + N) := j.hom
    let l : SU ⟶ Z' := ObjectProperty.homMk (prod.lift φ
      (y ≫ familyParameter ρ (JetAlgebra k H (2 * (M + N))) (M + N) :
        SU.obj ⟶ affineJetScheme k H (2 * (M + N))))
    have h₁ : (l ≫ g₁) ≫ q = j ≫ a₁ := ObjectProperty.hom_ext _ (by
      change (prod.lift φ (y ≫ familyParameter ρ (JetAlgebra k H (2 * (M + N))) (M + N) :
        SU.obj ⟶ affineJetScheme k H (2 * (M + N))) ≫ prod.fst) ≫ graphLattice ρ M (M + N) =
        j.hom ≫ ρ.ambientProjection (M + N) K
      rw [prod.lift_fst, hφ])
    have h₂' := lift_translation_graphLattice ρ (a := M) (b := M + N) y φ hφ
    -- the objects are named so that the kernel compares them without unfolding
    have h₂ : (l ≫ g₂) ≫ q = j ≫ a₂ := homMk_comp_eq_of_eq (P := smoothSeparated k) (A := SU)
      (X₂ := graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * (M + N)))
      (X₃ := graphAmbient ρ M (M + N)) (X₄ := ρ.latticeAmbient (M + N) k)
      (X₅ := familySource ρ (JetAlgebra k H (2 * (M + N))) (M + N))
      (p₂ := Z'.property) (p₃ := Z.property) (p₄ := B.property) (p₅ := S.property)
      (prod.lift φ (y ≫ familyParameter ρ (JetAlgebra k H (2 * (M + N))) (M + N) :
        SU.obj ⟶ affineJetScheme k H (2 * (M + N))))
      (prod.lift (prod.snd ≫ jetGraph ρ (M + N)) prod.fst ≫ graphComp ρ M (M + N) (M + N))
      (graphLattice ρ M (M + N)) y (ρ.ambientAction (M + N)) h₂'
    have hfst : l ≫ g₁ = ObjectProperty.homMk φ := ObjectProperty.hom_ext _ (prod.lift_fst _ _)
    have hmem : ∀ p, toSchemeHom (l ≫ g₁) p ∉ graphLocus ρ M (M + N) →
        toSchemeHom (j ≫ a₁) p ∈ W := fun p hp hpC => hp <| by
      rw [hfst]
      refine (coe_graphLocus ρ M N).ge (hover (toSchemeHom (restrictHom a₁ U O le_rfl) p) ?_)
      rw [← restrictHom_comp a₁ U O le_rfl] at hpC
      exact hpC
    obtain ⟨e⟩ := nonempty_shriekPullback_iso_of_translations I q g₁ g₂ l
      (graphLocus ρ M (M + N)) (W := W) hT hTW (K := Kc)
      (by
        apply nonempty_obj_iso_of_iso_comp
        case c => exact c
        case hA => exact ⟨hT, hTW⟩
        all_goals rfl) hinvK
      (fun p => leftTranslation_preimage_graphLocus ρ (Nat.le_add_right M N) (toSchemeHom l p))
      (fun p hp => by rw [h₁]; exact hmem p hp)
      (fun p hp => by
        rw [h₂]
        exact fun h => hmem p hp ((hC (toSchemeHom j p)).1 h))
    rw [h₁, h₂] at e
    -- back to modules
    have hj : SmoothOfRelativeDimension d (j.hom ≫ a₁.hom).left := by
      have : SmoothOfRelativeDimension (0 + d) (O.ι ≫ a₁.hom.left) := inferInstance
      rwa [zero_add] at this
    have hj' : SmoothOfRelativeDimension d (j.hom ≫ a₂.hom).left := by
      have : SmoothOfRelativeDimension (0 + d) (O.ι ≫ a₂.hom.left) := inferInstance
      rwa [zero_add] at this
    have : Smooth (j.hom ≫ a₁.hom).left := SmoothOfRelativeDimension.smooth d _
    have : Smooth (j.hom ≫ a₂.hom).left := SmoothOfRelativeDimension.smooth d _
    let γ := (shiftFunctor _ (d : ℤ)).preimageIso
      (((shriekPullbackSmoothIso (j.hom ≫ a₁.hom) d).app _).symm ≪≫ e ≪≫
        (shriekPullbackSmoothIso (j.hom ≫ a₂.hom) d).app _)
    obtain ⟨s₁⟩ := nonempty_derivedInverseImage_single_iso (j.hom ≫ a₁.hom) T
    obtain ⟨s₂⟩ := nonempty_derivedInverseImage_single_iso (j.hom ≫ a₂.hom) T
    let μ : transferPullback (j.hom ≫ a₁.hom) T ≅ transferPullback (j.hom ≫ a₂.hom) T :=
      (singleFunctor _ 0).preimageIso (s₁.symm ≪≫ γ ≪≫ s₂)
    exact ⟨(sheafTensorTransferIso j.hom).symm.app _ ≪≫
      (transferPullbackCompIso j.hom a₁.hom).app T ≪≫ μ ≪≫
      ((transferPullbackCompIso j.hom a₂.hom).app T).symm ≪≫
      (sheafTensorTransferIso j.hom).app _⟩
  let ε : K →ₐ[k] k := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * (M + N))
  have : SmoothOfRelativeDimension d (toSchemeHom a₁) := ha₁
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := exists_transferPullback_iso_of_local a₁ d ε
    (ρ.latticeAmbient (M + N) K).hom (isPullback_ambientProjection ρ (M + N) K) _ hloc
  -- at the unit the action and the projection are the identity
  let s := ρ.jetSlice (M + N) (ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * (M + N)))
  obtain ⟨e₀⟩ : Nonempty (T₀ ≅ T) :=
    ⟨(sheafTensorTransferIdIso _).symm.app T₀ ≪≫
      (transferPullbackCongr (ρ.jetSlice_projection (M + N) _).symm).app T₀ ≪≫
      ((transferPullbackCompIso s a₁.hom).app T₀).symm ≪≫
      (transferBimodule s).sheafTensorOnSheaves.mapIso e ≪≫
      (transferPullbackCompIso s a₂.hom).app T ≪≫
      (transferPullbackCongr (jetSlice_unitArc_action ρ (M + N))).app T ≪≫
      (sheafTensorTransferIdIso _).app T⟩
  have : Smooth a₁.hom.left := SmoothOfRelativeDimension.smooth d _
  have : Smooth a₂.hom.left := SmoothOfRelativeDimension.smooth d _
  exact ⟨_, transferUnit a₂.hom T, DModuleMap.postHom (transferUnit a₁.hom T)
      (((transferBimodule a₁.hom).sheafTensorOnSheaves.mapIso e₀.symm ≪≫ e).hom),
    isUniversal_transferUnit a₂.hom hT.isQuasicoherent,
    (isUniversal_transferUnit a₁.hom hT.isQuasicoherent).postHom_iso _⟩

include hG in
/-- **A module of level `N` with an invariant lift is an object of the Satake category.** -/
theorem isSatakeModule_of_isInvariantAlong_graphLift
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (hT : IsHolonomicDModule T)
    (hTW : IsZeroOn T ⟨(closure (ρ.loopClosedPoint (M + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    (hinv : IsInvariantAlong
      (prod.lift (prod.snd ≫ jetGraph ρ (M + N)) prod.fst ≫ graphComp ρ M (M + N) (M + N))
      (prod.fst : graphAmbient ρ M (M + N) ⨯ affineJetScheme k H (2 * (M + N)) ⟶ _)
      ((graphLift ρ M (M + N)).obj T))
    (hL : haveI := smooth_graphAmbient ρ M (M + N)
      isQuasicoherentDModule _ ((graphLift ρ M (M + N)).obj T)) :
    ρ.IsSatakeModule P (M + N) T ∧ VanishesOffLevel ρ P N (M + N) T := by
  have hlev := vanishesOffLevel_of_isZeroOn hG P ρ (Nat.le_add_left N M) hTW
  obtain ⟨S, -, hS⟩ := id hlev
  exact ⟨⟨hT, ⟨S, hS⟩, isInvariantAlong_of_isInvariantAlong_graphLift hG P ρ hT hTW hinv hL⟩,
    hlev⟩

end SatakePackage.LanglandsSatake

end
