import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.OrthonormalSheaves
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.RegularSheaf
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Unique.RegularComodule
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.SimpleComodules

/-!
# Weights of a reductive group

Let `Z` be the classifying stack of a connected reductive group.  The sheaves on a product `Z × D`
are the families of sheaves on `D` indexed by the irreducible representations: the twists of
pullback from `D` by their sheaves are fully faithful with orthogonal images that generate.  For the
sheaves of the irreducible representations are orthonormal, and the regular representation is their
sum.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isColimit_regular`: the regular representation as a sum.
* `SatakeTheory.CoarseFunctor.exists_hasWeights_of_simples`: the irreducible representations.
* `SatakeTheory.CoarseFunctor.exists_hasWeights_of_isReductive`: the weights.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory InfinityFoundations
  DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.PerfectStacks
  DerivedGeometry.TrivialTorsors LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Connective

variable {X Y : Prestack k}

/-- Retracts of connective sheaves are connective. -/
theorem mem_connectiveClasses_of_retract {A B : sheafColours Y} (r : Retract A B)
    (hB : toSkeleton B ∈ connectiveClasses Y) : toSkeleton A ∈ connectiveClasses Y := by
  obtain ⟨K, hK⟩ := exists_sheafClass_eq (toSkeleton A)
  obtain ⟨L, hL, hL'⟩ := hB
  obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hK
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hL'
  let T := toSheafColours Y
  have : T.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  let q : Retract (T.obj (hoObj K)) (T.obj (hoObj L)) :=
    (Retract.ofIso i).trans (r.trans (.ofIso j.symm))
  exact ⟨K, (connectiveHo Y).prop_of_retract (X := hoObj K) (Y := hoObj L)
    ⟨T.preimage q.i, T.preimage q.r, T.map_injective ((T.map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (T.map_preimage _) (T.map_preimage _)).trans
        (q.retract.trans (T.map_id _).symm)))⟩ hL, hK⟩

/-- **Affine pushforwards** of the structure sheaf are connective. -/
theorem toSkeleton_pushforward_mem_connectiveClasses {p : X ⟶ Y}
    (hp : leftFibrations (Hom.points p)) (ha : IsAffineMorphism (Hom.points p))
    {S : sheafColours X ⥤ sheafColours Y} (adj : colourPullback p ⊣ S) :
    toSkeleton (S.obj (𝟙_ _)) ∈ connectiveClasses Y := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have hd := leftFibrations_dgPointsMap p hp
  have ha' := isAffineMorphism_dgPointsMap p hp (isEquivalence_toAnimated k) ha
  obtain ⟨G, adjG, -⟩ := exists_affinePushforward p hd ha'
    (underlyingQCat (qcohMonoidal hm Y)).property (underlyingQCat (qcohMonoidal hm X)).property
  obtain ⟨S', ⟨adj'⟩, ⟨i⟩⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm Y)
    (D := qcohMonoidal hm X) (isSymMonFunctor_pullback hm p) adjG
  let A := adjG.homotopyCategoryAdjunction
  have hG : connectiveHo Y ((hoFunctor.map G.hom).toFunctor.obj (unitSheaf X)) :=
    connectiveHo_of_couniversal hd ha' (a := A.counit.app _)
      (fun N => (A.homEquiv _ _).symm.bijective) (connectiveHo_unitSheaf X)
  obtain ⟨t⟩ : Nonempty ((toSheafColours X).obj (unitSheaf X) ≅ 𝟙_ _) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (sheafClass_structureSheaf X)
  exact ⟨_, hG, CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
    ⟨(i.app _).symm ≪≫ S'.mapIso t ≪≫ (adj'.rightAdjointUniq adj).app _⟩⟩

end Connective

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj} [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)

include hH hη

/-- **The sheaf of the regular representation**, the pushforward of the structure sheaf from the
trivial torsor, is a sum of sheaves of irreducible representations in which all of them occur. -/
theorem exists_isColimit_regular [Algebra.FiniteType k H] {Λ : Type u}
    (V : Λ → FDComod.{u, u} k H) [∀ l, Simple (V l)] (hV : ∀ i j, Nonempty (V i ≅ V j) → i = j)
    (hall : ∀ S : FDComod.{u, u} k H, Simple S → ∃ l, Nonempty (S ≅ V l)) {x : Λ → sheafColours Z}
    (hx : ∀ l, IsRepresentationClass η (degreeZero (V l)) (toSkeleton (x l)))
    {S : sheafColours (pointSlice Z (η.left.app _ (trivialTorsor k H))) ⥤ sheafColours Z}
    (adj : colourPullback (pointSlice.toBase Z (η.left.app _ (trivialTorsor k H))) ⊣ S) :
    ∃ (J : Type u) (f : J → Λ) (c : Cofan fun j => x (f j)), Function.Surjective f ∧
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ S.obj (𝟙_ _)) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k H)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs.1 hs.areNaturallyEquivalent hG hGe hGR adj
  -- sheaves of representations keep sums
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k H
  have hS := (isSymmetricMonoidal_sectionsProj k H).isCoCartesianFibration
  have hQ := (qcohMonoidal hm Z).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let J := Σ l, Fin (Module.finrank k (V l))
  let T : hoFunctor.obj (underlyingSSet (qcohMonoidal hm Z)) ⥤ sheafColours Z :=
    underlyingToColours (qcohMonoidal hm Z)
  have : T.IsEquivalence := isEquivalence_underlyingToColours (qcohMonoidal hm Z)
  have hT : PreservesColimitsOfShape (Discrete J) T := inferInstance
  let Ψ : Comod.{u, u, u} k H ⥤ sheafColours Z := representationSheaf (hm := hm) hG
  have := preservesColimitsOfShape_representationClass φ hg J
  have : PreservesColimitsOfShape (Discrete J) Ψ :=
    @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _ _ T _ hT
  -- the regular representation
  obtain ⟨L⟩ := nonempty_isColimit_regular V hV hall hH.isActSemisimple FDComod.exists_mem_coeffSpan
  have hc (l) : Nonempty (x l ≅ Ψ.obj (V l).toComod) := by
    obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1
      ((hx l).unique hη (isRepresentationClass_complexSheaf hs hG.1 hGR _))
    exact (nonempty_iso_representationSheaf (hm := hm) hG (V l)).map fun t => j ≪≫ t.symm
  let ε : Discrete.functor (fun j : J => x j.1) ≅ Discrete.functor fun j : J =>
      Ψ.obj (V j.1).toComod := Discrete.natIso fun j => (hc j.as.1).some
  refine ⟨J, Sigma.fst, _, fun l => ?_, ⟨(IsColimit.precomposeHomEquiv ε _).symm
    (isColimitMapCoconeCofanMkEquiv Ψ _ _ (isColimitOfPreserves Ψ L))⟩, ⟨i⟩⟩
  have : Nontrivial (V l) := by
    by_contra h
    have := not_nontrivial_iff_subsingleton.1 h
    exact Simple.not_isZero (V l) ((IsZero.iff_id_eq_zero _).2
      (FDComod.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))
  exact ⟨⟨l, 0, Module.finrank_pos⟩, rfl⟩

/-- **Irreducible representations of a reductive group** have dualisable connective sheaves with
connective duals on its classifying stack, among them the structure sheaf, and these sheaves are
weights. -/
theorem exists_hasWeights_of_simples :
    ∃ (L : Type u) (V : L → FDComod.{u, u} k H) (x : L → sheafColours Z) (l₀ : L),
      (∀ l, Simple (V l) ∧ IsRepresentationClass η (degreeZero (V l)) (toSkeleton (x l))) ∧
      toSkeleton (x l₀) = 1 ∧
      (∀ l, toSkeleton (x l) ∈ connectiveClasses Z ∧
        ∃ A, Nonempty (ExactPairing (x l) A) ∧ toSkeleton A ∈ connectiveClasses Z) ∧
      HasWeights Z fun l => toSkeleton (x l) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k H := hH.1
  have hZ := isPerfectArtinStack_of_isClassifyingStack hη
  obtain ⟨L, V, hs, hV, hall⟩ := exists_simpleComodules k H
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  obtain ⟨x, hx⟩ := exists_toSkeleton_eq fun l => c (degreeZero (V l))
  have hx' (l) : IsRepresentationClass η (degreeZero (V l)) (toSkeleton (x l)) := hx l ▸ hc _
  -- duals and global sections
  obtain ⟨S₀, a₀, -⟩ := exists_pushforward_toPoint hm Z hZ.2.1 hZ.2.2
  obtain ⟨R₀, ⟨adj₀⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hm (point k))
    (D := qcohMonoidal hm Z) (isSymMonFunctor_pullback hm (toPoint Z)) a₀
  obtain ⟨y, hy, h₁, h₀, hy'⟩ := exists_orthonormal_duals hH hη (R₀ := R₀) adj₀ V hV hx'
  -- the regular representation
  have hp := pointSlice.leftFibrations_points Z (η.left.app _ (trivialTorsor k H))
  have ha := (isAffineMorphism_trivialTorsor hη).1
  obtain ⟨S, adj, -⟩ := exists_affineProjection hm _ hp ha
  obtain ⟨J, f, r, hf, ⟨hr⟩, ⟨e⟩⟩ := exists_isColimit_regular hH hη V hV hall hx' (S := S) adj
  have hreg : toSkeleton r.pt = toSkeleton (S.obj (𝟙_ _)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩
  have hconn (l) : toSkeleton (x l) ∈ connectiveClasses Z := by
    obtain ⟨j, rfl⟩ := hf l
    have := hasZeroObject_sheafColours Z
    let _ := HasZeroObject.zeroMorphismsOfZeroObject (C := sheafColours Z)
    classical
    refine mem_connectiveClasses_of_retract
      { i := r.inj j
        r := Cofan.IsColimit.desc hr fun i => if h : i = j then eqToHom (by rw [h]) else 0
        retract := by simp } (hreg ▸ toSkeleton_pushforward_mem_connectiveClasses hp ha adj)
  obtain ⟨l₀, ⟨j₀⟩⟩ := hall (𝟙_ _) inferInstance
  refine ⟨L, V, x, l₀, fun l => ⟨hs l, hx' l⟩, ?_, fun l => ⟨hconn l, y l, hy l, ?_⟩,
    hasWeights_of_exactPairing hZ adj₀ hy h₁ h₀ fun D W hW =>
      isZero_of_splitsProducts hr (hreg ▸ splitsProducts_trivialTorsor hH hη adj)
        fun j => hW (f j)⟩
  · obtain ⟨K, hK⟩ := exists_sheafClass_eq (c (degreeZero (𝟙_ (FDComod k H))))
    have hK' : IsRepresentationClass η (degreeZero (𝟙_ (FDComod k H))) (sheafClass K) := hK ▸ hc _
    obtain ⟨i⟩ := nonempty_iso_of_isRepresentationClass hη j₀ (x := objColour K) hK' (hx' l₀)
    exact (CategoryTheory.toSkeleton_eq_toSkeleton_iff.2 ⟨i.symm⟩).trans
      (sheafClass_unit_eq_one hη hK')
  · obtain ⟨V', hV', h⟩ := hy' l
    obtain ⟨m, ⟨i⟩⟩ := hall V' hV'
    rw [CategoryTheory.toSkeleton_eq_toSkeleton_iff.2
      (nonempty_iso_of_isRepresentationClass hη i h (hx' m))]
    exact hconn m

/-- **Weights of a reductive group**: on its classifying stack they are dualisable connective
sheaves with connective duals, among them the structure sheaf. -/
theorem exists_hasWeights_of_isReductive :
    ∃ (L : Type u) (x : L → sheafColours Z) (l₀ : L), toSkeleton (x l₀) = 1 ∧
      (∀ l, toSkeleton (x l) ∈ connectiveClasses Z ∧
        ∃ A, Nonempty (ExactPairing (x l) A) ∧ toSkeleton A ∈ connectiveClasses Z) ∧
      HasWeights Z fun l => toSkeleton (x l) := by
  obtain ⟨L, -, x, l₀, -, h⟩ := exists_hasWeights_of_simples hH hη
  exact ⟨L, x, l₀, h⟩

end SatakeTheory.CoarseFunctor

end
