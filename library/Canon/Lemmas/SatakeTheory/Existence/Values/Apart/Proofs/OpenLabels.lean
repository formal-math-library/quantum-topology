import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.Gluing

/-!
# Labelled points in affine opens

The tuples of points of a separated scheme that lie in given affine opens form an affine part of
all tuples.  So for a prestack in groupoids with finitely many labelled points of a smooth curve the
parts on which the points lie in affine opens with coordinates are affine, finitely many of them
contain all points over fields, and perverse degrees of crystals are seen on them.

## Main definitions and results

* `SatakeTheory.PointLabels.openLocus`: the points of a prestack whose labelled points lie in opens.
* `SatakeTheory.PointLabels.cutOut_openLocus`, `SatakeTheory.PointLabels.isAffineMorphism_openLocus`:
  they form an affine open part.
* `SatakeTheory.PointLabels.hasChartBound_of_openLocus`: bounds at charts and maps.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry
  InfinityCat LanglandsStatement ClassicalLanglands

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsTheory.Kashiwara
open LanglandsSpectral (isReduced_reduction)
open SSet (hoObj)

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A set lies in finitely many opens exactly when it lies in their intersection. -/
theorem subset_iInf_opens {T κ : Type*} [TopologicalSpace T] [Finite κ]
    (U : κ → TopologicalSpace.Opens T) (A : Set T) :
    A ⊆ (⨅ i, U i : TopologicalSpace.Opens T) ↔ ∀ i, A ⊆ U i := by
  rw [TopologicalSpace.Opens.coe_iInf, Set.subset_iInter_iff]

/-- The part of a spectrum that finitely many maps carry to affine opens is an affine open. -/
theorem isAffineOpen_iInf_preimage [IsSeparated X.hom] {κ : Type*} [Finite κ]
    {V : κ → X.left.Opens} (hV : ∀ i, IsAffineOpen (V i)) {R : CommAlgCat.{u} k}
    (f : κ → (testScheme R ⟶ X)) : IsAffineOpen (⨅ i, (f i).left ⁻¹ᵁ V i) := by
  rcases isEmpty_or_nonempty κ
  · rw [iInf_of_empty]
    exact isAffineOpen_top (AlgebraicGeometry.Spec (CommRingCat.of R))
  · refine IsAffineOpen.iInf fun i => ?_
    have : IsAffineHom ((f i).left ≫ X.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsAffineHom (AlgebraicGeometry.Spec.map _))
    have : IsAffineHom (f i).left := .of_comp _ X.hom
    exact (hV i).preimage _

section Tuples

variable {κ : Type u} {V : κ → X.left.Opens}

variable (V) in
/-- The tuples of points that lie in given opens. -/
def openTuples : ObjectProperty (tupleFunctor X κ).Elements :=
  fun c => ∀ i, ⊤ ≤ (c.2.down i).left ⁻¹ᵁ V i

/-- Points in an open stay there along maps of algebras. -/
theorem openTuples_of_hom {c d : (tupleFunctor X κ).Elements} (φ : c ⟶ d) (h : openTuples V c) :
    openTuples V d := fun i q _ => by
  have hi := congrFun (congrArg ULift.down φ.2) i
  rw [← hi]
  exact h i (x := ((algSpec (CommRingCat.of k)).map φ.1.op).left q) trivial

variable (V) in
/-- The points of `(X^κ)_dR` that are tuples in given opens. -/
def openTuplePoints : Set ((tuplesDeRham X κ).points _⦋0⦌) :=
  {t | openTuples V (nerveEquiv ((pullback.snd (animatedAlgebras.reducedPiZero k)
    (nerveMap (CategoryOfElements.π (tupleFunctor X κ)))).app (op ⦋0⦌) t))}

/-- They are closed under targets of edges. -/
theorem openTuplePoints_closed (a b : (tuplesDeRham X κ).points _⦋0⦌) (g : SSet.Edge a b)
    (ha : a ∈ openTuplePoints V) : b ∈ openTuplePoints V :=
  openTuples_of_hom (nerve.homEquiv (g.map (pullback.snd (animatedAlgebras.reducedPiZero k)
    (nerveMap (CategoryOfElements.π (tupleFunctor X κ)))))) ha

/-- **The tuples in affine opens form an affine part** of all tuples, and of every prestack over the
tuples. -/
theorem isAffineMorphism_openTuplePoints [CharZero k] [Finite κ] [IsSeparated X.hom]
    (hV : ∀ i, IsAffineOpen (V i)) {Y : Prestack k} (t : Y ⟶ tuplesDeRham X κ) :
    IsAffineMorphism (dgPointsMap
      (subprestackMap Y (subprestack.preimage_closed (openTuplePoints_closed (V := V)) t))) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgPoints Y
  have := quasicategory_dgPoints (tuplesDeRham X κ)
  refine IsAffineMorphism.of_isPullback ?_
    (isPullback_dgPointsMap_of_points (subprestack.isPullback_map openTuplePoints_closed t)
      (subprestack.map_ι openTuplePoints_closed t _ _))
    (leftFibrations_dgPointsMap t
      ((isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Hom.points_proj t)
        Y.property))
  refine isAffineMorphism_dgPointsMap_elements (F := tupleFunctor X κ)
    (isEquivalence_toAnimated k) (Z := tuplesDeRham X κ) (isDiscreteLeftFibration_nerveElements _ _)
    (ε := pullback.snd _ _) pullback.condition.symm (D := openTuples V) openTuples_of_hom
    (fun _ => Iff.rfl) openTuplePoints_closed fun a x => ?_
  let S := (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj a))
  have : IsSeparated S.hom := inferInstanceAs (IsSeparated (AlgebraicGeometry.Spec.map _))
  let W : S.left.Opens := ⨅ i, (x.down i).left ⁻¹ᵁ V i
  obtain ⟨E, f, hf, hfW, huniv⟩ := LanglandsTheory.CrystalPoint.exists_etale_openLift (X := S)
    (isAffineOpen_iInf_preimage hV x.down) a (𝟙 S)
  have hx : ∀ {C : CommAlgCat.{u} k} (φ : (CommAlgCat.nilradicalReduction k).obj a ⟶ C),
      openTuples V ⟨C, (tupleFunctor X κ).map φ x⟩ ↔
        Set.range ((algSpec (CommRingCat.of k)).map φ.op).left ⊆ W := fun φ => by
    refine Iff.trans ?_ (subset_iInf_opens _ _).symm
    simp only [Set.range_subset_iff]
    exact forall_congr' fun i => ⟨fun h q => h (x := q) trivial, fun h q _ => h q⟩
  have key : ∀ {C : CommAlgCat.{u} k} (g : a ⟶ C),
      openTuples V ((elementsUnder x).obj (Under.mk g)) ↔
        ((Scheme.schemePoints (CommRingCat.of k)).obj S).map
          ((CommAlgCat.nilradicalReduction k).map g) (𝟙 S) ∈ (Scheme.pointsIn S W).obj _ :=
    fun g => (hx _).trans (Scheme.map_mem_pointsIn_iff (X := S) (𝟙 S) _).symm
  exact ⟨E, f, hf, (key f).2 hfW, fun g hg => huniv g ((key g).1 hg)⟩

end Tuples

namespace PointLabels

variable {P : ClassicalPrestack k} {ι : Type} (x : PointLabels X P ι) (V : ι → X.left.Opens)

/-- The points whose labelled points lie in given opens. -/
def openLocus : Set P.obj := {a | ∀ i, ⊤ ≤ (x.point i a).left ⁻¹ᵁ V i}

/-- The points over which nowhere all labelled points lie in the given opens. -/
def closedLocus : Set P.obj :=
  {a | ∀ q : (testScheme (P.p.obj a)).left, ∃ i, (x.point i a).left q ∉ V i}

variable {x V}

/-- Labelled points in given opens stay there. -/
theorem openLocus_of_hom {a b : P.obj} (φ : a ⟶ b) (h : a ∈ x.openLocus V) : b ∈ x.openLocus V :=
  fun i q _ => by
    rw [← x.map_point i φ]
    exact h i (x := (testHom (P.p.map φ)).left q) trivial

variable (x) in
/-- The tuple of the labelled points lies in given opens exactly when they do. -/
theorem toTuples_mem_openTuplePoints (z : (deRham P).points _⦋0⦌) :
    (Hom.points x.toTuples).app _ z ∈ openTuplePoints (fun i : ULift.{u} ι => V i.down) ↔
      z ∈ deRhamSet P (x.openLocus V) := by
  have hz : Hom.points x.toTuples ≫ pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} ι)))) =
      deRhamPoints P ≫ nerveMap x.toElements := pullback.lift_snd _ _ _
  have h : nerveEquiv ((pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} ι))))).app (op ⦋0⦌)
        ((Hom.points x.toTuples).app _ z)) =
      x.toElements.obj (nerveEquiv ((deRhamPoints P).app _ z)) :=
    congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hz (op ⦋0⦌)) z)
  exact (Iff.of_eq (congrArg (openTuples fun i : ULift.{u} ι => V i.down) h)).trans ULift.forall

variable [Finite ι] [IsSeparated X.hom] (hV : ∀ i, IsAffineOpen (V i))

include hV

variable (x) in
/-- **The part on which the labelled points lie in affine opens** is cut out. -/
theorem cutOut_openLocus : CutOut P (x.closedLocus V) (x.openLocus V) := fun a _ => by
  let W : (testScheme (P.p.obj a)).left.Opens := ⨅ i, (x.point i a).left ⁻¹ᵁ V i
  obtain ⟨t, ht⟩ := exists_finset_comap_locus (R := P.p.obj a)
    (isAffineOpen_iInf_preimage hV (x.point · a)).isCompact W.isOpen
  refine ⟨t, fun b φ hb => ?_⟩
  obtain ⟨h₁, h₂⟩ := ht (P.p.obj b) (P.p.map φ).hom.toRingHom
  have hW (q : (testScheme (P.p.obj b)).left) :
      (testHom (P.p.map φ)).left q ∈ (W : Set _) ↔ ∀ i, (x.point i b).left q ∈ V i := by
    have h := subset_iInf_opens (fun i => (x.point i a).left ⁻¹ᵁ V i) {(testHom (P.p.map φ)).left q}
    simp only [Set.singleton_subset_iff] at h
    exact h.trans (forall_congr' fun i => by rw [← x.map_point i φ]; rfl)
  refine ⟨Iff.trans ?_ (h₂.trans (forall₂_congr fun _ _ => isNilpotent_iff_eq_zero)),
    Iff.trans ?_ h₁⟩
  · exact ⟨fun h => Set.range_subset_iff.2 fun q hq => (h q).elim fun i hi => hi ((hW q).1 hq i),
      fun h q => not_forall.1 fun hq => Set.range_subset_iff.1 h q ((hW q).2 hq)⟩
  · exact ⟨fun h => Set.range_subset_iff.2 fun q => (hW q).2 fun i => h i (x := q) trivial,
      fun h i q _ => (hW q).1 (Set.range_subset_iff.1 h q) i⟩

variable [CharZero k]

/-- **The part on which the labelled points lie in affine opens** is affine. -/
theorem isAffineMorphism_openLocus {Q : Prestack k} (t : Q ⟶ deRham P) :
    IsAffineMorphism (dgPointsMap (subprestackMap Q
      (subprestack.preimage_closed (x.cutOut_openLocus hV).deRhamSet_open_closed t))) := by
  have key {S S' : Set (Q.points _⦋0⦌)} (h : S = S')
      (hS : ∀ a b, SSet.Edge a b → a ∈ S → b ∈ S) (hS' : ∀ a b, SSet.Edge a b → a ∈ S' → b ∈ S')
      (haff : IsAffineMorphism (dgPointsMap (subprestackMap Q hS'))) :
      IsAffineMorphism (dgPointsMap (subprestackMap Q hS)) := by
    subst h
    exact haff
  exact key (Set.ext fun z => (x.toTuples_mem_openTuplePoints _).symm) _ _
    (isAffineMorphism_openTuplePoints (V := fun i : ULift.{u} ι => V i.down) (fun i => hV i.down)
      (t ≫ x.toTuples))

omit hV in
/-- **Perverse degrees are seen where the labelled points lie in affine opens with coordinates**:
bounds at charts, and maps to crystals with a bound. -/
theorem hasChartBound_of_openLocus [IsAlgClosed k] [QuasiCompact X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} {s t : ℤ}
    (hJ : ∀ V : ι → X.left.Opens, (∀ i, IsAffineOpen (V i) ∧ ∃ s : Γ(X.left, V i),
      IsCoordinate X.hom s) →
        HasChartBound (restrictPoints P (· ∈ x.openLocus V) openLocus_of_hom) s
          ((dmodPullback (restrictPointsι P (· ∈ x.openLocus V) openLocus_of_hom)).app _ J) ∧
        ∀ N, HasChartBound (restrictPoints P (· ∈ x.openLocus V) openLocus_of_hom) t N →
          Subsingleton (hoObj ((dmodPullback (restrictPointsι P (· ∈ x.openLocus V)
            openLocus_of_hom)).app _ J) ⟶ hoObj N)) :
    HasChartBound P s J ∧ ∀ N, HasChartBound P t N → Subsingleton (hoObj J ⟶ hoObj N) := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose U hxU hU f hf using exists_isCoordinate X.hom
  obtain ⟨κ, hκ⟩ := isCompact_univ.elim_finite_subcover (fun p => (U p : Set X.left))
    (fun p => (U p).isOpen) fun p _ => Set.mem_iUnion.2 ⟨p, hxU p⟩
  have hcut (c : ι → κ) := x.cutOut_openLocus (V := fun i => U (c i)) fun i => hU _
  have hJ' (c : ι → κ) := hJ (fun i => U (c i)) fun i => ⟨hU _, f _, hf _⟩
  suffices hcov : ∀ a : P.obj, IsField (P.p.obj a) → ∃ c : ι → κ, a ∈ x.openLocus fun i => U (c i)
    from ⟨hasChartBound_of_openCover hcut hcov (fun c {_ _} => openLocus_of_hom)
      fun c => (hJ' c).1, fun N hN => subsingleton_hom_of_openCover hcut hcov
        (fun c {_ _} => openLocus_of_hom) (fun c => isAffineMorphism_openLocus
          (V := fun i => U (c i)) (fun i => hU _) _) (fun c => (hJ' c).2) hN⟩
  intro a ha
  let := ha.toField
  let q : (testScheme (P.p.obj a)).left := (default : PrimeSpectrum (P.p.obj a))
  have hq (i) : ∃ p : κ, ⊤ ≤ (x.point i a).left ⁻¹ᵁ U p := by
    obtain ⟨p, hp, h⟩ := Set.mem_iUnion₂.1 (hκ (Set.mem_univ ((x.point i a).left q)))
    exact ⟨⟨p, hp⟩, fun q' _ => (Subsingleton.elim (α := PrimeSpectrum (P.p.obj a)) q q') ▸ h⟩
  choose c hc using hq
  exact ⟨c, hc⟩

end PointLabels

end SatakeTheory

end
