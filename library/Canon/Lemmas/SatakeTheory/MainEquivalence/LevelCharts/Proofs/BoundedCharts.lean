import Canon.Lemmas.Algebra.Homology.DerivedCategory.LinearHomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartTStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.DirectImage
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Representation
import Canon.Lemmas.SatakeTheory.MainEquivalence.ChartImages.Proofs.ChartFunctors
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Comparison
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.ConstantChanges
import Canon.Lemmas.SatakeTheory.MainEquivalence.LevelCharts.Proofs.Existence
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.FramedExtensions

/-!
# Charts with bounded direct images

On the coproduct of a level chart with a chart with a level frame the derivations along the level
chart are changes of the frame and translations.  The changes are the sum of the constant matrices
and of a nilpotent ideal, so direct images of the torsion of injective modules from the level chart
have no cohomology above the dimension of the constant matrices.  This bound is the same for all
level charts.  They reach every point of the gerbe of square roots on the stack of bundles, and
their basic open subsets are level charts.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_chartCohomology_of_subsingleton`: the cohomology of direct
  images from a chart.
* `SatakeTheory.MainEquivalence.exists_boundedCharts`: charts with bounded direct images.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsStatement SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Presentation

namespace SatakeTheory

namespace CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {a w d : X.obj} [Algebra.Smooth k (X.p.obj a)]
  [Algebra.Smooth k (X.p.obj w)] [Algebra.Smooth k (X.p.obj d)]

/-- **Cohomology of a direct image** from a chart: it vanishes in a degree if there are no maps from
the inverse image of the free module in this degree to that of the complex. -/
theorem isZero_chartCohomology_of_subsingleton
    (ha : ∀ x : X.obj, ∃ (c : X.obj) (m : x ⟶ c) (n : a ⟶ c),
      (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj a)))}
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} {η : (chartComplex a).obj M ⟶ K}
    (hη : ∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex a).map φ ≫ η) {m : a ⟶ d}
    {n : w ⟶ d} (hd : ∀ {y : X.obj} (f : a ⟶ y) (g : w ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    {i : ℤ} (h : Subsingleton ((derivedPullback (X.p.map n).hom).obj
      ((DerivedCategory.singleFunctor _ i).obj (ModuleCat.of (differentialOperators k (X.p.obj w))
        (differentialOperators k (X.p.obj w)))) ⟶ (derivedPullback (X.p.map m).hom).obj K)) :
    IsZero ((chartCohomology w i).obj M) := by
  obtain ⟨M', η', hη', h₁⟩ := exists_directImage ha K
  obtain ⟨f, hf⟩ := (hη M').2 η'
  obtain ⟨g, hg⟩ := (hη' M).2 η
  have hgf : g ≫ f = 𝟙 M := (hη M).1 (by
    change (chartComplex a).map (g ≫ f) ≫ η = (chartComplex a).map (𝟙 M) ≫ η
    rw [Functor.map_comp, Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp]
    exact (congrArg (_ ≫ ·) hf).trans hg)
  have hgf' : (chartComplex w).map g ≫ (chartComplex w).map f = 𝟙 _ := by
    rw [← Functor.map_comp, hgf, CategoryTheory.Functor.map_id]
  have : Mono ((chartComplex w).map g) := mono_of_mono_fac hgf'
  have h₂ := h₁ (fun f g => by simpa only [and_comm] using hd g f) _ h
  have hz (x : (chartCohomology w i).obj M) : x = 0 := by
    obtain ⟨z, u, rfl⟩ := DerivedCategory.exists_homologyFunctor_map_eq x
    have : z = 0 := (cancel_mono ((chartComplex w).map g)).1 (Subsingleton.elim _ _)
    rw [this, Functor.map_zero]
    rfl
  have : Subsingleton ((chartCohomology w i).obj M) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end CoarseFunctor.Joint

namespace MainEquivalence

attribute [local instance 100] LieRing.ofAssociativeRing

section Chart

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {a w : SquareRootPoint L} (A : Restriction C a.point) (W : Restriction C w.point)
  {n ℓ N r : ℕ} {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c)
  {φ : Fin ℓ → EvalModule A.family.P₀ c (Ideal.span {C.t ^ N})} {x : Fin r → a.point.algebra}
  (hφ : IsLevelChart A.family φ x) {ψ : Fin ℓ → EvalModule W.family.P₀ c (Ideal.span {C.t ^ N})}
  (hψ : IsLevelFrame W.family ψ) (hN : 0 < N)
  (ha : (squareRootGerbe L).HasInfinitesimalLifting a)

include hc hφ hψ hN ha in
/-- The inverse images on the coproduct of a level chart and a chart with a level frame. -/
private theorem subsingleton_hom_of_isLevelFrame [Algebra.Smooth k a.point.algebra]
    [Algebra.Smooth k w.point.algebra] {d : SquareRootPoint L} {i : a ⟶ d} {j : w ⟶ d}
    (hd : ∀ {y : SquareRootPoint L} (f : a ⟶ y) (g : w ⟶ y), ∃! t : d ⟶ y, i ≫ t = f ∧ j ≫ t = g)
    (hi : i.point.map.hom.toRingHom.Smooth) (hj : j.point.map.hom.toRingHom.Smooth)
    {m : ℕ} (κ : CoordinateSystem k a.point.algebra (Fin m)) {I : Ideal a.point.algebra}
    (hI : ∀ {b : SquareRootPoint L} (m m' : a ⟶ b),
      I.map m.point.map.hom = I.map m'.point.map.hom)
    {J T : ModuleCat.{u} (differentialOperators k a.point.algebra)} {ι : T ⟶ J} (hJ : Injective J)
    (hι : Mono ι) (hT : ∀ x : J, x ∈ Set.range ι.hom ↔ ∃ n, ∀ f ∈ I ^ n,
      (mulOperator f : differentialOperators k a.point.algebra) • x = 0) {p : ℕ} (hp : ℓ * ℓ ≤ p) :
    Subsingleton ((derivedPullback j.point.map.hom).obj
      ((DerivedCategory.singleFunctor _ ((p : ℤ) + 1)).obj
        (ModuleCat.of (differentialOperators k w.point.algebra)
          (differentialOperators k w.point.algebra))) ⟶
      (derivedPullback i.point.map.hom).obj ((DerivedCategory.singleFunctor _ 0).obj T)) := by
  let : Algebra a.point.algebra d.point.algebra := i.point.map.hom.toRingHom.toAlgebra
  let : Algebra w.point.algebra d.point.algebra := j.point.map.hom.toRingHom.toAlgebra
  have : IsScalarTower k a.point.algebra d.point.algebra :=
    .of_algebraMap_eq fun c => (i.point.map.hom.commutes c).symm
  have : IsScalarTower k w.point.algebra d.point.algebra :=
    .of_algebraMap_eq fun c => (j.point.map.hom.commutes c).symm
  have : Algebra.Smooth a.point.algebra d.point.algebra := hi
  have : Algebra.Smooth w.point.algebra d.point.algebra := hj
  obtain ⟨E, _, s, hE, hs, hsE⟩ := exists_isCompl_levelAlgebra k ℓ hN
  have h₀ : Module.finrank k (Matrix (Fin ℓ) (Fin ℓ) k) = ℓ * ℓ :=
    (Module.finrank_matrix k k (Fin ℓ) (Fin ℓ)).trans (by simp)
  obtain ⟨ξ, g, δ, h₁, -, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := exists_frameComparison
    (isUnit_iff_ne_zero.2 (two_ne_zero' k)) A W hd ha hc hφ hψ (fun _ => rfl) fun _ => rfl
  exact subsingleton_hom_of_frames hE hs hsE h₁ h₃ h₄ h₅ h₆ h₇ h₈ κ J (h₉ I hI) hT (h₀.trans_le hp)

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (hw : (squareRootGerbe L).HasInfinitesimalLifting w)
  [Algebra.Smooth k ((squareRootGerbe L).p.obj a)] [Algebra.Smooth k ((squareRootGerbe L).p.obj w)]

include hG hc hφ hψ hN ha hw in
/-- **Direct images from a level chart** have no cohomology on charts with a level frame in degrees
greater than the square of the length of the frames. -/
theorem isZero_chartCohomology_of_isLevelFrame {m : ℕ}
    (κ : CoordinateSystem k ((squareRootGerbe L).p.obj a) (Fin m))
    {I : Ideal ((squareRootGerbe L).p.obj a)} (hI : IsInvariantIdeal (V := squareRootGerbe L) a I)
    {J T : ModuleCat.{u} (differentialOperators k ((squareRootGerbe L).p.obj a))} {ι : T ⟶ J}
    (hJ : Injective J) (hι : Mono ι) (hT : ∀ x : J, x ∈ Set.range ι.hom ↔ ∃ n, ∀ f ∈ I ^ n,
      (mulOperator f : differentialOperators k ((squareRootGerbe L).p.obj a)) • x = 0)
    {M : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    {η : (chartComplex a).obj M ⟶ (DerivedCategory.singleFunctor _ 0).obj T}
    (hη : ∀ Q, Function.Bijective fun φ : Q ⟶ M => (chartComplex a).map φ ≫ η) {i : ℤ}
    (hi : ((ℓ * ℓ : ℕ) : ℤ) < i) : IsZero ((chartCohomology w i).obj M) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = (p : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨d, i₁, j₁, hd, hi₁, hj₁⟩ :=
    (hasFibreProducts_squareRootGerbe_bunStack L).haveSmoothCoproduct ha hw
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj d) := smooth_of_smooth_map hi₁
  refine isZero_chartCohomology_of_subsingleton (X := squareRootGerbe L)
    (fun x => exists_smooth_coproduct_of_lifting hG L ha x) hη hd ?_
  have h₁ : Algebra.Smooth k a.point.algebra :=
    inferInstanceAs (Algebra.Smooth k ((squareRootGerbe L).p.obj a))
  have h₂ : Algebra.Smooth k w.point.algebra :=
    inferInstanceAs (Algebra.Smooth k ((squareRootGerbe L).p.obj w))
  exact subsingleton_hom_of_isLevelFrame A W hc hφ hψ hN ha hd hi₁ hj₁ κ (fun m n => hI m n) hJ hι
    hT (by omega)

/-- Charts that reach every point have localisations with level frames of a given order that do. -/
theorem exists_levelFrameCharts {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
    (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (N : ℕ) {Λ : Type (u + 1)}
    {a : Λ → SquareRootPoint L} (ha : ∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth a x)
    (ha' : ∀ l, (squareRootGerbe L).HasInfinitesimalLifting (a l) ∧
      Algebra.Smooth k (a l).point.algebra) :
    ∃ (Λ' : Type (u + 1)) (b : Λ' → SquareRootPoint L),
      (∀ x : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj x) →
        ∀ q : PrimeSpectrum ((squareRootGerbe L).p.obj x),
        ∃ (i : Λ') (d : (squareRootGerbe L).obj) (m : x ⟶ d), Nonempty (b i ⟶ d) ∧
          ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
          q ∈ Set.range (PrimeSpectrum.comap ((squareRootGerbe L).p.map m).hom.toRingHom)) ∧
      ∀ l, Algebra.Smooth k ((squareRootGerbe L).p.obj (b l)) ∧
        (squareRootGerbe L).HasInfinitesimalLifting (b l) ∧ ∃ (B : Restriction C (b l).point)
          (ψ : Fin (n * Module.finrank k
              (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})) →
            EvalModule B.family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N})),
          IsLevelFrame B.family ψ := by
  have h (l : Λ) (q : PrimeSpectrum (a l).point.algebra) :
      ∃ (b : SquareRootPoint L) (m : a l ⟶ b) (g : (a l).point.algebra)
        (e : CommAlgCat.of k (Localization.Away g) ≅ (squareRootGerbe L).p.obj b),
        (g ∉ q.asIdeal ∧ (squareRootGerbe L).p.map m =
          CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ (Localization.Away g)) ≫ e.hom) ∧
        ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧ ∃ (B : Restriction C b.point)
          (ψ : Fin (n * Module.finrank k
              (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})) →
            EvalModule B.family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N})),
          IsLevelFrame B.family ψ := by
    let A := restriction C (a l).point
    obtain ⟨g, hg, φ, hφ⟩ := exists_isLevelFrame A.family hc N q
    obtain ⟨b, m, e, hm, hsm, -⟩ := exists_away (X := squareRootGerbe L) (a l) (q := q) hg
    change SquareRootPoint L at b
    change a l ⟶ b at m
    let B := restriction C b.point
    refine ⟨b, m, g, e, ⟨hg, hm⟩, hsm, B, _, hφ (A.hom B m.point) ?_⟩
    have hu := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map e.hom.hom
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm) g).symm ▸ hu
  choose b m g e h₁ h₂ h₃ using h
  refine ⟨Σ l, PrimeSpectrum (a l).point.algebra, fun i => b i.1 i.2, fun x _ q => ?_, fun i => ?_⟩
  · obtain ⟨d, m, hm, hq, i, hi⟩ := isLocallyReached_away (ha x)
      (b := fun i : Σ l, PrimeSpectrum (a l).point.algebra => b i.1 i.2)
      (fun l q => ⟨⟨l, q⟩, m l q, g l q, e l q, h₁ l q⟩) q
    exact ⟨i, d, m, hi, hm, hq⟩
  · have : Algebra.Smooth k ((squareRootGerbe L).p.obj (a i.1)) := (ha' i.1).2
    exact ⟨smooth_of_smooth_map (h₂ i.1 i.2),
      hasInfinitesimalLifting_of_smooth (ha' i.1).1 (m i.1 i.2) (h₂ i.1 i.2), h₃ i.1 i.2⟩

end Chart

section Away

/-- A point has basic open subsets. -/
theorem exists_isLocalization_away {k : Type u} [CommRing k] {V : ClassicalPrestack k} (a : V.obj)
    (f : V.p.obj a) : ∃ (b : V.obj) (m : a ⟶ b),
      letI := (V.p.map m).hom.toRingHom.toAlgebra
      IsLocalization.Away f (V.p.obj b) := by
  obtain ⟨b, m, e, hm⟩ := V.exists_lift_iso a
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (V.p.obj a) (Localization.Away f)))
  let _ := (V.p.map m).hom.toRingHom.toAlgebra
  exact ⟨b, m, IsLocalization.isLocalization_of_algEquiv (S := Localization.Away f) _
    { (CommAlgCat.algEquivOfIso e).toRingEquiv with
      commutes' := fun r => (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hm) r).symm }⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {n : ℕ}

/-- The smooth points with lifts and coordinates which are level charts with frames of length
`ℓ`. -/
private structure IsSmoothLevelChart (C : TwoChartCover X.hom) (c : Fin n → Fin n → H) (ℓ : ℕ)
    (a : SquareRootPoint L) : Prop where
  hasInfinitesimalLifting : (squareRootGerbe L).HasInfinitesimalLifting a
  smooth : Algebra.Smooth k ((squareRootGerbe L).p.obj a)
  exists_coordinates : ∃ m, Nonempty (CoordinateSystem k ((squareRootGerbe L).p.obj a) (Fin m))
  exists_isLevelChart : ∃ (A : Restriction C a.point) (N r : ℕ)
    (φ : Fin ℓ → EvalModule A.family.P₀ c (Ideal.span {C.toTwoChartCurve.t ^ N}))
    (x : Fin r → a.point.algebra), 0 < N ∧ IsLevelChart A.family φ x

/-- The basic open subsets of level charts are level charts. -/
private theorem isClosedUnderAway_smoothLevelCharts {C : TwoChartCover X.hom}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (ℓ : ℕ) :
    IsClosedUnderAway (V := squareRootGerbe L)
      (Subtype.val : {a : SquareRootPoint L // IsSmoothLevelChart C c ℓ a} → _) := by
  rintro ⟨a, ha⟩ f
  obtain ⟨b, m, hm⟩ := exists_isLocalization_away (V := squareRootGerbe L) a f
  let : Algebra ((squareRootGerbe L).p.obj a) ((squareRootGerbe L).p.obj b) :=
    ((squareRootGerbe L).p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k ((squareRootGerbe L).p.obj a) ((squareRootGerbe L).p.obj b) :=
    .of_algebraMap_eq fun c => (((squareRootGerbe L).p.map m).hom.commutes c).symm
  have := ha.smooth
  have hs : ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth :=
    RingHom.smooth_algebraMap.2 (Algebra.Smooth.of_isLocalization_Away f)
  have he : ((squareRootGerbe L).p.map m).hom.toRingHom.FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 (Algebra.FormallyEtale.of_isLocalization (.powers f))
  refine ⟨⟨b, hasInfinitesimalLifting_of_smooth ha.1 m hs, smooth_of_smooth_map hs, ?_, ?_⟩, m, hm⟩
  · obtain ⟨r, ⟨κ⟩⟩ := ha.exists_coordinates
    exact ⟨r, ⟨κ.localization (.powers f) _⟩⟩
  · obtain ⟨A, N, r, φ, x, hN, hφ⟩ := ha.exists_isLevelChart
    change SquareRootPoint L at b
    change a ⟶ b at m
    exact ⟨restriction C b.point, N, r, _, _, hN, hφ.map hc (A.hom _ m.point) he⟩

end Away

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))))
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hG in
/-- **Charts with bounded direct images** reach every point of the gerbe of square roots on the
stack of bundles. -/
theorem exists_boundedCharts :
    ∃ (d : ℤ) (Λ : Type (u + 1)) (a : Λ → (squareRootGerbe L).obj),
      (∀ x, (squareRootGerbe L).IsLocallyReached RingHom.Smooth a x) ∧ IsClosedUnderAway a ∧
      ∀ l, (squareRootGerbe L).HasInfinitesimalLifting (a l) ∧
        ∃ _ : Algebra.Smooth k ((squareRootGerbe L).p.obj (a l)), HasBoundedImages (a l) d := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Smooth k H := hG.1
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨⟨n, c, σ, hc, hσ, hdet, htop⟩, -, ⟨μ, hμ⟩, -⟩ := hG.exists_representation
  obtain ⟨Λ, a, ha, h⟩ := exists_levelCharts hσ hc htop C L hdet hμ
  let ℓ := n * Module.finrank k (C.toTwoChartCurve.A₀ ⧸ Ideal.span {C.toTwoChartCurve.t})
  have key (l : {a : SquareRootPoint L // IsSmoothLevelChart C c ℓ a}) :
      ∃ _ : Algebra.Smooth k ((squareRootGerbe L).p.obj l.1),
        HasBoundedImages (V := squareRootGerbe L) l.1 (ℓ * ℓ : ℕ) := by
    obtain ⟨l, hl, hs, ⟨m, ⟨κ⟩⟩, A, N, r, φ, x, hN, hφ⟩ := l
    refine ⟨hs, fun I hI J T ι hJ hι hT M η hη v _ hv i hi => ?_⟩
    obtain ⟨Λ', b, hb, hb'⟩ := exists_levelFrameCharts L hc N ha fun l => ⟨(h l).1, (h l).2.1⟩
    have := fun j => (hb' j).1
    refine isZero_chartCohomology_of_charts b hb (hasFibreProducts_squareRootGerbe_bunStack L)
      (fun j => (hb' j).2.1) (fun j => ?_) v hv
    obtain ⟨-, hl', B, ψ, hψ⟩ := hb' j
    exact isZero_chartCohomology_of_isLevelFrame A B hc hφ hψ hN hl hG hl' κ hI hJ hι hT hη hi
  refine ⟨(ℓ * ℓ : ℕ), _, _, fun x q => ?_, isClosedUnderAway_smoothLevelCharts hc ℓ,
    fun l => ⟨l.2.1, key l⟩⟩
  obtain ⟨d, m, hm, hq, l, t⟩ := ha x q
  obtain ⟨h₁, h₂, h₃, -, h₄⟩ := h l
  exact ⟨d, m, hm, hq, ⟨a l, h₁, h₂, h₃, h₄⟩, t⟩

end MainEquivalence

end SatakeTheory

end
