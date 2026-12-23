import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.ImmersedSupport
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ArcPoints
import Canon.Lemmas.SatakeTheory.CasselmanShalika.ConstantFactor
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelPoints
import Canon.Lemmas.SatakeTheory.PointWindow.LocalLoops

/-!
# Coefficients at different levels and depths

The twisted cohomology of an intersection cohomology module along the loops `t^(-l - κ) n t^l` does
not depend on the level of the lattices, nor on `l` if it is far in the dominant chamber: the loops
for `l` are among those for `l + m`, and these have no other points in the closure of the orbit.

## Main results

* `SatakeTheory.nonempty_holPull_loopPointOver_iso`: the level.
* `SatakeTheory.nonempty_coefficient_iso_coefficient`: the level and the cocharacter.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits DerivedCategory DerivedGeometry ClassicalLanglands
  HopfAlgebra ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite
  PositiveGradedBialgebra
open SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N N' : ℕ}
  {l l' κ ν : X →+ ℤ}

omit [IsAlgClosed k] [CharZero k] in
/-- Factors of immersions are immersions. -/
private theorem isImmersion_of_comp_eq {A B Y : SmoothVariety k} {i : A ⟶ B} {y : B ⟶ Y}
    {x : A ⟶ Y} (hi : i ≫ y = x) (hx : IsImmersion (toSchemeHom x)) :
    IsImmersion (toSchemeHom i) := by
  subst hi
  have : IsImmersion (toSchemeHom i ≫ toSchemeHom y) := hx
  exact IsImmersion.of_comp (toSchemeHom i) (toSchemeHom y)

section Family

variable [P.radical.IsHopfIdeal k] (hl : P.IsDominant l) {m m' : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
  (hx : HasLevel ρ N (P.movedArc l κ u)) (hl' : P.IsDominant l')
  {w : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m'))}
  (hw : IsUniversalArc P.radicalGrading (l + l') w) (hy : HasLevel ρ N (P.movedArc (l + l') κ w))

include hH hl hl' hw in
/-- The lattices for `l` are among those for `l + l'`. -/
private theorem exists_comp_loopPointOver_eq {f : P.simpleRoots → H ⧸ P.radical}
    (hf : ∀ α, f α ∈ P.radicalGrading α.1) :
    ∃ i : algebraVariety (affineAlgebra k m) ⟶ algebraVariety (affineAlgebra k m'),
      (i ≫ ObjectProperty.homMk (loopPointOver hy) :
        algebraVariety (affineAlgebra k m) ⟶ ambientVariety ρ N) =
          ObjectProperty.homMk (loopPointOver hx) ∧
      pullFunction i (algebraFunction (BorelTorus.arcResidue f (l + l') w)) =
        algebraFunction (BorelTorus.arcResidue f l u) := by
  have := hH.1
  obtain ⟨n, hn⟩ := BorelTorus.exists_movedArc_add_eq hH hl' u
  obtain ⟨φ, hφ⟩ := (hw (affineAlgebra k m) n).exists
  refine ⟨algebraVarietyMap (CommAlgCat.ofHom φ), ?_, ?_⟩
  · have h₁ : HasLevel ρ N (P.movedArc (l + l') κ n) := ((hn l).1 κ).symm ▸ hx
    have h₂ := BorelTorus.pointsMap_movedArc
      (CommAlgCat.ofHom φ : affineAlgebra k m' ⟶ affineAlgebra k m) (l + l') κ w
    have h₃ : HasLevel ρ N (P.movedArc (l + l') κ (pointsMap k _ (PowerSeries.mapAlgHom φ) w)) :=
      h₂ ▸ hy.map φ
    obtain ⟨a, ha⟩ := (windowPoint_eq_iff h₃ h₁).1 (congrArg Over.Hom.left
      (loopPointOver_movedArc_eq hH (fun α hα => add_nonneg (hl α hα) (hl' α hα)) hφ h₃ h₁))
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((map_windowPoint hy φ).trans
      ((windowPoint_eq_iff _ hx).2 ⟨a, ?_⟩)))
    rw [← (hn l).1 κ, ← ha]
    exact congrArg (· * _) h₂
  · refine (pullFunction_algebraFunction (CommAlgCat.ofHom φ) _).trans (congrArg algebraFunction ?_)
    refine (BorelTorus.map_arcResidue (l + l') φ w).trans ?_
    rw [← (hn l).2 f, ← mul_inv_cancel_left (pointsMap k _ (PowerSeries.mapAlgHom φ) w) n,
      BorelTorus.arcResidue_mul hf (l + l') hH, BorelTorus.arcResidue_eq_zero hf (l + l') hφ,
      add_zero]

include hH hl hl' hw in
/-- Those for `l + l'` in the closure of the orbit are lattices for `l`. -/
private theorem pointImage_mem_range (hu : IsUniversalArc P.radicalGrading l u)
    (hfar : P.IsFar l κ ν)
    {i : algebraVariety (affineAlgebra k m) ⟶ algebraVariety (affineAlgebra k m')}
    (hi : (i ≫ ObjectProperty.homMk (loopPointOver hy) :
      algebraVariety (affineAlgebra k m) ⟶ ambientVariety ρ N) =
        ObjectProperty.homMk (loopPointOver hx))
    (z : point ⟶ algebraVariety (affineAlgebra k m'))
    (hz : pointImage (z ≫ ObjectProperty.homMk (loopPointOver hy) : point ⟶ ambientVariety ρ N) ∈
      ρ.schubertVariety P N ν) : pointImage z ∈ Set.range (toSchemeHom i) := by
  have hyi : IsImmersion (loopPointOver hy).left :=
    isImmersion_loopPointOver_movedArc hH (fun α hα => add_nonneg (hl α hα) (hl' α hα)) hw hy
  obtain ⟨v, rfl⟩ := exists_algebraPoint_eq z
  have h₁ := pointImage_algebraPoint_comp hy v
  have hg := hasLevel_iff_isBounded.1 (hy.map v.hom)
  have h₂ := (ρ.closure_levelPoints_inter_closedPoints_eq hH P isClosed_closure).subset
    ⟨ρ.schubertVariety_subset_closure_levelPoints P ν (h₁ ▸ hz), ρ.isClosed_loopClosedPoint _⟩
  obtain ⟨z', hz'⟩ := exists_pointImage_eq_of_isFar hH hl hu hx hfar hg
    (BorelTorus.pointsMap_movedArc v (l + l') κ w ▸ P.loopQuotientPoint_movedArc_mem _ _ _)
    ((ρ.loopClosedPoint_mem_levelPoints hH P hg).1 h₂)
  refine ⟨pointImage z', (loopPointOver hy).left.isEmbedding.injective ?_⟩
  exact (congrArg (fun m => toSchemeHom m (pointImage z')) hi).trans (hz'.trans h₁.symm)

end Family

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k}

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- Intersection cohomology modules have no costalks outside the Schubert variety. -/
private theorem isZero_holPull_of_notMem
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) (hIC : ρ.IsIntersectionCohomology P N ν M)
    (z : point ⟶ ambientVariety ρ N) (hz : pointImage z ∉ ρ.schubertVariety P N ν) :
    IsZero ((Q.holPull z).obj (moduleComplex (ambientVariety ρ N) hM)) := by
  have h : IsZeroOn M ⟨(closure (ρ.schubertCell P N ν))ᶜ, isClosed_closure.isOpen_compl⟩ :=
    hIC.2.2.1
  exact isZero_holPull_of_isZeroOn Q (moduleComplex (ambientVariety ρ N) hM) (Iso.refl _) h z
    fun h' => hz (closure_minimal Set.sdiff_subset isClosed_closure h')

section Level

variable {R : CommAlgCat.{u} k} [Algebra.Smooth k R] {x : LoopGroup k H R} (hν : P.IsDominant ν)

include hH hν

/-- Intersection cohomology modules of one level and the next restrict alike. -/
private theorem nonempty_holPull_succ_iso (hx : HasLevel ρ N x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) (hIC : ρ.IsIntersectionCohomology P N ν M)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + 1) k))}
    (hM' : IsHolonomicDModule M') (hIC' : ρ.IsIntersectionCohomology P (N + 1) ν M') :
    Nonempty ((Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx))).obj
        (moduleComplex (ambientVariety ρ N) hM) ≅
      (Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx.succ))).obj
        (moduleComplex (ambientVariety ρ (N + 1)) hM')) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let γ : ambientVariety ρ N ⟶ ambientVariety ρ (N + 1) :=
    ObjectProperty.homMk (ρ.ambientInclusion N k)
  have hγ : IsClosedImmersion (toSchemeHom γ) := ρ.isClosedImmersion_ambientInclusion N k
  obtain ⟨adj, hadj⟩ := I.closedAdj γ hγ
  obtain ⟨p⟩ := nonempty_directImage_singleObj_iso γ.hom M
  obtain ⟨q⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hH P ρ hν
    (MatrixRealisation.IsIntersectionCohomology.pushforwardDModule hH P ρ hIC) hIC'
  let p' : (Q.holPush γ).obj (moduleComplex (ambientVariety ρ N) hM) ≅
      moduleComplex (ambientVariety ρ (N + 1)) hM' :=
    (holonomicComplexes _).ι.preimageIso (p ≪≫ (singleFunctor _ 0).mapIso q)
  let y : algebraVariety R ⟶ ambientVariety ρ N := ObjectProperty.homMk (loopPointOver hx)
  obtain ⟨g⟩ := I.operations.nonempty_pullComp_eq y γ
    (h := ObjectProperty.homMk (loopPointOver hx.succ))
    (ObjectProperty.hom_ext _ (loopPointOver_ambientInclusion hx))
  exact ⟨(Q.holPull y).mapIso (asIso (adj.unit.app (moduleComplex _ hM)) ≪≫
    (Q.holPull γ).mapIso p') ≪≫ g.app _⟩

/-- **Intersection cohomology modules of different levels** restrict alike to families of loops. -/
theorem nonempty_holPull_loopPointOver_iso (h : N ≤ N') (hx : HasLevel ρ N x)
    (hx' : HasLevel ρ N' x)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : IsHolonomicDModule M) (hIC : ρ.IsIntersectionCohomology P N ν M)
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N' k))}
    (hM' : IsHolonomicDModule M') (hIC' : ρ.IsIntersectionCohomology P N' ν M') :
    Nonempty ((Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx))).obj
        (moduleComplex (ambientVariety ρ N) hM) ≅
      (Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx'))).obj
        (moduleComplex (ambientVariety ρ N') hM')) := by
  induction N', h using Nat.le_induction with
  | base =>
    obtain ⟨q⟩ := MatrixRealisation.IsIntersectionCohomology.nonempty_iso hH P ρ hν hIC hIC'
    exact ⟨(Q.holPull _).mapIso ((holonomicComplexes _).ι.preimageIso
      ((singleFunctor _ 0).mapIso q))⟩
  | succ n h ih =>
    obtain ⟨A, hA⟩ := ρ.exists_isIntersectionCohomology hH P hν (hIC.1.mono h)
    obtain ⟨e⟩ := ih (hx.mono h) hA.2.1 hA
    obtain ⟨e'⟩ := nonempty_holPull_succ_iso (Q := Q) hH hν (hx.mono h) hA.2.1 hA hM' hIC'
    exact ⟨e ≪≫ e'⟩

end Level

variable (E : ExponentialTwists Q)

/-- Twisted cohomology is that of the restriction to an immersed subvariety with all costalks. -/
private theorem nonempty_push_twist_iso (E : ExponentialTwists Q) {A B Y : SmoothVariety k}
    (i : A ⟶ B) [IsImmersion (toSchemeHom i)] {x : A ⟶ Y} {y : B ⟶ Y} (hi : i ≫ y = x)
    {F : Γ(A.obj.left, ⊤)} {G : Γ(B.obj.left, ⊤)} (hF : pullFunction i G = F) (K : Hol.{w} Y)
    (hK : ∀ z : point ⟶ B, pointImage z ∉ Set.range (toSchemeHom i) →
      IsZero ((Q.holPull (z ≫ y)).obj K)) :
    Nonempty ((Q.holPush (toPoint A)).obj ((E.twist A F).obj ((Q.holPull x).obj K)) ≅
      (Q.holPush (toPoint B)).obj ((E.twist B G).obj ((Q.holPull y).obj K))) := by
  subst hF
  subst hi
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨e₁⟩ := nonempty_push_pull_iso_of_isImmersion Q I i ((Q.holPull y).obj K) fun z hz => by
    obtain ⟨c⟩ := Q.nonempty_holPullComp z y
    exact (hK z hz).of_iso (c.app K)
  obtain ⟨e₂⟩ := Q.nonempty_holPullComp i y
  obtain ⟨e₃⟩ := E.push i G
  obtain ⟨e₄⟩ := I.operations.nonempty_pushComp_eq i (toPoint B)
    (LanglandsSatake.eq_toPoint (i ≫ toPoint B))
  let L := (Q.holPull i).obj ((Q.holPull y).obj K)
  let T := (E.twist A (pullFunction i G)).obj L
  let a : (Q.holPush (toPoint B)).obj ((Q.holPush i).obj T) ≅ (Q.holPush (toPoint A)).obj T :=
    e₄.app T
  let b : (Q.holPush i).obj T ≅ (E.twist B G).obj ((Q.holPush i).obj L) := e₃.app L
  exact ⟨(Q.holPush (toPoint A)).mapIso ((E.twist A (pullFunction i G)).mapIso (e₂.app K).symm) ≪≫
    a.symm ≪≫ (Q.holPush (toPoint B)).mapIso (b ≪≫ (E.twist B G).mapIso e₁)⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The same for coefficients. -/
private theorem nonempty_coefficient_iso_of_comp {R S : CommAlgCat.{u} k} [Algebra.Smooth k R]
    [Algebra.Smooth k S] {x : LoopGroup k H R} {y : LoopGroup k H S} (hx : HasLevel ρ N x)
    (hx' : HasLevel ρ N' x) (hy : HasLevel ρ N' y) (i : algebraVariety R ⟶ algebraVariety S)
    [IsImmersion (toSchemeHom i)]
    (hi : (i ≫ ObjectProperty.homMk (loopPointOver hy) : algebraVariety R ⟶ ambientVariety ρ N') =
      ObjectProperty.homMk (loopPointOver hx')) {F : R} {G : S}
    (hF : pullFunction i (algebraFunction G) = algebraFunction F)
    (K : Hol.{w} (ambientVariety ρ N)) (K' : Hol.{w} (ambientVariety ρ N'))
    (e : (Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx))).obj K ≅
      (Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx'))).obj K')
    (hK : ∀ z : point ⟶ algebraVariety S, pointImage z ∉ Set.range (toSchemeHom i) →
      IsZero ((Q.holPull (Y := ambientVariety ρ N')
        (z ≫ ObjectProperty.homMk (loopPointOver hy))).obj K')) :
    Nonempty ((coefficient E F hx).obj K ≅ (coefficient E G hy).obj K') := by
  obtain ⟨e'⟩ := nonempty_push_twist_iso E i hi hF K' hK
  exact ⟨(Q.holPush (toPoint (algebraVariety R))).mapIso
    ((E.twist (algebraVariety R) (algebraFunction F)).mapIso e) ≪≫ e'⟩

variable [P.radical.IsHopfIdeal k] {m m' : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
  (hu : IsUniversalArc P.radicalGrading l u) {f : P.simpleRoots → H ⧸ P.radical}
  (hf : ∀ α, f α ∈ P.radicalGrading α.1) (hl : P.IsDominant l)
  (hx : HasLevel ρ N (P.movedArc l κ u))
  {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
  (hM : IsHolonomicDModule M) (hν : P.IsDominant ν) (hIC : ρ.IsIntersectionCohomology P N ν M)
  (hfar : P.IsFar l κ ν) (hl' : P.IsDominant l')

include hH hu hf hl hν hIC hfar hl'

/-- The case of a larger level and a cocharacter farther in the dominant chamber. -/
private theorem nonempty_coefficient_iso_of_add_eq {η : X →+ ℤ} (hη : l + l' = η) (hN : N ≤ N')
    {w : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m'))}
    (hw : IsUniversalArc P.radicalGrading η w) (hy : HasLevel ρ N' (P.movedArc η κ w))
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N' k))}
    (hM' : IsHolonomicDModule M') (hIC' : ρ.IsIntersectionCohomology P N' ν M') :
    Nonempty ((coefficient E (BorelTorus.arcResidue f l u) hx).obj
        (moduleComplex (ambientVariety ρ N) hM) ≅
      (coefficient E (BorelTorus.arcResidue f η w) hy).obj
        (moduleComplex (ambientVariety ρ N') hM')) := by
  subst hη
  obtain ⟨i, hi, hF⟩ := exists_comp_loopPointOver_eq hH hl (hx.mono hN) hl' hw hy hf
  have := isImmersion_of_comp_eq hi (isImmersion_loopPointOver_movedArc hH hl hu (hx.mono hN))
  obtain ⟨e⟩ := nonempty_holPull_loopPointOver_iso (Q := Q) hH hν hN hx (hx.mono hN) hM hIC hM' hIC'
  exact nonempty_coefficient_iso_of_comp E hx (hx.mono hN) hy i hi hF
    (moduleComplex (ambientVariety ρ N) hM) (moduleComplex (ambientVariety ρ N') hM') e
    fun z hz => isZero_holPull_of_notMem hM' hIC' _ fun hz' => hz
      (pointImage_mem_range hH hl (hx.mono hN) hl' hw hy hu hfar hi z hz')

/-- **Coefficients do not depend on the level and the depth.** -/
theorem nonempty_coefficient_iso_coefficient (hfar' : P.IsFar l' κ ν)
    {u' : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m'))}
    (hu' : IsUniversalArc P.radicalGrading l' u')
    (hx' : HasLevel ρ N' (P.movedArc l' κ u'))
    {M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N' k))}
    (hM' : IsHolonomicDModule M') (hIC' : ρ.IsIntersectionCohomology P N' ν M') :
    Nonempty ((coefficient E (BorelTorus.arcResidue f l u) hx).obj
        (moduleComplex (ambientVariety ρ N) hM) ≅
      (coefficient E (BorelTorus.arcResidue f l' u') hx').obj
        (moduleComplex (ambientVariety ρ N') hM')) := by
  obtain ⟨n, w, hw⟩ := BorelTorus.exists_isUniversalArc (P := P) hH (l + l')
  obtain ⟨N₀, hN₀⟩ := exists_hasLevel_movedArc P ρ (l + l') κ
  have hy : HasLevel ρ (N₀ + N + N') (P.movedArc (l + l') κ w) := (hN₀ _ w).mono (by omega)
  obtain ⟨A, hA⟩ := ρ.exists_isIntersectionCohomology hH P hν
    (hIC.1.mono (by omega : N ≤ N₀ + N + N'))
  obtain ⟨e⟩ := nonempty_coefficient_iso_of_add_eq hH E hu hf hl hx hM hν hIC hfar hl' rfl
    (by omega) hw hy hA.2.1 hA
  obtain ⟨e'⟩ := nonempty_coefficient_iso_of_add_eq hH E hu' hf hl' hx' hM' hν hIC' hfar' hl
    (add_comm _ _) (by omega) hw hy hA.2.1 hA
  exact ⟨e ≪≫ e'.symm⟩

end SatakeTheory

end
