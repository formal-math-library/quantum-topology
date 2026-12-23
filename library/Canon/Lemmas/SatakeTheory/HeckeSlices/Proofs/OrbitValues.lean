import Canon.Lemmas.SatakeTheory.CasselmanShalika.OpenStratum
import Canon.Lemmas.SatakeTheory.DModuleFoundations.AffineSpaceCoordinates
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphPoint
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.InverseLattices
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeSupport

/-!
# The crystal of a weight at a point of its orbit

The orbit of `t^l` under arcs has an open part that is an affine space: the orbit under arcs in the
unipotent radical.  So the crystal of the intersection cohomology of the weight `l` at a point of
the orbit is the ground field in the degree of the dimension of this space.

## Main result

* `SatakeTheory.HeckeSlices.nonempty_pull_latticeCrystal_iso`
-/

noncomputable section

universe w u

open ClassicalLanglands hiding schemePrestack
open CategoryTheory AlgebraicGeometry Opposite LanglandsStatement LanglandsTheory DerivedGeometry
  MonoidalCategory HopfAlgebra SatakeTheory.Transforms PositiveGradedBialgebra
open SatakeTheory.OneLabel (IsLoopClass classWindow ambientSmooth levelDegree)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.HeckeSlices

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} [P.radical.IsHopfIdeal k]
  {ρ : MatrixRealisation k H}

include hH

/-- The open stratum of a Schubert variety lies in its cell. -/
private theorem semiInfiniteCell_inter_schubertVariety_subset {l : Λ →+ ℤ} (hl : P.IsDominant l)
    {N : ℕ} : ρ.semiInfiniteCell P N l ∩ ρ.schubertVariety P N l ⊆ ρ.schubertCell P N l := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine ((ρ.isLocallyClosed_semiInfiniteCell P N l).inter
    isClosed_closure.isLocallyClosed).subset_of_closedPoints (ρ.isLocallyClosed_schubertCell P l) ?_
  rintro _ ⟨⟨h₁, h₂⟩, hc⟩
  obtain ⟨g, ⟨hg, hgl⟩, rfl⟩ := (ρ.semiInfiniteCell_inter_closedPoints hH P l).subset ⟨h₁, hc⟩
  obtain ⟨n, hn⟩ := exists_arcLoop_eq hH hl hgl ((ρ.loopClosedPoint_mem_levelPoints hH P hg).1
    ((ρ.closure_levelPoints_inter_closedPoints_eq hH P isClosed_closure).subset
      ⟨ρ.schubertVariety_subset_closure_levelPoints P l h₂, hc⟩))
  exact ((ρ.schubertCell_inter_closedPoints hH P hl).superset
    ⟨g, ⟨hg, hn ▸ (loopQuotientPoint_arcLoop_mem l n).2⟩, rfl⟩).1

variable [Algebra.FinitePresentation k H]
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)} (hE : AreComparisons E)
  (hρ : IsSelfDual ρ) {l : Λ →+ ℤ} (hl : P.IsDominant l)

include hE hρ hl

/-- **The crystal of a weight at a point of the orbit.** -/
theorem nonempty_pull_latticeCrystal_iso {g : LoopGroup k H k}
    (hg : loopQuotientPoint k H (.of k k) g ∈ P.arcOrbit l) {N : ℕ}
    (hN : IsLoopClass ρ N (loopTorsorClass k H (.of k k) g)) {I : DModule (ambientSmooth ρ N).obj}
    (hI : ρ.IsIntersectionCohomology P N l I.obj) {n : ℕ}
    {u : Points k (H ⧸ P.radical) (PowerSeries (MvPolynomial (Fin n) k))}
    (hu : IsUniversalArc P.radicalGrading l u) :
    Nonempty ((Crystals.pull (schemeMap (classWindow hN))).obj (latticeCrystal N E I) ≅
      (𝟙_ _)⟦(-n : ℤ)⟧) := by
  let R := affineAlgebra k n
  have hL : OneLabel.HasLevel ρ N (P.arcLoop (R := R) l u) := by
    have h := (OneLabel.hasLevel_one (ρ := ρ) (R := R) 0).mul_toLoopGroup
      (subgroupPoints P.radical u)
    rw [one_mul] at h
    exact h.mul ((OneLabel.hasLevel_iff_isBounded.2 hI.1).map (Algebra.ofId k R))
  let f := OneLabel.loopPointOver hL
  have : IsImmersion f.left := BorelTorus.isImmersion_windowPoint_arcLoop hH hl hu hL
  have : SmoothOfRelativeDimension n ((algSpec (.of k)).obj (op R)).hom :=
    smoothOfRelativeDimension_affineSpaceOver k n
  have : Nonempty ((algSpec (.of k)).obj (op R)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (MvPolynomial (Fin n) k)))
  obtain ⟨W, hW⟩ := exists_opens_inter_schubertVariety hH (ρ := ρ) (N := N) hl
  have hf : Set.range f.left = ρ.schubertCell P N l ∩ W := by
    rw [range_loopPointOver_arcLoop hH hl hu hL]
    exact subset_antisymm
      (fun x hx => ⟨semiInfiniteCell_inter_schubertVariety_subset hH hl hx, (hW.superset hx).1⟩)
      fun x hx => hW.subset ⟨hx.2, hx.1.1⟩
  have hx : Set.range (classWindow hN).left ⊆ ρ.schubertCell P N l := by
    have ⟨h, hh, hhg⟩ := hN
    obtain ⟨a, ha⟩ := OneLabel.loopTorsorClass_eq_iff.1 hhg
    have hh' : loopQuotientPoint k H (.of k k) h ∈ P.arcOrbit l :=
      (loopQuotientPoint_ground_eq_iff.2 ⟨a, eq_inv_mul_iff_mul_eq.2 ha⟩ :
        loopQuotientPoint k H (.of k k) h = loopQuotientPoint k H (.of k k) g) ▸ hg
    rw [OneLabel.classWindow_left hN hh hhg]
    refine (range_subset_iff_of_field (K := k) _).2 ?_
    rw [OneLabel.windowPoint_eq_loopPoint]
    exact ((ρ.schubertCell_inter_closedPoints hH P hl).superset
      ⟨h, ⟨OneLabel.hasLevel_iff_isBounded.1 hh, hh'⟩, rfl⟩).1
  have hD : levelDegree ρ N = ∑ j, (N * ρ.size j) ^ 2 := by
    simp only [levelDegree, Finset.mul_sum, mul_pow]
  obtain ⟨U, hU, h⟩ := exists_pull_singleCrystal_iso_of_range_eq hE (levelDegree ρ N)
    (ρ.isLocallyClosed_schubertCell P l) (ρ.isIrreducible_schubertCell hH P hl hI.1).2 hI.2 f hf n
    (D := levelDegree ρ N)
    (hD ▸ Set.sdiff_subset.trans (hρ.schubertVariety_subset_dimensionLocus l))
    (hx ⟨IsLocalRing.closedPoint k, rfl⟩)
  have : IsReduced ((algSpec (.of k)).obj (op (.of k k))).left :=
    inferInstanceAs (IsReduced (Spec (.of k)))
  have h := h (classWindow hN)
    ((range_subset_iff_of_field (K := k) (classWindow hN).left).2 ⟨hx ⟨_, rfl⟩, hU⟩)
  rwa [sub_sub_cancel_left] at h

end SatakeTheory.HeckeSlices

end
