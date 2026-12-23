import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Levels
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.CupTransfer.Subsets
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.SchubertClasses

/-!
# Schubert varieties of a higher level detect the classes of a level

Let a family of classes of the levels restrict downwards and let Schubert varieties of a higher
level `m` contain the translations of level `n`. If the class of level `m` vanishes on each of
them, the class of level `n` is zero: restriction takes the vanishing down along the closed
subsets of the loops of level `n`.

## Main results

* `SatakeTheory.CupTransfer.eq_zero_of_restrictsAt`
* `SatakeTheory.CupTransfer.eq_zero_of_restr_schubertVarieties`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation HopfAlgebra

namespace SatakePackage.SatakeTheory.CupTransfer

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints sectionsAlgebra smooth_latticeAmbient
  isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ} {x : Paired.LevelClasses ρ a}

omit [CharZero k] [IsAlgClosed k]
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The inclusion takes the loops of level `n` in level `j` into those in level `j + 1`. -/
theorem mem_closure_levelPoints_succ {s : Set ((loopQuotient k H).obj (CommAlgCat.of k k))}
    (j : ℕ) : ∀ z ∈ closure (ρ.levelPoints j s),
      (ρ.ambientInclusion j k).left z ∈ closure (ρ.levelPoints (j + 1) s) := fun z hz => by
  refine closure_mono ?_ (image_closure_subset_closure_image
    (ρ.ambientInclusion j k).left.continuous ⟨z, hz, rfl⟩)
  rintro _ ⟨_, ⟨g, ⟨hg, hs⟩, rfl⟩, rfl⟩
  exact ⟨g, ⟨hg.mono (Nat.le_succ j), hs⟩, (ρ.ambientInclusion_loopClosedPoint j hg).symm⟩

include hγ in
/-- **Vanishing on the loops of level `n` in a higher level is vanishing at level `n`.** -/
theorem eq_zero_of_restrictsAt (hres : ∀ n, RestrictsAt γ n (x n) (x (n + 1))) {n m : ℕ}
    (hnm : n ≤ m) (s : Set ((loopQuotient k H).obj (CommAlgCat.of k k)))
    (hs : ∀ g : LoopGroup k H k, ρ.IsBounded n g →
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ s)
    (h0 : Vanishes (k := k) (O := structureModuleOfDim (ρ.latticeAmbient m k)) (a := a) (x m)
      (isClosed_closure (s := ρ.levelPoints m s)).isLocallyClosed) :
    x n = 0 := by
  induction m, hnm using Nat.le_induction with
  | base =>
    exact h0.eq_zero (congrArg closure (show ρ.levelPoints n s = ρ.levelPoints n Set.univ from
      subset_antisymm (Set.image_mono fun g hg => ⟨hg.1, trivial⟩)
        (Set.image_mono fun g hg => ⟨hg.1, hs g hg.1⟩)))
  | succ m hm ih =>
    have := ρ.isClosedImmersion_ambientInclusion m k
    exact ih ((hres m).vanishes (ρ.ambientInclusion m k) (isClosed_grassmannianPart ρ m)
      isClosed_closure (isClosed_grassmannianPart ρ (m + 1)) isClosed_closure
      (mem_grassmannianPart_succ m) (mem_closure_levelPoints_succ m)
      (closure_mono (Set.image_mono fun g hg => ⟨hg.1, trivial⟩))
      (closure_mono (Set.image_mono fun g hg => ⟨hg.1, trivial⟩)) (hγ m) h0)

section Cells

variable {V : Over (Spec (CommRingCat.of k))} [Smooth V.hom] {Λ : Type*} [PartialOrder Λ]
  [Finite Λ] (S : Strata V.left.toPresheafedSpace.carrier Λ) {m d : Λ → ℕ}

/-- Classes of a closed union of cells are detected on closed unions that cover it. -/
theorem eq_zero_of_vanishes_cells (hm : ∀ b, IsCellChart V (S.stratum b) (m b))
    (hd : ∀ b, S.stratum b ⊆ dimensionLocus V (d b)) {C : LowerSet Λ} {ι : Type*}
    (E : ι → LowerSet Λ) (hE : ∀ i, E i ≤ C) (hcov : ∀ b ∈ C, ∃ i, b ∈ E i)
    (x : Paired.closedCohomology V (S.isClosed_closedUnion C) a)
    (hx : ∀ i, Vanishes (k := k) (O := structureModuleOfDim V) (a := a) x
      (S.isClosed_closedUnion (E i)).isLocallyClosed) : x = 0 := by
  choose θ hθ using fun i => exists_natural_closedRestriction
    (R := differentialOperatorSheaf V) (S.isClosed_closedUnion C)
    (S.isClosed_closedUnion (E i)) (S.closedUnion_mono (hE i))
  exact closedCohomology_eq_zero_of_restr S hm hd E hE hcov θ (fun i q => hθ i _) x fun i =>
    congrFun ((hx i).restrictClass_eq_zero (θ i) (hθ i))

omit [CharZero k] [IsAlgClosed k] [Smooth V.hom] in
/-- A class vanishes on a subset when its values on all restricted extensions are zero. -/
theorem vanishes_of_forall {Z W : Set V.left} {hZ : IsClosed Z} {hW : IsClosed W}
    {x : Paired.closedCohomology V hZ a}
    (h : ∀ η : extendByZero (R := differentialOperatorSheaf V) hZ.isLocallyClosed ⟶
        extendByZero hW.isLocallyClosed, (∀ M, IsCanonical (η.app M)) →
      ∀ p c, (x p).1 (IntExt.precomp (k := k) (η.app (structureModuleOfDim V p))
        (structureModuleOfDim V p) _ c) = 0) :
    Vanishes (k := k) (O := structureModuleOfDim V) (a := a) x hW.isLocallyClosed := by
  constructor
  exact fun η hη => funext fun p => Subtype.ext (LinearMap.ext (h η hη p))

end Cells

variable [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : IsReductive k H) {P : BorelTorus k H X}

include hγ hG in
set_option maxHeartbeats 600000 in
-- the extensions with supports in unions of cells are compared by unfolding
/-- **Schubert varieties of a higher level with all translations of level `n` detect the classes
of level `n`.** -/
theorem eq_zero_of_restr_schubertVarieties (hres : ∀ n, RestrictsAt γ n (x n) (x (n + 1)))
    {n m : ℕ} (hnm : n ≤ m) {ι : Type*} (ν : ι → X →+ ℤ) (hν : ∀ i, P.IsDominant (ν i))
    (hne : ∀ i, (ρ.schubertPoints P m (ν i)).Nonempty)
    (hcov : ∀ l, P.IsDominant l → ρ.IsBounded n (P.loopPoint l) → ∃ i, P.DominanceLE l (ν i))
    (h0 : ∀ i (η : extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient m k))
        (isClosed_grassmannianPart ρ m).isLocallyClosed ⟶
        extendByZero (isClosed_closure (s := ρ.schubertPoints P m (ν i))).isLocallyClosed),
      (∀ M, IsCanonical (η.app M)) → ∀ p c, (x m p).1 (IntExt.precomp (k := k)
        (η.app (structureModuleOfDim (ρ.latticeAmbient m k) p))
        (structureModuleOfDim (ρ.latticeAmbient m k) p) _ c) = 0) :
    x n = 0 := by
  obtain ⟨hfin, o, S, co, dim, C, E, hcell, hdim, hC, hall, hE, hmem⟩ :=
    exists_cells_schubertVarieties hG P ρ ν hν hne
  let s : Set ((loopQuotient k H).obj (CommAlgCat.of k k)) :=
    ⋃ i, closure (P.arcOrbit (ν i))
  refine eq_zero_of_restrictsAt hγ hres hnm s (fun g hg => ?_) ?_
  · obtain ⟨l, ⟨hl, hgl⟩, -⟩ :=
      P.existsUnique_mem_arcOrbit hG (loopQuotientPoint k H (CommAlgCat.of k k) g)
    obtain ⟨i, hi⟩ := hcov l hl ((ρ.schubertPoints_nonempty_iff P).1 ⟨_, g, ⟨hg, hgl⟩, rfl⟩)
    refine Set.mem_iUnion_of_mem i ?_
    rw [P.closure_arcOrbit_eq hG (hν i)]
    exact Set.mem_biUnion (⟨hl, hi⟩ : P.IsDominant l ∧ P.DominanceLE l (ν i)) hgl
  -- the closed union of the cells of the Schubert varieties contains the loops of level `n`
  let D : LowerSet {l : X →+ ℤ // ρ.IsBounded m (P.loopPoint l)} := ⨆ i, E i
  have hED : ∀ i, E i ≤ D := le_iSup E
  have hDC : D ≤ C := fun b _ => hall b
  have hsub : closure (ρ.levelPoints m s) ⊆ S.closedUnion D := by
    refine closure_minimal ?_ (S.isClosed_closedUnion D)
    rintro _ ⟨g, ⟨hg, hgs⟩, rfl⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hgs
    refine S.closedUnion_mono (hED i) (hE i ▸ ?_)
    rw [schubertVariety_eq_closure_levelPoints hG P ρ (hne i)]
    exact subset_closure ⟨g, ⟨hg, hi⟩, rfl⟩
  exact Vanishes.of_detecting (hZ := isClosed_grassmannianPart ρ m) (S.isClosed_closedUnion D)
    isClosed_closure (hC ▸ S.closedUnion_mono hDC) hsub
    (hE := fun i => S.isClosed_closedUnion (E i)) (fun i => S.closedUnion_mono (hED i))
    (eq_zero_of_vanishes_cells S hcell hdim E hED fun b hb => by simpa [D] using hb)
    fun i => (vanishes_of_forall (hW := isClosed_closure) (h0 i)).congr (hE i).symm _

end SatakePackage.SatakeTheory.CupTransfer

end
