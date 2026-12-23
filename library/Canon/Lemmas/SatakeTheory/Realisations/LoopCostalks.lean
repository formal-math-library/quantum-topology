import Canon.LanglandsStatement.Satake.Category
import Canon.Lemmas.LanglandsSatake.Exact.CostalkBound
import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.Exact.FibreStrata
import Canon.Lemmas.LanglandsSatake.Exact.JetOrbitCostalk
import Canon.Lemmas.SatakeTheory.Realisations.PartPoints

/-!
# The costalks of Satake modules at the points of loops

The costalks of an object of the Satake category at a level vanish outside the points of loops, and
at the point of a loop over the orbit of `ν` they are in degrees at least `⟨2ρ, ν⟩`. A holonomic
complex with such costalks is in degrees at least zero.

## Main definitions

* `SatakeTheory.HasLoopCostalks`

## Main results

* `SatakeTheory.HasLoopCostalks.isGE`
* `SatakeTheory.hasLoopCostalks_of_isSatakeModule`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  LanglandsSatake LanglandsStatement LanglandsStatement.MatrixRealisation
  ClassicalLanglands.ProperComparison

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ}
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (Q : HolonomicPreservation.{w} k)

/-- The costalks of a holonomic complex vanish outside the points of loops, and at the point of a
loop over the orbit of `ν` they are in degrees at least `⟨2ρ, ν⟩`. -/
def HasLoopCostalks (K : Hol.{w} (ambientVariety ρ N)) : Prop :=
  ∀ x : point ⟶ ambientVariety ρ N, IsZero ((Q.holPull x).obj K) ∨
    ∃ g, ρ.IsBounded N g ∧ pointImage x = ρ.loopClosedPoint N g ∧
      ∀ ν, P.IsDominant ν → loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit ν →
        ((Q.holPull x).obj K).obj.IsGE (ν P.twoRho)

variable {P ρ Q} [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {K : Hol.{w} (ambientVariety ρ N)}

include hG

/-- **A complex with such costalks is in degrees at least zero.** -/
theorem HasLoopCostalks.isGE (h : HasLoopCostalks P ρ Q K) : K.obj.IsGE 0 := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let A : Set (X →+ ℤ) := {ν | P.IsDominant ν ∧ ρ.IsBounded N (P.loopPoint ν)}
  have : Finite A := (finite_strata P hG ρ).to_subtype
  choose δ hδ using fun a : A => exists_nat_twoRho P hG a.2.1
  refine isGE_of_costalk Q I K (fun a : A => ρ.schubertCell P N a) δ (fun a => (δ a : ℤ))
    (fun a => topologicalKrullDim_closure_schubertCell_le P hG ρ a.2.1
      ((ρ.schubertPoints_nonempty_iff P).2 a.2.2) (hδ a)) (fun x => ?_) 0 fun a => (sub_self _).ge
  rcases h x with h | ⟨g, hg, hx, h⟩
  · exact Or.inl ((holonomicComplexes _).ι.map_isZero h)
  · obtain ⟨ν, -, hν, hb, -, hmem, hcell, -⟩ := exists_stratum P hG ρ hg
    exact Or.inr ⟨⟨ν, hν, hb⟩, hx ▸ hcell, by rw [hδ]; exact h ν hν hmem⟩

omit hG [CharZero k] [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- A Schubert variety lies in the closure of the points of loops. -/
theorem schubertVariety_subset_compl_levelOpen (l : X →+ ℤ) :
    ρ.schubertVariety P N l ⊆ (levelOpen ρ ρ N : Set (ρ.latticeAmbient N k).left)ᶜ := by
  refine (closure_mono ?_).trans (compl_compl _).ge
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg.1, rfl⟩

omit hG [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [ConnectedSpace (PrimeSpectrum H)] in
/-- An object of the Satake category at a level vanishes off the points of loops. -/
theorem isZeroOn_levelOpen
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) : IsZeroOn M (levelOpen ρ ρ N) :=
  hM.2.1.elim fun _ hS => hS _ <| Set.disjoint_iUnion₂_right.2 fun l _ =>
    Set.disjoint_left.2 fun _ hx hl => schubertVariety_subset_compl_levelOpen l hl hx

/-- **The costalks of an object of the Satake category at a level.** -/
theorem hasLoopCostalks_of_isSatakeModule
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hM : ρ.IsSatakeModule P N M) (e : K.obj ≅ (DerivedCategory.singleFunctor _ 0).obj M) :
    HasLoopCostalks P ρ Q K := by
  intro x
  by_cases hx : pointImage x ∈ levelOpen ρ ρ N
  · exact Or.inl (isZero_holPull_of_isZeroOn Q K e (isZeroOn_levelOpen hM) x hx)
  · obtain ⟨g, hg, he⟩ := exists_pointImage_eq_loopClosedPoint hG P ρ x hx
    refine Or.inr ⟨g, hg, he, fun ν hν hmem => ?_⟩
    have : Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom := (point (k := k)).property.1
    have : QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
      (point (k := k)).property.2.2
    have hx' : x.hom.left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P N ν := by
      rw [Subsingleton.elim (α := (point (k := k)).obj.left) (IsLocalRing.closedPoint k) default]
      exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨g, ⟨hg, hmem⟩, he.symm⟩).1
    obtain ⟨δ, hδ, h⟩ := exists_isGE_costalk_schubertCell hG P ρ hM.2.2 hν x.hom hx'
    rw [← hδ]
    exact @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ DerivedCategory.TStructure.t _ _
      ((shriekPullback x.hom).mapIso e.symm) _ h

end SatakeTheory

end
