import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologyInvariant
import Canon.Lemmas.SatakeTheory.SatakeObjects.DiscLoops

/-!
# Automorphisms of the disc on the affine Grassmannian

The automorphisms of the disc act on the ambient of level `N` through their jets of order `2N`: an
automorphism sends the point of a loop to that of the loop with the substitution made in it. So
they keep the Schubert cells, and `IC_m` is equivariant for them.

## Main definitions and results

* `SatakeTheory.AutDisc.discAction`: the action.
* `SatakeTheory.AutDisc.discTranslation_loopClosedPoint`: its values on the points of loops.
* `SatakeTheory.AutDisc.preimage_discAction_schubertCell`: the Schubert cells.
* `SatakeTheory.AutDisc.isInvariantAlong_discAction_of_isIntersectionCohomology`: `IC_m`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement Topology

namespace SatakeTheory.AutDisc

attribute [local instance] zariskiTopologyPoints

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- The action on the ambient of level `N` of the jets of order `2N` of the automorphisms of the
disc, by substitution in the lattices. -/
def discAction :
    (Over.map (Spec.map (CommRingCat.ofHom (algebraMap k (DiscJets k (2 * N)))))).obj
      (ρ.latticeAmbient N (DiscJets k (2 * N))) ⟶ ρ.latticeAmbient N k :=
  ρ.familyAction N (fun j => discMatrix ρ N j) fun j => discMatrix_rightInverse ρ N j

/-- The automorphism of the ambient given by the jet of one automorphism of the disc. -/
abbrev discTranslation (h : ArcGroup k (LaurentPolynomial k) k) :
    ρ.latticeAmbient N k ⟶ ρ.latticeAmbient N k :=
  ρ.linearTranslation N (fun j => (discMatrix ρ N j).map (ArcGroup.jetPoint h (2 * N)))
    (ρ.map_rightInverse N (fun j => discMatrix_rightInverse ρ N j) (ArcGroup.jetPoint h (2 * N)))

/-- **On the point of a loop it is the substitution in the loop.** -/
theorem discTranslation_loopClosedPoint (h : ArcGroup k (LaurentPolynomial k) k)
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    (discTranslation ρ N h).left (ρ.loopClosedPoint N g) =
      ρ.loopClosedPoint N (discLoop (arcUnit h) g) := by
  have e : ρ.loopPoint N g ≫ discTranslation ρ N h = ρ.loopPoint N (discLoop (arcUnit h) g) := by
    refine Over.OverMorphism.ext (ρ.ambient_hom_ext N ?_ fun j => ?_)
    · rw [Over.w, Over.w]
    · rw [Over.comp_left, Category.assoc]
      refine (congrArg ((ρ.loopPoint N g).left ≫ ·) (ρ.ambientMap_factor N _ _ _ j)).trans ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (over_pi_lift_left _ j)).trans ?_
      exact (subspacePoint_latticeFactorMap _ _ _ _ (window_discLoop ρ hg h j)).trans
        (over_pi_lift_left (fun i => MatrixRealisation.subspacePoint
          (ρ.window N (discLoop (arcUnit h) g) i) (ρ.finrank_window_lt N _ i)) j).symm
  rw [MatrixRealisation.loopClosedPoint, MatrixRealisation.loopClosedPoint, ← e]
  rfl

theorem isIso_discTranslation (h : ArcGroup k (LaurentPolynomial k) k) :
    IsIso (discTranslation ρ N h) := by
  choose D hD using ρ.map_rightInverse N (fun j => discMatrix_rightInverse ρ N j)
    (ArcGroup.jetPoint h (2 * N))
  have hD' := fun j => mul_eq_one_comm.1 (hD j)
  exact ⟨ρ.linearTranslation N D fun j => ⟨_, hD' j⟩,
    ρ.linearTranslation_comp_eq_id N _ _ hD, ρ.linearTranslation_comp_eq_id N _ _ hD'⟩

end Points

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG

/-- An automorphism of the disc keeps the closed points of a Schubert cell. -/
theorem discTranslation_mem_schubertCell_iff (hm : P.IsDominant m)
    (h : ArcGroup k (LaurentPolynomial k) k) {z : (ρ.latticeAmbient N k).left}
    (hz : z ∈ closedPoints (ρ.latticeAmbient N k).left) :
    (discTranslation ρ N h).left z ∈ ρ.schubertCell P N m ↔ z ∈ ρ.schubertCell P N m := by
  have := isIso_discTranslation ρ N h
  have : IsIso (discTranslation ρ N h).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (discTranslation ρ N h)))
  have hpts := ρ.schubertCell_inter_closedPoints hG P (N := N) hm
  have hmem : ∀ (u : (PowerSeries k)ˣ) (g : LoopGroup k H k), ρ.IsBounded N g →
      loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit m →
        ρ.loopClosedPoint N (discLoop u g) ∈ ρ.schubertCell P N m := fun u g hg hgm =>
    (hpts.superset ⟨_, ⟨(isBounded_discLoop_iff ρ u).2 hg, discLoop_mem_arcOrbit P u hgm⟩, rfl⟩).1
  constructor
  · intro hσ
    have hcl : (discTranslation ρ N h).left z ∈ closedPoints (ρ.latticeAmbient N k).left := by
      rw [mem_closedPoints_iff, ← Set.image_singleton (f := (discTranslation ρ N h).left)]
      exact (discTranslation ρ N h).left.homeomorph.isClosedMap _ (mem_closedPoints_iff.1 hz)
    obtain ⟨g, ⟨hg, hgm⟩, hgz⟩ := hpts.subset ⟨hσ, hcl⟩
    obtain ⟨v, hv⟩ := exists_discAut_discAut (arcUnit h)
    have hgv : discLoop (arcUnit h) (discLoop v g) = g :=
      Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => hv _))
    have e : ρ.loopClosedPoint N (discLoop v g) = z := by
      refine (discTranslation ρ N h).left.homeomorph.injective ?_
      change (discTranslation ρ N h).left _ = (discTranslation ρ N h).left z
      rw [discTranslation_loopClosedPoint ρ N h ((isBounded_discLoop_iff ρ v).2 hg), hgv, hgz]
    exact e ▸ hmem v g hg hgm
  · intro hzm
    obtain ⟨g, ⟨hg, hgm⟩, rfl⟩ := hpts.subset ⟨hzm, hz⟩
    rw [discTranslation_loopClosedPoint ρ N h hg]
    exact hmem _ g hg hgm

/-- **The action and the projection pull a Schubert cell back to the same set.** -/
theorem preimage_discAction_schubertCell (hm : P.IsDominant m) :
    (discAction ρ N).left ⁻¹' ρ.schubertCell P N m =
      (ρ.ambientProjection N (DiscJets k (2 * N))).left ⁻¹' ρ.schubertCell P N m := by
  have := JetAlgebra.smooth k (LaurentPolynomial k) (2 * N)
  refine MatrixRealisation.preimage_familyAction_schubertCell P ρ (C := fun j => discMatrix ρ N j)
    (hC := fun j => discMatrix_rightInverse ρ N j) fun φ z hz => ?_
  obtain ⟨h, rfl⟩ := ArcGroup.exists_jetPoint_eq φ
  exact discTranslation_mem_schubertCell_iff hG P ρ hm h hz

/-- **`IC_m` is equivariant for the automorphisms of the disc.** -/
theorem isInvariantAlong_discAction_of_isIntersectionCohomology
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hM : ρ.IsIntersectionCohomology P N m M) :
    IsInvariantAlong (discAction ρ N) (ρ.ambientProjection N (DiscJets k (2 * N))) M := by
  have := JetAlgebra.isDomain_of_smooth k (LaurentPolynomial k) (2 * N)
  have := JetAlgebra.smooth k (LaurentPolynomial k) (2 * N)
  exact MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_familyAction hG P ρ
    (C := fun j => discMatrix ρ N j) (hC := fun j => discMatrix_rightInverse ρ N j)
    (ArcGroup.jetPoint 1 (2 * N)) (preimage_discAction_schubertCell hG P ρ hm) hm hM

end SatakeTheory.AutDisc

end
