import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.TwistedSupport
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.FramedPairs

/-!
# The codimension of the fibres of a chart of pairs of lattices

On a chart of pairs of lattices the lattices of level `a` are a closed part of the lattices of level
`a + N`.  For a self-dual realisation its codimension at the lattices of loops is the difference of
the dimensions at the lattices of loops of the two levels, as pairs of loops go to pairs of loops.

## Main results

* `SatakeTheory.OneLabel.latticeLocus_subset_dimensionPairLocus`: the two dimensions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
open ClassicalLanglands (dimensionPairLocus dimensionLocus dimensionLocus_unique iSup_dimensionLocus
  preimage_dimensionLocus_le)

namespace SatakeTheory.OneLabel

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {a N : ℕ}

/-- **The codimension of the fibres of a chart** at the lattices of loops. -/
theorem latticeLocus_subset_dimensionPairLocus (hρ : IsSelfDual ρ) (c : PairChart ρ a N)
    (hc : (c.lattice.left ⁻¹' latticeLocus ρ N (a + N)).Nonempty) :
    (latticeLocus ρ a a : Set (ρ.latticeAmbient a k).left) ⊆
      dimensionPairLocus c.fibre (levelDegree ρ a, levelDegree ρ (a + N)) := by
  obtain ⟨b, hb⟩ := hc
  refine fun x hx => ⟨hρ.closure_loopClosedPoint_subset le_rfl hx, ?_⟩
  -- a point of the product over the two points, and its image `w` among the pairs
  obtain ⟨z, rfl, rfl⟩ := Scheme.exists_preimage_of_isPullback
    (isPullback_prod_left c.base (ρ.latticeAmbient a k)) b x (Subsingleton.elim _ _)
  set w := (prod.map (𝟙 c.base) c.fibre).left z with hw
  have happ : ∀ {X Y Z : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.left),
      g.left (f.left x) = (f ≫ g).left x := fun f g x => (Scheme.Hom.comp_apply _ _ _).symm
  have h₁ : (prod.fst : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left w =
      (prod.fst : c.base ⨯ ρ.latticeAmbient a k ⟶ _).left z := by
    rw [hw, happ, prod.map_fst, Category.comp_id]
  have h₂ : (prod.snd : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left w =
      c.fibre.left ((prod.snd : c.base ⨯ ρ.latticeAmbient a k ⟶ _).left z) := by
    rw [hw, happ, happ, prod.map_snd]
  have hdim := hρ.closure_loopClosedPoint_subset (Nat.le_add_left N a) hb
  -- the dimension at `w` from the pairs of loops
  have h₃ : (prod.fst : pairAmbient ρ (a + N) ⟶ _).left (c.pairs.left w) ∈
      dimensionLocus _ (levelDegree ρ (a + N)) := by
    rwa [happ, c.pairs_fst, ← happ, h₁]
  have h₄ : (prod.snd : pairAmbient ρ (a + N) ⟶ _).left (c.pairs.left w) ∈
      dimensionLocus _ (levelDegree ρ (a + N)) := by
    rw [hw, happ, happ, ← Category.assoc, c.map_fibre_pairs, Category.assoc, graphPair,
      prod.lift_snd, ← happ]
    refine hρ.closure_loopClosedPoint_subset (Nat.add_comm N a).le
      (graphAct_mem_closure ρ a N le_rfl ?_ ?_)
    · rw [happ, prod.map_fst, ← happ]
      exact c.subset_preimage hb
    · rwa [happ, prod.map_snd, Category.comp_id]
  -- the dimension at `w` from the factors
  obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_dimensionLocus (ρ.latticeAmbient (a + N) k)).ge (TopologicalSpace.Opens.mem_top
      ((prod.snd : c.base ⨯ ρ.latticeAmbient (a + N) k ⟶ _).left w)))
  have h := dimensionLocus_unique
    (preimage_dimensionLocus_le c.pairs _ (mem_dimensionLocus_prod h₃ h₄))
    (mem_dimensionLocus_prod (preimage_dimensionLocus_le c.lattice _ (h₁ ▸ hdim)) hd)
  obtain rfl : levelDegree ρ (a + N) = d := by omega
  exact h₂.subst (motive := (· ∈ dimensionLocus (ρ.latticeAmbient (a + N) k) _)) hd

end SatakeTheory.OneLabel

end
