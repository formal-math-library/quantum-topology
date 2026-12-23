import Canon.Lemmas.SatakeTheory.ConvolutionNotions.PointConvolution
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PairCharts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphLoops

/-!
# Pairs of lattices of loops on a chart

Let `g` and `h` be loops over a reduced algebra, and let the lattice of `g` lie on a chart of the
pairs of lattices.  Then the lattice of `g h` is the translate of the lattice of `h` by a jet.

## Main result

* `SatakeTheory.PairChart.exists_jet`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry ClassicalLanglands SatakeTheory.OneLabel

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X) {ρ : MatrixRealisation k H}
  {a N : ℕ} (c : PairChart ρ a N) {R : CommAlgCat.{u} k} [_root_.IsReduced R]
  {g h : LoopGroup k H R} (hg : HasLevel ρ N g) (hh : HasLevel ρ a h)

include hH P in
/-- On a chart the pair of the lattices of `g` and `g h` is the translate of the lattice of `h` by
a jet. -/
theorem PairChart.exists_jet (l : (algSpec (.of k)).obj (op R) ⟶ c.base)
    (hl : l ≫ c.lattice = loopPointOver (hg.mono (Nat.le_add_left N a))) :
    ∃ v : (algSpec (.of k)).obj (op R) ⟶ familySource ρ (JetAlgebra k H (2 * a)) a,
      v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) = loopPointOver hh ∧
        prod.lift l ((v ≫ ρ.ambientAction a) ≫ c.fibre) ≫ c.pairs =
          prod.lift (loopPointOver (hg.mono (Nat.le_add_left N a)))
            (loopPointOver (hg.mul hh)) := by
  let x := l ≫ c.graph
  let y := graphPointOver hg (le_refl (a + N))
  have hxy : x ≫ graphLattice ρ a (a + N) = y ≫ graphLattice ρ a (a + N) := by
    rw [graphPointOver_graphLattice hg (hg.mono (Nat.le_add_left N a)) le_rfl, ← hl, Category.assoc,
      c.graph_comp]
  have hy := range_graphPointOver_subset hH P hg (le_refl (a + N))
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op R)).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of R)))
  have hx : Set.range x.left ⊆ graphLocus ρ a (a + N) := by
    rintro _ ⟨q, rfl⟩
    rw [coe_graphLocus, Over.comp_left, Scheme.Hom.comp_apply]
    refine c.subset_preimage ?_
    have e : c.lattice.left (l.left q) = (graphLattice ρ a (a + N)).left (y.left q) := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hl, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        graphPointOver_graphLattice hg (hg.mono (Nat.le_add_left N a)) le_rfl]
    rw [Set.mem_preimage, e]
    exact graphLattice_mem_closure ρ a N ((coe_graphLocus ρ a N).subset (hy ⟨q, rfl⟩))
  obtain ⟨z, hz⟩ := exists_jet_of_graphLattice_eq hH P hx hy hxy
  have := isIso_jetParameter_lift ρ a
  let θ := prod.lift (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a)))
  let v := prod.lift z (loopPointOver hh) ≫ inv θ
  have hv : v ≫ θ = prod.lift z (loopPointOver hh) := by rw [Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  have hv₁ : v ≫ jetParameter ρ a = z := by
    rw [← prod.lift_fst (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))),
      ← Category.assoc]
    exact (congrArg (· ≫ prod.fst) hv).trans (prod.lift_fst _ _)
  have hv₂ : v ≫ ρ.ambientProjection a (JetAlgebra k H (2 * a)) = loopPointOver hh := by
    rw [← prod.lift_snd (jetParameter ρ a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))),
      ← Category.assoc]
    exact (congrArg (· ≫ prod.snd) hv).trans (prod.lift_snd _ _)
  refine ⟨v, hv₂, ?_⟩
  have hact : v ≫ ρ.ambientAction a = graphImage (z ≫ jetGraph ρ a) (loopPointOver hh) := by
    have e : ρ.ambientAction a = prod.lift (jetParameter ρ a ≫ jetGraph ρ a)
        (ρ.ambientProjection a (JetAlgebra k H (2 * a))) ≫ graphAct ρ a a :=
      (lift_translationGraph_act ρ (fun j => ρ.jetMatrix j a)
        fun j => ρ.jetMatrix_rightInverse j a).symm
    rw [e, prod.comp_lift_assoc, ← Category.assoc, hv₁, hv₂, graphImage]
  have hpair : prod.lift l (v ≫ ρ.ambientAction a) ≫ prod.map (𝟙 _) c.fibre ≫ c.pairs =
      prod.lift (loopPointOver (hg.mono (Nat.le_add_left N a))) (loopPointOver (hg.mul hh)) := by
    rw [c.map_fibre_pairs, prod.lift_map_assoc, Category.comp_id, graphPair, prod.comp_lift,
      prod.lift_fst_assoc, Category.assoc, c.graph_comp, hl, hact]
    congr 1
    refine Eq.trans ?_ (graphPointOver_graphAct hg hh (hg.mul hh) le_rfl)
    rw [← hz]
    exact (graphImage_graphMul x (z ≫ jetGraph ρ a) (loopPointOver hh)).symm
  rwa [prod.lift_map_assoc, Category.comp_id] at hpair

end SatakeTheory

end
