import Canon.Lemmas.LanglandsSatake.Exact.TwistedSatake
import Canon.Lemmas.LanglandsSatake.Graph.JetTorsorCover
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphArcs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphRange
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints

/-!
# Points of the locus of graphs come from loops locally

Two graphs over one lattice in the locus of the graphs of loops of level `N` differ by a jet.  The
lattice of a graph in the locus is locally that of a loop, so the graph is that of the loop times an
arc.

## Main results

* `SatakeTheory.OneLabel.exists_jet_of_graphLattice_eq`: graphs over one lattice.
* `SatakeTheory.OneLabel.exists_loop_of_graph`: points of the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
open DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) (P : BorelTorus k H X) {ρ : MatrixRealisation k H}
  {a N : ℕ}

include hH P

/-- **Graphs of the locus over one lattice differ by a jet.** -/
theorem exists_jet_of_graphLattice_eq {T : Over (Spec (.of k))} [AlgebraicGeometry.IsReduced T.left]
    {x y : T ⟶ graphAmbient ρ a (a + N)} (hx : Set.range x.left ⊆ graphLocus ρ a (a + N))
    (hy : Set.range y.left ⊆ graphLocus ρ a (a + N))
    (h : x ≫ graphLattice ρ a (a + N) = y ≫ graphLattice ρ a (a + N)) :
    ∃ z : T ⟶ affineJetScheme k H (2 * a), graphMul x (z ≫ jetGraph ρ a) = y := by
  have : Algebra.Smooth k H := hH.1
  have := JetAlgebra.smooth k H (2 * a)
  have hJ : smoothSeparated k (affineJetScheme k H (2 * a)) :=
    smoothSeparated_baseOver (k := k) (JetAlgebra k H (2 * a))
  have hZ := smoothSeparated_graphAmbient ρ a (a + N)
  have hB := smoothSeparated_latticeAmbient ρ (a + N)
  obtain ⟨γ, hγf, hγg, hγ, hcover⟩ := exists_jetTorsor hH P ρ hZ hB (smoothSeparated_prod hZ hJ)
    (ObjectProperty.homMk prod.fst) (ObjectProperty.homMk (rightJetAction ρ a (a + N))) rfl rfl
  rw [coe_graphLocus] at hx hy
  let l : T.left ⟶ (pullbackVariety (latticeHom ρ hZ hB) (latticeHom ρ hZ hB)).obj.left :=
    pullback.lift y.left x.left (congrArg Over.Hom.left h.symm)
  have hl₁ : l ≫ toSchemeHom (pullbackFst _ _) = y.left := pullback.lift_fst _ _ _
  have hl₂ : l ≫ toSchemeHom (pullbackSnd _ _) = x.left := pullback.lift_snd _ _ _
  obtain ⟨w, hw⟩ := exists_lift_of_range_subset (toSchemeHom γ) l (by
    rintro _ ⟨t, rfl⟩
    refine hcover _ ?_ ?_
    · rw [← Scheme.Hom.comp_apply, hl₂]
      exact hx ⟨t, rfl⟩
    · rw [← Scheme.Hom.comp_apply, hl₁]
      exact hy ⟨t, rfl⟩)
  have h₁ : w ≫ (prod.fst : graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) ⟶ _).left =
      x.left := by
    rw [← hl₂, ← hw, Category.assoc]
    exact congrArg (w ≫ ·) (congrArg toSchemeHom hγf).symm
  have h₂ : w ≫ (rightJetAction ρ a (a + N)).left = y.left := by
    rw [← hl₁, ← hw, Category.assoc]
    exact congrArg (w ≫ ·) (congrArg toSchemeHom hγg).symm
  let v : T ⟶ graphAmbient ρ a (a + N) ⨯ affineJetScheme k H (2 * a) := Over.homMk w (by
    rw [← Over.w prod.fst, ← Category.assoc, h₁, Over.w])
  have hv₁ : v ≫ prod.fst = x := Over.OverMorphism.ext h₁
  have hv₂ : v ≫ rightJetAction ρ a (a + N) = y := Over.OverMorphism.ext h₂
  refine ⟨v ≫ prod.snd, ?_⟩
  rw [← hv₂, rightJetAction, ← Category.assoc, graphMul]
  refine congrArg (· ≫ _) (prod.hom_ext ?_ ?_)
  · rw [prod.lift_fst, Category.assoc, prod.map_fst, Category.comp_id, hv₁]
  · rw [prod.lift_snd, Category.assoc, Category.assoc, prod.map_snd]

/-- **Points of the locus of graphs come from loops locally.** -/
theorem exists_loop_of_graph {b : ℕ} (hb : a + N = b) {R : CommAlgCat.{u} k} [_root_.IsReduced R]
    (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b)
    (hx : Set.range x.left ⊆ graphLocus ρ a b) (p : PrimeSpectrum R) :
    ∃ f ∉ p.asIdeal, ∃ (g : LoopGroup k H (CommAlgCat.of k (Localization.Away f)))
      (hg : HasLevel ρ N g), graphPointOver hg hb.le = (algSpec (.of k)).map
        (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f)) :
          R ⟶ CommAlgCat.of k (Localization.Away f)).op ≫ x := by
  subst hb
  have : Algebra.Smooth k H := hH.1
  have hN := Nat.le_add_left N a
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_closedPoints hμ hN isClosed_closure
    (closure_boundedPoints_inter_closedPoints hH P ρ hN).subset
    (Over.w (x ≫ graphLattice ρ a (a + N))) (by
      rintro _ ⟨q, rfl⟩
      exact graphLattice_mem_closure ρ a N ((coe_graphLocus ρ a N).subset (hx ⟨q, rfl⟩))) p
  refine ⟨f, hf, ?_⟩
  let R' := CommAlgCat.of k (Localization.Away f)
  let m : R ⟶ R' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away f))
  have : AlgebraicGeometry.IsReduced ((algSpec (.of k)).obj (op R')).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (.of (Localization.Away f))))
  have h : graphPointOver (R := R') hg le_rfl ≫ graphLattice ρ a (a + N) =
      ((algSpec (.of k)).map m.op ≫ x) ≫ graphLattice ρ a (a + N) := by
    rw [graphPointOver_graphLattice hg (hg.mono hN), Category.assoc]
    exact Over.OverMorphism.ext e
  obtain ⟨z, hz⟩ := exists_jet_of_graphLattice_eq hH P (range_graphPointOver_subset hH P hg le_rfl)
    (by
      rintro _ ⟨q, rfl⟩
      exact hx ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩) h
  obtain ⟨c, hgc, h'⟩ := exists_graphMul_jetGraph (R := R') hg le_rfl z
  exact ⟨_, hgc, h'.symm.trans hz⟩

end SatakeTheory.OneLabel

end
