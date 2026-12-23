import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceSpaces
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.ChainJets
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphMoves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphRange

/-!
# Composites and jets keep the locus of the graphs of loops

The composite of two families of graphs in the loci of loop graphs is one.  So is a family moved by
jets with one change of the coordinate: over the ground field they are those of a map of formal
discs with arcs, which keeps loops, and such pairs of jets are the values of a universal one over a
smooth algebra.

## Main results

* `SatakeTheory.OneLabel.range_graphMul_subset`: composites.
* `SatakeTheory.OneLabel.range_moveGraph_subset`: graphs moved by jets.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake Opposite

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b c m n N : ℕ}

/-- Over a field jets with one change of the coordinate are those of one map of discs. -/
theorem DiscJet.exists_jets_eq [Algebra.Smooth k H] {γ : DiscJet k H (CommAlgCat.of k k) n}
    {γ' : DiscJet k H (CommAlgCat.of k k) m} (hmn : m ≤ n)
    (h : (truncate hmn γ).factor = γ'.factor) :
    ∃ (c : DiscChange (CommAlgCat.of k k) (CommAlgCat.of k k)) (u v : ArcGroup k H k),
      c.base = 𝟙 _ ∧ c.jet n u = γ ∧ c.jet m v = γ' := by
  obtain ⟨c, u, hc, rfl⟩ := DiscJet.exists_jet_eq γ
  obtain ⟨d, v, -, rfl⟩ := DiscJet.exists_jet_eq γ'
  rw [DiscChange.truncate_jet] at h
  exact ⟨c, u, v, hc, rfl, DiscJet.ext h rfl⟩

/-- Over the ground field jets with one change of the coordinate keep the graphs of loops. -/
theorem exists_moveGraph_graphPoint [Algebra.Smooth k H] (hab : 2 * a ≤ 2 * (a + N))
    {γ : DiscJet k H (CommAlgCat.of k k) (2 * (a + N))}
    {γ' : DiscJet k H (CommAlgCat.of k k) (2 * a)}
    (h : (DiscJet.truncate hab γ).factor = γ'.factor) {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) : ∃ (g' : LoopGroup k H k) (hg' : ρ.IsBounded N g'),
      moveGraph γ γ' (graphPoint ρ a N g hg) = graphPoint ρ a N g' hg' := by
  obtain ⟨c, u, v, hc, rfl, rfl⟩ := DiscJet.exists_jets_eq hab h
  have hl := hasLevel_iff_isBounded.2 hg
  have hl' := hl.mul_loops_mul c u v⁻¹
  refine ⟨_, hasLevel_iff_isBounded.1 hl', ?_⟩
  rw [← graphPointOver_eq_graphPoint hl hg le_rfl, ← graphPointOver_eq_graphPoint hl' _ le_rfl,
    ← moveGraph_graphPointOver (R := .of k k) (S := .of k k) c u v hl le_rfl, hc]
  exact congrArg (moveGraph _ _)
    ((congrArg (· ≫ _) ((algSpec (.of k)).map_id _)).trans (Category.id_comp _)).symm

/-- The values of the map that moves all graphs by jets. -/
theorem lift_graphMul_discJetGraph {C R : CommAlgCat.{u} k} (γ : DiscJet k H C (2 * b))
    (γ' : DiscJet k H C (2 * a)) (φ : C ⟶ R)
    (x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b) :
    prod.lift ((algSpec (.of k)).map φ.op) x ≫
      graphMul (graphMul (prod.fst ≫ discJetGraph ρ b γ) prod.snd)
        (prod.fst ≫ discJetGraph ρ a γ'⁻¹) =
          moveGraph (DiscJet.map φ.hom γ) (DiscJet.map φ.hom γ') x := by
  rw [comp_graphMul, comp_graphMul, prod.lift_fst_assoc, prod.lift_fst_assoc, prod.lift_snd,
    map_discJetGraph, map_discJetGraph, map_inv]
  rfl

variable [IsAlgClosed k]

/-- The rational points of a smooth affine scheme are dense. -/
theorem dense_range_point (C : CommAlgCat.{u} k) [Algebra.Smooth k C] :
    closure (Set.range fun z : (algSpec (.of k)).obj (op (.of k k)) ⟶
      (algSpec (.of k)).obj (op C) => z.left (IsLocalRing.closedPoint k)) = Set.univ := by
  have : LocallyOfFiniteType ((algSpec (.of k)).obj (op C)).hom := by
    have := smooth_baseOver_of_smooth (k := k) C
    exact inferInstanceAs (LocallyOfFiniteType (baseOver k C).hom)
  exact Set.univ_subset_iff.1 (subset_of_forall_point isClosed_univ isClosed_closure
    fun z _ => subset_closure ⟨z, rfl⟩)

variable {R : CommAlgCat.{u} k}

/-- **Composites of graphs in the loci of loop graphs lie in the locus.** -/
theorem range_graphMul_subset (hab : a ≤ b) (hbc : b ≤ c)
    {x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ b c}
    {y : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b}
    (hx : Set.range x.left ⊆ graphLocus ρ b c) (hy : Set.range y.left ⊆ graphLocus ρ a b) :
    Set.range (graphMul x y).left ⊆ graphLocus ρ a c := by
  rintro _ ⟨t, rfl⟩
  refine graphComp_mem_graphLocus ρ hab hbc (p := (prod.lift x y).left t) ?_ ?_
  · exact hx ⟨t, congrArg (fun f => f.left t) (prod.lift_fst x y).symm⟩
  · exact hy ⟨t, congrArg (fun f => f.left t) (prod.lift_snd x y).symm⟩

variable [Algebra.Smooth k H]

/-- Jets with one change of the coordinate over a smooth algebra keep the locus. -/
theorem graphMul_discJetGraph_mem {C : CommAlgCat.{u} k} [Algebra.Smooth k C]
    (hab : 2 * a ≤ 2 * (a + N)) {γ : DiscJet k H C (2 * (a + N))} {γ' : DiscJet k H C (2 * a)}
    (h : (DiscJet.truncate hab γ).factor = γ'.factor)
    {p : ((algSpec (.of k)).obj (op C) ⨯ graphAmbient ρ a (a + N)).left}
    (hp : (prod.snd : _ ⟶ graphAmbient ρ a (a + N)).left p ∈ loopGraphLocus ρ a N) :
    (graphMul (graphMul (prod.fst ≫ discJetGraph ρ (a + N) γ) prod.snd)
      (prod.fst ≫ discJetGraph ρ a γ'⁻¹)).left p ∈ loopGraphLocus ρ a N := by
  have : (algSpec (.of k)).Full := algSpec.instFull
  have := smooth_baseOver_of_smooth (k := k) C
  have : LocallyOfFiniteType ((algSpec (.of k)).obj (op C) ⨯ graphAmbient ρ a (a + N)).hom :=
    locallyOfFiniteType_prod (baseOver k C) _
  refine image_prod_subset _ id
    (fun g : {g : LoopGroup k H k // ρ.IsBounded N g} => graphPoint ρ a N g.1 g.2)
    (isClosed_loopGraphLocus ρ a N) (fun z l => ?_)
    ((dense_range_point C).symm ▸ Set.mem_univ _) hp
  obtain ⟨f, rfl⟩ := (algSpec (.of k)).map_surjective (X := op (CommAlgCat.of k k)) (Y := op C) z
  obtain ⟨l', hl', e⟩ := exists_moveGraph_graphPoint (ρ := ρ) hab
    (γ := DiscJet.map f.unop.hom γ) (γ' := DiscJet.map f.unop.hom γ')
      ((congrArg DiscJet.factor (DiscJet.truncate_map hab f.unop.hom γ)).trans
        (congrArg (Units.map _) h)) l.2
  exact subset_closure ⟨⟨l', hl'⟩, congrArg (fun f => f.left (IsLocalRing.closedPoint k))
    ((lift_graphMul_discJetGraph _ _ f.unop _).trans e).symm⟩

/-- **Jets with one change of the coordinate keep the locus of loop graphs.** -/
theorem range_moveGraph_subset [IsDomain H] (hab : a ≤ b) {γ : DiscJet k H R (2 * b)}
    {γ' : DiscJet k H R (2 * a)}
    (h : (DiscJet.truncate (Nat.mul_le_mul_left 2 hab) γ).factor = γ'.factor)
    {x : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b}
    (hx : Set.range x.left ⊆ graphLocus ρ a b) :
    Set.range (moveGraph γ γ' x).left ⊆ graphLocus ρ a b := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
  let m : Fin 2 → ℕ := Fin.cons (2 * (a + N)) fun _ => 2 * a
  let δ : ∀ i, DiscJet k H R (m i) := Fin.cons γ fun _ => γ'
  have hm : ∀ i, m i ≤ m 0 := Fin.forall_fin_two.2 ⟨le_rfl, Nat.mul_le_mul_left 2 hab⟩
  have hδ : δ ∈ chainJet k H R m := mem_chainJet hm (Fin.forall_fin_two.2
    ⟨congrArg DiscJet.factor (DiscJet.truncate_self le_rfl γ), h⟩)
  obtain ⟨C, g, hC, -, hg⟩ := exists_universalChainJet k H m
  obtain ⟨φ, γ₀, γ₁, h₀, rfl, rfl⟩ : ∃ (φ : C ⟶ R) (γ₀ : DiscJet k H C (2 * (a + N)))
      (γ₁ : DiscJet k H C (2 * a)), (DiscJet.truncate (hm 1) γ₀).factor = γ₁.factor ∧
        DiscJet.map φ.hom γ₀ = γ ∧ DiscJet.map φ.hom γ₁ = γ' := by
    obtain ⟨φ, hφ⟩ := (hg R).2 ⟨δ, hδ⟩
    exact ⟨CommAlgCat.ofHom φ, g.1 0, g.1 1, g.2 0 1 (hm 1), congr(($hφ).1 0), congr(($hφ).1 1)⟩
  rw [coe_graphLocus] at hx ⊢
  rintro _ ⟨t, rfl⟩
  rw [← lift_graphMul_discJetGraph γ₀ γ₁ φ x]
  refine graphMul_discJetGraph_mem (hm 1) h₀
    (p := (prod.lift ((algSpec (.of k)).map φ.op) x).left t) ?_
  exact hx ⟨t, congrArg (fun f => f.left t) (prod.lift_snd _ x).symm⟩

end SatakeTheory.OneLabel

end
