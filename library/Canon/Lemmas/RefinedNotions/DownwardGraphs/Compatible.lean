/-
Compatible triples and reversed bands.
-/
import Canon.CGP.SurgeryInvariant.Downward
import Canon.Lemmas.CGP.ReversedRibbons.Surgery
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Reversed

/-!
# Compatible triples and reversed bands

A ribbon graph whose downward bands stand for their colours is compatible with a class exactly when
the graph with all its bands reversed is compatible with the opposite class.

## Main results

* `RefinedNotions.DownwardGraph.isEdge_reversed_iff`: the edges of the reversed graph.
* `RefinedNotions.DownwardGraph.isMeridian_reversed_iff`: its meridians.
* `RefinedNotions.isDownwardCompatible_iff`: compatible triples.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB QuantumGroup UnrolledSl2 AlgebraicTopology
  CGP.ReversedRibbons
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

namespace DownwardGraph

variable (T : DownwardGraph C o)

/-- A graph and the reversed graph have the same points. -/
theorem support_reversed : T.reversed.support = T.shape.support :=
  T.reversed.support_eq_carrier.trans T.shape.support_eq_carrier.symm

variable {T} {e : Set M}

/-- The edges of a reversed graph are those of the graph, with the same colours. -/
theorem isEdge_reversed_iff [T2Space M] {X : C} : T.reversed.IsEdge e X ↔
    T.shape.IsEdge e default ∧ ∃ z ∈ T.strands, z.1 ∈ e ∧ z.2.2.2 = X := by
  obtain h | h := T.strands.eq_empty_or_nonempty
  · refine ⟨fun he => absurd he (InManifold.not_isEdge_of_strands_eq_empty
      (by rw [reversed_strands, h, image_empty]) _ _), fun ⟨_, z, hz, _⟩ => ?_⟩
    exact absurd (h ▸ hz) (notMem_empty z)
  obtain ⟨P, K, hP, hQ⟩ := T.exists_graph_eq h
  have he (ρ : Fin P.diagram.graph.ribbons) : (reversedDrawing P K).edge ρ = P.edge ρ :=
    congrArg (P.chart '' ·) (image_strand_reverseWith (T := P.diagram) K.reversed ρ)
  constructor
  · intro hX
    obtain ⟨x, hx⟩ := hX.nonempty
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl, rfl⟩ := hX.exists_mem_strands hx
    refine ⟨?_, z, hz, hx, rfl⟩
    rw [← hQ, InManifold.Drawing.isEdge_iff] at hX
    obtain ⟨ρ, rfl, -⟩ := hX
    exact ⟨P, ρ, hP, (he ρ).symm, rfl⟩
  · rintro ⟨hX, z, hz, hx, rfl⟩
    rw [← hP, InManifold.Drawing.isEdge_iff] at hX
    obtain ⟨ρ, rfl, -⟩ := hX
    have h1 := (reversedDrawing P K).isEdge ρ
    rw [hQ, he] at h1
    exact (colour_eq_of_mem_edge h1 hx (mem_image_of_mem _ hz)) ▸ h1

/-- The meridians of a reversed graph are the meridians of the graph, run backwards. -/
theorem isMeridian_reversed_iff [T2Space M] {μ : C(Circle, ↥(T.shape.support)ᶜ)}
    {μ' : C(Circle, ↥(T.reversed.support)ᶜ)} (hμ : ∀ z, (μ' z : M) = μ z⁻¹) :
    T.reversed.IsMeridian e μ' ↔ T.shape.IsMeridian e μ := by
  refine ⟨fun hm => Checks.RibbonGraph.isMeridian_of_reversed T.support_reversed.symm
    (fun x hx τ ν X hX hz => ?_) hm fun z => by rw [hμ, inv_inv], fun hm =>
    Checks.RibbonGraph.isMeridian_of_reversed T.support_reversed (fun x hx τ ν X hX hz => ?_) hm hμ⟩
  · obtain ⟨⟨y, τ', ν', X'⟩, hy, h⟩ := hz
    obtain rfl : y = x := congrArg Sigma.fst h
    have h' : (-τ', ν', X') = (τ, ν, X) := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : -τ' = τ := congrArg Prod.fst h'
    exact ⟨ν', default, (isEdge_reversed_iff.1 hX).1, _, hy, by rw [neg_neg]⟩
  · obtain ⟨⟨y, τ', ν', X'⟩, hy, h⟩ := hz
    obtain rfl : y = x := congrArg Sigma.fst h
    have h' : (τ', ν', default) = (τ, ν, X) := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : τ' = τ := congrArg Prod.fst h'
    exact ⟨ν', X', isEdge_reversed_iff.2 ⟨hX, _, hy, hx, rfl⟩, mem_image_of_mem _ hy⟩

end DownwardGraph

/-- A graph is compatible with a class when the reversed graph is compatible with the opposite
class. -/
theorem isDownwardCompatible_iff [T2Space M] {r : ℕ} [NeZero r]
    {T : DownwardGraph (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.shape.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T.reversed.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hw : AreOpposite w w') : IsDownwardCompatible r T w ↔ CGP.IsCompatible r T.reversed w' := by
  constructor
  · intro h e X he μ' hμ'
    obtain ⟨-, z, hz, hx, rfl⟩ := DownwardGraph.isEdge_reversed_iff.1 he
    obtain ⟨μ, h2⟩ := exists_inverse_loop (compl_subset_compl.2 T.support_reversed.ge) μ'
    have h3 (z) : (μ' z : M) = μ z⁻¹ := by rw [h2, inv_inv]
    rw [hw μ μ' h3]
    exact h e μ ((DownwardGraph.isMeridian_reversed_iff h3).1 hμ') z hz hx
  · intro h e μ hμ z hz hx
    have he : T.shape.IsEdge e default := by
      obtain ⟨-, -, -, -, -, -, -, -, ⟨X, -, -, hX, -⟩, -⟩ := hμ
      exact Subsingleton.elim X default ▸ hX
    obtain ⟨μ', h2⟩ := exists_inverse_loop (compl_subset_compl.2 T.support_reversed.le) μ
    rw [← hw μ μ' h2]
    exact h e _ (DownwardGraph.isEdge_reversed_iff.2 ⟨he, z, hz, hx, rfl⟩) μ'
      ((DownwardGraph.isMeridian_reversed_iff h2).2 hμ)

end RefinedNotions
