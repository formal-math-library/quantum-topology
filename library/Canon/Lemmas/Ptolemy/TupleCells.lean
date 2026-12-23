/-
Lifted tetrahedra with the cosets of a decoration, as cells of tuples.
-/
import Canon.Lemmas.Ptolemy.BoundaryCosets
import Canon.Lemmas.Ptolemy.CellValue

/-!
# The cells of a decorated triangulation

The lifts of the tetrahedra of a decorated triangulation, decorated by their four cosets, are cells
of the completed cover in any system of tuples containing these quadruples, with one coset at each
ideal point. Paired faces differ by a loop, in the simplices and in the tuples at once.

Route: the lifts and the coset at each ideal point, assembled for the value of a cycle of tuples.

## Main results

* `Ptolemy.DecoratedRepresentation.exists_tupleCells`: the cells and their translations.
-/

noncomputable section

open Set Topology Filter CuspChains TetrahedralGluing
open scoped Manifold

universe u v w w'

namespace Ptolemy.DecoratedRepresentation

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] {x₀ : M} {τ : Type v}
  {g : TetrahedralGluing τ} {h : g.space ≃ₜ BoundaryCollapse M}
  {hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices} {n : ℕ}
  (d : DecoratedRepresentation g (g.complementMap h hcone) x₀ n)
  {H : Type w} {P : Type w'} [TopologicalSpace H] [MulAction (FundamentalGroup M x₀) H]
  [MulAction (FundamentalGroup M x₀) P] [ContinuousConstSMul (FundamentalGroup M x₀) H]
  {S : BallSystem (FundamentalGroup M x₀) H P} {j : H → UniversalCover M x₀}
  {cone : P → BoundaryCollapse M}

/-- **The cells of a decorated triangulation.** -/
theorem exists_tupleCells (hord : g.IsOrdered) (hS : IsCollarSystem S j cone)
    (v : P → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)
    (hv : ∀ q, ∀ᶠ z in deepFilter S j cone q, d.HasCoset (j z) (v q))
    (ξ : ∀ t, Path.Homotopic.Quotient x₀ (g.complementMap h hcone (g.centre t))) :
    let _ : MulAction (FundamentalGroup M x₀)
        (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) :=
      MulAction.compHom _ d.rep
    (∀ (p : FundamentalGroup M x₀) q, v (p • q) = p • v q) ∧
    ∃ σ : τ → C(SingularSubdivision.Splx 3, S.Hat),
      (∀ (Q : TupleSystem (FundamentalGroup M x₀)
          (Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) t,
        Q.mem 3 (d.coset t (ξ t)) → S.IsTupleCell Q v (σ t) (d.coset t (ξ t))) ∧
      (∀ f : τ × Fin 4, ∃ p : FundamentalGroup M x₀,
        p • (σ f.1).comp (SingularSubdivision.face 2 f.2) =
          (σ (g.partner f).1).comp (SingularSubdivision.face 2 (g.partner f).2) ∧
        p • (d.coset f.1 (ξ f.1) ∘ f.2.succAbove) =
          d.coset (g.partner f).1 (ξ (g.partner f).1) ∘ (g.partner f).2.succAbove) ∧
      ∀ t u, Sum.elim (collapsePoint j) cone (σ t u) = h (Quot.mk g.Glued ⟨t, u⟩) := by
  intro _
  obtain ⟨v', hv', hvc, hcell⟩ := d.exists_ballCoset hS
  obtain rfl : v' = v := funext fun q => by
    have := hS.neBot q
    obtain ⟨z, hz, hz'⟩ := ((hvc q).and (hv q)).exists
    exact hz.unique hz'
  refine ⟨hv', fun t => g.coverCell h hcone hS t (ξ t), fun Q t hQ =>
    ⟨hQ, fun u hu => g.coverCell_mem_range_incl h hcone hS t (ξ t) u hu,
      fun i q hq => hcell t (ξ t) i q hq⟩, fun f => ?_,
    fun t u => g.elim_coverCell h hcone hS t (ξ t) u⟩
  obtain ⟨p, hp⟩ := g.exists_translation h hcone ξ f
  refine ⟨p, g.smul_cell_face h hcone hS hord ξ f p hp, funext fun a => ?_⟩
  show d.rep p • d.coset f.1 (ξ f.1) (f.2.succAbove a) =
    d.coset (g.partner f).1 (ξ (g.partner f).1) ((g.partner f).2.succAbove a)
  rw [hp, d.coset_equivariant, ← congrFun (g.vertexMap_succAbove hord f) a]
  exact congrArg (d.rep p • ·) (d.coset_crossing f (ξ f.1) _ (Fin.succAbove_ne _ _)).symm

end Ptolemy.DecoratedRepresentation

end
