/-
Stratified subspaces with their conically smooth structures.
-/
import Canon.Lemmas.Topology.OpenConeMap
import Canon.Topology.Stratified.Conical.Map

/-!
# Inclusions of stratified subspaces

A conically smooth stratified space `S` is a subspace of `Y` by a map `i` when `i` is an embedding
of stratified spaces that keeps the order of the strata, and around each point there are charts of
`S` and of `Y` in which `i` is the standard inclusion `ℓ × C(j)` of `ℝ^k × C(L)` in `ℝ^n × C(Z)`, for
a linear injection `ℓ` and the inclusion `j` of a subspace `L` of the link `Z`.  This is the way in
which a submanifold carries a smooth structure.

## Main definitions

* `Topology.IsStratifiedInclusion S Y i`: the space `S` is a stratified subspace of `Y` by `i`.
-/

open Set

noncomputable section

namespace Topology

/-- The conically smooth stratified space `S` is a **stratified subspace** of `Y` by the map `i`:
the map is stratified, it is an embedding, the strata of `S` are ordered as those of `Y`, and at each
point of `S` there are charts `ℝ^k × C(L)` of `S` and `ℝ^n × C(Z)` of `Y`, centred at the point, in
which `i` is the product of a linear injection with the cone of a map `j : L → Z` by which the link
`L` is a stratified subspace of the link `Z`.  The recursion is on the rank of `Y`. -/
def IsStratifiedInclusion (S Y : ConicallySmoothStratifiedSpace) (i : S.carrier → Y.carrier) :
    Prop :=
  (∃ F : StratifiedHom S.toStratifiedSpace.strat Y.toStratifiedSpace.strat,
      ⇑F.toContinuousMap = i) ∧
    IsEmbedding i ∧
    (∀ s s', Y.toStratifiedSpace.strat (i s) ≤ Y.toStratifiedSpace.strat (i s') →
      S.toStratifiedSpace.strat s ≤ S.toStratifiedSpace.strat s') ∧
    ∀ s, ∃ φ, ∃ _ : φ ∈ S.str.charts, ∃ ψ, ∃ _ : ψ ∈ Y.str.charts,
      ∃ (l : EuclideanSpace ℝ (Fin φ.dim) →L[ℝ] EuclideanSpace ℝ (Fin ψ.dim))
        (j : φ.link.carrier → ψ.link.carrier),
        φ.map (0, OpenCone.apex) = s ∧ ψ.map (0, OpenCone.apex) = i s ∧ Function.Injective l ∧
          i ∘ φ.map = ψ.map ∘ Prod.map l (OpenCone.map j) ∧
          ψ.map ⁻¹' range i = range (Prod.map l (OpenCone.map j)) ∧
          IsStratifiedInclusion ⟨φ.link, φ.str⟩ ⟨ψ.link, ψ.str⟩ j
termination_by Y.str.1
decreasing_by exact conicallySmoothLevel.rank_link_lt Y.str ψ ‹_›

end Topology
