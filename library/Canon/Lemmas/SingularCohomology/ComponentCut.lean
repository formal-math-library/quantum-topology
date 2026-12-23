/-
Singular cochains cut down to a connected component.
-/
import Canon.Lemmas.SingularCohomology.Relative

/-!
# Cochains cut down to a connected component

A singular simplex of a space lies in one connected component.  So a singular cochain `φ` can be
cut down to the connected component of a point `p`: the cochain `componentCut p n φ` agrees with
`φ` on the simplices in the component of `p` and vanishes on all others.  Cutting down commutes
with the coboundary, so it carries cocycles to cocycles, and a cochain is the sum of its cuts
when the components are finite in number.  Thus a cohomology class of a space with finitely many
components is a sum of classes each of which vanishes off one component.

## Main definitions

* `AlgebraicTopology.componentCut p n φ`: the cochain `φ` cut down to the component of `p`.

## Main results

* `AlgebraicTopology.singularCoboundary_componentCut`: cutting down commutes with the coboundary.
* `AlgebraicTopology.singularCochainMap_restrict_componentCut`: the cut vanishes off the
  component.
* `AlgebraicTopology.sum_componentCut`: a cochain is the sum of its cuts.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- The points of a singular simplex lie in one connected component. -/
theorem SingularSimplex.toMap_mem_connectedComponent {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (s t : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap σ s ∈ connectedComponent (SingularSimplex.toMap σ t) :=
  (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_connectedComponent
    (Set.mem_range_self t) (Set.mem_range_self s)

/-- Two points of one connected component lie in the same connected components. -/
theorem mem_connectedComponent_iff_of_mem {x y : X} (h : x ∈ connectedComponent y) (p : X) :
    x ∈ connectedComponent p ↔ y ∈ connectedComponent p := by
  constructor
  · intro hx
    rw [connectedComponent_eq hx, ← connectedComponent_eq h]
    exact mem_connectedComponent
  · intro hy
    rw [connectedComponent_eq hy]
    exact h

/-- The singular simplex `σ` *lies in the connected component* of the point `p`: its first
vertex does, and then so do all its points. -/
def SingularSimplex.InComponent (p : X) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Prop :=
  SingularSimplex.toMap σ (stdSimplex.vertex 0) ∈ connectedComponent p

/-- A simplex lies in the component of `p` exactly when one of its points does. -/
theorem SingularSimplex.inComponent_iff (p : X) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.InComponent p σ ↔ SingularSimplex.toMap σ s ∈ connectedComponent p :=
  mem_connectedComponent_iff_of_mem (SingularSimplex.toMap_mem_connectedComponent σ _ s) p

/-- A face of a simplex, or any simplex obtained from it by a simplicial operator, lies in the
component of `p` exactly when the simplex does. -/
theorem SingularSimplex.inComponent_map_iff (p : X) {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    SingularSimplex.InComponent p ((TopCat.toSSet.obj (TopCat.of X)).map g.op σ) ↔
      SingularSimplex.InComponent p σ :=
  (SingularSimplex.inComponent_iff p σ (stdSimplex.map g.toOrderHom (stdSimplex.vertex 0))).symm

open Classical in
/-- The singular cochain `φ` *cut down to the connected component* of the point `p`: it agrees
with `φ` on the singular simplices which lie in the component of `p` and vanishes on all the
others. -/
noncomputable def componentCut (p : X) (n : ℕ) (φ : singularCochain X A n) :
    singularCochain X A n :=
  fun σ => if SingularSimplex.InComponent p σ then φ σ else 0

/-- The cut agrees with the cochain on the simplices which lie in the component. -/
theorem componentCut_apply_of_inComponent {p : X} {n : ℕ} (φ : singularCochain X A n)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : SingularSimplex.InComponent p σ) :
    componentCut p n φ σ = φ σ :=
  if_pos h

/-- The cut vanishes on the simplices which do not lie in the component. -/
theorem componentCut_apply_of_not_inComponent {p : X} {n : ℕ} (φ : singularCochain X A n)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (h : ¬ SingularSimplex.InComponent p σ) :
    componentCut p n φ σ = 0 :=
  if_neg h

/-- The cut of the zero cochain is zero. -/
theorem componentCut_zero (p : X) (n : ℕ) :
    componentCut p n (0 : singularCochain X A n) = 0 := by
  funext σ
  by_cases h : SingularSimplex.InComponent p σ
  · rw [componentCut_apply_of_inComponent _ h]
  · rw [componentCut_apply_of_not_inComponent _ h]
    rfl

variable (R) in
/-- **Cutting down to a component commutes with the coboundary**: the faces of a simplex lie in
the component in which the simplex lies. -/
theorem singularCoboundary_componentCut (p : X) (n : ℕ) (φ : singularCochain X A n) :
    singularCoboundary R X A n (componentCut p n φ) =
      componentCut p (n + 1) (singularCoboundary R X A n φ) := by
  funext σ
  have hface : ∀ i : Fin (n + 2),
      SingularSimplex.InComponent p ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) ↔
        SingularSimplex.InComponent p σ :=
    fun i => SingularSimplex.inComponent_map_iff p (SimplexCategory.δ i) σ
  by_cases h : SingularSimplex.InComponent p σ
  · rw [componentCut_apply_of_inComponent _ h, singularCoboundary_apply_eq_sum,
      singularCoboundary_apply_eq_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [componentCut_apply_of_inComponent _ ((hface i).2 h)]
  · rw [componentCut_apply_of_not_inComponent _ h, singularCoboundary_apply_eq_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [componentCut_apply_of_not_inComponent _ fun hi => h ((hface i).1 hi), smul_zero]

variable (R) in
/-- The cut of a cocycle is a cocycle. -/
theorem componentCut_mem_singularCocycles (p : X) {n : ℕ} {φ : singularCochain X A n}
    (hφ : φ ∈ singularCocyclesB R X A n) : componentCut p n φ ∈ singularCocyclesB R X A n := by
  rw [mem_singularCocycles_iff] at hφ ⊢
  rw [singularCoboundary_componentCut, hφ, componentCut_zero]

variable (R) in
/-- **The cut vanishes off the component**: the restriction to the complement of the component
of `p` of a cochain cut down to this component is zero. -/
theorem singularCochainMap_restrict_componentCut (p : X) (n : ℕ) (φ : singularCochain X A n) :
    singularCochainMap R A n ((ContinuousMap.id X).restrict (connectedComponent p)ᶜ)
      (componentCut p n φ) = 0 := by
  rw [singularCochainMap_restrict_eq_zero_iff]
  intro σ hσ
  exact componentCut_apply_of_not_inComponent _ fun h => hσ (stdSimplex.vertex 0) h

/-- **A cochain is the sum of its cuts**, one for each connected component, when the space has
finitely many components: `q` assigns a point to each component. -/
theorem sum_componentCut [Fintype (ConnectedComponents X)] (q : ConnectedComponents X → X)
    (hq : ∀ c, (q c : ConnectedComponents X) = c) (n : ℕ) (φ : singularCochain X A n) :
    ∑ c, componentCut (q c) n φ = φ := by
  funext σ
  rw [Finset.sum_apply]
  have hiff : ∀ c, SingularSimplex.InComponent (q c) σ ↔
      (SingularSimplex.toMap σ (stdSimplex.vertex 0) : ConnectedComponents X) = c := fun c => by
    rw [SingularSimplex.InComponent, ← ConnectedComponents.coe_eq_coe', hq]
  rw [Finset.sum_eq_single (SingularSimplex.toMap σ (stdSimplex.vertex 0) : ConnectedComponents X)]
  · exact componentCut_apply_of_inComponent _ ((hiff _).2 rfl)
  · intro c _ hc
    exact componentCut_apply_of_not_inComponent _ fun h => hc ((hiff c).1 h).symm
  · intro h
    exact (h (Finset.mem_univ _)).elim

end AlgebraicTopology
