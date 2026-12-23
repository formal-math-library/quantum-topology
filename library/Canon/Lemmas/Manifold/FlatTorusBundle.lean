import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Topology.EquivariantMap
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# The lattice bundle of the flat torus

The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` is a principal bundle for the group of the translations
by the lattice of the points with integer coordinates, the kernel of the projection, and, its
total space being contractible, a universal one: the torus is a classifying space of `ℤᵈ`.

## Main results

* `Manifold.FlatTorus.projHom`: the covering projection as a homomorphism of additive groups.
* `Manifold.FlatTorus.isPrincipalBundle_proj`, `Manifold.FlatTorus.isUniversalPrincipalBundle_proj`:
  the covering projection is a universal principal bundle of the lattice.
* `Manifold.FlatTorus.not_exists_continuousMap_smul`: in positive dimension it is not trivial.
-/

open Set Topology

namespace Manifold.FlatTorus

variable {d : ℕ}

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` as a homomorphism of additive groups; its kernel is
the lattice of the points with integer coordinates. -/
def projHom (d : ℕ) : EuclideanSpace ℝ (Fin d) →+ FlatTorus d where
  toFun := proj
  map_zero' := proj_zero
  map_add' := proj_add

/-- The homomorphism `projHom d` takes a point `x` to `proj x`. -/
@[simp]
theorem projHom_apply (x : EuclideanSpace ℝ (Fin d)) : projHom d x = proj x :=
  rfl

/-- The lattice consists of the points all of whose coordinates are integers. -/
theorem mem_ker_projHom {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (projHom d).ker ↔ ∀ i, ∃ n : ℤ, x i = n := by
  rw [AddMonoidHom.mem_ker, projHom_apply, ← proj_zero, eq_comm, proj_eq_proj_iff]
  simp

/-- The lattice is a discrete subgroup of `ℝᵈ`. -/
theorem discreteTopology_ker_projHom (d : ℕ) : DiscreteTopology (projHom d).ker := by
  obtain ⟨e, he0, he⟩ := isLocalHomeomorph_proj (d := d) 0
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨e.source, e.open_source, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : proj (x : EuclideanSpace ℝ (Fin d)) = proj 0 := by
      rw [proj_zero]
      exact x.2
    rw [he] at h1
    exact Subtype.ext (e.injOn hx he0 h1)
  · rw [mem_singleton_iff.1 hx]
    exact he0

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` is a principal bundle for the group of the
translations by the lattice. -/
theorem isPrincipalBundle_proj (d : ℕ) :
    IsPrincipalBundle (Multiplicative (projHom d).ker)
      (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) := by
  have := discreteTopology_ker_projHom d
  exact (((isQuotientMap_proj (d := d)).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (f := projHom d) DiscreteTopology.isDiscrete).toMultiplicative _).isPrincipalBundle

/-- The covering projection `ℝᵈ → ℝᵈ / ℤᵈ` is a universal principal bundle for the group of the
translations by the lattice: the torus is a classifying space of `ℤᵈ`. -/
theorem isUniversalPrincipalBundle_proj (d : ℕ) :
    IsUniversalPrincipalBundle (Multiplicative (projHom d).ker)
      (proj : EuclideanSpace ℝ (Fin d) → FlatTorus d) :=
  (isPrincipalBundle_proj d).isUniversalPrincipalBundle

/-- In positive dimension the lattice is not trivial. -/
theorem nontrivial_ker_projHom (d : ℕ) : Nontrivial (Multiplicative (projHom (d + 1)).ker) := by
  have h1 : (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) ∈ (projHom (d + 1)).ker := by
    rw [mem_ker_projHom]
    intro i
    by_cases hi : i = 0
    · exact ⟨1, by simp [hi]⟩
    · exact ⟨0, by simp [hi]⟩
  refine ⟨⟨Multiplicative.ofAdd ⟨_, h1⟩, 1, fun h => ?_⟩⟩
  have h2 := congrArg (fun g : Multiplicative (projHom (d + 1)).ker =>
    ((Multiplicative.toAdd g : (projHom (d + 1)).ker) : EuclideanSpace ℝ (Fin (d + 1))) 0) h
  simp at h2

/-- In positive dimension the covering projection `ℝᵈ → ℝᵈ / ℤᵈ` is not a trivial bundle: `ℝᵈ`
has no continuous map to the lattice that carries the translation by `g` to the multiplication
by `g`. -/
theorem not_exists_continuousMap_smul (d : ℕ) :
    ¬ ∃ c : C(EuclideanSpace ℝ (Fin (d + 1)), Multiplicative (projHom (d + 1)).ker),
      ∀ (g : Multiplicative (projHom (d + 1)).ker) (x : EuclideanSpace ℝ (Fin (d + 1))),
        c (g • x) = g * c x :=
  have := nontrivial_ker_projHom d
  have := discreteTopology_ker_projHom (d + 1)
  IsPrincipalBundle.not_exists_continuousMap_smul

end Manifold.FlatTorus
