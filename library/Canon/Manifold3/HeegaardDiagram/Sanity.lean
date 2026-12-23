import Canon.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.HeegaardSphereCircle
import Canon.Lemmas.Manifold3.InessentialCircle
import Canon.Lemmas.Manifold3.CliffordChart
import Canon.Lemmas.Manifold3.DoubleDiagram
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Tests for Heegaard diagrams

* Genus zero: a Heegaard splitting of genus zero carries exactly the diagram without circles; the
  two hemispheres of the 3-sphere are an instance.
* Genus one: on the Clifford torus of the 3-sphere, a circle in the first two coordinates and a
  circle in the last two coordinates form a Heegaard diagram, and they meet in exactly one
  point; two parallel circles do not form a Heegaard diagram, because the second one bounds no
  disc in the upper solid torus.
* A small circle on the Clifford torus bounds a disc in the lower solid torus, but it cuts the
  torus into two pieces, so it is not a lower circle: the condition that the circles do not
  disconnect the surface is needed.
* The product of the 2-sphere and the circle: the equators over two points of the circle form
  a Heegaard diagram of genus one, on the splitting into the two solid tori over the
  hemispheres.
* Every genus: the double of the standard handlebody of genus `g` carries a Heegaard diagram of
  genus `g`, whose `g` meridian circles are at once its lower and its upper circles.
* Genus two: on the double of the handlebody of genus two there are two disjoint circles, each
  bounding a disc in the first handlebody and each leaving the surface connected when it alone
  is removed, which are not the lower circles of any Heegaard diagram, because together they cut
  the surface into two pieces: the lower circles must not disconnect the surface together, which
  is more than not disconnecting it one by one.
* A space with a Heegaard diagram is compact and connected, and the two pieces form a Heegaard
  splitting; the whole space taken twice carries no diagram.
* Exchanging the handlebodies exchanges the lower and the upper circles.
* The lower circles and the upper circles may be numbered anew, each family by itself.
* The circles are simple closed curves on the Heegaard surface; the embedding condition on the
  lower circles follows from the discs.
-/

namespace Manifold3

open Set Topology Metric
open scoped RealInnerProductSpace

section General

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- Property. A space with a Heegaard diagram is compact. -/
theorem IsHeegaardDiagram.compactSpace (h : IsHeegaardDiagram g H₁ H₂ α β) : CompactSpace M :=
  h.isHeegaardSplitting.compactSpace

/-- Property. A space with a Heegaard diagram is connected. -/
theorem IsHeegaardDiagram.connectedSpace (h : IsHeegaardDiagram g H₁ H₂ α β) :
    ConnectedSpace M :=
  h.isHeegaardSplitting.connectedSpace

/-- Property. Exchanging the two handlebodies turns the lower circles into upper circles and the
upper circles into lower circles. -/
theorem isHeegaardDiagram_comm :
    IsHeegaardDiagram g H₁ H₂ α β ↔ IsHeegaardDiagram g H₂ H₁ β α :=
  ⟨fun h => h.symm, fun h => h.symm⟩

/-- Property. The lower circles of a Heegaard diagram lie in both handlebodies. -/
theorem IsHeegaardDiagram.lower_mem (h : IsHeegaardDiagram g H₁ H₂ α β) (i : Fin g)
    (u : Circle) : α i u ∈ H₁ ∧ α i u ∈ H₂ :=
  h.lower_subset i (mem_range_self u)

/-- Property. Different points of a lower circle, and points of different lower circles, are
different points of the space. -/
theorem IsHeegaardDiagram.lower_eq_iff (h : IsHeegaardDiagram g H₁ H₂ α β) (i i' : Fin g)
    (u u' : Circle) : α i u = α i' u' ↔ i = i' ∧ u = u' := by
  constructor
  · intro he
    have hi : i = i' := by
      by_contra hne
      exact disjoint_left.1 (h.lower_disjoint hne) (mem_range_self u) (he ▸ mem_range_self u')
    subst hi
    exact ⟨rfl, (h.lower_isEmbedding i).injective he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Property. The lower circles do not disconnect the Heegaard surface, so there is a point of
the surface on no lower circle. -/
theorem IsHeegaardDiagram.exists_notMem_lower (h : IsHeegaardDiagram g H₁ H₂ α β) :
    ∃ p ∈ H₁ ∩ H₂, ∀ i u, α i u ≠ p := by
  obtain ⟨p, hp, hp'⟩ := h.lower_connected.nonempty
  exact ⟨p, hp, fun i u hu => hp' (mem_iUnion.2 ⟨i, u, hu⟩)⟩

/-- Non-example. The whole space taken twice carries no Heegaard diagram. -/
theorem not_isHeegaardDiagram_univ_univ : ¬ IsHeegaardDiagram g (univ : Set M) univ α β := by
  intro h
  obtain ⟨x, -, hx⟩ := h.isHeegaardSplitting.exists_mem_fst_notMem_snd
  exact hx (mem_univ x)

/-- Non-example. A family containing a constant curve is not the family of lower circles of a
Heegaard diagram. -/
theorem not_isHeegaardDiagram_of_const (i : Fin g) (p : M) (hα : ∀ u, α i u = p) :
    ¬ IsHeegaardDiagram g H₁ H₂ α β := by
  intro h
  have h1 : (1 : Circle) = -1 := (h.lower_isEmbedding i).injective ((hα 1).trans (hα (-1)).symm)
  have h2 := congrArg (fun u : Circle => (u : ℂ)) h1
  norm_num at h2

/-- Property. The numbering of the circles is free: the lower circles and the upper circles may be
numbered anew, each family by itself. So the numbers say nothing about which lower circle meets
which upper circle. -/
theorem isHeegaardDiagram_comp_perm_iff (σ τ : Equiv.Perm (Fin g)) :
    IsHeegaardDiagram g H₁ H₂ (α ∘ σ) (β ∘ τ) ↔ IsHeegaardDiagram g H₁ H₂ α β := by
  have h1 : ∀ {α β : Fin g → Circle → M} (σ τ : Equiv.Perm (Fin g)),
      IsHeegaardDiagram g H₁ H₂ α β → IsHeegaardDiagram g H₁ H₂ (α ∘ σ) (β ∘ τ) :=
    fun {α β} σ τ h =>
      { isHeegaardSplitting := h.isHeegaardSplitting
        lower_isEmbedding := fun i => h.lower_isEmbedding (σ i)
        upper_isEmbedding := fun j => h.upper_isEmbedding (τ j)
        lower_subset := fun i => h.lower_subset (σ i)
        upper_subset := fun j => h.upper_subset (τ j)
        lower_disjoint := fun _ _ hne => h.lower_disjoint (σ.injective.ne hne)
        upper_disjoint := fun _ _ hne => h.upper_disjoint (τ.injective.ne hne)
        lower_bounds := fun i => h.lower_bounds (σ i)
        upper_bounds := fun j => h.upper_bounds (τ j)
        lower_connected :=
          (σ.surjective.iUnion_comp fun i => range (α i)).symm ▸ h.lower_connected
        upper_connected :=
          (τ.surjective.iUnion_comp fun j => range (β j)).symm ▸ h.upper_connected }
  refine ⟨fun h => ?_, h1 σ τ⟩
  simpa only [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel, Equiv.Perm.coe_one,
    Function.comp_id] using h1 σ⁻¹ τ⁻¹ h

end General

section GenusOne

/-- Example (the 3-sphere, genus one). The Clifford torus cuts the unit sphere of `ℝ⁴` into the
solid tori `x₀² + x₁² ≤ x₂² + x₃²` (lower) and `x₂² + x₃² ≤ x₀² + x₁²` (upper). For points `a`,
`b` of the circle, the circle `u ↦ (u, a) / √2` as lower circle and the circle
`u ↦ (b, u) / √2` as upper circle form a Heegaard diagram of genus one. -/
theorem isHeegaardDiagram_clifford_torus (a b : Circle)
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    IsHeegaardDiagram 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β :=
  isHeegaardDiagram_clifford_sphere a b hα hβ

/-- Example (the curves exist). There are circles with these coordinates, and they form a
Heegaard diagram of genus one of the 3-sphere. -/
theorem exists_isHeegaardDiagram_clifford_torus (a b : Circle) :
    ∃ α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2]) ∧
      (∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2]) ∧
      IsHeegaardDiagram 1
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
        α β := by
  obtain ⟨α, β, hα, hβ⟩ := exists_clifford_circles a b
  exact ⟨α, β, hα, hβ, isHeegaardDiagram_clifford_torus a b hα hβ⟩

/-- Value. The lower and the upper circle of the standard diagram of genus one meet in exactly
one point: the lower circle at the parameter `b`, the upper circle at the parameter `a`. -/
theorem clifford_torus_lower_eq_upper_iff (a b : Circle)
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (a : ℂ).re / √2, (a : ℂ).im / √2])
    (hβ : ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(b : ℂ).re / √2, (b : ℂ).im / √2, (u : ℂ).re / √2, (u : ℂ).im / √2])
    (i j : Fin 1) (u v : Circle) : α i u = β j v ↔ u = b ∧ v = a :=
  clifford_sphere_lower_eq_upper_iff a b (hα i) (hβ j) u v

/-- Non-example (two parallel circles). In the unit sphere of `ℂ²`, with the solid tori
`‖z‖ ≤ ‖w‖` (lower) and `‖w‖ ≤ ‖z‖` (upper), a circle `u ↦ (u, b) / √2` is not an upper circle:
it runs once around the upper solid torus, so it bounds no disc there. So no family of lower
circles forms a Heegaard diagram with it. -/
theorem not_isHeegaardDiagram_clifford_torus_parallel (b : Circle)
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((u : ℂ) / √2, (b : ℂ) / √2)) :
    ¬ IsHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      α β :=
  not_isHeegaardDiagram_clifford_meridians b hβ

/-- Non-example (a circle that cuts the surface). On the Clifford torus `‖z‖ = ‖w‖` of the unit
sphere of `ℂ²`, the level set `re z + re w = 1 / √2` is a small circle around the point
`(1, 1) / √2`. A curve that runs exactly over it is not a lower circle, whatever the upper circle
is: its complement in the torus is not connected. -/
theorem not_isHeegaardDiagram_clifford_torus_inessential
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hα : ∀ i, range (α i) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2}) :
    ¬ IsHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      α β :=
  fun h => not_isConnected_cliffordTorus_diff hα h.lower_connected

/-- Example (the circle of the previous test). There is a curve that runs exactly over the level
set `re z + re w = 1 / √2` of the Clifford torus and has every other property of a lower circle:
it is a simple closed curve, and it bounds a disc embedded in the lower solid torus `‖z‖ ≤ ‖w‖`
which meets the upper solid torus exactly along the curve. So it is only the connectedness of
the complement that excludes it. -/
theorem exists_inessential_circle_clifford_torus :
    ∃ α : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
      (∀ i, range (α i) = {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
        ‖(p : ℂ × ℂ).1‖ = ‖(p : ℂ × ℂ).2‖ ∧ (p : ℂ × ℂ).1.re + (p : ℂ × ℂ).2.re = 1 / √2}) ∧
      (∀ i, IsEmbedding (α i)) ∧
      ∀ i, ∃ F : closedBall (0 : ℂ) 1 → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1},
        IsEmbedding F ∧
        range F ⊆ {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
          ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} ∧
        (∀ z : closedBall (0 : ℂ) 1,
          F z ∈ {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
            ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u := by
  obtain ⟨α, hα⟩ := exists_inessentialCircle
  exact ⟨α, range_inessentialCircle hα, isEmbedding_inessentialCircle hα,
    exists_disc_inessentialCircle hα⟩

/-- Example (the product of the 2-sphere and the circle). The equator of the 2-sphere cuts the
product of the 2-sphere and the circle into the solid tori over the lower and the upper
hemisphere. The equator over a point `a` of the circle as lower circle and the equator over a
point `b` as upper circle form a Heegaard diagram of genus one; each of them bounds the
hemisphere over its point. -/
theorem isHeegaardDiagram_sphere_prod_circle (a b : Circle)
    {α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (hα₁ : ∀ i u, ((α i u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hα₂ : ∀ i u, (α i u).2 = a)
    (hβ₁ : ∀ j u, ((β j u).1 : EuclideanSpace ℝ (Fin 3)) = !₂[(u : ℂ).re, (u : ℂ).im, 0])
    (hβ₂ : ∀ j u, (β j u).2 = b) :
    IsHeegaardDiagram 1
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        (p.1 : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}
      {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle |
        0 ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 2} α β :=
  isHeegaardDiagram_sphereCircle a b hα₁ hα₂ hβ₁ hβ₂

end GenusOne

section GenusZero

variable {M : Type*} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M}

/-- Value (genus zero). A diagram of genus zero has no circles, and it is a Heegaard diagram
exactly when the two pieces form a Heegaard splitting of genus zero. -/
theorem isHeegaardDiagram_zero_iff_isHeegaardSplitting (α β : Fin 0 → Circle → M) :
    IsHeegaardDiagram 0 H₁ H₂ α β ↔ IsHeegaardSplitting 0 H₁ H₂ :=
  ⟨fun h => h.isHeegaardSplitting, fun h => h.isHeegaardDiagram_zero α β⟩

/-- Example (the 3-sphere, genus zero). The two closed hemispheres of the 3-sphere carry the
Heegaard diagram without circles. -/
theorem isHeegaardDiagram_hemispheres (α β : Fin 0 →
      Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsHeegaardDiagram 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0} α β :=
  (isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
    (EuclideanSpace.single 0 1) (by simp)).isHeegaardDiagram_zero α β

end GenusZero

section EveryGenus

/-- The double of the standard handlebody of genus `g`, as a subset of `(ℂ × ℝ) × ℝ`: the union
of the graphs over the handlebody of plus and minus the distance to its boundary surface. The
graph `0 ≤ q.2` and the graph `q.2 ≤ 0` are handlebodies of genus `g`; they meet at height `0`,
over the boundary surface, and form a Heegaard splitting of the double. -/
abbrev handlebodyDouble (g : ℕ) : Set ((ℂ × ℝ) × ℝ) :=
  {q | q.1 ∈ handlebody g ∧ |q.2| = infDist q.1 (frontier (handlebody g))}

/-- Example (every genus). On the double of the standard handlebody of genus `g`, split into its
two graphs, there is a Heegaard diagram of genus `g` whose lower circles are also its upper
circles. The `i`-th circle is the part of the Heegaard surface over the real points of the disc
with holes from `i + 1 / 4`, on the circle about `i`, to `i + 3 / 4`, on the circle about
`i + 1`; for the last index `i = g - 1` it reaches to the outer circle. -/
theorem exists_isHeegaardDiagram_every_genus (g : ℕ) :
    ∃ α : Fin g → Circle → handlebodyDouble g,
      IsHeegaardDiagram g {q : handlebodyDouble g | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
        {q : handlebodyDouble g | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} α α ∧
      ∀ i : Fin g, Subtype.val '' range (α i) =
        {q : (ℂ × ℝ) × ℝ | q.2 = 0 ∧ q.1 ∈ frontier (handlebody g) ∧ q.1.1.im = 0 ∧
          (i : ℝ) + 1 / 4 ≤ q.1.1.re ∧ (q.1.1.re ≤ i + 3 / 4 ∨ ¬ (i : ℕ) + 1 < g)} :=
  exists_isHeegaardDiagram_double g

/-- Non-example (genus two, circles that cut the surface together). On the double of the
standard handlebody of genus two there are two curves which meet every condition on the lower
circles of a Heegaard diagram one by one, but not together. They are disjoint simple closed
curves, each of them bounds a disc embedded in the first handlebody that meets the second one
exactly along the curve, and each of them alone leaves the Heegaard surface connected. But they
are not the lower circles of any Heegaard diagram on this splitting: they run over the two
segments of the imaginary axis in the disc with two holes, and together they separate the part
of the surface to the left of the imaginary axis from the part to its right. -/
theorem exists_circles_genus_two_not_isHeegaardDiagram :
    ∃ α : Fin 2 → Circle → handlebodyDouble 2,
      (∀ i, IsEmbedding (α i)) ∧
      (Pairwise fun i j => Disjoint (range (α i)) (range (α j))) ∧
      (∀ i, ∃ F : closedBall (0 : ℂ) 1 → handlebodyDouble 2, IsEmbedding F ∧
        range F ⊆ {q : handlebodyDouble 2 | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} ∧
        (∀ z : closedBall (0 : ℂ) 1,
          F z ∈ {q : handlebodyDouble 2 | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u) ∧
      (∀ i, IsConnected (({q : handlebodyDouble 2 | 0 ≤ (q : (ℂ × ℝ) × ℝ).2} ∩
        {q : handlebodyDouble 2 | (q : (ℂ × ℝ) × ℝ).2 ≤ 0}) \ range (α i))) ∧
      ∀ β : Fin 2 → Circle → handlebodyDouble 2,
        ¬ IsHeegaardDiagram 2 {q : handlebodyDouble 2 | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
          {q : handlebodyDouble 2 | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} α β := by
  obtain ⟨α, h1, h2, h3, h4, h5⟩ := exists_circles_double_imaginary
  exact ⟨α, h1, h2, h5, h4, fun β => not_isHeegaardDiagram_double_of_iUnion_range h3⟩

end EveryGenus

end Manifold3
