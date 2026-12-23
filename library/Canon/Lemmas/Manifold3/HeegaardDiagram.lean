/-
Heegaard diagrams: transport along homeomorphisms, genus zero, and the standard diagram of genus
one of the three-sphere.
-/
import Canon.Manifold3.HeegaardDiagram
import Canon.Lemmas.Manifold3.AttachingCircles

/-!
# Heegaard diagrams: first properties and the standard diagram of the three-sphere

A Heegaard diagram consists of a Heegaard splitting, attaching circles of the lower handlebody
and attaching circles of the upper handlebody; the two sets of conditions on the circles have the
same shape, collected in `Manifold3.IsAttachingCircles`.

## Main results

* `Manifold3.isHeegaardDiagram_iff`: a Heegaard diagram is a Heegaard splitting with attaching
  circles of both handlebodies.
* `Manifold3.IsHeegaardDiagram.image`: Heegaard diagrams are carried along homeomorphisms.
* `Manifold3.IsHeegaardDiagram.map_lower`: the lower circles of a Heegaard diagram may be moved
  by a homeomorphism that keeps the two handlebodies.
* `Manifold3.isHeegaardDiagram_zero_iff`: in genus zero a diagram is just a splitting.
* `Manifold3.isHeegaardDiagram_clifford`, `Manifold3.isHeegaardDiagram_clifford_sphere`: the
  standard diagram of genus one of the three-sphere, a meridian and a longitude of the Clifford
  torus, which meet in one point (`Manifold3.clifford_lower_eq_upper_iff`).
* `Manifold3.not_isHeegaardDiagram_clifford_meridians`: two meridians of the same solid torus are
  not a Heegaard diagram of the three-sphere.
-/

open Set Metric Topology

namespace Manifold3

section Attaching

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {g : ℕ}

/-- A Heegaard diagram is a Heegaard splitting together with attaching circles of the lower
handlebody and attaching circles of the upper handlebody. -/
theorem isHeegaardDiagram_iff [T2Space M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M} :
    IsHeegaardDiagram g H₁ H₂ α β ↔
      IsHeegaardSplitting g H₁ H₂ ∧ IsAttachingCircles H₁ H₂ α ∧ IsAttachingCircles H₂ H₁ β := by
  constructor
  · intro h
    refine ⟨h.isHeegaardSplitting, ⟨h.lower_isEmbedding, h.lower_subset, h.lower_disjoint,
      h.lower_bounds, h.lower_connected⟩, ⟨h.upper_isEmbedding, fun j => ?_, h.upper_disjoint,
      h.upper_bounds, ?_⟩⟩
    · rw [inter_comm]
      exact h.upper_subset j
    · rw [inter_comm]
      exact h.upper_connected
  · rintro ⟨hs, ⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩⟩
    refine ⟨hs, a1, b1, a2, fun j => ?_, a3, b3, a4, b4, a5, ?_⟩
    · rw [inter_comm]
      exact b2 j
    · rw [inter_comm]
      exact b5

/-- Heegaard diagrams are carried along homeomorphisms of the ambient space. -/
theorem IsHeegaardDiagram.image [T2Space M] [T2Space N] {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} (h : IsHeegaardDiagram g H₁ H₂ α β) (e : M ≃ₜ N) :
    IsHeegaardDiagram g (e '' H₁) (e '' H₂) (fun i => e ∘ α i) (fun j => e ∘ β j) := by
  obtain ⟨hs, ha, hb⟩ := isHeegaardDiagram_iff.1 h
  exact isHeegaardDiagram_iff.2 ⟨hs.image e, ha.image e, hb.image e⟩

/-- The lower circles of a Heegaard diagram may be moved by a homeomorphism of the space that
maps each of the two handlebodies onto itself. -/
theorem IsHeegaardDiagram.map_lower [T2Space M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) (e : M ≃ₜ M) (h₁ : e '' H₁ = H₁) (h₂ : e '' H₂ = H₂) :
    IsHeegaardDiagram g H₁ H₂ (fun i u => e (α i u)) β := by
  obtain ⟨hs, ha, hb⟩ := isHeegaardDiagram_iff.1 h
  have ha' := ha.image e
  rw [h₁, h₂] at ha'
  exact isHeegaardDiagram_iff.2 ⟨hs, ha', hb⟩

/-- In genus zero there are no circles: a Heegaard diagram of genus zero is just a Heegaard
splitting of genus zero. -/
theorem isHeegaardDiagram_zero_iff [T2Space M] {H₁ H₂ : Set M} {α β : Fin 0 → Circle → M} :
    IsHeegaardDiagram 0 H₁ H₂ α β ↔ IsHeegaardSplitting 0 H₁ H₂ := by
  refine ⟨fun h => h.isHeegaardSplitting, fun h => ?_⟩
  have hc : IsConnected (H₁ ∩ H₂) := h.isConnected_inter
  refine ⟨h, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
  · simpa using hc
  · simpa using hc

end Attaching

section Clifford

/-- The standard Heegaard diagram of genus one of the three-sphere. On the Clifford torus of the
unit sphere of `ℂ × ℂ` the lower circle is `u ↦ (u / √2, a / √2)` and the upper circle is
`u ↦ (b / √2, u / √2)`; they meet in the single point `(b / √2, a / √2)`. -/
theorem isHeegaardDiagram_clifford (a b : Circle)
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2)) :
    IsHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      α β := by
  exact isHeegaardDiagram_iff.2
    ⟨isHeegaardSplitting_clifford, isAttachingCircles_clifford a hα,
      isAttachingCircles_clifford_swap b hβ⟩

/-- A circle `u ↦ (u / √2, b / √2)` on the Clifford torus is not an upper circle for the solid
torus `‖p.2‖ ≤ ‖p.1‖`: it runs once around that solid torus, so it bounds no disc in it. In
particular two such circles, one taken as lower and one as upper circle, do not form a Heegaard
diagram of the three-sphere. -/
theorem not_isHeegaardDiagram_clifford_meridians
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}} (b : Circle)
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((u : ℂ) / √2, (b : ℂ) / √2)) :
    ¬ IsHeegaardDiagram 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖}
      α β := by
  intro h
  have hc : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  obtain ⟨F, hF, hFH, -, hFβ⟩ := h.upper_bounds 0
  -- on the upper solid torus the first coordinate does not vanish
  have hne : ∀ z, (F z : ℂ × ℂ).1 ≠ 0 := by
    intro z h0
    have h1 : ‖(F z : ℂ × ℂ).2‖ ≤ ‖(F z : ℂ × ℂ).1‖ := hFH (mem_range_self z)
    have h2 : ‖(F z : ℂ × ℂ).1‖ ^ 2 + ‖(F z : ℂ × ℂ).2‖ ^ 2 = 1 := (F z).2
    rw [h0, norm_zero] at h1 h2
    have h3 : ‖(F z : ℂ × ℂ).2‖ = 0 := le_antisymm h1 (norm_nonneg _)
    rw [h3] at h2
    norm_num at h2
  -- so the disc retracts onto the circle, by the direction of the first coordinate
  let G : C(closedBall (0 : ℂ) 1, Circle) :=
    Circle.ofNonzero.comp ⟨fun z => ⟨(F z : ℂ × ℂ).1, hne z⟩, by
      refine Continuous.subtype_mk ?_ _
      exact continuous_fst.comp (continuous_subtype_val.comp hF.continuous)⟩
  have hG : G.comp Circle.toClosedBall = ContinuousMap.id Circle := by
    ext u
    have h1 : F (Circle.toClosedBall u) = β 0 u := hFβ _ u rfl
    change ((F (Circle.toClosedBall u) : ℂ × ℂ).1 / ‖(F (Circle.toClosedBall u) : ℂ × ℂ).1‖ : ℂ)
      = u
    rw [h1, hβ]
    change (u : ℂ) / (√2 : ℝ) / (‖(u : ℂ) / (√2 : ℝ)‖ : ℝ) = u
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc.le, Circle.norm_coe]
    have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast
    field_simp
  exact Circle.not_nullhomotopic_id (hG ▸ Circle.nullhomotopic_of_extends_closedBall G)

/-- The two circles of the standard diagram of genus one meet in exactly one point: the lower
circle `u ↦ (u / √2, a / √2)` at `u = b`, the upper circle `v ↦ (b / √2, v / √2)` at `v = a`. -/
theorem clifford_lower_eq_upper_iff (a b : Circle)
    {α β : Fin 1 → Circle → {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}}
    (hα : ∀ i u, (α i u : ℂ × ℂ) = ((u : ℂ) / √2, (a : ℂ) / √2))
    (hβ : ∀ j u, (β j u : ℂ × ℂ) = ((b : ℂ) / √2, (u : ℂ) / √2)) (i j : Fin 1) (u v : Circle) :
    α i u = β j v ↔ u = b ∧ v = a := by
  have hcne : ((√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)).ne'
  rw [← Subtype.coe_inj, hα, hβ, Prod.mk_inj, div_left_inj' hcne, div_left_inj' hcne,
    Circle.coe_inj, Circle.coe_inj, eq_comm (a := a)]

/-- The standard Heegaard diagram of genus one of the three-sphere, in real coordinates: on the
torus `x 0 ^ 2 + x 1 ^ 2 = x 2 ^ 2 + x 3 ^ 2` of the unit sphere of `EuclideanSpace ℝ (Fin 4)`,
the lower circle runs in the first two coordinates and the upper circle in the last two. -/
theorem isHeegaardDiagram_clifford_sphere (a b : Circle)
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
      α β := by
  obtain ⟨f, hf⟩ := exists_homeomorph_sphere_complexSphere
  have hn : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have hd := isHeegaardDiagram_clifford a b (α := fun i => f ∘ α i) (β := fun j => f ∘ β j)
    (fun i u => by
      change (f (α i u) : ℂ × ℂ) = _
      rw [hf, hα]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp)
    (fun j u => by
      change (f (β j u) : ℂ × ℂ) = _
      rw [hf, hβ]
      refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp)
  have h := hd.image f.symm
  have h1 : f.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} := by
    rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hf x]
    rw [← hn, ← hn, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  have h2 : f.symm '' {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} |
      ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
    rw [Homeomorph.image_symm]
    ext x
    simp only [mem_preimage, mem_ofPred_eq, hf x]
    rw [← hn, ← hn, pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]
  have h3 : (fun i => f.symm ∘ f ∘ α i) = α :=
    funext fun i => funext fun u => f.symm_apply_apply (α i u)
  have h4 : (fun j => f.symm ∘ f ∘ β j) = β :=
    funext fun j => funext fun u => f.symm_apply_apply (β j u)
  rw [h1, h2, h3, h4] at h
  exact h

end Clifford

end Manifold3
