/-
Facts on Heegaard splittings, and the basic examples.
-/
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Topology.BallGluing
import Canon.Manifold3.Heegaard

/-!
# Heegaard splittings

First properties of `Manifold3.IsHeegaardSplitting`, the classification in genus zero, the
Heegaard surface as a closed surface of genus `g`, and the basic examples: the two hemispheres of
the three-sphere, the two solid tori cut out by the Clifford torus, and the double of the standard
handlebody of any genus.
-/

section Basic

/-!
## Heegaard splittings: first properties

The two pieces of a Heegaard splitting can be exchanged, both are compact and closed, the ambient
space is compact and connected, and the Heegaard surface is a nonempty copy of the boundary surface
of the standard handlebody, a two-sphere in genus zero and a torus in genus one. Heegaard
splittings are carried along homeomorphisms of the ambient space.
A splitting of genus zero is, up to homeomorphism, the splitting of the three-sphere into two
closed hemispheres; in particular a space with a Heegaard splitting of genus zero is a
three-sphere.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Manifold3

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The two pieces of a Heegaard splitting can be exchanged. -/
theorem symm (h : IsHeegaardSplitting g H₁ H₂) : IsHeegaardSplitting g H₂ H₁ :=
  ⟨by rw [union_comm]; exact h.union_eq_univ, h.exists_homeomorph_snd, h.exists_homeomorph_fst⟩

/-- The first piece of a Heegaard splitting is compact. -/
theorem isCompact_fst (h : IsHeegaardSplitting g H₁ H₂) : IsCompact H₁ := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  have h1 : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have h2 : CompactSpace H₁ := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 h2

/-- The second piece of a Heegaard splitting is compact. -/
theorem isCompact_snd (h : IsHeegaardSplitting g H₁ H₂) : IsCompact H₂ :=
  h.symm.isCompact_fst

/-- The first piece of a Heegaard splitting is closed. -/
theorem isClosed_fst (h : IsHeegaardSplitting g H₁ H₂) : IsClosed H₁ :=
  h.isCompact_fst.isClosed

/-- The second piece of a Heegaard splitting is closed. -/
theorem isClosed_snd (h : IsHeegaardSplitting g H₁ H₂) : IsClosed H₂ :=
  h.isCompact_snd.isClosed

/-- A space with a Heegaard splitting is compact. -/
theorem compactSpace (h : IsHeegaardSplitting g H₁ H₂) : CompactSpace M :=
  isCompact_univ_iff.1 (h.union_eq_univ ▸ h.isCompact_fst.union h.isCompact_snd)

/-- The Heegaard surface `H₁ ∩ H₂` is homeomorphic to the boundary surface of the standard
handlebody. -/
theorem nonempty_homeomorph_inter (h : IsHeegaardSplitting g H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ frontier (handlebody g)) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨e', -⟩ := exists_homeomorph_inter (isClosed_handlebody g).frontier_subset e he
  exact ⟨e'⟩

/-- The Heegaard surface is connected. -/
theorem isConnected_inter (h : IsHeegaardSplitting g H₁ H₂) : IsConnected (H₁ ∩ H₂) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter
  have h1 : ConnectedSpace (frontier (handlebody g)) :=
    isConnected_iff_connectedSpace.1 (isConnected_frontier_handlebody g)
  have h2 : ConnectedSpace (H₁ ∩ H₂ : Set M) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 h2

/-- The Heegaard surface is not empty. -/
theorem inter_nonempty (h : IsHeegaardSplitting g H₁ H₂) : (H₁ ∩ H₂).Nonempty := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨y, hy⟩ := frontier_handlebody_nonempty g
  have hy' : y ∈ handlebody g := (isClosed_handlebody g).frontier_subset hy
  refine ⟨(e.symm ⟨y, hy'⟩ : M), Subtype.coe_prop _, ?_⟩
  rw [he, e.apply_symm_apply]
  exact hy

/-- The first piece of a Heegaard splitting has a point outside the second. -/
theorem exists_mem_fst_notMem_snd (h : IsHeegaardSplitting g H₁ H₂) : ∃ x ∈ H₁, x ∉ H₂ := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_fst
  obtain ⟨y, hy⟩ := interior_handlebody_nonempty g
  have hy' : y ∈ handlebody g := interior_subset hy
  refine ⟨(e.symm ⟨y, hy'⟩ : M), Subtype.coe_prop _, ?_⟩
  rw [he, e.apply_symm_apply]
  exact fun hf => hf.2 hy

/-- The second piece of a Heegaard splitting has a point outside the first. -/
theorem exists_mem_snd_notMem_fst (h : IsHeegaardSplitting g H₁ H₂) : ∃ x ∈ H₂, x ∉ H₁ :=
  h.symm.exists_mem_fst_notMem_snd

/-- The first piece of a Heegaard splitting is connected. -/
theorem isConnected_fst (h : IsHeegaardSplitting g H₁ H₂) : IsConnected H₁ := by
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  have h1 : ConnectedSpace (handlebody g) :=
    isConnected_iff_connectedSpace.1 (isConnected_handlebody g)
  have h2 : ConnectedSpace H₁ := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 h2

/-- The second piece of a Heegaard splitting is connected. -/
theorem isConnected_snd (h : IsHeegaardSplitting g H₁ H₂) : IsConnected H₂ :=
  h.symm.isConnected_fst

/-- A space with a Heegaard splitting is connected. -/
theorem connectedSpace (h : IsHeegaardSplitting g H₁ H₂) : ConnectedSpace M :=
  connectedSpace_iff_univ.2
    (h.union_eq_univ ▸ IsConnected.union h.inter_nonempty h.isConnected_fst h.isConnected_snd)

/-- If the first piece of a Heegaard splitting is contractible, the genus is zero. -/
theorem genus_eq_zero_of_contractibleSpace [ContractibleSpace H₁]
    (h : IsHeegaardSplitting g H₁ H₂) : g = 0 := by
  by_contra hg
  obtain ⟨e, -⟩ := h.exists_homeomorph_fst
  exact (isEmpty_homeomorph_handlebody_of_contractibleSpace (Nat.pos_of_ne_zero hg)).false e

/-- A pair of subsets that is a Heegaard splitting of genus zero is not one of another genus. -/
theorem genus_eq_zero (h : IsHeegaardSplitting g H₁ H₂) (h0 : IsHeegaardSplitting 0 H₁ H₂) :
    g = 0 := by
  obtain ⟨e, -⟩ := h0.exists_homeomorph_fst
  have h1 := contractibleSpace_handlebody_zero
  have h2 : ContractibleSpace H₁ := e.contractibleSpace
  exact h.genus_eq_zero_of_contractibleSpace

/-- The Heegaard surface of a splitting of genus zero is a two-sphere. -/
theorem nonempty_homeomorph_inter_sphere (h : IsHeegaardSplitting 0 H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter
  obtain ⟨e'⟩ := nonempty_homeomorph_frontier_handlebody_zero
  exact ⟨e.trans e'⟩

/-- The Heegaard surface of a splitting of genus one is a torus. -/
theorem nonempty_homeomorph_inter_torus (h : IsHeegaardSplitting 1 H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ Circle × Circle) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter
  obtain ⟨e'⟩ := nonempty_homeomorph_frontier_handlebody_one
  exact ⟨e.trans e'⟩

/-- Heegaard splittings are carried along homeomorphisms of the ambient space. -/
theorem image {N : Type*} [TopologicalSpace N] [T2Space N] (h : IsHeegaardSplitting g H₁ H₂)
    (f : M ≃ₜ N) : IsHeegaardSplitting g (f '' H₁) (f '' H₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← image_union, h.union_eq_univ, image_univ, f.surjective.range_eq]
  · obtain ⟨e, he⟩ := h.exists_homeomorph_fst
    exact exists_homeomorph_image_of_isEmbedding f.isEmbedding
      (p := fun y : handlebody g => (y : ℂ × ℝ) ∈ frontier (handlebody g)) e he
  · obtain ⟨e, he⟩ := h.exists_homeomorph_snd
    exact exists_homeomorph_image_of_isEmbedding f.isEmbedding
      (p := fun y : handlebody g => (y : ℂ × ℝ) ∈ frontier (handlebody g)) e he

/-- A Heegaard splitting of genus zero is the splitting of a three-sphere into two hemispheres:
for every unit vector `v` of a four-dimensional real inner product space `E` there is a
homeomorphism of the ambient space onto the unit sphere of `E` carrying the two pieces onto the
closed hemispheres `{x | 0 ≤ ⟪x, v⟫}` and `{x | ⟪x, v⟫ ≤ 0}`. -/
theorem exists_homeomorph_sphere_of_genus_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (v : E)
    (hv : ‖v‖ = 1) (h : IsHeegaardSplitting 0 H₁ H₂) :
    ∃ G : M ≃ₜ sphere (0 : E) 1, G '' H₁ = {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫} ∧
      G '' H₂ = {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} := by
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  obtain ⟨c, hc⟩ := exists_homeomorph_handlebody_zero
  have hd : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 := by
    rw [hE]
    simp
  exact exists_homeomorph_sphere_of_ballGluing hd v hv h.union_eq_univ
    (e₁.trans c) (fun x => by rw [he₁, hc]; rfl) (e₂.trans c) (fun x => by rw [he₂, hc]; rfl)

/-- A Hausdorff space with a Heegaard splitting of genus zero is homeomorphic to the
three-sphere, the unit sphere of Euclidean four-space. -/
theorem nonempty_homeomorph_sphere (h : IsHeegaardSplitting 0 H₁ H₂) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨G, -, -⟩ := h.exists_homeomorph_sphere_of_genus_zero (E := EuclideanSpace ℝ (Fin 4))
    (by simp) (EuclideanSpace.single 0 1) (by simp)
  exact ⟨G⟩

end IsHeegaardSplitting

end Manifold3

end Basic

section HeegaardSurface

/-!
## The Heegaard surface

The Heegaard surface of a Heegaard splitting of genus `g` is a closed orientable surface of genus
`g`.
-/

namespace Manifold3

namespace IsHeegaardSplitting

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The Heegaard surface of a Heegaard splitting of genus `g` is homeomorphic to the standard
closed surface of genus `g`. -/
theorem nonempty_homeomorph_inter_standard (h : IsHeegaardSplitting g H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ Surface.standard g) := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter
  obtain ⟨e'⟩ := nonempty_homeomorph_frontier_handlebody_standard g
  exact ⟨e.trans e'⟩

/-- The Heegaard surface of a Heegaard splitting of genus `g` is a closed orientable surface of
genus `g`. -/
theorem isOfType_inter (h : IsHeegaardSplitting g H₁ H₂) :
    Surface.IsOfType (H₁ ∩ H₂ : Set M) g 0 0 := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_inter_standard
  exact Surface.isOfType_of_homeomorph_standard e

end IsHeegaardSplitting

end Manifold3

end HeegaardSurface

section Sphere

/-!
## Heegaard splittings of the three-sphere

The unit sphere of a four-dimensional real inner product space is split by every hyperplane
through the origin into two closed hemispheres, a Heegaard splitting of genus zero. The unit
sphere of `ℂ × ℂ` is split by the Clifford torus `‖u‖ = ‖v‖` into two solid tori, a Heegaard
splitting of genus one; in real coordinates this is the splitting of the unit sphere of
`EuclideanSpace ℝ (Fin 4)` along `x 0 ^ 2 + x 1 ^ 2 = x 2 ^ 2 + x 3 ^ 2`.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace Manifold3

/-- The two closed hemispheres cut out by a unit vector `v` form a Heegaard splitting of genus
zero of the unit sphere of a four-dimensional real inner product space. -/
theorem isHeegaardSplitting_hemispheres {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 4) (v : E)
    (hv : ‖v‖ = 1) :
    IsHeegaardSplitting 0 {x : sphere (0 : E) 1 | 0 ≤ ⟪(x : E), v⟫}
      {x : sphere (0 : E) 1 | ⟪(x : E), v⟫ ≤ 0} :=
  ⟨eq_univ_of_forall fun x => le_total 0 ⟪(x : E), v⟫,
    exists_homeomorph_upperHemisphere_handlebody_zero hE v hv,
    exists_homeomorph_lowerHemisphere_handlebody_zero hE v hv⟩

/-- The Clifford torus splits the unit sphere of `ℂ × ℂ` into the two solid tori `‖u‖ ≤ ‖v‖` and
`‖v‖ ≤ ‖u‖`: a Heegaard splitting of genus one. -/
theorem isHeegaardSplitting_clifford :
    IsHeegaardSplitting 1
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).1‖ ≤ ‖(p : ℂ × ℂ).2‖}
      {p : {p : ℂ × ℂ | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1} | ‖(p : ℂ × ℂ).2‖ ≤ ‖(p : ℂ × ℂ).1‖} :=
  ⟨eq_univ_of_forall fun p => le_total ‖(p : ℂ × ℂ).1‖ ‖(p : ℂ × ℂ).2‖,
    exists_homeomorph_cliffordSolidTorus_handlebody_one,
    exists_homeomorph_cliffordSolidTorus'_handlebody_one⟩

/-- The three-sphere, as the unit sphere of `EuclideanSpace ℝ (Fin 4)`, has a Heegaard splitting
of genus one: the two solid tori `x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2` and
`x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2`. -/
theorem isHeegaardSplitting_clifford_sphere :
    IsHeegaardSplitting 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  obtain ⟨f, hf⟩ := exists_homeomorph_sphere_complexSphere
  have hn : ∀ a b : ℝ, ‖(⟨a, b⟩ : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [Complex.sq_norm, Complex.normSq_mk]
    ring
  have h := isHeegaardSplitting_clifford.image f.symm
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
  rw [h1, h2] at h
  exact h

end Manifold3

end Sphere

section Double

/-!
## The double of a handlebody

The double of the standard handlebody of genus `g` is modelled inside `(ℂ × ℝ) × ℝ` as the union
of the graphs over the handlebody of the distance to its boundary surface and of the negative of
that distance. The two sheets form a Heegaard splitting of genus `g` of the double, so Heegaard
splittings of every genus exist.
-/

open Set Metric

namespace Manifold3

/-- The two sheets of the double of the standard handlebody of genus `g` form a Heegaard splitting
of genus `g`. -/
theorem isHeegaardSplitting_double (g : ℕ) :
    IsHeegaardSplitting g
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} :=
  ⟨graphDouble_union_eq_univ,
    exists_homeomorph_graphDouble_upper (frontier_handlebody_nonempty g),
    exists_homeomorph_graphDouble_lower (frontier_handlebody_nonempty g)⟩

end Manifold3

end Double
