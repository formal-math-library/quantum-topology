/-
Tests for Heegaard splittings.
-/
import Canon.Manifold3.Heegaard
import Canon.Manifold3.LensSpace
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Lemmas.Manifold3.LensSpace.SolidTorus
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for `Manifold3.IsHeegaardSplitting`

Examples: the three-sphere split into two hemispheres (genus zero), the same splitting as the
sublevel and superlevel sets of a height function, the three-sphere split into two solid tori
along the Clifford torus (genus one), a splitting of the three-sphere of every genus, the double
of the standard handlebody (every genus), and the splitting of a lens space `L(p, q)` into two
solid tori (genus one; for `p ≥ 2` there is none of genus zero).
Properties: symmetry, invariance under homeomorphisms, compactness and connectedness, the Heegaard
surface as a closed surface of genus `g` and as the boundary of each piece, the characterisation
by two handlebodies that meet exactly in their boundaries, uniqueness of the genus, and the fact
that a splitting of genus zero is the one of the three-sphere into two hemispheres. Pairs of
subsets that are not Heegaard splittings.
-/

namespace Manifold3

open Set Metric
open scoped RealInnerProductSpace

section Examples

/-- The three-sphere is split by every hyperplane through the origin into two closed hemispheres,
a Heegaard splitting of genus zero. -/
theorem heegaardSplitting_hemispheres (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) :
    IsHeegaardSplitting 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} :=
  isHeegaardSplitting_hemispheres (by simp) v hv

/-- A Heegaard splitting from a height function. The function `f x = 3 / 2 * (1 + ⟪x, v⟫)` maps
the three-sphere into `[0, 3]`, with the value `0` only at `-v` and the value `3` only at `v`, and
the preimages of `[0, 3 / 2]` and of `[3 / 2, 3]` form a Heegaard splitting of genus zero. -/
theorem heegaardSplitting_height (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) :
    (∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫) ∈ Icc (0 : ℝ) 3 ∧
      (3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫) = 0 ↔
        (x : EuclideanSpace ℝ (Fin 4)) = -v) ∧
      (3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫) = 3 ↔
        (x : EuclideanSpace ℝ (Fin 4)) = v)) ∧
    IsHeegaardSplitting 0
      ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫)) ⁻¹' Icc 0 (3 / 2))
      ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫)) ⁻¹' Icc (3 / 2) 3) := by
  have hb : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      |⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫| ≤ 1 := fun x => by
    have h := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin 4)) v
    rwa [norm_eq_of_mem_sphere x, hv, one_mul] at h
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, ?_⟩
  · have h := abs_le.1 (hb x)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [← inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere x) hv]
    exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩
  · rw [← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) (norm_eq_of_mem_sphere x) hv]
    exact ⟨fun h => by linarith, fun h => by rw [h]; ring⟩
  · have h := (isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp) v hv).symm
    have e1 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫)) ⁻¹' Icc 0 (3 / 2) =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} := by
      ext x
      have h := abs_le.1 (hb x)
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq]
      exact ⟨fun h' => by linarith [h'.2], fun h' => ⟨by linarith [h.1], by linarith⟩⟩
    have e2 : (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        3 / 2 * (1 + ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫)) ⁻¹' Icc (3 / 2) 3 =
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫} := by
      ext x
      have h := abs_le.1 (hb x)
      simp only [mem_preimage, mem_Icc, mem_ofPred_eq]
      exact ⟨fun h' => by linarith [h'.1], fun h' => ⟨by linarith, by linarith [h.2]⟩⟩
    rw [e1, e2]
    exact h

/-- The three-sphere has a Heegaard splitting of genus one into the two solid tori
`x 0 ^ 2 + x 1 ^ 2 ≤ x 2 ^ 2 + x 3 ^ 2` and `x 2 ^ 2 + x 3 ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2`, which meet
in the Clifford torus. -/
theorem heegaardSplitting_clifford :
    IsHeegaardSplitting 1
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
  isHeegaardSplitting_clifford_sphere

/-- The three-sphere has a Heegaard splitting of every genus `g`. -/
theorem heegaardSplitting_sphere (g : ℕ) :
    ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsHeegaardSplitting g H₁ H₂ :=
  exists_isHeegaardSplitting_sphere g

/-- The three-sphere has, for every genus `g`, a Heegaard splitting whose pieces are the
complements of two open subsets. -/
theorem heegaardSplitting_sphere_opens (g : ℕ) :
    ∃ U₁ U₂ : TopologicalSpace.Opens (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsHeegaardSplitting g (U₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ
        (U₁ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  exists_opens_isHeegaardSplitting_sphere g

/-- Heegaard splittings of every genus exist: the double of the standard handlebody of genus `g`,
the union of the graphs over it of plus and minus the distance to its boundary surface, is split
by its two sheets. -/
theorem heegaardSplitting_double (g : ℕ) :
    IsHeegaardSplitting g
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} :=
  isHeegaardSplitting_double g

/-- The lens space `L(p, q)`, for `p ≥ 1` and `q` coprime to `p`, is a Hausdorff space with a
Heegaard splitting of genus one: the images of the two solid tori `‖z‖ ≤ ‖w‖` and `‖w‖ ≤ ‖z‖` of
the unit sphere of `ℂ²`, which meet in the image of the Clifford torus. -/
theorem heegaardSplitting_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    ∃ _ : T2Space (LensSpace p q),
      IsHeegaardSplitting 1
        (LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤
          ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖})
        (LensSpace.mk p q '' {x | ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤
          ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖}) := by
  have hq : Topology.IsQuotientMap (LensSpace.mk p q) := isQuotientMap_quotient_mk'
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  have hfib : ∀ x y, LensSpace.mk p q x = LensSpace.mk p q y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 =
          (Circle.exp (2 * Real.pi / p) ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 :=
    fun _ _ => Quotient.eq (r := lensSetoid p q)
  obtain ⟨f, hf⟩ := exists_homeomorph_handlebody_one
  obtain ⟨e₁, he₁⟩ := ComplexSphere.exists_homeomorph_solidTorus_frontier hq hζ hp.ne' hpq hfib
  obtain ⟨e₂, he₂⟩ :=
    ComplexSphere.exists_homeomorph_solidTorus_swap_frontier hq hζ hp.ne' hpq hfib
  have hT : T2Space (LensSpace p q) :=
    ComplexSphere.t2Space_of_cyclic hq hζ.pow_eq_one hp hfib
  exact ⟨hT, ComplexSphere.image_union_image_eq_univ hq.surjective,
    ⟨e₁.trans f.symm, fun P => by rw [he₁ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩,
    ⟨e₂.trans f.symm, fun P => by rw [he₂ P, Homeomorph.trans_apply, hf, f.apply_symm_apply]⟩⟩

/-- Every Hausdorff space homeomorphic to a lens space `L(p, q)`, with `p ≥ 1` and `q` coprime to
`p`, has a Heegaard splitting of genus one. -/
theorem heegaardSplitting_of_homeomorph_lensSpace {M : Type*} [TopologicalSpace M] [T2Space M]
    (p : ℕ) (hp : 0 < p) (q : ℤ) (hpq : IsCoprime (p : ℤ) q) (e : M ≃ₜ LensSpace p q) :
    ∃ V₁ V₂ : Set M, IsHeegaardSplitting 1 V₁ V₂ := by
  obtain ⟨_, h⟩ := heegaardSplitting_lensSpace p hp q hpq
  exact ⟨_, _, h.image e.symm⟩

end Examples

section Properties

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- The two pieces of a Heegaard splitting can be exchanged. -/
theorem heegaardSplitting_comm : IsHeegaardSplitting g H₁ H₂ ↔ IsHeegaardSplitting g H₂ H₁ :=
  ⟨IsHeegaardSplitting.symm, IsHeegaardSplitting.symm⟩

/-- Being a Heegaard splitting is invariant under homeomorphisms of the ambient space. -/
theorem heegaardSplitting_image_iff {N : Type*} [TopologicalSpace N] [T2Space N] (f : M ≃ₜ N) :
    IsHeegaardSplitting g (f '' H₁) (f '' H₂) ↔ IsHeegaardSplitting g H₁ H₂ := by
  refine ⟨fun h => ?_, fun h => h.image f⟩
  have e : ∀ H : Set M, f.symm '' (f '' H) = H := fun H => by
    rw [image_image]
    simp
  have h' := h.image f.symm
  rwa [e, e] at h'

/-- The pieces of a Heegaard splitting cover the space, and they are closed and connected. -/
theorem heegaardSplitting_pieces (h : IsHeegaardSplitting g H₁ H₂) :
    H₁ ∪ H₂ = univ ∧ (IsClosed H₁ ∧ IsConnected H₁) ∧ IsClosed H₂ ∧ IsConnected H₂ :=
  ⟨h.union_eq_univ, ⟨h.isClosed_fst, h.isConnected_fst⟩, h.isClosed_snd, h.isConnected_snd⟩

/-- A space with a Heegaard splitting is compact. -/
theorem heegaardSplitting_compactSpace (h : IsHeegaardSplitting g H₁ H₂) : CompactSpace M :=
  h.compactSpace

/-- A space with a Heegaard splitting is connected. -/
theorem heegaardSplitting_connectedSpace (h : IsHeegaardSplitting g H₁ H₂) : ConnectedSpace M :=
  h.connectedSpace

/-- Each piece of a Heegaard splitting of genus `g` is a handlebody of genus `g`. -/
theorem heegaardSplitting_pieces_handlebody (h : IsHeegaardSplitting g H₁ H₂) :
    Nonempty (H₁ ≃ₜ handlebody g) ∧ Nonempty (H₂ ≃ₜ handlebody g) := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  exact ⟨⟨e₁⟩, ⟨e₂⟩⟩

/-- Each piece of a Heegaard splitting of genus one is a solid torus. -/
theorem heegaardSplitting_pieces_solidTorus (h : IsHeegaardSplitting 1 H₁ H₂) :
    Nonempty (H₁ ≃ₜ closedBall (0 : ℂ) 1 × Circle) ∧
      Nonempty (H₂ ≃ₜ closedBall (0 : ℂ) 1 × Circle) := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  obtain ⟨c, -⟩ := exists_homeomorph_handlebody_one
  exact ⟨⟨e₁.trans c⟩, ⟨e₂.trans c⟩⟩

/-- The Heegaard surface `H₁ ∩ H₂` is a copy of the boundary surface of the standard handlebody;
it is not empty, and neither piece lies in the other. -/
theorem heegaardSplitting_surface (h : IsHeegaardSplitting g H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ frontier (handlebody g)) ∧ (H₁ ∩ H₂).Nonempty ∧
      (∃ x ∈ H₁, x ∉ H₂) ∧ ∃ x ∈ H₂, x ∉ H₁ :=
  ⟨h.nonempty_homeomorph_inter, h.inter_nonempty, h.exists_mem_fst_notMem_snd,
    h.exists_mem_snd_notMem_fst⟩

/-- The Heegaard surface is connected. -/
theorem heegaardSplitting_surface_isConnected (h : IsHeegaardSplitting g H₁ H₂) :
    IsConnected (H₁ ∩ H₂) :=
  h.isConnected_inter

/-- The Heegaard surface of a splitting of genus zero is a two-sphere. -/
theorem heegaardSplitting_surface_genus_zero (h : IsHeegaardSplitting 0 H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  h.nonempty_homeomorph_inter_sphere

/-- The Heegaard surface of a splitting of genus one is a torus. -/
theorem heegaardSplitting_surface_genus_one (h : IsHeegaardSplitting 1 H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ Circle × Circle) :=
  h.nonempty_homeomorph_inter_torus

/-- The Heegaard surface of a splitting of genus `g` is a closed orientable surface of genus `g`:
it is homeomorphic to the standard closed surface `Surface.standard g`, and so it has type
`(g, 0, 0)`. -/
theorem heegaardSplitting_surface_closed (h : IsHeegaardSplitting g H₁ H₂) :
    Nonempty ((H₁ ∩ H₂ : Set M) ≃ₜ Surface.standard g) ∧
      Surface.IsOfType (H₁ ∩ H₂ : Set M) g 0 0 :=
  ⟨h.nonempty_homeomorph_inter_standard, h.isOfType_inter⟩

/-- Two Heegaard splittings, possibly of different spaces, whose Heegaard surfaces are
homeomorphic have the same genus. -/
theorem heegaardSplitting_genus_eq_of_homeomorph {N : Type*} [TopologicalSpace N] [T2Space N]
    {g' : ℕ} {K₁ K₂ : Set N} (h : IsHeegaardSplitting g H₁ H₂)
    (h' : IsHeegaardSplitting g' K₁ K₂) (e : (H₁ ∩ H₂ : Set M) ≃ₜ (K₁ ∩ K₂ : Set N)) :
    g = g' := by
  obtain ⟨f⟩ := h.nonempty_homeomorph_inter_standard
  obtain ⟨f'⟩ := h'.nonempty_homeomorph_inter_standard
  exact Surface.eq_of_homeomorph_standard ((f.symm.trans e).trans f')

/-- The genus of a Heegaard splitting is determined by its two pieces. -/
theorem heegaardSplitting_genus_unique {g' : ℕ} (h : IsHeegaardSplitting g H₁ H₂)
    (h' : IsHeegaardSplitting g' H₁ H₂) : g = g' :=
  heegaardSplitting_genus_eq_of_homeomorph h h' (Homeomorph.refl _)

/-- A Heegaard splitting of genus zero is, up to homeomorphism, the splitting of the three-sphere
into two closed hemispheres. In particular the space is a three-sphere. -/
theorem heegaardSplitting_genus_zero (h : IsHeegaardSplitting 0 H₁ H₂)
    (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) :
    ∃ G : M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      G '' H₁ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫} ∧
      G '' H₂ = {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} :=
  h.exists_homeomorph_sphere_of_genus_zero (by simp) v hv

/-- The genus of the splitting of the three-sphere into two hemispheres is zero and nothing
else. -/
theorem heegaardSplitting_hemispheres_iff (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) (g : ℕ) :
    IsHeegaardSplitting g
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | ⟪(x : EuclideanSpace ℝ (Fin 4)), v⟫ ≤ 0} ↔
      g = 0 := by
  refine ⟨fun h => h.genus_eq_zero (heegaardSplitting_hemispheres v hv), ?_⟩
  rintro rfl
  exact heegaardSplitting_hemispheres v hv

/-- The genus of the splitting of the three-sphere along the Clifford torus is one and nothing
else. -/
theorem heegaardSplitting_clifford_iff (g : ℕ) :
    IsHeegaardSplitting g
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} ↔
      g = 1 := by
  refine ⟨fun h => heegaardSplitting_genus_unique h heegaardSplitting_clifford, ?_⟩
  rintro rfl
  exact heegaardSplitting_clifford

/-- The two sheets of the double of the standard handlebody of genus `g` form a Heegaard
splitting of genus `g` and of no other genus. -/
theorem heegaardSplitting_double_iff (g g' : ℕ) :
    IsHeegaardSplitting g'
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | 0 ≤ (q : (ℂ × ℝ) × ℝ).2}
      {q : {q : (ℂ × ℝ) × ℝ | q.1 ∈ handlebody g ∧
        |q.2| = infDist q.1 (frontier (handlebody g))} | (q : (ℂ × ℝ) × ℝ).2 ≤ 0} ↔
      g' = g := by
  refine ⟨fun h => heegaardSplitting_genus_unique h (heegaardSplitting_double g), ?_⟩
  rintro rfl
  exact heegaardSplitting_double _

/-- The Heegaard surface is the boundary of each piece: the points of a piece that some chart
into the closed half-space sends to the bounding plane are its points lying in the other piece. -/
theorem heegaardSplitting_boundary (h : IsHeegaardSplitting g H₁ H₂) :
    TopManifold.boundary 3 H₁ = {x : H₁ | (x : M) ∈ H₂} ∧
      TopManifold.boundary 3 H₂ = {x : H₂ | (x : M) ∈ H₁} :=
  ⟨h.boundary_fst, h.boundary_snd⟩

/-- The homeomorphisms of the definition can be chosen freely: every homeomorphism of the first
piece onto the standard handlebody sends the Heegaard surface onto the boundary surface. -/
theorem heegaardSplitting_forall_homeomorph (h : IsHeegaardSplitting g H₁ H₂)
    (e : H₁ ≃ₜ handlebody g) (x : H₁) :
    (x : M) ∈ H₂ ↔ (e x : ℂ × ℝ) ∈ frontier (handlebody g) :=
  (h.mem_frontier_iff_fst e x).symm

/-- A Heegaard splitting of genus `g` is a covering of the space by two subsets, each
homeomorphic to the standard handlebody of genus `g`, such that each meets the other exactly in
its boundary as a three-manifold with boundary. -/
theorem heegaardSplitting_iff_boundary :
    IsHeegaardSplitting g H₁ H₂ ↔ H₁ ∪ H₂ = univ ∧ Nonempty (H₁ ≃ₜ handlebody g) ∧
      Nonempty (H₂ ≃ₜ handlebody g) ∧ TopManifold.boundary 3 H₁ = {x : H₁ | (x : M) ∈ H₂} ∧
        TopManifold.boundary 3 H₂ = {x : H₂ | (x : M) ∈ H₁} :=
  isHeegaardSplitting_iff_boundary

/-- A space with a Heegaard splitting is a closed connected three-manifold: it is compact and
connected, it has a countable basis of open sets, each of its points, also on the Heegaard
surface, has a neighbourhood homeomorphic to an open subset of `ℝ³`, and it has no boundary
points. -/
theorem heegaardSplitting_closed_manifold (h : IsHeegaardSplitting g H₁ H₂) :
    CompactSpace M ∧ ConnectedSpace M ∧ SecondCountableTopology M ∧
      (∀ x : M, ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Ψ.source) ∧
        TopManifold.boundary 3 M = ∅ :=
  ⟨h.compactSpace, h.connectedSpace, h.secondCountableTopology, h.exists_chart,
    h.boundary_eq_empty⟩

end Properties

section NonExamples

/-- The two solid tori of the Clifford splitting do not form a splitting of genus zero: they are
not balls. -/
theorem not_heegaardSplitting_zero_clifford :
    ¬ IsHeegaardSplitting 0
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
  fun h => one_ne_zero (heegaardSplitting_clifford.genus_eq_zero h)

/-- The whole space taken twice is never a Heegaard splitting: the pieces must meet in their
boundary surfaces only. -/
theorem not_heegaardSplitting_univ_univ (M : Type*) [TopologicalSpace M] [T2Space M] (g : ℕ) :
    ¬ IsHeegaardSplitting g (univ : Set M) univ := by
  intro h
  obtain ⟨x, -, hx⟩ := h.exists_mem_fst_notMem_snd
  exact hx (mem_univ x)

/-- Two disjoint subsets never form a Heegaard splitting: the pieces must meet. -/
theorem not_heegaardSplitting_of_disjoint {M : Type*} [TopologicalSpace M] [T2Space M] (g : ℕ)
    {H₁ H₂ : Set M} (hd : Disjoint H₁ H₂) : ¬ IsHeegaardSplitting g H₁ H₂ := by
  intro h
  obtain ⟨x, hx⟩ := h.inter_nonempty
  exact disjoint_left.1 hd hx.1 hx.2

/-- The two hemispheres of the three-sphere do not form a Heegaard splitting of the ambient
Euclidean four-space: the pieces must cover the space. -/
theorem not_heegaardSplitting_hemispheres_ambient :
    ¬ IsHeegaardSplitting 0
      ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4))) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫})
      ((fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (x : EuclideanSpace ℝ (Fin 4))) ''
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          ⟪(x : EuclideanSpace ℝ (Fin 4)), EuclideanSpace.single 0 1⟫ ≤ 0}) := by
  intro h
  have h0 := h.union_eq_univ ▸ mem_univ (0 : EuclideanSpace ℝ (Fin 4))
  rcases h0 with ⟨x, -, hx⟩ | ⟨x, -, hx⟩
  · have h1 := mem_sphere_zero_iff_norm.1 x.2
    simp only at hx
    rw [hx, norm_zero] at h1
    exact zero_ne_one h1
  · have h1 := mem_sphere_zero_iff_norm.1 x.2
    simp only at hx
    rw [hx, norm_zero] at h1
    exact zero_ne_one h1

/-- Inside the standard handlebody, its boundary surface and the whole handlebody do not form a
Heegaard splitting: the first piece must be a handlebody whose whole boundary, and nothing else,
lies in the second. -/
theorem not_heegaardSplitting_frontier_univ (g : ℕ) :
    ¬ IsHeegaardSplitting g
      {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} (univ : Set (handlebody g)) := by
  intro h
  obtain ⟨x, -, hx⟩ := h.exists_mem_fst_notMem_snd
  exact hx (mem_univ x)

/-- Inside the standard handlebody, the whole handlebody and its boundary surface do not form a
Heegaard splitting either. -/
theorem not_heegaardSplitting_univ_frontier (g : ℕ) :
    ¬ IsHeegaardSplitting g
      (univ : Set (handlebody g)) {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} := by
  intro h
  obtain ⟨x, -, hx⟩ := h.exists_mem_snd_notMem_fst
  exact hx (mem_univ x)

/-- No pair of subsets of three-space is a Heegaard splitting: a space with a Heegaard splitting
is compact. -/
theorem not_heegaardSplitting_space (g : ℕ) (H₁ H₂ : Set (ℂ × ℝ)) :
    ¬ IsHeegaardSplitting g H₁ H₂ := by
  intro h
  have h2 : CompactSpace (ℂ × ℝ) := h.compactSpace
  have h3 : CompactSpace ℝ := (Prod.snd_surjective (α := ℂ)).compactSpace continuous_snd
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) h3

/-- The closed three-ball has no Heegaard splitting of any genus: it is a compact connected
three-manifold whose boundary is not empty, while two handlebodies glued along their whole
boundaries leave no boundary. -/
theorem not_heegaardSplitting_closedBall (g : ℕ)
    (H₁ H₂ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ¬ IsHeegaardSplitting g H₁ H₂ := by
  intro h
  have h1 := h.boundary_eq_empty
  rw [TopManifold.boundary_closedBall] at h1
  have hn : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hmem : (⟨EuclideanSpace.single 0 1, mem_closedBall_zero_iff.2 hn.le⟩ :
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ∈
        {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := hn
  rw [h1] at hmem
  exact hmem

/-- The Heegaard genus of a lens space is one: for `p ≥ 2` and `q` coprime to `p`, the lens space
`L(p, q)` has no Heegaard splitting of genus zero, since it is not a three-sphere, while it has
one of genus one by `heegaardSplitting_lensSpace`. -/
theorem not_heegaardSplitting_zero_lensSpace (p : ℕ) (hp : 1 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) [T2Space (LensSpace p q)] (H₁ H₂ : Set (LensSpace p q)) :
    ¬ IsHeegaardSplitting 0 H₁ H₂ := by
  intro h
  obtain ⟨e⟩ := h.nonempty_homeomorph_sphere
  exact (ComplexSphere.isEmpty_homeomorph_sphere_of_cyclic (f := LensSpace.mk p q)
    isQuotientMap_quotient_mk' (Circle.isPrimitiveRoot_exp_two_pi_div p (by omega)) hp hpq
    (fun _ _ => Quotient.eq (r := lensSetoid p q))).false e

end NonExamples

end Manifold3
