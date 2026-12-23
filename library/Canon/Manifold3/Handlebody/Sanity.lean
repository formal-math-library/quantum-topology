/-
Tests for the standard handlebodies.
-/
import Canon.Manifold3.Handlebody
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Manifold3.HeegaardManifold
import Canon.Lemmas.Manifold3.HeegaardSphere
import Canon.Surface.Basic.Witnesses.Genus

/-!
# Tests for `Manifold3.handlebody`

Points inside and outside the model in small genus, the models of genus zero and one in closed
form, compactness and connectedness, the boundary surface and its identification with the closed
surface of genus `g`, the identification of genus zero with the closed three-ball and of genus one
with the solid torus, the three-sphere as a union of two handlebodies of genus `g`, the handlebody
as a three-manifold with boundary whose boundary is the boundary surface, the genus as an invariant
of the homeomorphism type, and spaces that are not handlebodies.
-/

namespace Manifold3

open Set Metric

section Points

/-- The origin at height zero lies in the handlebody of genus zero. -/
theorem zero_mem_handlebody_zero : ((0 : ℂ), (0 : ℝ)) ∈ handlebody 0 := by
  simp [handlebody, discWithHoles]

/-- The origin at height one lies in the handlebody of genus zero. -/
theorem top_mem_handlebody_zero : ((0 : ℂ), (1 : ℝ)) ∈ handlebody 0 := by
  simp [handlebody, discWithHoles]

/-- The handlebody of genus zero is the solid cylinder of radius one and height one. -/
theorem mem_handlebody_zero_iff (z : ℂ) (t : ℝ) :
    (z, t) ∈ handlebody 0 ↔ ‖z‖ ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 := by
  simp [handlebody, discWithHoles]

/-- The handlebody of genus one is the thickened annulus of radii `1 / 4` and `2` and height
one. -/
theorem mem_handlebody_one_iff (z : ℂ) (t : ℝ) :
    (z, t) ∈ handlebody 1 ↔ (1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) ∧ 0 ≤ t ∧ t ≤ 1 := by
  rw [handlebody_one]
  simp only [mem_prod, mem_ofPred_eq, mem_Icc]
  tauto

/-- Every point of a handlebody has height between zero and one. -/
theorem height_mem_Icc_of_mem_handlebody {g : ℕ} {z : ℂ} {t : ℝ} (h : (z, t) ∈ handlebody g) :
    0 ≤ t ∧ t ≤ 1 :=
  h.2

/-- The centre of the hole of the handlebody of genus one is not in it. -/
theorem zero_notMem_handlebody_one : ((0 : ℂ), (0 : ℝ)) ∉ handlebody 1 := by
  rw [mem_handlebody_one_iff]
  norm_num

/-- The centres of the `g` holes, at any height, are not in the handlebody of genus `g`. -/
theorem center_notMem_handlebody {g k : ℕ} (hk : k < g) (t : ℝ) :
    ((k : ℂ), t) ∉ handlebody g := by
  intro h
  have h1 := h.1.2 k hk
  norm_num at h1

/-- The point `1` is the centre of the second hole of the handlebody of genus two. -/
theorem one_notMem_handlebody_two : ((1 : ℂ), (0 : ℝ)) ∉ handlebody 2 := by
  have h := center_notMem_handlebody (g := 2) (k := 1) (by norm_num) 0
  simpa using h

/-- The point `-1` lies in the handlebody of genus two: no hole is centred there. -/
theorem neg_one_mem_handlebody_two : ((-1 : ℂ), (0 : ℝ)) ∈ handlebody 2 := by
  refine ⟨⟨by norm_num, fun k hk => ?_⟩, by simp⟩
  have h1 : ((-1 : ℂ) - k) = ((-1 - k : ℝ) : ℂ) := by push_cast; ring
  have h2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  linarith

/-- The point `1 / 2`, half way between the two holes, lies in the handlebody of genus two. -/
theorem half_mem_handlebody_two : ((1 / 2 : ℂ), (0 : ℝ)) ∈ handlebody 2 := by
  have h := half_circle_mem_discWithHoles 2 1
  exact ⟨by simpa using h, by simp⟩

/-- The inner boundary circle of the handlebody of genus one has radius `1 / 4`: the point `1 / 4`
lies in it. -/
theorem quarter_mem_handlebody_one : ((1 / 4 : ℂ), (0 : ℝ)) ∈ handlebody 1 := by
  rw [mem_handlebody_one_iff]
  norm_num

/-- Points of the real axis at distance less than `1 / 4` from the origin are not in the
handlebody of genus one. -/
theorem ofReal_notMem_handlebody_one {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1 / 4) :
    ((r : ℂ), (0 : ℝ)) ∉ handlebody 1 := by
  rw [mem_handlebody_one_iff, Complex.norm_real, Real.norm_of_nonneg h0]
  intro h
  linarith [h.1.1]

/-- The outer boundary circle of the handlebody of genus `g` has radius `g + 1`: the point
`g + 1` lies in it. -/
theorem outer_mem_handlebody (g : ℕ) : (((g : ℝ) + 1 : ℝ) : ℂ) ∈ discWithHoles g ∧
    ((((g : ℝ) + 1 : ℝ) : ℂ), (0 : ℝ)) ∈ frontier (handlebody g) := by
  have h : ((((g : ℝ) + 1 : ℝ) : ℂ), (0 : ℝ)) ∈ handlebody g := by
    refine ⟨⟨?_, fun k hk => ?_⟩, by simp⟩
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    · have h1 : ((((g : ℝ) + 1 : ℝ) : ℂ) - (k : ℂ)) = (((g : ℝ) + 1 - k : ℝ) : ℂ) := by
        push_cast
        ring
      have h2 : (k : ℝ) + 1 ≤ g := by exact_mod_cast hk
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  refine ⟨h.1, ?_⟩
  rw [frontier_handlebody]
  exact Or.inl ⟨h.1, Or.inl rfl⟩

/-- Points of the real axis beyond `g + 1` are not in the handlebody of genus `g`. -/
theorem ofReal_notMem_handlebody {g : ℕ} {r : ℝ} (hr : (g : ℝ) + 1 < r) (t : ℝ) :
    ((r : ℂ), t) ∉ handlebody g := by
  intro h
  have h1 := h.1.1
  have h2 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
  linarith

end Points

section Topology

/-- The standard handlebody is compact. -/
theorem handlebody_isCompact (g : ℕ) : IsCompact (handlebody g) :=
  isCompact_handlebody g

/-- The standard handlebody is path-connected. -/
theorem handlebody_isPathConnected (g : ℕ) : IsPathConnected (handlebody g) :=
  isPathConnected_handlebody g

/-- The standard handlebody has interior points: it is three-dimensional. -/
theorem handlebody_interior_nonempty (g : ℕ) : (interior (handlebody g)).Nonempty :=
  interior_handlebody_nonempty g

/-- The boundary surface of the standard handlebody consists of the bottom, the top, and the
walls over the outer circle and the `g` inner circles. -/
theorem mem_frontier_handlebody_iff (g : ℕ) (z : ℂ) (t : ℝ) :
    (z, t) ∈ frontier (handlebody g) ↔ (z, t) ∈ handlebody g ∧
      (t = 0 ∨ t = 1 ∨ ‖z‖ = g + 1 ∨ ∃ k : ℕ, k < g ∧ ‖z - k‖ = 1 / 4) := by
  rw [frontier_handlebody, frontier_discWithHoles]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, handlebody]
  constructor
  · rintro (⟨h1, h2 | h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨h1, by simp [h2]⟩, Or.inl h2⟩
    · exact ⟨⟨h1, by simp [h2]⟩, Or.inr (Or.inl h2)⟩
    · exact ⟨⟨h1, h3⟩, Or.inr (Or.inr h2)⟩
  · rintro ⟨⟨h1, h2⟩, h3 | h3 | h3⟩
    · exact Or.inl ⟨h1, Or.inl h3⟩
    · exact Or.inl ⟨h1, Or.inr h3⟩
    · exact Or.inr ⟨⟨h1, h3⟩, h2⟩

/-- The boundary surface of the standard handlebody is connected. -/
theorem frontier_handlebody_isConnected (g : ℕ) : IsConnected (frontier (handlebody g)) :=
  isConnected_frontier_handlebody g

/-- The handlebody of genus zero is a closed three-ball, and its boundary surface corresponds to
the unit sphere. -/
theorem handlebody_zero_homeomorph_closedBall :
    ∃ e : handlebody 0 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ x : handlebody 0, (x : ℂ × ℝ) ∈ frontier (handlebody 0) ↔
        ‖(e x : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
  exists_homeomorph_handlebody_zero

/-- The handlebody of genus one is a solid torus, and its boundary surface corresponds to the
boundary torus. -/
theorem handlebody_one_homeomorph_solidTorus :
    ∃ e : handlebody 1 ≃ₜ closedBall (0 : ℂ) 1 × Circle,
      ∀ x : handlebody 1, (x : ℂ × ℝ) ∈ frontier (handlebody 1) ↔ ‖((e x).1 : ℂ)‖ = 1 :=
  exists_homeomorph_handlebody_one

/-- The boundary surface of the handlebody of genus zero is a two-sphere. -/
theorem frontier_handlebody_zero_homeomorph_sphere :
    Nonempty (frontier (handlebody 0) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  nonempty_homeomorph_frontier_handlebody_zero

/-- The boundary surface of the handlebody of genus one is a torus. -/
theorem frontier_handlebody_one_homeomorph_torus :
    Nonempty (frontier (handlebody 1) ≃ₜ Circle × Circle) :=
  nonempty_homeomorph_frontier_handlebody_one

/-- The boundary surface of the handlebody of genus `g` is the closed surface of genus `g`: it is
homeomorphic to the standard closed surface `Surface.standard g`. -/
theorem frontier_handlebody_homeomorph_standard (g : ℕ) :
    Nonempty (frontier (handlebody g) ≃ₜ Surface.standard g) :=
  nonempty_homeomorph_frontier_handlebody_standard g

/-- The boundary surface of the handlebody of genus `g` is a closed orientable surface of genus
`g`, with no boundary circles and no punctures. -/
theorem frontier_handlebody_isOfType (g : ℕ) :
    Surface.IsOfType (frontier (handlebody g)) g 0 0 :=
  isOfType_frontier_handlebody g

/-- The genus of a handlebody is read off from its boundary surface: the boundary surfaces of the
handlebodies of genus `g` and `g'` are homeomorphic exactly when `g = g'`. -/
theorem frontier_handlebody_homeomorph_iff (g g' : ℕ) :
    Nonempty (frontier (handlebody g) ≃ₜ frontier (handlebody g')) ↔ g = g' := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨f⟩ := nonempty_homeomorph_frontier_handlebody_standard g
    obtain ⟨f'⟩ := nonempty_homeomorph_frontier_handlebody_standard g'
    exact Surface.eq_of_homeomorph_standard ((f.symm.trans e).trans f')
  · rintro rfl
    exact ⟨Homeomorph.refl _⟩

/-- The three-sphere is, for every `g`, the union of two handlebodies of genus `g` which meet in
a copy of the boundary surface of the standard handlebody. -/
theorem handlebody_union_sphere (g : ℕ) :
    ∃ H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), H₁ ∪ H₂ = univ ∧
      Nonempty (H₁ ≃ₜ handlebody g) ∧ Nonempty (H₂ ≃ₜ handlebody g) ∧
      Nonempty ((H₁ ∩ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ≃ₜ
        frontier (handlebody g)) :=
  exists_handlebody_union_sphere g

/-- The standard handlebody of genus `g` is a three-manifold with boundary: each of its points has
an open neighbourhood homeomorphic to an open subset of the closed half-space. -/
theorem handlebody_halfSpaceChart (g : ℕ) (x : handlebody g) :
    ∃ Φ : OpenPartialHomeomorph (handlebody g) (EuclideanHalfSpace 3), x ∈ Φ.source :=
  exists_handlebody_halfSpaceChart g x

/-- The boundary surface does not depend on the way the handlebody lies in `ℂ × ℝ`: the frontier
of the standard handlebody is its boundary as a three-manifold with boundary, the set of the
points that some chart into the closed half-space sends to the bounding plane. -/
theorem handlebody_boundary (g : ℕ) :
    TopManifold.boundary 3 (handlebody g) =
      {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} :=
  boundary_handlebody g

/-- Every homeomorphism between two standard handlebodies carries the boundary surface onto the
boundary surface. -/
theorem handlebody_homeomorph_frontier {g g' : ℕ} (e : handlebody g ≃ₜ handlebody g')
    (x : handlebody g) :
    (e x : ℂ × ℝ) ∈ frontier (handlebody g') ↔ (x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  rw [← mem_boundary_iff_of_homeomorph_handlebody e, boundary_handlebody]
  rfl

end Topology

section NonExamples

/-- The handlebody of genus zero is contractible, and no handlebody of positive genus is: the
genus zero is recognised by the homeomorphism type. -/
theorem handlebody_contractibleSpace_iff (g : ℕ) : ContractibleSpace (handlebody g) ↔ g = 0 := by
  constructor
  · intro h
    by_contra hg
    exact not_contractibleSpace_handlebody (Nat.pos_of_ne_zero hg) h
  · rintro rfl
    exact contractibleSpace_handlebody_zero

/-- The solid torus is not a handlebody of genus zero, and the closed three-ball is not a
handlebody of positive genus. -/
theorem handlebody_homeomorph_zero_iff (g : ℕ) :
    Nonempty (handlebody g ≃ₜ handlebody 0) ↔ g = 0 := by
  constructor
  · rintro ⟨e⟩
    exact eq_zero_of_homeomorph_handlebody_zero e
  · rintro rfl
    exact ⟨Homeomorph.refl _⟩

/-- The genus of a handlebody is an invariant of its homeomorphism type: the standard handlebodies
of genus `g` and `g'` are homeomorphic exactly when `g = g'`. A homeomorphism between them carries
the boundary surface onto the boundary surface, and the boundary surfaces tell the genus. -/
theorem handlebody_homeomorph_iff (g g' : ℕ) :
    Nonempty (handlebody g ≃ₜ handlebody g') ↔ g = g' := by
  constructor
  · rintro ⟨e⟩
    have key : ∀ n : ℕ,
        Subtype.val '' {x : handlebody n | (x : ℂ × ℝ) ∈ frontier (handlebody n)} =
          frontier (handlebody n) := by
      intro n
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hp
        exact ⟨⟨p, (isCompact_handlebody n).isClosed.frontier_subset hp⟩, hp, rfl⟩
    have himg : e '' {x : handlebody g | (x : ℂ × ℝ) ∈ frontier (handlebody g)} =
        {x : handlebody g' | (x : ℂ × ℝ) ∈ frontier (handlebody g')} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (handlebody_homeomorph_frontier e x).2 hx
      · intro hy
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        have h := handlebody_homeomorph_frontier e (e.symm y)
        rw [e.apply_symm_apply] at h
        exact h.1 hy
    exact (frontier_handlebody_homeomorph_iff g g').1
      ⟨((Homeomorph.setCongr (key g)).symm.trans
        (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
          ((e.image _).trans ((Homeomorph.setCongr himg).trans
            ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
              (Homeomorph.setCongr (key g')))))⟩
  · rintro rfl
    exact ⟨Homeomorph.refl _⟩

/-- The closed three-ball is not a solid torus. -/
theorem closedBall_not_homeomorph_handlebody_one :
    IsEmpty (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ handlebody 1) := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, by simp⟩
  exact isEmpty_homeomorph_handlebody_of_contractibleSpace one_pos

/-- Three-space is not a handlebody: handlebodies are compact. -/
theorem space_not_homeomorph_handlebody (g : ℕ) : IsEmpty ((ℂ × ℝ) ≃ₜ handlebody g) := by
  refine ⟨fun e => ?_⟩
  have h1 : CompactSpace (handlebody g) := isCompact_iff_compactSpace.1 (isCompact_handlebody g)
  have h2 : CompactSpace (ℂ × ℝ) := e.symm.compactSpace
  have h3 : CompactSpace ℝ := (Prod.snd_surjective (α := ℂ)).compactSpace continuous_snd
  exact not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) h3

end NonExamples

end Manifold3
