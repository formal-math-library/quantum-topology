/-
The identification of peripheral classes by a 0–2 move in singular homology.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.CrushFlux
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Lemmas.ThreeDIndex.Moves.Proofs.Displacement
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.Homeomorph

/-!
# A 0–2 move and the homology of the boundary

The homeomorphism of a 0–2 move is the inclusion of the old tetrahedra up to a deformation that
presses the two new tetrahedra flat.  Such a deformation changes a map of the boundary to the
circle by a function only, so cycles that agree on the old truncation triangles have the same
coordinates in the homology of the boundary tori.  Hence the move identifies a peripheral class
with its image under the homeomorphism, and with no other class.

## Main result

* `TuraevViro.GluedTetrahedra.ZeroTwoMove.exists_homeomorph_identifies_iff`: the homeomorphism of a
  0–2 move, and the identification as its map on the homology of the boundary.
-/

noncomputable section

open scoped Manifold unitInterval
open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology Set

universe u v

namespace SpineCalculus

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {T T' : GluedTetrahedra M}

/-- A homeomorphism preserves the truncation surface. -/
theorem mem_truncationSurface_of_isHomeomorph {g : M → M} (hg : IsHomeomorph g) {x : M}
    (hx : x ∈ T.truncationSurface) : g x ∈ T.truncationSurface := by
  obtain ⟨t, a, p, ha, hp, rfl⟩ := hx
  rw [truncationSurface_eq_boundary T, ← truncationSurface_eq_boundary (transport T hg.homeomorph)]
  exact ⟨t, a, p, ha, hp, rfl⟩

/-- A crushing preserves the truncation surface. -/
theorem mem_truncationSurface_of_crush (hI : ∀ t a, T.ideal t a) {F : C(I × M, M)}
    (hF : ∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) (r : I) {x : M}
    (hx : x ∈ T.truncationSurface) : F (r, x) ∈ T.truncationSurface := by
  have hS : IsClosed T.truncationSurface := by
    rw [← range_surfaceMap hI]
    exact (isCompact_range (surfaceMap T).continuous).isClosed
  have h : closure (Iio (1 : I)) ⊆ {r | F (r, x) ∈ T.truncationSurface} :=
    closure_minimal (fun r hr => mem_truncationSurface_of_isHomeomorph (hF r hr) hx)
      (hS.preimage (F.continuous.comp (continuous_id.prodMk continuous_const)))
  rw [closure_Iio' ⟨0, zero_lt_one⟩] at h
  exact h unitInterval.le_one'

/-- A 0–2 move identifies peripheral classes as the homology of the boundary does, when a
deformation that keeps the boundary takes the old tetrahedra after the move to those before it. -/
theorem identifies_iff_isImageClass_refl {r : ℕ} (hM : Nonempty (Manifold3.BoundaryTori M r))
    (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) (m : ZeroTwoMove T T') {F : C(I × M, M)}
    (hF0 : ∀ x, F (0, x) = x)
    (hF : ∀ r, ∀ x ∈ T'.truncationSurface, F (r, x) ∈ T'.truncationSurface)
    (hF1 : ∀ (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (T'.ideal (m.keep t).1)), (p' : Fin 4 → ℝ) = p →
        F (1, T'.tetrahedronMap (m.keep t).1 p') = T.tetrahedronMap t p)
    (x : T.PeripheralHomology) (x' : T'.PeripheralHomology) :
    m.Identifies x x' ↔ T.IsImageClass (Homeomorph.refl M) T' x x' := by
  have hS := truncationSurface_eq_boundary T
  have hS' := truncationSurface_eq_boundary T'
  let S := (𝓡∂ 3).boundary M
  have hmem (x : S) (r : I) : F (r, x) ∈ S := by
    have := hF r x (hS' ▸ x.2)
    rwa [hS'] at this
  have himage {x x'} (h : m.Identifies x x') : T.IsImageClass (Homeomorph.refl M) T' x x' := by
    obtain ⟨φ, φ', rfl, rfl, h⟩ := h
    refine isImageClass_refl_of_displacementOn_eq hM hT hT' fun ℓ => ?_
    let H : C(I × S, Circle) := ⟨fun p => ℓ ⟨F (p.1, p.2), hmem p.2 p.1⟩ * (ℓ p.2)⁻¹, by fun_prop⟩
    obtain ⟨δ, hδ⟩ := Circle.exists_lift_of_nullhomotopic
      ⟨fun x => H (1, x), by fun_prop⟩ ⟨1, ⟨{
        toFun := fun p => H (unitInterval.symm p.1, p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun x => by simp
        map_one_left := fun x => by simp [H, hF0] }⟩⟩
    refine ZeroTwo.displacementOn_eq m hT.1 hT'.1 hS hS' (δ := δ) (fun t a x h h' => ?_) h
    rw [hδ]
    refine (mul_left_comm _ _ _).trans ?_
    rw [mul_inv_cancel, mul_one]
    exact congrArg ℓ (Subtype.ext (hF1 t ⟨x.1, trianglePoints_subset_truncated _ _ x.2⟩
      ⟨x.1, trianglePoints_subset_truncated _ _ x.2⟩ rfl))
  refine ⟨himage, fun h => ?_⟩
  obtain ⟨x'', hx'', -⟩ := (m.existsUnique_identifies hT hT').1 x
  rwa [(existsUnique_isImageClass hM (Homeomorph.refl M) hT hT' x).unique h (himage hx'')]

end SpineCalculus

namespace TuraevViro.GluedTetrahedra.ZeroTwoMove

open SpineCalculus

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {N : Type v} [TopologicalSpace N]
  {T' : GluedTetrahedra N}

/-- A 0–2 move from the image of a triangulation under a homeomorphism. -/
def transport (m : ZeroTwoMove T T') (f : M ≃ₜ N) :
    ZeroTwoMove (SpineCalculus.transport T f) T' where
  pillow := m.pillow
  pillow_injective := m.pillow_injective
  keep := m.keep
  label := m.label
  outerSide := m.outerSide
  outerMap := m.outerMap
  outerMap_apex := m.outerMap_apex
  faces_ne := m.faces_ne
  common_ends := m.common_ends
  split := m.split
  glue_inner := m.glue_inner
  glue_first := m.glue_first
  glue_second := m.glue_second
  glue_keep := m.glue_keep
  ideal_keep := m.ideal_keep

variable [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {r : ℕ}
  (hN : Nonempty (Manifold3.BoundaryTori N r)) (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
  (m : ZeroTwoMove T T') {f : M ≃ₜ N}
include hN hT hT'

/-- If the triangulation after a 0–2 move crushes to the image under `f` of that before it, then the
move identifies a peripheral class with its image under `f` in the homology of the boundary. -/
theorem identifies_iff_isImageClass
    (hf : CrushesTo T' (SpineCalculus.transport T f) fun t => (m.keep t).1)
    (x : T.PeripheralHomology) (x' : T'.PeripheralHomology) :
    m.Identifies x x' ↔ T.IsImageClass f T' x x' := by
  obtain ⟨F, hF0, hF, hF1⟩ := hf
  exact identifies_iff_isImageClass_refl hN (T := SpineCalculus.transport T f) hT hT'
    (m.transport f) hF0 (fun r _ => mem_truncationSurface_of_crush hT'.1 hF r) hF1 x x'

/-- **The identification of peripheral classes by a 0–2 move is that of its homeomorphism**: there
is a homeomorphism `f` that is the inclusion of the old tetrahedra up to a deformation `F` pressing
the new space onto itself, and the move identifies `x'` with `x` exactly when `x'` is the image of
`x` under `f` in the homology of the boundary. -/
theorem exists_homeomorph_identifies_iff :
    ∃ f : M ≃ₜ N, (∃ F : C(I × N, N), (∀ x, F (0, x) = x) ∧
        (∀ r : I, r < 1 → IsHomeomorph fun x => F (r, x)) ∧
        ∀ (t : T.Tet) (p : TuraevViro.truncatedTetrahedron (T.ideal t))
          (p' : TuraevViro.truncatedTetrahedron (T'.ideal (m.keep t).1)), (p' : Fin 4 → ℝ) = p →
            F (1, T'.tetrahedronMap (m.keep t).1 p') = f (T.tetrahedronMap t p)) ∧
      ∀ x x', m.Identifies x x' ↔ T.IsImageClass f T' x x' := by
  obtain ⟨f, F, hF0, hF, hF1⟩ := Pillow.exists_homeomorph_crushesTo m hT.1 fun t b c h e =>
    hT'.not_hasReversedEdge ⟨t, b, c, h, e⟩
  have h : CrushesTo T' (SpineCalculus.transport T f) fun t => (m.keep t).1 :=
    ⟨⟨fun p => f (F (p.1, f.symm p.2)), by fun_prop⟩, fun x => by simp [hF0],
      fun r hr => f.isHomeomorph.comp ((hF r hr).comp f.symm.isHomeomorph),
      fun t p p' e => congrArg f (hF1 t p p' e)⟩
  exact ⟨f, h, m.identifies_iff_isImageClass hN hT hT' h⟩

end TuraevViro.GluedTetrahedra.ZeroTwoMove

end
