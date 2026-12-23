import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.AtlasCalculus
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Tracking

/-!
# The mark of a crossing of a moving link in any coordinates

Whether the corner at a crossing of a moving link is marked may be read in the coordinates of any
open set of the atlas that contains the crossing.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable (G : SurfaceFamily A)

/-- The plane coordinates of a moving component are smooth where it lies over their open set. -/
lemma contDiffAt_plane {b : F} {i : Fin G.numComponents} {z : ℝ × ℝ}
    (hz : G.shadow i z ∈ A.base b) : ContDiffAt ℝ ∞ (G.plane b i) z := by
  have he : G.shadow i z ∈ (chartAt H b).source := by
    rw [← extChartAt_source I]
    exact A.base_subset b hz
  exact contMDiffAt_iff_contDiffAt.1 ((A.model : E →L[ℝ] ℝ × ℝ).contMDiff.contMDiffAt.comp z
    ((contMDiffAt_extChartAt' he).comp z (G.contMDiff_shadow i).contMDiffAt))

/-- The velocity in plane coordinates is the image of the velocity on the surface. -/
lemma partialParam_plane {b : F} {τ : ℝ} {a : Fin G.numComponents × ℝ}
    (ha : G.shadow a.1 (τ, a.2) ∈ A.base b) :
    partialParam (G.plane b a.1) (τ, a.2) =
      A.coordDiff b (G.shadow a.1 (τ, a.2)) (G.velocity τ a) := by
  rw [velocity, A.coordDiff_velocity (γ := fun u => G.shadow a.1 (τ, u))
    (((G.contMDiff_shadow a.1).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) _) ha]
  exact (hasDerivAt_param ((G.contDiffAt_plane ha).differentiableAt (by simp))).deriv.symm

/-- A corner is marked exactly when, in coordinates of any open set round the crossing, the
cross product of the velocities and the difference of the heights have one sign. -/
theorem isMarkedAt_iff {τ : ℝ} {a c : Fin G.numComponents × ℝ} (hm : G.IsMeeting τ a c) {b : F}
    (hb : G.shadow a.1 (τ, a.2) ∈ A.base b) :
    G.IsMarkedAt τ a c ↔
      0 < Link.planeCross (partialParam (G.plane b a.1) (τ, a.2))
          (partialParam (G.plane b c.1) (τ, c.2)) *
        (G.height b a.1 (τ, a.2) - G.height b c.1 (τ, c.2)) := by
  set x := G.shadow a.1 (τ, a.2)
  have key : ∀ β, x ∈ A.base β →
      (0 < Link.planeCross (partialParam (G.plane β a.1) (τ, a.2))
          (partialParam (G.plane β c.1) (τ, c.2)) *
        (G.height β a.1 (τ, a.2) - G.height β c.1 (τ, c.2)) ↔
      0 < A.orientedHeight β (G.velocity τ a) (G.velocity τ c) (G.curve a.1 (τ, a.2)) -
        A.orientedHeight β (G.velocity τ a) (G.velocity τ c) (G.curve c.1 (τ, c.2))) :=
    fun β hβ => by
    rw [G.partialParam_plane hβ, G.partialParam_plane (hm.1 ▸ hβ), FibreAtlas.orientedHeight,
      FibreAtlas.orientedHeight, show p (G.curve a.1 (τ, a.2)) = x from rfl,
      show p (G.curve c.1 (τ, c.2)) = x from hm.1.symm, ← hm.1, ← mul_sub]
    unfold FibreAtlas.coordCross height
    rcases lt_trichotomy (Link.planeCross (A.coordDiff β x (G.velocity τ a))
      (A.coordDiff β x (G.velocity τ c))) 0 with h | h | h
    · rw [sign_neg h, SignType.coe_neg_one, mul_pos_iff]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, h'⟩) <;> linarith
      · exact fun h' => Or.inr ⟨h, by linarith⟩
    · rw [h]
      simp
    · rw [sign_pos h, SignType.coe_one, one_mul]
      exact mul_pos_iff_of_pos_left h
  have hc : p (G.curve c.1 (τ, c.2)) = x := hm.1.symm
  rw [IsMarkedAt, and_iff_right hm, key x (A.mem_base x), key b hb,
    A.orientedHeight_eq (b := b) (b' := x) hb (A.mem_base x),
    A.orientedHeight_eq (b := b) (b' := x) (y := G.curve c.1 (τ, c.2))
      (hc ▸ hb) (hc ▸ A.mem_base x)]

end SurfaceFamily

end Canon
