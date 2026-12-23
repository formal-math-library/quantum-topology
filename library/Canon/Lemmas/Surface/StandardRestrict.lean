/-
Restriction to the standard surface of maps of three-space that preserve it.
-/
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Surface.MappingClassGroup

/-!
# Restricting maps of three-space to the standard surface

Two maps `F`, `F'` of `ℝ³` which preserve the standard surface of genus `g`, are inverse to each
other on it and smooth at its points, restrict to a homeomorphism
`Surface.standardRestrict` of the surface, smooth with smooth inverse.  If moreover `F` fixes
every point outside a closed set that misses a point of the surface, the restriction preserves
the orientation of the surface (which is connected), and so lies in the group
`Surface.diffeoGroup` of orientation-preserving diffeomorphisms.  This is how Dehn twists of the
standard surface are obtained from explicit maps of `ℝ³`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable (g : ℕ) (F F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
  (hF : MapsTo F (standard g) (standard g)) (hF' : MapsTo F' (standard g) (standard g))
  (hl : LeftInvOn F' F (standard g)) (hr : RightInvOn F' F (standard g))
  (hs : ∀ q ∈ standard g, ContDiffAt ℝ ∞ F q) (hs' : ∀ q ∈ standard g, ContDiffAt ℝ ∞ F' q)

/-- The homeomorphism of the standard surface induced by a map `F` of `ℝ³` which preserves the
surface, with inverse induced by `F'`, both maps being smooth at the points of the surface. -/
def standardRestrict : standard g ≃ₜ standard g where
  toFun x := ⟨F x, hF x.2⟩
  invFun x := ⟨F' x, hF' x.2⟩
  left_inv x := Subtype.ext (hl x.2)
  right_inv x := Subtype.ext (hr x.2)
  continuous_toFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun x : standard g =>
      ContinuousAt.comp (g := F) (hs x x.2).continuousAt continuous_subtype_val.continuousAt) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun x : standard g =>
      ContinuousAt.comp (g := F') (hs' x x.2).continuousAt
        continuous_subtype_val.continuousAt) _

/-- The restriction is the map `F` on points. -/
@[simp]
theorem standardRestrict_val (x : standard g) :
    (standardRestrict g F F' hF hF' hl hr hs hs' x : EuclideanSpace ℝ (Fin 3)) = F x := rfl

/-- The inverse of the restriction is the map `F'` on points. -/
@[simp]
theorem standardRestrict_symm_val (x : standard g) :
    ((standardRestrict g F F' hF hF' hl hr hs hs').symm x : EuclideanSpace ℝ (Fin 3)) = F' x :=
  rfl

/-- The restriction is smooth. -/
theorem contMDiff_standardRestrict :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (standardRestrict g F F' hF hF' hl hr hs hs') :=
  contMDiff_standard_of_comp_val g fun x =>
    (hs x x.2).contMDiffAt.comp x (contMDiff_standard_val g x)

/-- The inverse of the restriction is smooth. -/
theorem contMDiff_standardRestrict_symm :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (standardRestrict g F F' hF hF' hl hr hs hs').symm :=
  contMDiff_standard_of_comp_val g fun x =>
    (hs' x x.2).contMDiffAt.comp x (contMDiff_standard_val g x)

/-- **Restrictions supported away from a point preserve the orientation.**  If `F` fixes every
point outside a closed set `C` which misses a point of the surface, its restriction to the
standard surface is an orientation-preserving diffeomorphism: a member of
`Surface.diffeoGroup`. -/
theorem standardRestrict_mem_diffeoGroup {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C)
    (hid : ∀ q, q ∉ C → F q = q) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ standard g)
    (hx₀C : x₀ ∉ C) :
    standardRestrict g F F' hF hF' hl hr hs hs' ∈
      diffeoGroup (standardOrientation g) (∅ : Set (standard g)) := by
  have hc : ConnectedSpace (standard g) :=
    isConnected_iff_connectedSpace.1 (StandardModel.isPathConnected_carrier g).isConnected
  let Φ : standard g ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ standard g :=
    { toEquiv := (standardRestrict g F F' hF hF' hl hr hs hs').toEquiv
      contMDiff_toFun := contMDiff_standardRestrict g F F' hF hF' hl hr hs hs'
      contMDiff_invFun := contMDiff_standardRestrict_symm g F F' hF hF' hl hr hs hs' }
  have hpres : (standardOrientation g).Preserves (standardOrientation g) Φ :=
    Manifold.Orientation.preserves_diffeomorph_of_eq_off (by simp) (standardOrientation g) Φ
      isPreconnected_univ (hC.preimage continuous_subtype_val) (subset_univ _)
      (fun x hx => Subtype.ext (hid x hx)) (mem_univ (⟨x₀, hx₀⟩ : standard g)) hx₀C
  refine ⟨⟨⟨contMDiff_standardRestrict g F F' hF hF' hl hr hs hs',
    contMDiff_standardRestrict_symm g F F' hF hF' hl hr hs hs', hpres⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [boundary_standard] at hx
    exact hx.elim
  · exact image_empty _

end Surface
