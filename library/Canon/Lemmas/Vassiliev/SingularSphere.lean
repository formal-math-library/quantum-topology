/-
Complete resolutions of singular links of the 3-sphere come from Euclidean 3-space.
-/
import Canon.Lemmas.Vassiliev.UnfoldingMap
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Resolutions in the 3-sphere come from `ℝ³`

A complete resolution of a singular link of the 3-sphere `S³ = ℝ³ ∪ {∞}` is, corner by corner,
isotopic to the image of a complete resolution of a singular link of `ℝ³`
(`Vassiliev.exists_resolution_toSphere`).  So the alternating sums that define the Vassiliev
invariants of links of the sphere are alternating sums over complete resolutions in `ℝ³`.

The proof moves a whole unfolding of the singular link off a point.  The image of the singular
link misses a point `q` of the sphere; the members of the unfolding with small parameters still
miss `q`; the parameters are squeezed into that range by a change of coordinates, which moves each
corner through links only; a rotation carries `q` to the pole of the stereographic projection;
and the rotated unfolding is projected to `ℝ³`.
-/

open scoped Manifold ContDiff EuclideanSpace
open Metric

namespace Vassiliev

open Knot MarkedSingularLink

/-- For `η > 0` there is a smooth function on the line with values in `[-η, η]` that vanishes at
`0` only, has derivative `η` at `0`, and is positive at `1` and negative at `-1`: the function
`s ↦ η s / (1 + s²)`. -/
theorem exists_contDiff_forall_abs_le {η : ℝ} (hη : 0 < η) :
    ∃ ϑ : ℝ → ℝ, ContDiff ℝ ∞ ϑ ∧ (∀ s, ϑ s = 0 ↔ s = 0) ∧ HasDerivAt ϑ η 0 ∧
      (∀ s, |ϑ s| ≤ η) ∧ 0 < ϑ 1 ∧ ϑ (-1) < 0 := by
  have hpos : ∀ s : ℝ, (0 : ℝ) < 1 + s ^ 2 := fun s => by positivity
  refine ⟨fun s => η * (s / (1 + s ^ 2)), ?_, fun s => ?_, ?_, fun s => ?_, ?_, ?_⟩
  · exact contDiff_const.mul
      (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun s => (hpos s).ne')
  · simp [hη.ne', (hpos s).ne']
  · have h := ((hasDerivAt_id' (0 : ℝ)).div (((hasDerivAt_id' (0 : ℝ)).pow 2).const_add 1)
      (by norm_num)).const_mul η
    simpa using h
  · have h1 : |s / (1 + s ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (hpos s), div_le_one (hpos s)]
      nlinarith [sq_abs s, sq_nonneg (|s| - 1), abs_nonneg s]
    show |η * (s / (1 + s ^ 2))| ≤ η
    rw [abs_mul, abs_of_pos hη]
    exact mul_le_of_le_one_right hη.le h1
  · show 0 < η * (1 / (1 + 1 ^ 2))
    positivity
  · show η * (-1 / (1 + (-1) ^ 2)) < 0
    norm_num
    exact hη

/-- **Resolutions in the 3-sphere come from `ℝ³`.**  Every complete resolution `T` of a
singular link of the 3-sphere is, corner by corner, isotopic to the image of a complete
resolution of a singular link of `ℝ³`. -/
theorem exists_resolution_toSphere {n k : ℕ}
    (K : MarkedSingularLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n k)
    (T : (Fin k → Bool) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (hT : K.IsUnsignedResolution T) :
    ∃ (K' : MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n k)
      (T' : (Fin k → Bool) → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      K'.IsUnsignedResolution T' ∧ ∀ ε, (T ε).IsotopicB (T' ε).toSphere := by
  obtain ⟨F, hF, hTF⟩ := hT
  -- a point `q` of the sphere off the singular link, near the pole
  have hKc : ∀ i, ContDiff ℝ 1 fun t => (K i t : EuclideanSpace ℝ (Fin 4)) := fun i =>
    (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4))
      (n := 3)).comp (K.contMDiff i))).of_le
      (by simp)
  obtain ⟨p, hp1, hpN, hp⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun i t => (K i t : EuclideanSpace ℝ (Fin 4))) hKc
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)
    (x := (spherePole : EuclideanSpace ℝ (Fin 4))) (by simp) one_pos
  have hpN' : p ≠ -(spherePole : EuclideanSpace ℝ (Fin 4)) := by
    rintro rfl
    rw [dist_eq_norm, ← neg_add', norm_neg,
      ← two_smul ℝ (spherePole : EuclideanSpace ℝ (Fin 4)), norm_smul] at hpN
    simp at hpN
  obtain ⟨q, hqp⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (q : EuclideanSpace ℝ (Fin 4)) = p := ⟨⟨p, by simp [hp1]⟩, rfl⟩
  have hKq : ∀ i t, K i t ≠ q := fun i t h => hp i ⟨t, (congrArg Subtype.val h).trans hqp⟩
  -- squeeze the parameters of the unfolding so that all its members miss `q`
  obtain ⟨η, hη, hFq⟩ := hF.exists_forall_abs_le_ne hKq
  obtain ⟨ϑ, hϑ, hϑ0, hϑd, hϑle, hϑ1, hϑ1'⟩ := exists_contDiff_forall_abs_le hη
  have hF' : K.IsUnfolding fun u => F fun j => ϑ (u j) := hF.comp_coord hϑ hϑ0 hη.ne' hϑd
  have hF'q : ∀ (u : Fin k → ℝ) i t, F (fun j => ϑ (u j)) i t ≠ q := fun u =>
    hFq _ fun j => hϑle (u j)
  -- a path of rotations from the identity to a rotation `R 1` that carries `q` to the pole
  obtain ⟨R, hR0, hR1, hRs, -, -⟩ := InnerProductGeometry.exists_rotation_path
    (N := (spherePole : EuclideanSpace ℝ (Fin 4))) (p := p) (by simp) hp1 hpN'
  have hA : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ≠ q →
      Manifold.sphereEquiv (R 1) y ∈
        ({spherePole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    intro y hy h
    apply hy
    have h' : R 1 (y : EuclideanSpace ℝ (Fin 4)) = (spherePole : EuclideanSpace ℝ (Fin 4)) :=
      congrArg Subtype.val h
    rw [← hR1, ← hqp] at h'
    exact Subtype.ext ((R 1).injective h')
  -- the rotated unfolding
  have hF₁ := hF'.map (Manifold.sphereEquiv (R 1))
    ((Manifold.contMDiff_sphereEquiv (n := 3) (R 1)).of_le le_top)
    (Manifold.sphereEquiv (R 1)).injective (Link.injective_mfderiv_sphereEquiv (R 1))
  -- the stereographic projection of the rotated unfolding
  have hσinj : Set.InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
      {spherePole}ᶜ := fun x hx y hy hxy => by
    rw [← stereoInv_stereoProj_of_ne_spherePole hx, ← stereoInv_stereoProj_of_ne_spherePole hy]
    exact congrArg stereoInv hxy
  have hσd := Link.injective_mfderiv_of_rightInverse contMDiff_stereoInv
    contMDiffOn_stereoProj_coe fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
  have hF₂ := hF₁.mapOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
    isOpen_compl_singleton contMDiffOn_stereoProj_coe hσinj hσd (fun i t => hA _ (hKq i t))
    (fun u i t => hA _ (hF'q u i t))
  refine ⟨_, fun ε => hF₂.link _ (IsUnfolding.corner_ne_zero ε), hF₂.isUnsignedResolution,
    fun ε => ?_⟩
  -- the corner of the unfolding is isotopic to the corner of the squeezed unfolding
  have h1 : T ε = hF.link _ (IsUnfolding.corner_ne_zero ε) :=
    Link.ext fun i t => hTF ε i t
  have hne : ∀ j, ϑ (if ε j then (1 : ℝ) else -1) ≠ 0 := fun j => by
    rw [Ne, hϑ0]
    exact IsUnfolding.corner_ne_zero ε j
  have h2 : (hF.link _ (IsUnfolding.corner_ne_zero ε)).IsotopicB
      (hF.link (fun j => ϑ (if ε j then 1 else -1)) hne) :=
    hF.isotopic_link _ _ fun j => by
      split_ifs
      · simpa using hϑ1
      · linarith
  have h3 : hF.link (fun j => ϑ (if ε j then 1 else -1)) hne =
      hF'.link _ (IsUnfolding.corner_ne_zero ε) :=
    Link.ext fun i t => rfl
  -- the squeezed corner is isotopic to its rotated copy, which comes from `ℝ³`
  have h4 : (hF'.link _ (IsUnfolding.corner_ne_zero ε)).IsotopicB
      ((hF'.link _ (IsUnfolding.corner_ne_zero ε)).rotate (R 1)) := by
    have hfam : Link.IsSmoothFamily fun u =>
        (hF'.link _ (IsUnfolding.corner_ne_zero ε)).rotate (R u) :=
      (Link.isSmoothFamily_const _).rotate hRs
    have h := Link.isotopic_of_isSmoothFamily hfam 0 1
    simp only [hR0, Link.rotate_refl] at h
    exact h
  have h5 : (hF'.link _ (IsUnfolding.corner_ne_zero ε)).rotate (R 1) =
      (hF₂.link _ (IsUnfolding.corner_ne_zero ε)).toSphere :=
    Link.ext fun i t => (stereoInv_stereoProj_of_ne_spherePole (hA _ (hF'q _ i t))).symm
  rw [h1, ← h5, ← h3]
  exact h2.trans (h3 ▸ h4)

end Vassiliev
