/-
Tubes about tilted discs across a solid cylinder, and facts on planes and spheres, for the tests.
-/
import Canon.Lemmas.StandardForms.CassonGordon.RoundedCylinder
import Canon.Manifold3.Irreducible

/-!
# Tilted discs and simple components

* `StandardForms.CassonGordon.RoundedCylinder.shearTube a h`: space as a tube about the graph of
  `z ↦ a * z.re + h` over the disc.
* `StandardForms.CassonGordon.RoundedCylinder.not_boundsBall_self`: a sphere bounds no ball in
  itself.
* `StandardForms.CassonGordon.RoundedCylinder.not_nonempty_homeomorph_sphere`.
-/

namespace StandardForms.CassonGordon.RoundedCylinder

open Set Metric Topology Manifold3.WeakReducibilityTest
open scoped Manifold ContDiff

/-- Space as a tube about a tilted disc across the vertical cylinder. -/
noncomputable def shearTube (a h : ℝ) : PartialDiffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) E3 ∞ where
  toFun p := spaceTube (p.1, p.2 + a * p.1.re + h)
  invFun q := (shadow 0 q, q 2 - a * q 0 - h)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    simp [spaceTube, shadow, Complex.re_add_im]
    ext <;> simp
    ring
  right_inv' q _ := by
    ext i
    fin_cases i <;> simp [spaceTube, shadow]
    ring
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := by
    refine ContMDiff.contMDiffOn ((contMDiffOn_univ.1 spaceTube.contMDiffOn_toFun).comp ?_)
    exact contMDiff_iff_contDiff.2 (contDiff_fst.prodMk ((contDiff_snd.add (contDiff_const.mul
      (Complex.reCLM.contDiff.comp contDiff_fst))).add contDiff_const))
  contMDiffOn_invFun := by
    refine (contMDiff_iff_contDiff.2 ?_).contMDiffOn
    refine ContDiff.prodMk ?_ (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).sub contDiff_const)
    unfold shadow
    exact ((Complex.ofRealCLM.contDiff.comp (((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 3)).contDiff).sub contDiff_const))).add ((Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff).mul contDiff_const)

/-- A sphere bounds no ball in itself. -/
theorem not_boundsBall_self :
    ¬ Manifold3.BoundsBall (M := ↥(sphere (0 : E3) 1)) (Subtype.val ⁻¹' sphere (0 : E3) 1) := by
  rintro ⟨f, hf, -, himg⟩
  have hmem : f ⟨0, by simp⟩ ∈ Subtype.val ⁻¹' sphere (0 : E3) 1 := (f ⟨0, by simp⟩).2
  rw [← himg] at hmem
  obtain ⟨y, hy, he⟩ := hmem
  obtain rfl := hf.injective he
  simp at hy

/-- A horizontal plane is connected. -/
theorem isPreconnected_plane (c : ℝ) : IsPreconnected {q : E3 | q 2 = c} :=
  (convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isLinear c).isPreconnected

/-- A set containing a horizontal plane is not compact, so no sphere. -/
theorem not_nonempty_homeomorph_sphere {S : Set E3} (c : ℝ) (hS : {q : E3 | q 2 = c} ⊆ S) :
    ¬ Nonempty (S ≃ₜ sphere (0 : E3) 1) := by
  rintro ⟨φ⟩
  have hK : IsCompact S := isCompact_iff_compactSpace.2 φ.symm.compactSpace
  obtain ⟨C, hC⟩ := hK.isBounded.subset_closedBall 0
  have hq := hS (show !₂[|C| + 1, 0, c] ∈ {q : E3 | q 2 = c} by simp)
  have h1 := (abs_le.1 ((PiLp.norm_apply_le (!₂[|C| + 1, 0, c] : E3) 0).trans
    (mem_closedBall_zero_iff.1 (hC hq)))).2
  simp at h1
  linarith [le_abs_self C]

/-- The common boundary of the ball with the half-space above height `3`, and the rest. -/
theorem ball_halfSpace_inter :
    (closedBall (0 : E3) 1 ∪ {q : E3 | 3 ≤ q 2}) ∩ {q : E3 | 1 ≤ ‖q‖ ∧ q 2 ≤ 3} =
      sphere 0 1 ∪ {q : E3 | q 2 = 3} := by
  ext q
  have hq : q 2 ≤ ‖q‖ := (le_abs_self _).trans (PiLp.norm_apply_le q 2)
  simp only [mem_inter_iff, mem_union, mem_closedBall_zero_iff, mem_ofPred_eq,
    mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨h | h, h1, h2⟩
    · exact Or.inl (le_antisymm h h1)
    · exact Or.inr (le_antisymm h2 h)
  · rintro (h | h)
    · exact ⟨Or.inl h.le, h.ge, by linarith⟩
    · exact ⟨Or.inr h.ge, by linarith, h.le⟩

end StandardForms.CassonGordon.RoundedCylinder
