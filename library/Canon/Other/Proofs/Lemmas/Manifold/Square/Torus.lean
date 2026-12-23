import Canon.Other.Proofs.Lemmas.Manifold.Surface.Orientation
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The square torus

The torus `(ℝ/ℤ)²`, covered by the plane in the coordinates in which the square with corners
`1, i, -1, -i` is a fundamental domain, and oriented by the local inverses of the covering.
-/

open Set Metric Filter Topology

noncomputable section

namespace Canon.SquareTorus

/-- The torus. -/
abbrev Space : Type :=
  AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The coordinates of the plane in which the square with corners `1, i, -1, -i` is the unit
square centred at the origin. -/
def coords : ℂ ≃ₜ ℝ × ℝ where
  toFun w := ((w.re + w.im) / 2, (w.im - w.re) / 2)
  invFun p := ⟨p.1 - p.2, p.1 + p.2⟩
  left_inv w := Complex.ext (by ring) (by ring)
  right_inv p := Prod.ext (by ring) (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have : (fun p : ℝ × ℝ => (⟨p.1 - p.2, p.1 + p.2⟩ : ℂ)) =
        Complex.equivRealProdCLM.symm ∘ fun p => (p.1 - p.2, p.1 + p.2) := by
      funext p
      apply Complex.ext <;> simp
    rw [this]
    fun_prop

/-- The covering of the torus by the plane. -/
def proj (w : ℂ) : Space :=
  (((coords w).1 : AddCircle (1 : ℝ)), ((coords w).2 : AddCircle (1 : ℝ)))

theorem continuous_proj : Continuous proj :=
  ((AddCircle.continuous_mk' 1).comp (continuous_fst.comp coords.continuous)).prodMk
    ((AddCircle.continuous_mk' 1).comp (continuous_snd.comp coords.continuous))

/-- Numbers less than one apart are equal when they agree modulo one. -/
theorem eq_of_coe_eq {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = y) (hxy : |x - y| < 1) : x = y := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1
    (show ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  rw [zsmul_one] at hn
  rw [← hn, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hxy
  rw [hxy, Int.cast_zero] at hn
  linarith

theorem eq_of_proj_eq {z w : ℂ} (h : proj z = proj w)
    (h₁ : |(coords z).1 - (coords w).1| < 1) (h₂ : |(coords z).2 - (coords w).2| < 1) : z = w :=
  coords.injective <| Prod.ext (eq_of_coe_eq (congrArg Prod.fst h) h₁)
    (eq_of_coe_eq (congrArg Prod.snd h) h₂)

/-- A continuous map that commutes with the covering is a translation near each point, so it
preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_lift {g : ℂ → ℂ} {p : ℂ} (hc : ContinuousAt g p)
    (h : ∀ᶠ w in 𝓝 p, proj (g w) = proj w) : IsPlaneOrientationPreservingAt g p := by
  refine (isPlaneOrientationPreservingAt_affine one_ne_zero (g p - p) p).congr ?_
  have hd : ContinuousAt (fun w => coords (g w) - coords w) p :=
    (coords.continuous.continuousAt.comp hc).sub coords.continuous.continuousAt
  filter_upwards [h, hd.preimage_mem_nhds (ball_mem_nhds _ one_pos)] with w hw hwd
  rw [mem_preimage, mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwd
  have hp := h.self_of_nhds
  have e₁ : (coords (g w) - coords w).1 = (coords (g p) - coords p).1 := by
    refine eq_of_coe_eq ?_ hwd.1
    simp only [Prod.fst_sub, AddCircle.coe_sub]
    exact ((sub_eq_zero.2 (congrArg Prod.fst hw)).trans (sub_eq_zero.2 (congrArg Prod.fst hp)).symm)
  have e₂ : (coords (g w) - coords w).2 = (coords (g p) - coords p).2 := by
    refine eq_of_coe_eq ?_ hwd.2
    simp only [Prod.snd_sub, AddCircle.coe_sub]
    exact ((sub_eq_zero.2 (congrArg Prod.snd hw)).trans (sub_eq_zero.2 (congrArg Prod.snd hp)).symm)
  simp only [coords, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Prod.fst_sub,
    Prod.snd_sub] at e₁ e₂
  apply Complex.ext <;> simp <;> linarith

/-- The torus oriented by the local inverses of the covering. -/
def orientation : SurfaceOrientation Space where
  charts := {e | ∀ x ∈ e.source, proj (e x) = x}
  exists_chart := by
    rintro ⟨x, y⟩ -
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
    let P := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)
    let Q := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (b - 1 / 2)
    refine ⟨(coords.toOpenPartialHomeomorph.trans (P.prod Q)).symm, fun z hz => ?_, ?_⟩
    · exact (coords.toOpenPartialHomeomorph.trans (P.prod Q)).right_inv hz
    · have h := (coords.toOpenPartialHomeomorph.trans (P.prod Q)).map_source
        (x := coords.symm (a, b)) (by simp [P, Q]; constructor <;> linarith)
      simpa [P, Q] using h
  compatible := by
    intro e he e' he' x hx
    have h₁ : ∀ᶠ w in 𝓝 (e x), w ∈ e.target ∧ e.symm w ∈ e'.source :=
      (e.open_target.eventually_mem (e.map_source hx.1)).and
        ((e.continuousAt_symm (e.map_source hx.1)).eventually
          (e'.open_source.eventually_mem (by rw [e.left_inv hx.1]; exact hx.2)))
    refine isPlaneOrientationPreservingAt_lift (ContinuousAt.comp
      (by rw [e.left_inv hx.1]; exact e'.continuousAt hx.2)
      (e.continuousAt_symm (e.map_source hx.1))) (h₁.mono fun w hw => ?_)
    calc proj (e' (e.symm w)) = e.symm w := he' _ hw.2
      _ = proj (e (e.symm w)) := (he _ (e.map_target hw.1)).symm
      _ = proj w := by rw [e.right_inv hw.1]

theorem mem_manifoldInterior (x : Space) : x ∈ manifoldInterior 2 Space := by
  obtain ⟨x, y⟩ := x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  let P := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a - 1 / 2)
  let Q := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (b - 1 / 2)
  let F := coords.toOpenPartialHomeomorph.trans (P.prod Q)
  refine ⟨F.symm.trans (Complex.orthonormalBasisOneI.repr).toHomeomorph.toOpenPartialHomeomorph,
    ?_, mem_univ _⟩
  simpa [F, P, Q] using F.map_source (x := coords.symm (a, b))
    (by simp [F, P, Q]; constructor <;> linarith)

/-- The torus is a closed surface. -/
theorem isClosedTopologicalManifold : IsClosedTopologicalManifold 2 Space where
  compactSpace := inferInstance
  t2Space := inferInstance
  secondCountable := inferInstance
  interior_eq_univ := eq_univ_of_forall mem_manifoldInterior

/-- The covering is positive. -/
theorem isPositiveAt_proj (p : ℂ) : orientation.IsPositiveAt proj p :=
  ⟨mem_manifoldInterior _, continuous_proj.continuousAt, fun e he hp =>
    isPlaneOrientationPreservingAt_lift
      ((e.continuousAt hp).comp continuous_proj.continuousAt)
      ((continuous_proj.continuousAt.eventually (e.open_source.eventually_mem hp)).mono
        fun _ hw => he _ hw)⟩

end Canon.SquareTorus

end
