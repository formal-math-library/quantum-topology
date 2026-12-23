/-
A retraction of a cusped hyperbolic 3-manifold with a boundary plane onto the manifold.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Manifold3.BoundaryPlane

/-!
# Retracting the boundary plane into the cusp

Let `X` be a complete hyperbolic 3-manifold with a cusp `G : S¹ × S¹ × [1, ∞) → X`, and let the
closed half-space be glued to `X` along the copy `Manifold3.cuspChart G` of the upper half-space
inside the cusp, as in `Manifold3.exists_boundary_plane`.

* `Manifold3.exists_continuous_glued_halfSpace`: there is a continuous map of the glued space to
  `X` that is the identity on the points of `X` off the cusp. In the coordinates `(z, t)` of the
  upper half-space it raises the points of height `t < 1 / (1 + |z|²)` to this height.
-/

open Set Topology Function

namespace Manifold3

universe u

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- The map of the upper half-space that raises the point `(z, t)` to the height
`1 / (1 + |z|²)` if it lies below it. -/
noncomputable def raise (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk p.z (max p.t (1 / (1 + ‖p.z‖ ^ 2)))
    (lt_of_lt_of_le p.t_pos (le_max_left _ _))

theorem continuous_raise : Continuous raise := by
  have h1 : Continuous fun p : UpperHalfSpace => p.t := continuous_snd.comp continuous_coords
  have h2 : Continuous fun p : UpperHalfSpace => p.z := continuous_fst.comp continuous_coords
  refine Continuous.subtype_mk (h2.prodMk (h1.max ?_)) _
  refine continuous_const.div (continuous_const.add (h2.norm.pow 2)) fun p => ?_
  positivity

theorem raise_eq_self {p : UpperHalfSpace} (h : 1 / (1 + ‖p.z‖ ^ 2) ≤ p.t) : raise p = p :=
  UpperHalfSpace.ext (mk_z _ _ _) (by rw [raise, mk_t, max_eq_left h])

variable {X : Type u} [TopologicalSpace X]

/-- A cusped hyperbolic manifold with a boundary plane attached in the cusp maps continuously to
the manifold, by a map that is the identity on the points of the manifold off the cusp. -/
theorem exists_continuous_glued_halfSpace [T2Space X] (S : CompleteStructure X)
    {G : Circle × Circle × Ici (1 : ℝ) → X} (hG : IsClosedEmbedding G) :
    ∃ ρ : GluedSpace (cuspChart G) toHalfSpace → X, Continuous ρ ∧
      ∀ x ∉ range G, ρ (GluedSpace.inl (cuspChart G) toHalfSpace x) = x := by
  classical
  have ha := isOpenEmbedding_cuspChart S hG
  have : Nonempty UpperHalfSpace := ⟨UpperHalfSpace.mk 0 1 one_pos⟩
  set φ := ha.toOpenPartialHomeomorph (cuspChart G) with hφ
  have hφinv : ∀ p, φ.symm (cuspChart G p) = p := fun p =>
    ha.toOpenPartialHomeomorph_left_inv
  have hφc : ContinuousOn φ.symm (range (cuspChart G)) := by
    have h := φ.continuousOn_symm
    rwa [hφ, IsOpenEmbedding.toOpenPartialHomeomorph_target] at h
  set ρA : X → X := fun x =>
    if x ∈ range (cuspChart G) then cuspChart G (raise (φ.symm x)) else x with hρA
  have hρAa : ∀ p, ρA (cuspChart G p) = cuspChart G (raise p) := fun p => by
    rw [hρA]
    simp only [if_pos (mem_range_self p), hφinv]
  have hρAn : ∀ x ∉ range (cuspChart G), ρA x = x := fun x hx => by
    rw [hρA]
    simp only [if_neg hx]
  have hρAc : Continuous ρA := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ range (cuspChart G)
    · have h1 : ContinuousOn (fun x => cuspChart G (raise (φ.symm x))) (range (cuspChart G)) :=
        (continuous_cuspChart hG.continuous).comp_continuousOn
          (continuous_raise.comp_continuousOn hφc)
      refine (h1.continuousAt (ha.isOpen_range.mem_nhds hx₀)).congr ?_
      filter_upwards [ha.isOpen_range.mem_nhds hx₀] with x hx
      rw [hρA]
      simp only [if_pos hx]
    · obtain ⟨U, hU, ε, hε, hUε⟩ := exists_nhds_forall_cuspChart_notMem hG x₀
      set K : Set UpperHalfSpace := {p | ‖p.z‖ ≤ 1 / ε ∧ p.t ∈ Icc ε 1} with hK
      have hKc : IsCompact (cuspChart G '' K) :=
        (isCompact_setOf_norm_z_le_and_t_mem_Icc (1 / ε) hε 1).image
          (continuous_cuspChart hG.continuous)
      have hx₀K : x₀ ∉ cuspChart G '' K := fun ⟨p, _, hp⟩ => hx₀ ⟨p, hp⟩
      refine continuousAt_id.congr ?_
      filter_upwards [hU, hKc.isClosed.isOpen_compl.mem_nhds hx₀K] with x hxU hxK
      by_cases hx : x ∈ range (cuspChart G)
      · obtain ⟨p, rfl⟩ := hx
        have hpε : ε ≤ p.t := not_lt.1 fun h => hUε p h hxU
        have hp : 1 / (1 + ‖p.z‖ ^ 2) ≤ p.t := by
          by_contra hlt
          rw [not_le] at hlt
          have hpos : (0 : ℝ) < 1 + ‖p.z‖ ^ 2 := by positivity
          have h1 : p.t ≤ 1 := by
            have h2 : 1 / (1 + ‖p.z‖ ^ 2) ≤ 1 := by
              rw [div_le_one hpos]
              nlinarith [sq_nonneg ‖p.z‖]
            linarith
          have h3 : ‖p.z‖ ≤ 1 / ε := by
            have h4 : ε < 1 / (1 + ‖p.z‖ ^ 2) := lt_of_le_of_lt hpε hlt
            have h5 : ε * (1 + ‖p.z‖ ^ 2) < 1 := by
              rwa [lt_div_iff₀ hpos] at h4
            rw [le_div_iff₀ hε]
            nlinarith [sq_nonneg (‖p.z‖ - 1), norm_nonneg p.z]
          exact hxK ⟨p, ⟨h3, hpε, h1⟩, rfl⟩
        change id (cuspChart G p) = ρA (cuspChart G p)
        rw [hρAa, raise_eq_self hp]
        rfl
      · exact (hρAn x hx).symm
  set ρB : EuclideanHalfSpace 3 → X := fun y =>
    cuspChart G (UpperHalfSpace.mk ⟨y.1 1, y.1 2⟩
      (max (y.1 0) (1 / (1 + ‖(⟨y.1 1, y.1 2⟩ : ℂ)‖ ^ 2)))
      (lt_of_lt_of_le (by positivity) (le_max_right _ _))) with hρB
  have hρBc : Continuous ρB := by
    have hz : Continuous fun y : EuclideanHalfSpace 3 => (⟨y.1 1, y.1 2⟩ : ℂ) := by
      have h : (fun y : EuclideanHalfSpace 3 => (⟨y.1 1, y.1 2⟩ : ℂ)) =
          fun y => (y.1 1 : ℂ) + (y.1 2 : ℂ) * Complex.I := by
        funext y
        apply Complex.ext <;> simp
      rw [h]
      fun_prop
    have h0 : Continuous fun y : EuclideanHalfSpace 3 => y.1 0 := by fun_prop
    refine (continuous_cuspChart hG.continuous).comp
      (Continuous.subtype_mk (hz.prodMk (h0.max ?_)) _)
    refine continuous_const.div (continuous_const.add (hz.norm.pow 2)) fun y => ?_
    positivity
  have hAB : ∀ p, ρA (cuspChart G p) = ρB (toHalfSpace p) := fun p => by
    rw [hρAa]
    rfl
  refine ⟨GluedSpace.desc ρA ρB hAB, GluedSpace.continuous_desc hAB hρAc hρBc, fun x hx => ?_⟩
  rw [GluedSpace.desc_inl]
  refine hρAn x fun ⟨p, hp⟩ => hx ⟨_, hp⟩

end Manifold3
