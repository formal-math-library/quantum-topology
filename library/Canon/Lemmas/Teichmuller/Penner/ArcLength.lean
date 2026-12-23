/-
The length function of a closed curve is the infimum of the hyperbolic lengths in its class.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Teichmuller.Penner.IsometryPlane
import Canon.Lemmas.Teichmuller.Penner.LengthTrace
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# The length function as an infimum of hyperbolic lengths

The length function on the Teichmüller space measures each closed curve by the distance between
the ends of a lift over one turn. The hyperbolic length of the curve is the length of this lift,
which is at least that distance; and the lift can be moved to the geodesic segment between its
ends, which moves the closed curve within its class. So both have the same infimum over the class.

## Main results

* `Teichmuller.exists_isometry_apply_eq`: two points of the hyperbolic plane lie on a geodesic.
* `Teichmuller.FiniteAreaSpace.ofReal_lengthFunction_eq_iInf_eVariationOn`: the length function is
  the infimum of the lengths of the freely homotopic closed curves.
-/

open UpperHalfPlane Topology Set
open scoped MatrixGroups unitInterval ContinuousMap

namespace Teichmuller

/-- Two points of the hyperbolic plane lie on a geodesic line. -/
theorem exists_isometry_apply_eq (a b : ℍ) :
    ∃ (γ : ℝ → ℍ) (d : ℝ), Isometry γ ∧ γ 0 = a ∧ γ d = b := by
  obtain ⟨N, rfl⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I a
  obtain ⟨θ, hθ⟩ := exists_rot_re_eq_zero (N⁻¹ • b)
  refine ⟨fun t => N • (rot θ)⁻¹ • ⟨⟨0, Real.exp t⟩, Real.exp_pos t⟩,
    Real.log (rot θ • N⁻¹ • b).im, (isometry_smul ℍ N).comp
      ((isometry_smul ℍ (rot θ)⁻¹).comp (isometry_vertical_line 0)), ?_, ?_⟩
  · refine congrArg (N • ·) (inv_smul_eq_iff.2 ((rot_smul_I θ).symm ▸ ?_))
    exact UpperHalfPlane.ext (Complex.ext (by simp) (by simp))
  · refine (eq_inv_smul_iff.1 (inv_smul_eq_iff.2 ?_))
    exact UpperHalfPlane.ext (Complex.ext hθ.symm (Real.exp_log (rot θ • N⁻¹ • b).im_pos))

variable {S : Type*} [TopologicalSpace S] {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S}

/-- A closed curve can be moved freely so that its lift runs over one turn along the geodesic
segment between its ends. -/
theorem IsUniformization.exists_homotopic_eVariationOn_le (hp : IsUniformization Δ p)
    {c : C(Circle, S)} {l : C(ℝ, ℍ)} (hl : ∀ s : ℝ, p (l s) = c (Circle.exp (2 * Real.pi * s))) :
    ∃ (c' : C(Circle, S)) (l' : C(ℝ, ℍ)), c'.Homotopic c ∧
      (∀ s : ℝ, p (l' s) = c' (Circle.exp (2 * Real.pi * s))) ∧
      eVariationOn l' (Icc 0 1) ≤ edist (l 0) (l 1) := by
  obtain ⟨γ, d, hγ, h0, h1⟩ := exists_isometry_apply_eq (l 0) (l 1)
  have hpc : Continuous p := hp.2.1.continuous
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hp.2.1 hp.2.2.1 hp.2.2.2
  have hgc : Continuous fun s : ℝ => γ (d * s) := hγ.continuous.comp (continuous_const_mul d)
  let g : Path (l 0) (l 1) :=
    ⟨⟨fun t => γ (d * t), hgc.comp continuous_subtype_val⟩, by simpa using h0, by simpa using h1⟩
  let m : Path (l 0) (l 1) :=
    ⟨⟨fun t => l t, l.continuous.comp continuous_subtype_val⟩, by simp, by simp⟩
  have he : p (l 0) = p (l 1) := by simp [hl]
  have hgm : ((g.map hpc).cast rfl he).Homotopic ((m.map hpc).cast rfl he) := by
    obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic g m).map ⟨p, hpc⟩
    exact ⟨F.cast (by ext; rfl) (by ext; rfl)⟩
  obtain ⟨c', hc'⟩ := FundamentalGroup.exists_circleMap ((g.map hpc).cast rfl he)
  obtain ⟨l', ⟨hl'0, hl'⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (c'.comp ⟨fun s : ℝ => Circle.exp (2 * Real.pi * s), by fun_prop⟩) 0 (l 0)
    (by simpa [h0] using (hc' 0).symm)
  have hl'' : ∀ s : ℝ, p (l' s) = c' (Circle.exp (2 * Real.pi * s)) := congrFun hl'
  have hev : (fun s : I => l' s) = fun s : I => γ (d * s) :=
    cov.eq_of_comp_eq (l'.continuous.comp continuous_subtype_val)
      (hgc.comp continuous_subtype_val) (funext fun s => (hl'' s).trans (hc' s)) 0
      (by simp [hl'0, h0])
  refine ⟨c', l', FundamentalGroup.homotopic_of_path_homotopic hgm hc' fun t => (hl t).symm,
    hl'', ?_⟩
  have hL : LipschitzWith (nndist (l 0) (l 1)) fun s : ℝ => γ (d * s) :=
    LipschitzWith.of_dist_le_mul fun s t => by
      rw [hγ.dist_eq, coe_nndist, ← h0, ← h1, hγ.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        ← mul_sub, abs_mul, zero_sub, abs_neg]
  have h2 := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  rw [eVariationOn.congr (g := fun s : ℝ => γ (d * s)) fun s hs => congrFun hev ⟨s, hs⟩,
    edist_nndist]
  refine ((hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le
    (mapsTo_univ id (Icc 0 1))).trans_eq ?_
  rw [inter_self] at h2
  simp [h2]

namespace FiniteAreaSpace

/-- **The length of a closed curve**: the length function of a closed curve `c`, at a metric with
covering projection `p`, is the infimum of the hyperbolic lengths of the closed curves `c'` freely
homotopic to `c`, the length of `c'` being that of a lift of one turn to the hyperbolic plane. -/
theorem ofReal_lengthFunction_eq_iInf_eVariationOn (hp : IsFiniteAreaUniformization p)
    (c : C(Circle, S)) :
    ENNReal.ofReal (lengthFunction c (mk p hp)) =
      ⨅ (c' : C(Circle, S)) (_ : c'.Homotopic c) (l : C(ℝ, ℍ))
        (_ : ∀ s : ℝ, p (l s) = c' (Circle.exp (2 * Real.pi * s))), eVariationOn l (Icc 0 1) := by
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  have e : {r | ∃ p' hp', mk p' hp' = mk p hp ∧ r ∈ straightenedLengths p' c} =
      straightenedLengths p c := Set.Subset.antisymm
    (fun r ⟨p', hp', he, hr⟩ => straightenedLengths_subset_of_mk_eq he c hr)
    fun r hr => ⟨p, hp, rfl, hr⟩
  rw [lengthFunction, e]
  refine le_antisymm (le_iInf₂ fun c' hc' => le_iInf₂ fun l hl => ?_)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
  · refine le_trans ?_ (eVariationOn.edist_le l (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one))
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (csInf_le ⟨0, ?_⟩ ⟨c', l, hc', hl, rfl⟩)
    rintro _ ⟨_, _, _, _, rfl⟩
    exact dist_nonneg
  · obtain ⟨z, hz⟩ := hΔ.2.1.surjective (c (Circle.exp (2 * Real.pi * 0)))
    obtain ⟨l₀, ⟨-, hl₀⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (c.comp ⟨fun s : ℝ => Circle.exp (2 * Real.pi * s), by fun_prop⟩) 0 z hz
    obtain ⟨_, ⟨c₁, l, hc₁, hl, rfl⟩, hr⟩ := Real.lt_sInf_add_pos
      (s := straightenedLengths p c) ⟨_, c, l₀, .refl c, congrFun hl₀, rfl⟩ (NNReal.coe_pos.2 hε)
    obtain ⟨c', l', hc', hl', h⟩ := hΔ.exists_homotopic_eVariationOn_le hl
    have hc : c'.Homotopic c := hc'.trans hc₁
    refine (iInf₂_le_of_le c' hc (iInf₂_le_of_le l' hl' h)).trans ?_
    rw [edist_dist]
    refine (ENNReal.ofReal_le_ofReal hr.le).trans (ENNReal.ofReal_add_le.trans ?_)
    simp

end FiniteAreaSpace

end Teichmuller
