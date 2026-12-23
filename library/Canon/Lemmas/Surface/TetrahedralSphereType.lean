/-
The surface of a tetrahedron is a sphere.
-/
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Lemmas.Surface.TetrahedralSphere

/-!
# The sphere with four punctures of the tetrahedron

The surface of the tetrahedron is mapped to the unit sphere of `ℝ³` by the projection from the
barycentre.  So the surface without its four corners is a sphere with four punctures.

## Main results

* `Surface.TetrahedralSphere.isPuncturedSurface_val`: the surface has type `(0, 4)`.
-/

open Set Topology

noncomputable section

namespace Surface.TetrahedralSphere

/-- A point of the plane of weight one as a vector at the barycentre. -/
def centred (p : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0 + p 1 - p 2 - p 3, p 0 - p 1 + p 2 - p 3, p 0 - p 1 - p 2 + p 3]

/-- A coordinate of a vector. -/
private abbrev coordinate (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  v i

/-- The barycentre is not on the surface. -/
theorem centred_ne_zero (p : Space) : centred p.1 ≠ 0 := by
  obtain ⟨p, ⟨-, hs⟩, h0⟩ := p
  intro h
  rw [Fin.sum_univ_four] at hs
  have h1 : p 0 + p 1 - p 2 - p 3 = 0 := by
    simpa [centred, coordinate] using congrArg (coordinate 0) h
  have h2 : p 0 - p 1 + p 2 - p 3 = 0 := by
    simpa [centred, coordinate] using congrArg (coordinate 1) h
  have h3 : p 0 - p 1 - p 2 + p 3 = 0 := by
    simpa [centred, coordinate] using congrArg (coordinate 2) h
  have e : p 0 = 1 / 4 ∧ p 1 = 1 / 4 ∧ p 2 = 1 / 4 ∧ p 3 = 1 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at h0
  norm_num at h0

/-- The projection from the barycentre. -/
def radial (p : Space) : standard 0 :=
  ⟨‖centred p.1‖⁻¹ • centred p.1, by
    rw [standard_zero_eq_sphere, mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (centred_ne_zero p)⟩

/-- The projection is continuous. -/
theorem continuous_radial : Continuous radial := by
  have hc : Continuous fun p : Space => centred p.1 := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    have h : ∀ j, Continuous fun p : Space => p.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    fin_cases i
    exacts [(((h 0).add (h 1)).sub (h 2)).sub (h 3), (((h 0).sub (h 1)).add (h 2)).sub (h 3),
      (((h 0).sub (h 1)).sub (h 2)).add (h 3)]
  exact ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (centred_ne_zero p)).smul hc).subtype_mk _

/-- The projection is injective. -/
theorem radial_injective : Function.Injective radial := by
  intro a b h
  have key : ∀ (p q : Fin 4 → ℝ) (c : ℝ), ∑ i, p i = 1 → p 0 * p 1 * p 2 * p 3 = 0 →
      (∀ i, 0 ≤ q i) → ∑ i, q i = 1 → centred q = c • centred p →
      c ≤ 1 ∧ ∀ i, q i = c * p i + (1 - c) / 4 := by
    intro p q c hps hp0 hq hqs hc
    rw [Fin.sum_univ_four] at hps hqs
    have e1 : q 0 + q 1 - q 2 - q 3 = c * (p 0 + p 1 - p 2 - p 3) := by
      simpa [centred, coordinate] using congrArg (coordinate 0) hc
    have e2 : q 0 - q 1 + q 2 - q 3 = c * (p 0 - p 1 + p 2 - p 3) := by
      simpa [centred, coordinate] using congrArg (coordinate 1) hc
    have e3 : q 0 - q 1 - q 2 + q 3 = c * (p 0 - p 1 - p 2 + p 3) := by
      simpa [centred, coordinate] using congrArg (coordinate 2) hc
    have hall : ∀ i, q i = c * p i + (1 - c) / 4 := by
      have hc1 : c * p 0 + c * p 1 + c * p 2 + c * p 3 = c := by
        linear_combination c * hps
      intro i
      fin_cases i <;> simp <;> linarith
    refine ⟨?_, hall⟩
    simp only [mul_eq_zero] at hp0
    rcases hp0 with ((h | h) | h) | h <;>
      [have := hall 0; have := hall 1; have := hall 2; have := hall 3] <;>
      rw [h] at this <;> linarith [hq 0, hq 1, hq 2, hq 3]
  have h' : ‖centred a.1‖⁻¹ • centred a.1 = ‖centred b.1‖⁻¹ • centred b.1 :=
    congrArg Subtype.val h
  have ha : 0 < ‖centred a.1‖ := norm_pos_iff.2 (centred_ne_zero a)
  have hb : 0 < ‖centred b.1‖ := norm_pos_iff.2 (centred_ne_zero b)
  obtain ⟨h1, e1⟩ := key a.1 b.1 (‖centred b.1‖ / ‖centred a.1‖) a.2.1.2 a.2.2 b.2.1.1 b.2.1.2 <| by
    rw [div_eq_mul_inv, mul_smul, h', smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  obtain ⟨h2, -⟩ := key b.1 a.1 (‖centred a.1‖ / ‖centred b.1‖) b.2.1.2 b.2.2 a.2.1.1 a.2.1.2 <| by
    rw [div_eq_mul_inv, mul_smul, ← h', smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [div_le_one ha] at h1
  rw [div_le_one hb] at h2
  refine Subtype.ext (funext fun i => ?_)
  rw [e1 i, le_antisymm h1 h2, div_self ha.ne']
  ring

/-- The projection is onto. -/
theorem radial_surjective : Function.Surjective radial := by
  intro u
  have hu : ‖(u : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (standard_zero_eq_sphere ▸ u.2)
  set v : EuclideanSpace ℝ (Fin 3) := u.1 with hv
  let s : Fin 4 → ℝ :=
    ![v 0 + v 1 + v 2, v 0 - v 1 - v 2, -v 0 + v 1 - v 2, -v 0 - v 1 + v 2]
  obtain ⟨j, hj⟩ := Finite.exists_min s
  have hm : s j < 0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ i, s i = 0 := by
      have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by simp [s]; ring
      intro i
      fin_cases i <;> simp <;> linarith [hj 0, hj 1, hj 2, hj 3]
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    simp [s] at h0 h1 h2
    have : v = 0 := by
      ext i
      fin_cases i <;> simp <;> linarith
    rw [this, norm_zero] at hu
    exact zero_ne_one hu
  let p : Fin 4 → ℝ := fun i => (1 - s i / s j) / 4
  have hp : p ∈ stdSimplex ℝ (Fin 4) ∧ p 0 * p 1 * p 2 * p 3 = 0 := by
    refine ⟨⟨fun i => div_nonneg (sub_nonneg.2 ((div_le_one_of_neg hm).2 (hj i))) (by norm_num),
      ?_⟩, ?_⟩
    · simp [Fin.sum_univ_four, p, s]
      field_simp
      ring
    · have : p j = 0 := by simp [p, div_self hm.ne]
      fin_cases j <;> simp_all
  refine ⟨⟨p, hp⟩, Subtype.ext ?_⟩
  have e : centred p = (-1 / s j) • v := by
    ext i
    fin_cases i <;> simp [centred, p, s] <;> ring
  have hpos : 0 < -1 / s j := div_pos_of_neg_of_neg (by norm_num) hm
  show ‖centred p‖⁻¹ • centred p = v
  rw [e, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos hpos, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul]

/-- The surface of the tetrahedron is a closed surface of genus zero. -/
theorem isOfType_space : IsOfType Space 0 0 0 := by
  have : CompactSpace Space := isCompact_iff_compactSpace.1 <|
    (isCompact_stdSimplex ℝ (Fin 4)).inter_right (isClosed_eq (by fun_prop) continuous_const)
  exact isOfType_of_homeomorph_standard (continuous_radial.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective radial ⟨radial_injective, radial_surjective⟩))

/-- **The tetrahedron without its corners** is the sphere with four punctures. -/
theorem isPuncturedSurface_val :
    IsPuncturedSurface (Subtype.val : ↥((corners : Set Space)ᶜ) → Space) 0 4 := by
  have hr : (range (Subtype.val : ↥((corners : Set Space)ᶜ) → Space))ᶜ = corners := by
    rw [Subtype.range_coe, compl_compl]
  refine ⟨isOfType_space, corners.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal,
    by rw [hr]; exact corners.finite_toSet, ?_⟩
  rw [hr, ncard_coe_finset, corners, Finset.card_map, Finset.card_univ, Fintype.card_fin]

end Surface.TetrahedralSphere

end
