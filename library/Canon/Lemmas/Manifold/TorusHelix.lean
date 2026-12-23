/-
A loop in the three-torus that goes twice around the third coordinate, cut into two arcs.
-/
import Canon.Lemmas.Manifold.TorusSlab
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A double helix in the three-torus

The loop `t ↦ (cos (2 π t) / 4, sin (2 π t) / 4, 2 t)`, `0 ≤ t ≤ 1`, of the three-torus is
homologous to twice the third coordinate circle.  A circle-valued function with real lifts on
its two halves winds along the third coordinate circle half of the difference of the jumps of
the lifts at the two common points.

## Main definitions

* `Manifold.FlatTorus.helix`: the loop on the line.
* `Manifold.FlatTorus.helixAngle`: a continuous function of the torus equal to the parameter `t`
  on the first half and to `1 - t` on the second.
-/

open scoped Manifold ContDiff Real
open Set Manifold AlgebraicTopology Module SeibergWitten

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The loop `t ↦ (cos (2 π t) / 4, sin (2 π t) / 4, 2 t)`, on `ℝ³`. -/
def helix (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos (2 * π * t) / 4, Real.sin (2 * π * t) / 4, 2 * t]

/-- The first half of the loop. -/
def firstHalf : Set (FlatTorus 3) :=
  (proj ∘ helix) '' Icc 0 (1 / 2)

/-- The second half of the loop. -/
def secondHalf : Set (FlatTorus 3) :=
  (proj ∘ helix) '' Icc (1 / 2) 1

/-- The parameter of the loop, folded at one half, as a function of the torus. -/
def helixAngle (q : FlatTorus 3) : ℝ :=
  Real.arccos (2 / π * Real.arcsin (torusPhase (Pi.single (0 : Fin 3) 1) q).im) / (2 * π)

/-- The function on the two common points of the halves with value zero at the start and `a`
elsewhere. -/
abbrev helixDomain (a : ℤ) (q : FlatTorus 3) : ℤ :=
  if helixAngle q = 0 then 0 else a

/-- The loop is continuous. -/
theorem continuous_helix : Continuous helix := by
  unfold helix
  fun_prop

/-- The folded parameter is continuous. -/
theorem continuous_helixAngle : Continuous helixAngle := by
  have h : Continuous (torusPhase (Pi.single (0 : Fin 3) 1) : FlatTorus 3 → ℂ) :=
    isQuotientMap_proj.continuous_iff.2 (contDiff_torusPhase _).continuous
  unfold helixAngle
  exact (Real.continuous_arccos.comp (continuous_const.mul
    (Real.continuous_arcsin.comp (Complex.continuous_im.comp h)))).div_const _

/-- The loop closes. -/
theorem proj_helix_one : proj (helix 1) = proj (helix 0) :=
  proj_eq_proj_iff.2 fun i => by
    fin_cases i
    · exact ⟨0, by simp [helix]⟩
    · exact ⟨0, by simp [helix]⟩
    · exact ⟨-2, by simp [helix]⟩

/-- The character of a coordinate. -/
theorem torusPhase_single_proj (j : Fin 3) (k : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    torusPhase (Pi.single j k) (proj x) = Circle.exp (2 * π * (k * x j)) := by
  rw [torusPhase_proj, Circle.coe_exp, Finset.sum_eq_single j]
  · simp; ring_nf
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The imaginary part of the first character on the loop. -/
theorem im_torusPhase_zero_helix (t : ℝ) :
    (torusPhase (Pi.single (0 : Fin 3) 1) (proj (helix t))).im =
      Real.sin (π / 2 * Real.cos (2 * π * t)) := by
  rw [torusPhase_single_proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  congr 1
  simp [helix]
  ring

/-- The folded parameter on the first half. -/
theorem helixAngle_proj_of_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    helixAngle (proj (helix t)) = t := by
  have hπ := Real.pi_pos
  have hc : Real.arcsin (Real.sin (π / 2 * Real.cos (2 * π * t))) = π / 2 * Real.cos (2 * π * t) :=
    Real.arcsin_sin (by nlinarith [Real.neg_one_le_cos (2 * π * t)])
      (by nlinarith [Real.cos_le_one (2 * π * t)])
  unfold helixAngle
  rw [im_torusPhase_zero_helix, hc]
  rw [show 2 / π * (π / 2 * Real.cos (2 * π * t)) = Real.cos (2 * π * t) by field_simp,
    Real.arccos_cos (by nlinarith [ht.1]) (by nlinarith [ht.2])]
  field_simp

/-- The folded parameter on the second half. -/
theorem helixAngle_proj_of_ge {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    helixAngle (proj (helix t)) = 1 - t := by
  have h := helixAngle_proj_of_le (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e : (torusPhase (Pi.single (0 : Fin 3) 1) (proj (helix (1 - t)))).im =
      (torusPhase (Pi.single (0 : Fin 3) 1) (proj (helix t))).im := by
    rw [im_torusPhase_zero_helix, im_torusPhase_zero_helix,
      show 2 * π * (1 - t) = 2 * π - 2 * π * t by ring, Real.cos_two_pi_sub]
  simpa only [helixAngle, e] using h

/-- The two halves meet exactly in two points. -/
theorem firstHalf_inter_secondHalf :
    firstHalf ∩ secondHalf = {proj (helix 0), proj (helix (1 / 2))} := by
  ext q
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, t', ht', e⟩
    have e' : proj (helix t') = proj (helix t) := e
    have h1 := helixAngle_proj_of_le ht
    rw [← e', helixAngle_proj_of_ge ht'] at h1
    obtain ⟨n, hn⟩ := proj_eq_proj_iff.1 e' 1
    have hs : Real.sin (2 * π * t') = -Real.sin (2 * π * t) := by
      rw [show 2 * π * t' = 2 * π - 2 * π * t by rw [← h1]; ring, Real.sin_two_pi_sub]
    have hn' : (n : ℝ) = Real.sin (2 * π * t) / 2 := by
      rw [← hn]
      simp [helix, hs]
      ring
    have hn0 : n = 0 := by
      have a1 : (n : ℝ) < 1 := by rw [hn']; linarith [Real.sin_le_one (2 * π * t)]
      have a2 : (-1 : ℝ) < n := by rw [hn']; linarith [Real.neg_one_le_sin (2 * π * t)]
      have b1 : n < 1 := by exact_mod_cast a1
      have b2 : -1 < n := by exact_mod_cast a2
      omega
    have hsin : Real.sin (2 * π * t) = 0 := by
      rw [hn0] at hn'
      push_cast at hn'
      linarith
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    have hk' : (k : ℝ) = 2 * t := by
      have := Real.pi_pos
      field_simp at hk ⊢
      linarith
    have c1 : (0 : ℤ) ≤ k := by exact_mod_cast (show (0 : ℝ) ≤ k by linarith [ht.1])
    have c2 : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith [ht.2])
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · left
      rw [show t = 0 by push_cast at hk'; linarith]
      rfl
    · right
      rw [show t = 1 / 2 by push_cast at hk'; linarith]
      rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by norm_num, rfl⟩, 1, by norm_num, proj_helix_one⟩
    · exact ⟨⟨1 / 2, by norm_num, rfl⟩, 1 / 2, by norm_num, rfl⟩

/-- The character `exp (2 π i w q₂)` has lifts on the two halves with jump `0` at the start and
`2 w` at the middle. -/
theorem torusPhase_single_eq_exp_helix (w : ℤ) :
    (∀ q ∈ firstHalf, torusPhase (Pi.single (2 : Fin 3) w) q =
        Circle.exp (2 * π * (2 * w * helixAngle q))) ∧
      ∀ q ∈ secondHalf, torusPhase (Pi.single (2 : Fin 3) w) q =
        Circle.exp (2 * π * (-(2 * w * helixAngle q))) := by
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    simp only [Function.comp_apply]
    rw [torusPhase_single_proj, helixAngle_proj_of_le ht]
    congr 2
    simp [helix]
    ring
  · rintro _ ⟨t, ht, rfl⟩
    simp only [Function.comp_apply]
    rw [torusPhase_single_proj, helixAngle_proj_of_ge ht]
    refine congrArg (fun z : Circle => (z : ℂ)) (Circle.exp_eq_exp.2 ⟨2 * w, ?_⟩)
    simp [helix]
    ring

/-- A function of modulus one with lifts on the two halves of the loop winds along the third
coordinate circle half of the jump at the middle less the jump at the start. -/
theorem two_mul_windingHom_of_helix_lifts {F : FlatTorus 3 → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (FlatTorus 3))) →+ ℤ}
    (hα : IsWindingHom F α) {f₁ f₂ : FlatTorus 3 → ℝ} (hc₁ : ContinuousOn f₁ firstHalf)
    (hc₂ : ContinuousOn f₂ secondHalf) (h₁ : ∀ q ∈ firstHalf, F q = Circle.exp (2 * π * f₁ q))
    (h₂ : ∀ q ∈ secondHalf, F q = Circle.exp (2 * π * f₂ q)) :
    2 * (α (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
      (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) : ℝ) =
      (f₁ (proj (helix (1 / 2))) - f₂ (proj (helix (1 / 2)))) -
        (f₁ (proj (helix 0)) - f₂ (proj (helix 0))) := by
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => ⟨F (proj x), mem_sphere_zero_iff_norm.2 (hα.2.1 _)⟩,
      (hα.1.comp continuous_proj).subtype_mk _⟩ : C(EuclideanSpace ℝ (Fin 3), Circle))
    0 ((F (proj 0)).arg) (Subtype.ext (by
      show ((Circle.exp (F (proj 0)).arg : Circle) : ℂ) = F (proj 0)
      rw [Circle.coe_exp]
      have := Complex.norm_mul_exp_arg_mul_I (F (proj 0))
      rw [hα.2.1 _] at this
      simpa using this))
  have hL' : ∀ x, F (proj x) = Circle.exp (L x) := fun x =>
    (congrArg (fun z : Circle => (z : ℂ)) (congrFun hL x)).symm
  -- two continuous lifts of one map differ by a constant
  have key : ∀ {X : Type} [TopologicalSpace X] {S : Set X}, IsPreconnected S →
      ∀ {a b : X → ℝ}, ContinuousOn a S → ContinuousOn b S →
      (∀ x ∈ S, Circle.exp (2 * π * a x) = Circle.exp (b x)) →
      ∀ x ∈ S, ∀ y ∈ S, 2 * π * (a x - a y) = b x - b y := by
    intro X _ S hS a b ha hb hab x hx y hy
    have hpre : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
    have h := Circle.isCoveringMap_exp.const_of_comp
      (g := fun s : S => 2 * π * a s - b s)
      ((continuous_const.mul ha.domRestrict).sub hb.domRestrict)
      (fun s s' => by rw [Circle.exp_sub, Circle.exp_sub, hab _ s.2, hab _ s'.2, div_self',
        div_self']) ⟨x, hx⟩ ⟨y, hy⟩
    simp only at h
    linarith
  -- translations by the third unit vector change the lift by one constant
  set c := L (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - L 0 with hc
  have hshift : ∀ x, L (x + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - L x = c := by
    intro x
    have := Circle.isCoveringMap_exp.const_of_comp
      (g := fun x => L (x + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) - L x)
      ((L.continuous.comp (continuous_id.add continuous_const)).sub L.continuous)
      (fun s s' => by
        rw [Circle.exp_sub, Circle.exp_sub]
        have e : ∀ r, Circle.exp (L (r + EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
            Circle.exp (L r) := fun r =>
          Subtype.ext ((hL' _).symm.trans ((congrArg F (proj_add_single_one r 2)).trans (hL' r)))
        rw [e, e, div_self', div_self']) x 0
    simpa [hc] using this
  let θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => L ((0 : EuclideanSpace ℝ (Fin 3)) + (s : Fin 2 → ℝ) 1 •
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) / (2 * π),
      (L.continuous.comp (continuous_const.add (((continuous_apply 1).comp
        continuous_subtype_val).smul continuous_const))).div_const _⟩
  have hw := hα.2.2 _ θ (coordSimplex_vertex 2 0) (fun s => by
    show F (proj _) = _
    rw [hL', Circle.coe_exp]
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [θ, ContinuousMap.coe_mk]
    push_cast
    congr 1
    field_simp)
  have hv1 : ((stdSimplex.vertex (S := ℝ) (1 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      1 := by simp [stdSimplex.vertex]
  have hv0 : ((stdSimplex.vertex (S := ℝ) (0 : Fin 2) : stdSimplex ℝ (Fin 2)) : Fin 2 → ℝ) 1 =
      0 := by simp [stdSimplex.vertex]
  simp only [θ, ContinuousMap.coe_mk, hv1, hv0, one_smul, zero_smul, zero_add] at hw
  have hA := key isPreconnected_Icc
    (hc₁.comp (continuous_proj.comp continuous_helix).continuousOn (mapsTo_image _ _))
    (L.continuous.comp continuous_helix).continuousOn
    (fun t ht => Subtype.ext ((h₁ _ (mem_image_of_mem _ ht)).symm.trans (hL' (helix t))))
    (1 / 2) (right_mem_Icc.2 (by norm_num)) 0 (left_mem_Icc.2 (by norm_num))
  have hB := key isPreconnected_Icc
    (hc₂.comp (continuous_proj.comp continuous_helix).continuousOn (mapsTo_image _ _))
    (L.continuous.comp continuous_helix).continuousOn
    (fun t ht => Subtype.ext ((h₂ _ (mem_image_of_mem _ ht)).symm.trans (hL' (helix t))))
    1 (right_mem_Icc.2 (by norm_num)) (1 / 2) (left_mem_Icc.2 (by norm_num))
  simp only [Function.comp_apply] at hA hB
  rw [proj_helix_one] at hB
  have he : helix 1 = helix 0 + EuclideanSpace.single (2 : Fin 3) (1 : ℝ) +
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [helix]
    norm_num
  have h2c : L (helix 1) - L (helix 0) = 2 * c := by
    rw [he]
    linarith [hshift (helix 0 + EuclideanSpace.single (2 : Fin 3) (1 : ℝ)), hshift (helix 0)]
  rw [hw]
  have hπ := Real.pi_pos
  field_simp
  linarith

/-- For a field homologous to the pillowcase field the degree is read from lifts on the two
halves of the loop. -/
theorem degree_of_homologous_pillowField_helix
    {e : Fin 3 → (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ q, ((he.toBasisAt (mem_univ q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (orientation 3).toFun q)
    {θ : FlatTorus 3 → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ q, ‖θ q‖ = 1)
    {u : (q : FlatTorus 3) → TangentSpace (𝓡 3) q}
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => (⟨q, u q⟩ : TangentBundle (𝓡 3) (FlatTorus 3))))
    (hu0 : ∀ q, u q ≠ 0) (h : SmoothEulerStructure.Homologous (𝓡 3) u pillowField)
    {f₁ f₂ : FlatTorus 3 → ℝ} (hc₁ : ContinuousOn f₁ firstHalf)
    (hc₂ : ContinuousOn f₂ secondHalf) (h₁ : ∀ q ∈ firstHalf, θ q = Circle.exp (2 * π * f₁ q))
    (h₂ : ∀ q ∈ secondHalf, θ q = Circle.exp (2 * π * f₂ q)) :
    SeibergWitten.IsTuraevClass.degree (orientation 3) he θ u =
      (f₁ (proj (helix (1 / 2))) - f₂ (proj (helix (1 / 2)))) -
        (f₁ (proj (helix 0)) - f₂ (proj (helix 0))) := by
  obtain ⟨α, hα⟩ := exists_isWindingHom hθ.continuous hθ1
  rw [degree_eq_two_mul_windingHom he ho hθ hθ1 hus hu0 h hα,
    two_mul_windingHom_of_helix_lifts hα hc₁ hc₂ h₁ h₂]

end FlatTorus

end Manifold
