import Canon.Lasagna.Cable
import Canon.Topology.Knot.Braid

/-!
# Braids of the copies of a component are braids of the plane

The copies of a component of a link move in the open unit disc from and to fixed places of its
real diameter.  A homeomorphism of the plane with the disc that increases along the real line
takes the standard points of the plane to these places, so for each component the moving copies
are a geometric braid of the plane.

## Main definitions

* `SharedLemmasB.CableBraids.planeDisc q`: the homeomorphism of the plane with the open disc.
* `SharedLemmasB.CableBraids.number`: the copies of a component numbered by their places.

## Main results

* `SharedLemmasB.CableBraids.isBraidPath_iff`: smooth paths are a braid of the strands of a cable
  exactly when those of each component are a geometric braid.
-/

open Metric unitInterval
open scoped ContDiff

noncomputable section

namespace SharedLemmasB.CableBraids

/-- The plane is homeomorphic to its open unit disc by the radial map `z ↦ z / (1 + ‖z‖)`. -/
def radial : ℂ ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨(1 + ‖z‖)⁻¹ • z, by
    have h : 0 < 1 + ‖z‖ := by positivity
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ h]
    linarith⟩
  invFun w := (1 - ‖(w : ℂ)‖)⁻¹ • (w : ℂ)
  left_inv z := by
    have h : 0 < 1 + ‖z‖ := by positivity
    simp only [norm_smul, norm_inv, Real.norm_of_nonneg h.le, smul_smul]
    rw [show (1 - (1 + ‖z‖)⁻¹ * ‖z‖)⁻¹ * (1 + ‖z‖)⁻¹ = 1 by field_simp; ring, one_smul]
  right_inv w := by
    have h : 0 < 1 - ‖(w : ℂ)‖ := sub_pos.2 (mem_ball_zero_iff.1 w.2)
    ext1
    simp only [norm_smul, norm_inv, Real.norm_of_nonneg h.le, smul_smul]
    rw [show (1 + (1 - ‖(w : ℂ)‖)⁻¹ * ‖(w : ℂ)‖)⁻¹ * (1 - ‖(w : ℂ)‖)⁻¹ = 1 by
      field_simp; ring, one_smul]
  continuous_toFun := by
    refine (((continuous_const.add continuous_norm).inv₀ fun z => ?_).smul
      continuous_id).subtype_mk _
    exact (by positivity : 0 < 1 + ‖z‖).ne'
  continuous_invFun := by
    refine ((continuous_const.sub continuous_subtype_val.norm).inv₀ fun w => ?_).smul
      continuous_subtype_val
    exact (sub_pos.2 (mem_ball_zero_iff.1 w.2)).ne'

/-- The increasing change of the coordinate of the line that takes the integers from `q` on to
`1, 2, …` and those below `q` to `-1, -2, …`. -/
def spread (q : ℕ) (x : ℝ) : ℝ :=
  (x - q + 2⁻¹) + max (-2⁻¹) (min 2⁻¹ (x - q + 2⁻¹))

theorem strictMono_spread (q : ℕ) : StrictMono (spread q) := fun x y h =>
  add_lt_add_of_lt_of_le (by linarith)
    (max_le_max le_rfl (min_le_min le_rfl (by linarith)))

theorem surjective_spread (q : ℕ) : Function.Surjective (spread q) := by
  refine Continuous.surjective (by unfold spread; fun_prop) ?_ ?_
  · refine Filter.tendsto_atTop_mono (f := fun x : ℝ => x + -q) (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id)
    have := le_max_left (-2⁻¹ : ℝ) (min 2⁻¹ (x - q + 2⁻¹))
    simp only [spread]
    linarith
  · refine Filter.tendsto_atBot_mono (f := fun x : ℝ => x + (1 - q)) (fun x => ?_)
      (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id)
    have : max (-2⁻¹ : ℝ) (min 2⁻¹ (x - q + 2⁻¹)) ≤ 2⁻¹ :=
      max_le (by norm_num) (min_le_left _ _)
    simp only [spread]
    linarith

theorem spread_add (q j : ℕ) : spread q (q + j) = j + 1 := by
  have h : min (2⁻¹ : ℝ) (q + j - q + 2⁻¹) = 2⁻¹ := min_eq_left (by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    linarith)
  rw [spread, h, max_eq_right (by norm_num)]
  ring

theorem spread_sub (q j : ℕ) : spread q (q - (j + 1)) = -(j + 1) := by
  have h : (q - (j + 1) - q + 2⁻¹ : ℝ) ≤ -2⁻¹ := by
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    norm_num
    linarith
  rw [spread, max_eq_left ((min_le_right _ _).trans h)]
  ring

/-- A homeomorphism of the plane with the open unit disc, increasing along the real line.  It
takes the standard points `(q, 0), (q + 1, 0), …` to the places of the copies of a component
directed like it, and `(q - 1, 0), (q - 2, 0), …` to those of the copies directed against it. -/
def planeDisc (q : ℕ) : ℝ × ℝ ≃ₜ ball (0 : ℂ) 1 :=
  (((strictMono_spread q).orderIsoOfSurjective _ (surjective_spread q)).toHomeomorph.prodCongr
    (Homeomorph.refl ℝ)).trans (Complex.equivRealProdCLM.symm.toHomeomorph.trans radial)

theorem planeDisc_real (q : ℕ) (x : ℝ) :
    (planeDisc q (x, 0) : ℂ) = ((1 + |spread q x|)⁻¹ * spread q x : ℝ) := by
  have h : Complex.equivRealProdCLM.symm (spread q x, 0) = (spread q x : ℂ) := by
    apply Complex.ext <;> simp
  change (1 + ‖Complex.equivRealProdCLM.symm (spread q x, 0)‖)⁻¹ •
    Complex.equivRealProdCLM.symm (spread q x, 0) = _
  rw [h, Complex.norm_real, Complex.real_smul]
  push_cast
  rfl

/-- The copies of a component numbered by their places on the diameter, from `-1` to `1`. -/
def number (p q : ℕ) : Fin p ⊕ Fin q ≃ Fin (q + p) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The homeomorphism takes the standard points to the places of the copies. -/
theorem planeDisc_basePoint (i : Fin m) (a : Fin (k.1 i) ⊕ Fin (k.2 i)) :
    (planeDisc (k.2 i) (GeometricBraid.basePoint (number _ _ a)) : ℂ) =
      Lasagna.Strand.point (k := k) ⟨i, a⟩ := by
  rcases a with j | j
  · have h : GeometricBraid.basePoint (number (k.1 i) (k.2 i) (Sum.inl j)) =
        (((k.2 i : ℕ) + (j : ℕ) : ℝ), 0) := by
      simp [GeometricBraid.basePoint, number]
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [h, planeDisc_real, spread_add, abs_of_nonneg (by positivity)]
    simp only [Lasagna.Strand.point, Sum.elim_inl, Lasagna.copyRadius]
    congr 1
    rw [inv_mul_eq_div]
    ring
  · have h : GeometricBraid.basePoint (number (k.1 i) (k.2 i) (Sum.inr j)) =
        (((k.2 i : ℕ) - ((j : ℕ) + 1) : ℝ), 0) := by
      have := j.2
      simp [GeometricBraid.basePoint, number, Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt this)]
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [h, planeDisc_real, spread_sub, abs_neg, abs_of_nonneg (by positivity)]
    simp only [Lasagna.Strand.point, Sum.elim_inr, Lasagna.copyRadius]
    push_cast
    rw [inv_mul_eq_div]
    ring

/-- Smooth paths of the strands of a cable are a braid with the permutations `τ` exactly when for
each component the homeomorphism of the disc with the plane takes the paths of its copies to a
geometric braid with the permutation of the component. -/
theorem isBraidPath_iff (τ : Lasagna.CablePerm k) (γ : Lasagna.Strand k → ℝ → ℂ) :
    Lasagna.IsBraidPath τ γ ↔ (∀ a, ContDiff ℝ ∞ (γ a)) ∧
      ∀ i, ∃ β : GeometricBraid (k.2 i + k.1 i),
        β.perm = (number _ _).permCongr (Equiv.sumCongr (τ i).1 (τ i).2) ∧
        ∀ a (t : I), (planeDisc (k.2 i) (β.strand (number _ _ a) t) : ℂ) =
          γ ⟨i, a⟩ ((1 + t) / 2) := by
  refine and_congr_right fun hsmooth => ⟨?_, ?_⟩
  · rintro ⟨hends, hdisc, hinj⟩ i
    have hmem (t : I) : ((1 + t) / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 :=
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hball (a : Fin (k.1 i) ⊕ Fin (k.2 i)) (t : I) :
        γ ⟨i, a⟩ ((1 + t) / 2) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hdisc _ _ (hmem t))
    refine ⟨⟨(number _ _).permCongr (Equiv.sumCongr (τ i).1 (τ i).2), fun j =>
      ⟨⟨fun t => (planeDisc (k.2 i)).symm ⟨_, hball ((number _ _).symm j) t⟩, ?_⟩, ?_, ?_⟩,
      fun t j l h => ?_⟩, rfl, fun a t => ?_⟩
    · exact (planeDisc (k.2 i)).symm.continuous.comp (Continuous.subtype_mk
        ((hsmooth _).continuous.comp (by fun_prop)) _)
    · rw [Homeomorph.symm_apply_eq]
      ext1
      have := planeDisc_basePoint (k := k) i ((number _ _).symm j)
      rw [Equiv.apply_symm_apply] at this
      rw [this, ← (hends _).1]
      norm_num
    · rw [Homeomorph.symm_apply_eq]
      ext1
      rw [Equiv.permCongr_apply, planeDisc_basePoint]
      refine Eq.trans ?_ (hends ⟨i, (number _ _).symm j⟩).2
      norm_num
    · have := hinj ⟨i, (number _ _).symm j⟩ ⟨i, (number _ _).symm l⟩ _ (hmem t) rfl
        (congrArg Subtype.val ((planeDisc (k.2 i)).symm.injective h))
      simpa using this
    · refine (congrArg Subtype.val ((planeDisc (k.2 i)).apply_symm_apply _)).trans ?_
      simp
  · intro h
    have hval (i : Fin m) (ρ : ℝ) (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
        (1 + ((⟨2 * ρ - 1, by linarith [hρ.1], by linarith [hρ.2]⟩ : I) : ℝ)) / 2 = ρ := by
      simp
    refine ⟨fun ⟨i, a⟩ => ?_, fun ⟨i, a⟩ ρ hρ => ?_, fun ⟨i, a⟩ ⟨j, b⟩ ρ hρ hij hγ => ?_⟩
    · obtain ⟨β, hβ, hs⟩ := h i
      constructor
      · have := hs a 0
        rw [Path.source, planeDisc_basePoint] at this
        rw [this]
        norm_num
      · have := hs a 1
        rw [Path.target, hβ, Equiv.permCongr_apply, Equiv.symm_apply_apply,
          planeDisc_basePoint] at this
        rw [show (1 : ℝ) = (1 + ((1 : I) : ℝ)) / 2 by norm_num, ← this]
        rfl
    · obtain ⟨β, -, hs⟩ := h i
      rw [← hval i ρ hρ, ← hs]
      exact mem_ball_zero_iff.1 (Subtype.prop _)
    · obtain rfl : i = j := hij
      obtain ⟨β, -, hs⟩ := h i
      rw [← hval i ρ hρ, ← hs, ← hs] at hγ
      have := β.injective _ ((planeDisc (k.2 i)).injective (Subtype.ext hγ))
      rw [(number _ _).injective this]

end SharedLemmasB.CableBraids
