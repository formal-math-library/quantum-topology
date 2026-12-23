/-
The series of symmetric functions is unchanged by a translation of the variable.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Invariance
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Rotation.ValueMap

/-!
# Translations

The substitution `y ↦ y - t`, with `t ∈ ℂ[[x]]`, carries the window of `f` to that of
`f (x, y - t)`, commutes with `x`, and `y` goes to `y - t (0)` modulo multiples of `x`.  As the
symmetric function of a pair ignores scalars, the series of the two polynomials are equal.

## Main results

* `SkeinStructure.PlaneCurve.exists_translate`: the equivalence of the windows.
* `SkeinStructure.PlaneCurve.symSeries_comp`.
-/

open Set Module Polynomial

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {f : Polynomial (PowerSeries ℂ)} (t : PowerSeries ℂ) (L : ℕ)

/-- The automorphism of the translation is the substitution. -/
theorem algEquivAevalXAddC_neg_apply (h : Polynomial (PowerSeries ℂ)) :
    algEquivAevalXAddC (-t) h = h.comp (X - C t) := by
  rw [sub_eq_add_neg, ← C_neg]
  rfl

/-- The substitution `y ↦ y - t` on the windows. -/
theorem exists_translate (hf : f.Monic) :
    ∃ e : (Fin L × Fin f.natDegree → ℂ) ≃ₗ[ℂ] (Fin L × Fin (f.comp (X - C t)).natDegree → ℂ),
      ∀ h, e (toCoord f L h) = toCoord (f.comp (X - C t)) L (h.comp (X - C t)) := by
  set g := f.comp (X - C t) with hgdef
  have hg : g.Monic := hf.comp_X_sub_C t
  let τ := (algEquivAevalXAddC (-t)).restrictScalars ℂ
  have hτ : ∀ h, τ h = h.comp (X - C t) := algEquivAevalXAddC_neg_apply t
  have hmap : (truncIdeal f L).map (algEquivAevalXAddC (-t)) = truncIdeal g L := by
    rw [truncIdeal, truncIdeal, Ideal.map_span, image_pair, algEquivAevalXAddC_neg_apply,
      algEquivAevalXAddC_neg_apply, C_comp]
  let ψ := (toCoord g L).comp τ.toLinearMap
  have hψ : Function.Surjective ψ := (toCoord_surjective hg).comp τ.surjective
  have hker : LinearMap.ker (toCoord f L) = LinearMap.ker ψ := by
    ext h
    simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      toCoord_eq_zero_iff hf, toCoord_eq_zero_iff hg, hτ, ← hmap]
    rw [← algEquivAevalXAddC_neg_apply t h]
    refine ⟨Ideal.mem_map_of_mem _, fun h' => ?_⟩
    obtain ⟨h₀, hh₀, e⟩ := (Ideal.mem_map_iff_of_surjective _
      (algEquivAevalXAddC (-t)).surjective).1 h'
    exact (algEquivAevalXAddC (-t)).injective e ▸ hh₀
  refine ⟨((toCoord f L).quotKerEquivOfSurjective (toCoord_surjective hf)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ ψ.quotKerEquivOfSurjective hψ, fun h => ?_⟩
  have e1 : ((toCoord f L).quotKerEquivOfSurjective (toCoord_surjective hf)).symm (toCoord f L h) =
      Submodule.Quotient.mk h := (LinearEquiv.symm_apply_eq _).2 rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e1, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, ← hτ]
  rfl

variable {t L}

/-- Below the degree of `f` a translation keeps the coefficient of `y ^ (n - 1)`. -/
theorem coeff_comp_X_sub_C {p : Polynomial (PowerSeries ℂ)} {m : ℕ} (hp : p.natDegree ≤ m) :
    (p.comp (X - C t)).coeff m = p.coeff m := by
  have hd : (p.comp (X - C t)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  rcases hp.lt_or_eq with h | h
  · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]
  · subst h
    conv_lhs => rw [← hd]
    rw [coeff_natDegree, coeff_natDegree, leadingCoeff_comp (by simp), leadingCoeff_X_sub_C,
      one_pow, mul_one]

/-- A translation keeps the top coefficient. -/
theorem topCoeff_toCoord_comp (hf : f.Monic) (h : Polynomial (PowerSeries ℂ)) :
    topCoeff L (f.comp (X - C t)).natDegree
        (toCoord (f.comp (X - C t)) L (h.comp (X - C t))) =
      topCoeff L f.natDegree (toCoord f L h) := by
  have hd : (f.comp (X - C t)).natDegree = f.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  unfold topCoeff
  by_cases hn : 0 < L ∧ 0 < f.natDegree
  · rw [dif_pos hn, dif_pos (by rwa [hd]), LinearMap.proj_apply, LinearMap.proj_apply,
      toCoord_apply, toCoord_apply]
    simp only [hd]
    rw [← coeff_comp_X_sub_C (t := t) (m := f.natDegree - 1) (p := h %ₘ f)
      (by have := natDegree_modByMonic_lt h hf (by rintro rfl; simp at hn); omega)]
    congr 2
    refine ((div_modByMonic_unique ((h /ₘ f).comp (X - C t)) _ (hf.comp_X_sub_C t) ⟨?_, ?_⟩).2)
    · rw [← mul_comp, ← add_comp, modByMonic_add_div]
    · refine degree_lt_degree ?_
      rw [hd, natDegree_comp, natDegree_X_sub_C, mul_one]
      exact natDegree_modByMonic_lt h hf (by rintro rfl; simp at hn)
  · rw [dif_neg hn, dif_neg (by rwa [hd])]
    rfl

/-- A translation does not change the series of symmetric functions. -/
theorem symSeries_comp (f : Polynomial (PowerSeries ℂ)) (hf : f.Monic) (t : PowerSeries ℂ) :
    symSeries (f.comp (Polynomial.X - Polynomial.C t)) = symSeries f := by
  refine PowerSeries.ext fun l => ?_
  set g := f.comp (X - C t) with hgdef
  have hg : g.Monic := hf.comp_X_sub_C t
  obtain ⟨e, he⟩ := exists_translate t (l + 1) hf
  have heX : ∀ v, e (mulX (l + 1) f.natDegree v) = mulX (l + 1) g.natDegree (e v) := fun v => by
    obtain ⟨h, rfl⟩ := toCoord_surjective hf v
    rw [← toCoord_C_X_mul, he, he, mul_comp, C_comp, toCoord_C_X_mul]
  have heY : ∀ h, e (mulY f (l + 1) f.natDegree (toCoord f (l + 1) h)) =
      toCoord g (l + 1) ((X - C t) * h.comp (X - C t)) := fun h => by
    rw [← toCoord_X_mul hf, he, mul_comp, X_comp]
  have hset : idealSubspaces g l = (fun W => W.map e.toLinearMap) '' idealSubspaces f l := by
    ext W'
    constructor
    · intro h'
      have hmap : (W'.comap e.toLinearMap).map e.toLinearMap = W' :=
        Submodule.map_comap_eq_of_surjective e.surjective W'
      refine ⟨W'.comap e.toLinearMap, ⟨fun v hv => ?_, fun v hv => ?_, ?_⟩, hmap⟩
      · simpa [heX] using h'.1 hv
      · obtain ⟨h, rfl⟩ := toCoord_surjective hf v
        simp only [Submodule.mem_comap, LinearEquiv.coe_coe, he, heY] at hv ⊢
        exact toCoord_mul_mem hg h'.1 h'.2.1 hv _
      · rw [← e.finrank_map_eq (W'.comap e.toLinearMap), hmap,
          show f.natDegree = g.natDegree by
            rw [hgdef, natDegree_comp, natDegree_X_sub_C, mul_one]]
        exact h'.2.2
    · rintro ⟨W, hW, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨_, hW.1 hv, heX v⟩
      · rintro _ ⟨v, hv, rfl⟩
        obtain ⟨h, rfl⟩ := toCoord_surjective hf v
        refine ⟨_, toCoord_mul_mem hf hW.1 hW.2.1 hv (X + C t), ?_⟩
        rw [LinearEquiv.coe_coe, he, he, mul_comp, add_comp, X_comp, C_comp, sub_add_cancel,
          toCoord_X_mul hg]
      · rw [e.finrank_map_eq, show g.natDegree = f.natDegree by
            rw [hgdef, natDegree_comp, natDegree_X_sub_C, mul_one]]
        exact hW.2.2
  rw [symSeries, symSeries, orbitSeries, orbitSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    hset]
  refine subspaceSum_image e fun W hW => ?_
  have hW' : W.map e.toLinearMap ∈ idealSubspaces g l := hset ▸ mem_image_of_mem _ hW
  refine idealValue_map (fun _ e' a η => omega_conj e' a η)
    (fun _ c a η => omega_add_scalar c a η) hf hg e hW.2.1 hW'.2.1 ?_
    (PowerSeries.constantCoeff t) (fun v hv => ?_) fun v _ => ?_
  · rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun T => W.map T) (LinearMap.ext heX)
  · obtain ⟨h, rfl⟩ := toCoord_surjective hf v
    rw [heY, he, ← toCoord_X_mul hg, ← map_sub, ← toCoord_C_C_mul, ← map_add]
    have hh : toCoord g (l + 1) (h.comp (X - C t)) ∈ W.map e.toLinearMap := ⟨_, hv, he h⟩
    refine ⟨_, toCoord_mul_mem hg hW'.1 hW'.2.1 hh
      (-C (PowerSeries.mk fun p => PowerSeries.coeff (p + 1) t)), ?_⟩
    rw [← toCoord_C_X_mul]
    congr 1
    have ht := congrArg (C (R := PowerSeries ℂ)) (PowerSeries.eq_X_mul_shift_add_const t)
    rw [map_add, map_mul] at ht
    linear_combination h.comp (X - C t) * ht
  · obtain ⟨h, rfl⟩ := toCoord_surjective hf v
    rw [he]
    exact topCoeff_toCoord_comp hf h

end SkeinStructure.PlaneCurve

end
