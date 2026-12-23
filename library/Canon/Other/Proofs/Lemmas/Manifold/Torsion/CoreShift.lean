import Canon.Other.Proofs.Lemmas.Manifold.TangentFamilySum
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PushField

/-!
# Fields shifted to a collar of cores

About a subcomplex the weight of the vertices off it grows along the field that scales their
coordinates, and so along every mixture of the singular fields of a triangulation and of its
subdivision along flags. Hence a mixture can be changed on a small collar, through the scaling
field and a second field, to a third one next to the subcomplex, without new zeros.

## Main definitions

* `Canon.SmoothTriangulation.offWeight`, `Canon.scaleOff`;
* `Canon.SmoothTriangulation.coreShift`.

## Main results

* `Canon.SmoothTriangulation.coreShift_ne_zero`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_segment_scale_mixField_ne_zero`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace Canon

/-- The field that scales the coordinates of some vertices and keeps the sum. -/
def scaleOff {ι : Type*} [DecidableEq ι] (D : Finset ι) (y : ι → ℝ) (v : ι) : ℝ :=
  if v ∈ D then y v * (1 - ∑ w ∈ D, y w) else -(y v * ∑ w ∈ D, y w)

theorem sum_scaleOff {ι : Type*} [DecidableEq ι] (D : Finset ι) (y : ι → ℝ) :
    ∑ v ∈ D, scaleOff D y v = (∑ v ∈ D, y v) * (1 - ∑ v ∈ D, y v) := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => if_pos hv

theorem continuous_scaleOff {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    Continuous (scaleOff D) := by
  refine continuous_pi fun v => ?_
  unfold scaleOff
  split_ifs <;> fun_prop

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] {T T' : SmoothTriangulation n M}

variable (T') in
/-- The weight of some vertices at a point. -/
def offWeight (D : Finset (Fin T'.numVertices)) (q : M) : ℝ :=
  ∑ v ∈ D, (T'.homeo.symm q).1 v

omit [Nonempty M] in
theorem continuous_offWeight (D : Finset (Fin T'.numVertices)) :
    Continuous (T'.offWeight D) := by
  unfold offWeight; fun_prop

omit [Nonempty M] in
theorem isParallel_scaleOff (D : Finset (Fin T'.numVertices)) : T'.IsParallel (scaleOff D) :=
  fun t _ y hy => by
    refine ⟨?_, fun v hv => by simp [scaleOff, hv]⟩
    rw [← Finset.sum_add_sum_compl D, sum_scaleOff,
      show ∑ v ∈ Dᶜ, scaleOff D y v = ∑ v ∈ Dᶜ, -(y v * ∑ w ∈ D, y w) from
        Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv), Finset.sum_neg_distrib,
      ← Finset.sum_mul, eq_sub_of_add_eq' ((Finset.sum_add_sum_compl D y).trans hy.1.2)]
    ring

variable (T') in
/-- The third field next to the subcomplex off which `D` spans, then the second, the scaling field,
and the first from four times the width `e` on. -/
def coreShift (D : Finset (Fin T'.numVertices)) (e : ℝ)
    (b R X : ∀ q : M, TangentSpace (𝓡 n) q) (q : M) : TangentSpace (𝓡 n) q :=
  let c : ℕ → ℝ := fun k => projIcc 0 1 zero_le_one (T'.offWeight D q / e - k)
  (1 - c 3) • ((1 - c 2) • ((1 - c 1) • b q + c 1 • R q) + c 2 • T'.pushField (scaleOff D) q) +
    c 3 • X q

variable {D : Finset (Fin T'.numVertices)} {e : ℝ} {b R X : ∀ q : M, TangentSpace (𝓡 n) q}
  {q : M}

omit [Nonempty M] in
theorem projIcc_offWeight_of_le {k : ℕ} (he : 0 < e) (h : T'.offWeight D q ≤ k * e) :
    (projIcc 0 1 zero_le_one (T'.offWeight D q / e - k) : ℝ) = 0 := by
  rw [projIcc_of_le_left _ (sub_nonpos.2 ((div_le_iff₀ he).2 h))]

omit [Nonempty M] in
theorem projIcc_offWeight_of_ge {k : ℕ} (he : 0 < e) (h : (k + 1) * e ≤ T'.offWeight D q) :
    (projIcc 0 1 zero_le_one (T'.offWeight D q / e - k) : ℝ) = 1 := by
  rw [projIcc_of_right_le _ (le_sub_iff_add_le'.2 ((le_div_iff₀ he).2 h))]

/-- Up to the width the shifted field is the field next to the subcomplex. -/
theorem coreShift_of_le (he : 0 < e) (h : T'.offWeight D q ≤ e) :
    T'.coreShift D e b R X q = b q := by
  have h1 := projIcc_offWeight_of_le (k := 1) he (h.trans (by simp))
  have h2 := projIcc_offWeight_of_le (k := 2) he (h.trans (by push_cast; linarith))
  have h3 := projIcc_offWeight_of_le (k := 3) he (h.trans (by push_cast; linarith))
  simp only [coreShift, h1, h2, h3, sub_zero, one_smul, zero_smul, add_zero]

/-- From four times the width on the field is not changed. -/
theorem coreShift_of_ge (he : 0 < e) (h : 4 * e ≤ T'.offWeight D q) :
    T'.coreShift D e b R X q = X q := by
  have h3 := projIcc_offWeight_of_ge (k := 3) he (le_trans (by norm_num) h)
  simp only [coreShift, h3, sub_self, one_smul, zero_smul, zero_add]

/-- The shifted field has no zero where neighbouring ones of the fields have no zero combination. -/
theorem coreShift_ne_zero (he : 0 < e)
    (hbR : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • b q + s • R q ≠ 0)
    (hRS : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • R q + s • T'.pushField (scaleOff D) q ≠ 0)
    (hSX : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • T'.pushField (scaleOff D) q + s • X q ≠ 0) :
    T'.coreShift D e b R X q ≠ 0 := by
  have hI : ∀ k : ℕ, (projIcc 0 1 zero_le_one (T'.offWeight D q / e - k) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun k => Subtype.coe_prop _
  rcases le_total (T'.offWeight D q) (2 * e) with h | h
  · have h2 := projIcc_offWeight_of_le (k := 2) he (by simpa using h)
    have h3 := projIcc_offWeight_of_le (k := 3) he (h.trans (by push_cast; linarith))
    simp only [coreShift, h2, h3, sub_zero, one_smul, zero_smul, add_zero]
    exact hbR _ (hI 1)
  have h1 := projIcc_offWeight_of_ge (k := 1) he (le_trans (by norm_num) h)
  rcases le_total (T'.offWeight D q) (3 * e) with h' | h'
  · have h3 := projIcc_offWeight_of_le (k := 3) he (by simpa using h')
    simp only [coreShift, h1, h3, sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add]
    exact hRS _ (hI 2)
  · have h2 := projIcc_offWeight_of_ge (k := 2) he (le_trans (by norm_num) h')
    simp only [coreShift, h1, h2, sub_self, one_smul, zero_smul, zero_add]
    exact hSX _ (hI 3)

variable {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- Next to a subcomplex no combination of the scaling field with a mixture of the singular fields
vanishes. -/
theorem IsFlagSubdivision.exists_segment_scale_mixField_ne_zero (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) :
    ∃ ε > 0, ∀ q, 0 < T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q →
      T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C) q < ε →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        (1 - s) • T'.pushField (scaleOff (Finset.univ.filter fun v => ¬F v ⊆ C)) q +
          s • T.mixField T' (fun v => simplexBarycentre (F v)) 1 a q ≠ 0 := by
  classical
  set D := Finset.univ.filter fun v => ¬F v ⊆ C
  refine ⟨1 / (2 * T.numVertices + T'.numVertices + 2), by positivity,
    fun q hO hε a ha s hs h0 => ?_⟩
  rw [h.mixField_eq, ← pushField_combination, mul_one] at h0
  have hW := eq_zero_of_pushField_eq_zero ((isParallel_scaleOff D).combination
    (h.isParallel_flagField.combination isParallel_simplexField _ _) _ _) h0
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  set y := (T'.homeo.symm q).1
  have hO' : (2 * T.numVertices + T'.numVertices + 2) * ∑ v ∈ D, y v < 1 :=
    (lt_div_iff₀' (by positivity)).1 hε
  have hO0 : 0 < ∑ v ∈ D, y v := hO
  obtain ⟨x, hx, -⟩ := h.exists_linear (T'.homeo.symm q)
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 x.2
  have hQ := one_le_card_mul_sum_sq hxu
  rw [hx] at hQ
  set Q := ∑ i, (∑ v, y v • simplexBarycentre (F v)) i ^ 2
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hucard : (u.card : ℝ) ≤ T.numVertices := by exact_mod_cast card_finset_fin_le u
  have htcard : (t.card : ℝ) ≤ T'.numVertices := by exact_mod_cast card_finset_fin_le t
  have hflag : 0 < ∑ v ∈ D, flagField F y v := by
    refine sum_flagRate_pos hy (fun v hv w _ hvw => ?_) hO0 ?_
    · simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact fun hwC => hv (hvw.trans hwC)
    · by_contra hle
      have hle' := mul_le_mul_of_nonneg_left (not_lt.1 hle) (Nat.cast_nonneg (α := ℝ) u.card)
      nlinarith [mul_le_mul_of_nonneg_right hucard hO0.le]
  have hsimp : 0 < ∑ v ∈ D, simplexField y v := sum_simplexField_pos hy hO0 (by
    nlinarith [mul_le_mul_of_nonneg_right htcard hO0.le])
  have hscale : 0 < ∑ v ∈ D, scaleOff D y v := by
    rw [sum_scaleOff]
    have hpos : (0 : ℝ) ≤ 2 * T.numVertices + T'.numVertices + 1 := by positivity
    exact mul_pos hO0 (by nlinarith [mul_nonneg hpos hO0.le])
  have hsum := congrArg (fun W : Fin T'.numVertices → ℝ => ∑ v ∈ D, W v) hW
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Pi.zero_apply, Finset.sum_const_zero] at hsum
  have hmix : 0 < (1 - a) * ∑ v ∈ D, flagField F y v + a * ∑ v ∈ D, simplexField y v := by
    rcases ha.1.eq_or_lt with rfl | ha0
    · simpa using hflag
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ha.2) hflag.le) (mul_pos ha0 hsimp)
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp at hsum
    linarith
  · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hscale.le, mul_pos hs0 hmix]

end SmoothTriangulation

end Canon

end
