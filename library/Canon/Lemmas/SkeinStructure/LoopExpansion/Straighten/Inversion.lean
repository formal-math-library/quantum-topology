/-
A link with a round component is isotopic to one in which this component is a large oval.
-/
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.GeneralPosition
import Canon.Lemmas.SkeinStructure.LoopExpansion.Straighten.Oval

/-!
# A round component opened into a large oval

Let the first component of a link be the unit circle of the horizontal plane.  After a small
horizontal motion of the others the vertical line over the point `(1, 0)` misses them.  The
inversions in the points of this line above `(1, 0, ε)`, composed with reflections, then carry
the link, through links, to one in which the circle is an oval of size `1 / ε` and the other
components stay within a bound that does not depend on `ε`.

## Main results

* `SkeinStructure.LoopExpansion.exists_isotopicB_inversion`.
* `SkeinStructure.LoopExpansion.exists_isotopicB_oval`.
-/

open Set Kontsevich
open scoped ContDiff Manifold

noncomputable section

namespace SkeinStructure.LoopExpansion

/-- **Inversion through links.** If a link misses the closed half-line above `(0, 0, 1)` of the
vertical axis, it is isotopic to its image under the inversion in that point followed by a
reflection and a translation. -/
theorem exists_isotopicB_inversion {n : ℕ} (L : Link3 n)
    (h : ∀ i t, L i t 0 = 0 → L i t 1 = 0 → L i t 2 < 1) :
    ∃ L' : Link3 n, L.IsotopicB L' ∧ ∀ i t, L' i t =
      !₂[L i t 0 / (L i t 0 ^ 2 + L i t 1 ^ 2 + (1 - L i t 2) ^ 2),
        L i t 1 / (L i t 0 ^ 2 + L i t 1 ^ 2 + (1 - L i t 2) ^ 2),
        (L i t 2 - (L i t 0 ^ 2 + L i t 1 ^ 2 + L i t 2 ^ 2)) /
          (L i t 0 ^ 2 + L i t 1 ^ 2 + (1 - L i t 2) ^ 2)] := by
  let σ := Real.smoothTransition
  let N : Fin n → ℝ → ℝ := fun i t => L i t 0 ^ 2 + L i t 1 ^ 2 + L i t 2 ^ 2
  let D : ℝ → Fin n → ℝ → ℝ := fun u i t =>
    (σ u * L i t 0) ^ 2 + (σ u * L i t 1) ^ 2 + (1 - σ u * L i t 2) ^ 2
  have hD : ∀ u i t, 0 < D u i t := by
    intro u i t
    by_contra hle
    have h0 := sq_nonneg (σ u * L i t 0)
    have h1 := sq_nonneg (σ u * L i t 1)
    have h2 := sq_nonneg (1 - σ u * L i t 2)
    simp only [D, not_lt] at hle
    have e0 : σ u * L i t 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have e1 : σ u * L i t 1 = 0 := sq_eq_zero_iff.1 (by linarith)
    have e2 : 1 - σ u * L i t 2 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hσ : σ u ≠ 0 := fun e => by rw [e] at e2; linarith
    have hlt := h i t ((mul_eq_zero.1 e0).resolve_left hσ) ((mul_eq_zero.1 e1).resolve_left hσ)
    have hσ0 : 0 < σ u := lt_of_le_of_ne (Real.smoothTransition.nonneg u) (Ne.symm hσ)
    have hσ1 : σ u ≤ 1 := Real.smoothTransition.le_one u
    nlinarith
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    !₂[L i t 0 / D u i t, L i t 1 / D u i t, (L i t 2 - σ u * N i t) / D u i t]
  have hcoord : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × ℝ => L i p.2 j := fun i j =>
    (contDiff_euclidean.1 (L.contDiff i) j).comp contDiff_snd
  have hσc : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hNc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => N i p.2 := fun i =>
    (((hcoord i 0).pow 2).add ((hcoord i 1).pow 2)).add ((hcoord i 2).pow 2)
  have hDc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => D p.1 i p.2 := fun i =>
    (((hσc.mul (hcoord i 0)).pow 2).add ((hσc.mul (hcoord i 1)).pow 2)).add
      ((contDiff_const.sub (hσc.mul (hcoord i 2))).pow 2)
  have hΓc : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 i p.2 := by
    intro i
    rw [contDiff_euclidean]
    intro j
    have hne : ∀ p : ℝ × ℝ, D p.1 i p.2 ≠ 0 := fun p => (hD p.1 i p.2).ne'
    fin_cases j
    · simpa [Γ] using (hcoord i 0).fun_div (hDc i) hne
    · simpa [Γ] using (hcoord i 1).fun_div (hDc i) hne
    · simpa [Γ] using ((hcoord i 2).sub (hσc.mul (hNc i))).fun_div (hDc i) hne
  -- the inverse map
  let E : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun u z =>
    1 + 2 * σ u * z 2 + σ u ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)
  let G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u z =>
    !₂[z 0 / E u z, z 1 / E u z, (z 2 + σ u * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)) / E u z]
  have hM : ∀ u i t, Γ u i t 0 ^ 2 + Γ u i t 1 ^ 2 + Γ u i t 2 ^ 2 = N i t / D u i t := by
    intro u i t
    have hne := (hD u i t).ne'
    show (L i t 0 / D u i t) ^ 2 + (L i t 1 / D u i t) ^ 2 +
      ((L i t 2 - σ u * N i t) / D u i t) ^ 2 = _
    field_simp
    simp only [N, D]
    ring
  have hE : ∀ u i t, E u (Γ u i t) = 1 / D u i t := by
    intro u i t
    have hne := (hD u i t).ne'
    simp only [E]
    rw [hM]
    show 1 + 2 * σ u * ((L i t 2 - σ u * N i t) / D u i t) + σ u ^ 2 * (N i t / D u i t) = _
    field_simp
    simp only [N, D]
    ring
  have hGΓ : ∀ u i t, G u (Γ u i t) = L i t := by
    intro u i t
    have hne := (hD u i t).ne'
    simp only [G]
    rw [hM, hE]
    ext j
    fin_cases j <;> simp [Γ] <;> field_simp
    ring
  have hinj : ∀ u i j s t, Γ u i s = Γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
    fun u i j s t e => L.injective (by rw [← hGΓ u i s, ← hGΓ u j t, e])
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ, D, N, L.periodic i t]
  have hderiv : ∀ u i t, deriv (Γ u i) t ≠ 0 := by
    intro u i t h0
    have hcur : ContDiff ℝ ∞ (Γ u i) := (hΓc i).comp (contDiff_const.prodMk contDiff_id)
    have hne : E u (Γ u i t) ≠ 0 := by rw [hE]; exact one_div_ne_zero (hD u i t).ne'
    have hG : DifferentiableAt ℝ (G u) (Γ u i t) := by
      rw [differentiableAt_euclidean]
      intro j
      fin_cases j <;> simp only [G, E] at hne ⊢ <;> simp <;>
        fun_prop (disch := exact hne)
    have hd : HasDerivAt (G u ∘ Γ u i) (fderiv ℝ (G u) (Γ u i t) 0) t :=
      hG.hasFDerivAt.comp_hasDerivAt t (h0 ▸ (hcur.differentiable (by simp) t).hasDerivAt)
    rw [show G u ∘ Γ u i = L i from funext fun s => hGΓ u i s, map_zero] at hd
    exact L.deriv_ne_zero i t hd.deriv
  refine ⟨Knot.Link.ofContDiff (Γ 1) (fun i => (hΓc i).comp (contDiff_const.prodMk contDiff_id))
    (hper 1) (hderiv 1) (hinj 1), ?_, fun i t => ?_⟩
  · refine Knot.Link.isotopic_of_curveFamily L _ Γ hΓc (fun u _ => hper u) (fun u _ => hderiv u)
      (fun u _ => hinj u) (fun i t => ?_) fun _ _ => rfl
    ext j
    fin_cases j <;> simp [Γ, D, N, σ, Real.smoothTransition.zero]
  · show Γ 1 i t = _
    simp [Γ, D, N, σ, Real.smoothTransition.one]

/-- The linear part of the map that puts the opened circle into the vertical plane, at the time
`u`: two quarter turns and a shear. -/
def uprightMap (ε u : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let c := Real.cos (u * (Real.pi / 2))
  let s := Real.sin (u * (Real.pi / 2))
  let X := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  let Y := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  let Z := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![c • X - s • Z,
      c • Y - s • (s • X + c • Z) - (u * (ε / 2)) • (c • X - s • Z),
      s • Y + c • (s • X + c • Z)])

/-- The coordinates of the image. -/
theorem uprightMap_apply (ε u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    uprightMap ε u p =
      !₂[Real.cos (u * (Real.pi / 2)) * p 0 - Real.sin (u * (Real.pi / 2)) * p 2,
        Real.cos (u * (Real.pi / 2)) * p 1 - Real.sin (u * (Real.pi / 2)) *
          (Real.sin (u * (Real.pi / 2)) * p 0 + Real.cos (u * (Real.pi / 2)) * p 2) -
          u * (ε / 2) *
            (Real.cos (u * (Real.pi / 2)) * p 0 - Real.sin (u * (Real.pi / 2)) * p 2),
        Real.sin (u * (Real.pi / 2)) * p 1 + Real.cos (u * (Real.pi / 2)) *
          (Real.sin (u * (Real.pi / 2)) * p 0 + Real.cos (u * (Real.pi / 2)) * p 2)] := by
  ext j
  fin_cases j <;> simp [uprightMap] <;> ring

/-- The map is injective at every time. -/
theorem uprightMap_injective (ε u : ℝ) : Function.Injective (uprightMap ε u) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h0 := congrArg (fun q => q 0) hp
  have h1 := congrArg (fun q => q 1) hp
  have h2 := congrArg (fun q => q 2) hp
  simp [uprightMap_apply] at h0 h1 h2
  have hcs := Real.sin_sq_add_cos_sq (u * (Real.pi / 2))
  generalize Real.cos (u * (Real.pi / 2)) = c at *
  generalize Real.sin (u * (Real.pi / 2)) = s at *
  rw [h0, mul_zero, sub_zero] at h1
  have hy : p 1 = 0 := by linear_combination c * h1 + s * h2 - p 1 * hcs
  have hw : s * p 0 + c * p 2 = 0 := by
    linear_combination (-s) * h1 + c * h2 - (s * p 0 + c * p 2) * hcs
  ext j
  fin_cases j
  · show p 0 = 0
    linear_combination c * h0 + s * hw - p 0 * hcs
  · exact hy
  · show p 2 = 0
    linear_combination -s * h0 + c * hw - p 2 * hcs

/-- The map depends smoothly on the time and the point. -/
theorem contDiff_uprightMap (ε : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => uprightMap ε q.1 q.2 := by
  simp only [uprightMap_apply]
  rw [contDiff_euclidean]
  intro j
  fin_cases j <;> simp <;> fun_prop

variable {m : ℕ}

/-- The image of a point under the inversion above `(0, 0, 1)` followed by the upright map has
the coordinates of the inverted vector from that point. -/
theorem uprightMap_inversion_apply (ε : ℝ) {X Y Z D : ℝ} (hD : D = X ^ 2 + Y ^ 2 + (1 - Z) ^ 2)
    (hD0 : D ≠ 0) :
    uprightMap ε 1 !₂[X / D, Y / D, (Z - (X ^ 2 + Y ^ 2 + Z ^ 2)) / D] +
        !₂[-1, ε / 2 - 1 / 2, 0] =
      !₂[-((1 - Z) / D), -(X / D) + ε / 2 * ((1 - Z) / D) - 1 / 2, Y / D] := by
  have hlast : (Z - (X ^ 2 + Y ^ 2 + Z ^ 2)) / D = (1 - Z) / D - 1 := by
    field_simp
    rw [hD]
    ring
  ext j
  fin_cases j <;> simp [uprightMap_apply, hlast] <;> ring

/-- **Clearing a vertical line.** The components other than a round one move a little, so that
they keep away from the vertical line over `(1, 0)`. -/
theorem exists_isotopicB_clear (L : Link3 (m + 1)) (hL : ∀ t, L 0 t = Knot.unknotCurve t) :
    ∃ (L₁ : Link3 (m + 1)) (ρ : ℝ), L.IsotopicB L₁ ∧ (∀ t, L₁ 0 t = Knot.unknotCurve t) ∧ 0 < ρ ∧
      ∀ (i : Fin m) t, ρ ^ 2 ≤ (L₁ i.succ t 0 - 1) ^ 2 + L₁ i.succ t 1 ^ 2 := by
  classical
  -- the other components keep a distance from the circle
  have hcpt : ∀ i, IsCompact (range (L i)) := fun i =>
    (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contDiff i).continuous
  obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist (hcpt 0)
    (isCompact_iUnion fun i : Fin m => hcpt i.succ).isClosed (by
      rw [Set.disjoint_left]
      rintro _ ⟨t, rfl⟩ hmem
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hmem
      exact Fin.succ_ne_zero i (L.injective hs).1)
  -- a horizontal motion clearing the vertical line over `(1, 0)`
  let sh : Fin m → ℝ → ℝ × ℝ := fun i t => (L i.succ t 0, L i.succ t 1)
  have hsh : ∀ i, ContDiff ℝ ∞ (sh i) := fun i =>
    (contDiff_euclidean.1 (L.contDiff _) 0).prodMk (contDiff_euclidean.1 (L.contDiff _) 1)
  obtain ⟨q, hqball, hq⟩ : ∃ q ∈ Metric.ball ((1 : ℝ), (0 : ℝ)) ((r : ℝ) / 2),
      q ∉ ⋃ i, range (sh i) := by
    refine Set.not_subset.1 fun hsub => (Metric.measure_ball_pos MeasureTheory.volume _
      (half_pos (NNReal.coe_pos.2 hr))).ne' (MeasureTheory.measure_mono_null hsub
        (MeasureTheory.measure_iUnion_null fun i => ?_))
    have h := null_image_point ((hsh i).differentiable (by simp)).neg 0
    simpa using h
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin 3), d = !₂[1 - q.1, -q.2, 0] := ⟨_, rfl⟩
  have hdn : ‖d‖ < r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hqball
    obtain ⟨h1, h2⟩ := hqball
    rw [hd, EuclideanSpace.norm_eq]
    rw [Real.sqrt_lt' (NNReal.coe_pos.2 hr)]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    simp
    nlinarith [abs_lt.1 h1, abs_lt.1 h2, sq_abs (q.1 - 1), sq_abs q.2]
  set A : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun _ _ => ContinuousLinearMap.id ℝ _
  set b : Fin (m + 1) → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u => if i = 0 then 0 else u • d
    with hb
  have hbc : ∀ i, ContDiff ℝ ∞ (b i) := fun i => by
    rcases eq_or_ne i 0 with h | h
    · simp only [hb, h, if_true]; exact contDiff_const
    · simp only [hb, h, if_false]; exact contDiff_id.smul contDiff_const
  have hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, L i s + b i u = L j t + b j u → i = j := by
    intro u hu i j s t e
    have key : ∀ (i : Fin m) s t, L i.succ s + u • d ≠ L 0 t := by
      intro i s t e
      have h := hdist _ ⟨t, rfl⟩ _ (mem_iUnion.2 ⟨i, s, rfl⟩)
      rw [← e, edist_dist, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1,
        ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff'] at h
      nlinarith [h.1, hu.2, norm_nonneg d]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · simp only [hb, if_true, Fin.succ_ne_zero, if_false, add_zero] at e
      exact absurd e.symm (key j' t s)
    · simp only [hb, if_true, Fin.succ_ne_zero, if_false, add_zero] at e
      exact absurd e (key i' s t)
    · simp only [hb, Fin.succ_ne_zero, if_false, add_left_inj] at e
      exact (L.injective e).1
  obtain ⟨L₁, hiso₁, hL₁⟩ : ∃ L₁ : Link3 (m + 1), L.IsotopicB L₁ ∧
      ∀ i t, L₁ i t = L i t + b i 1 := by
    refine ⟨Knot.Link.ofContDiff (fun i t => L i t + b i 1)
      (fun i => (L.contDiff i).add contDiff_const) (fun i t => by simp only [L.periodic i t])
      (fun i t => by rw [deriv_add_const]; exact L.deriv_ne_zero i t)
      (fun i j s t e => ?_), ?_, fun _ _ => rfl⟩
    · obtain rfl := hdisj 1 (right_mem_Icc.2 zero_le_one) i j s t e
      exact L.injective (add_right_cancel e)
    · refine Knot.Link.isotopic_of_affineFamily L L _ A b (fun i => contDiff_snd) hbc
        (fun u _ i => fun _ _ h => h) hdisj (fun i t => ?_) fun _ _ => rfl
      rcases eq_or_ne i 0 with h | h <;> simp [A, hb, h]
  have hU : ∀ t, L₁ 0 t = Knot.unknotCurve t := fun t => by simp [hL₁, hb, hL]
  -- the distance from the vertical line
  let dv : Fin m → ℝ → ℝ := fun i t => (L₁ i.succ t 0 - 1) ^ 2 + L₁ i.succ t 1 ^ 2
  have hdvpos : ∀ i t, 0 < dv i t := by
    intro i t
    by_contra hle
    simp only [dv, not_lt] at hle
    have e0 : L₁ i.succ t 0 - 1 = 0 := by nlinarith [sq_nonneg (L₁ i.succ t 1)]
    have e1 : L₁ i.succ t 1 = 0 := by nlinarith [sq_nonneg (L₁ i.succ t 0 - 1)]
    simp [hL₁, hb, hd] at e0 e1
    exact hq (mem_iUnion.2 ⟨i, t, Prod.ext (by show L i.succ t 0 = q.1; linarith)
      (by show L i.succ t 1 = q.2; linarith)⟩)
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ i t, ρ ^ 2 ≤ dv i t := by
    have hc : ∀ i, Continuous (dv i) := fun i => by
      have h0 : Continuous fun t => L₁ i.succ t 0 :=
        (contDiff_euclidean.1 (L₁.contDiff _) 0).continuous
      have h1 : Continuous fun t => L₁ i.succ t 1 :=
        (contDiff_euclidean.1 (L₁.contDiff _) 1).continuous
      exact ((h0.sub continuous_const).pow 2).add (h1.pow 2)
    have hp : ∀ i, Function.Periodic (dv i) (2 * Real.pi) := fun i t => by
      simp only [dv, L₁.periodic i.succ t]
    have hS : IsCompact (⋃ i, range (dv i)) := isCompact_iUnion fun i =>
      (hp i).compact_of_continuous Real.two_pi_pos.ne' (hc i)
    obtain ⟨e, he, hmem⟩ : ∃ e, 0 < e ∧ ∀ x ∈ ⋃ i, range (dv i), e ≤ x := by
      rcases (⋃ i, range (dv i)).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [h]; exact notMem_empty x)⟩
      · obtain ⟨x₀, hx₀, hmin⟩ := hS.exists_isMinOn h continuousOn_id
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx₀
        exact ⟨dv i t, hdvpos i t, hmin⟩
    exact ⟨Real.sqrt e, Real.sqrt_pos.2 he, fun i t => (Real.sq_sqrt he.le).trans_le
      (hmem _ (mem_iUnion.2 ⟨i, t, rfl⟩))⟩
  exact ⟨L₁, ρ, hiso₁, hU, hρ, hρle⟩

/-- **A round component becomes a large oval.** A link whose first component is the unit circle of
the horizontal plane is isotopic, for every small `ε`, to a link with the oval of `ε` as first
component and the other components within a bound that does not depend on `ε`. -/
theorem exists_isotopicB_oval (L : Link3 (m + 1)) (hL : ∀ t, L 0 t = Knot.unknotCurve t) :
    ∃ R : ℝ, 0 < R ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ L' : Link3 (m + 1), L.IsotopicB L' ∧
      (∀ t, L' 0 t = ofBoxSpace (oval ε (t / (2 * Real.pi)))) ∧
      ∀ (i : Fin m) t j, |L' i.succ t j| ≤ R := by
  obtain ⟨L₁, ρ, hiso₁, hU, hρ, hρle⟩ := exists_isotopicB_clear L hL
  refine ⟨2 / ρ + 1, by positivity, fun ε hε hε1 => ?_⟩
  -- the inversion
  obtain ⟨o, ho⟩ : ∃ o : EuclideanSpace ℝ (Fin 3), o = !₂[-1, 0, 1 - ε] := ⟨_, rfl⟩
  set L₂ : Link3 (m + 1) := L₁.mapAffine (ContinuousLinearMap.id ℝ _) Function.injective_id o
    with hL₂def
  have hL₂ : ∀ i t, L₂ i t = L₁ i t + o := fun i t => rfl
  have hiso₂ : L₁.IsotopicB L₂ := Knot.Link.isotopic_of_translation o hL₂
  obtain ⟨L₃, hiso₃, hL₃⟩ := exists_isotopicB_inversion L₂ fun i t h0 h1 => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp [hL₂, hU, Knot.unknotCurve, ho]
      linarith
    · exfalso
      simp [hL₂, ho] at h0 h1
      have := hρle i' t
      rw [h1, show L₁ i'.succ t 0 = 1 by linarith] at this
      nlinarith
  -- upright
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : EuclideanSpace ℝ (Fin 3), b₁ = !₂[-1, ε / 2 - 1 / 2, 0] := ⟨_, rfl⟩
  set L₄ : Link3 (m + 1) := L₃.mapAffine (uprightMap ε 1) (uprightMap_injective ε 1) b₁ with hL₄
  have hiso₄ : L₃.IsotopicB L₄ := Knot.Link.isotopic_of_linearFamily L₃ L₃ L₄ (uprightMap ε)
    (fun u => u • b₁) (contDiff_uprightMap ε) (contDiff_id.smul contDiff_const)
    (fun u _ => uprightMap_injective ε u)
    (fun i t => by ext j; fin_cases j <;> simp [uprightMap_apply])
    (fun i t => by simp [hL₄])
  refine ⟨L₄, hiso₁.trans (hiso₂.trans (hiso₃.trans hiso₄)), fun t => ?_, fun i t j => ?_⟩
  · have e : 2 * Real.pi * (t / (2 * Real.pi)) = t := mul_div_cancel₀ t (by positivity)
    have hpos := ovalDen_pos hε (t / (2 * Real.pi))
    simp only [ovalDen, e] at hpos
    have hs := Real.sin_sq_add_cos_sq t
    have hkey : (Real.cos t + -1) ^ 2 + Real.sin t ^ 2 + ε ^ 2 =
        2 * (1 - Real.cos t) + ε ^ 2 := by linear_combination hs
    obtain ⟨Dt, hDt⟩ : ∃ Dt, Dt = 2 * (1 - Real.cos t) + ε ^ 2 := ⟨_, rfl⟩
    rw [← hDt] at hpos hkey
    ext j
    simp only [hL₄, Knot.Link.mapAffine_apply, uprightMap_apply, hL₃, hL₂, hU, ho, hb₁]
    fin_cases j <;>
      simp [Knot.unknotCurve, ofBoxSpace_apply, oval, ovalDen, e, hkey, ← hDt] <;>
      field_simp <;>
      first | linear_combination hkey | linear_combination (-ε) * hkey - hDt
  · have hb' := hρle i t
    obtain ⟨X, hX⟩ : ∃ X, X = L₂ i.succ t 0 := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = L₂ i.succ t 1 := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = L₂ i.succ t 2 := ⟨_, rfl⟩
    have hX' : X = L₁ i.succ t 0 - 1 := by simp [hX, hL₂, ho]; ring
    have hY' : Y = L₁ i.succ t 1 := by simp [hY, hL₂, ho]
    rw [← hX', ← hY'] at hb'
    obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = X ^ 2 + Y ^ 2 + (1 - Z) ^ 2 := ⟨_, rfl⟩
    have hDρ : ρ ^ 2 ≤ Dd := by nlinarith [sq_nonneg (1 - Z)]
    have hDpos : 0 < Dd := lt_of_lt_of_le (by positivity) hDρ
    simp only [hL₄, Knot.Link.mapAffine_apply, hL₃, hb₁]
    rw [← hX, ← hY, ← hZ, ← hDd, uprightMap_inversion_apply ε hDd hDpos.ne']
    obtain ⟨k, hk⟩ : ∃ k, k = 1 / ρ := ⟨_, rfl⟩
    have hk0 : 0 < k := by rw [hk]; positivity
    have hbd : ∀ a : ℝ, a ^ 2 ≤ Dd → |a / Dd| ≤ k := by
      intro a ha
      rw [hk, abs_div, abs_of_pos hDpos, div_le_div_iff₀ hDpos hρ, one_mul]
      nlinarith [sq_abs a, abs_nonneg a, mul_nonneg (abs_nonneg a) hρ.le]
    have c0 := abs_le.1 (hbd X (by nlinarith [sq_nonneg Y, sq_nonneg (1 - Z)]))
    have c1 := abs_le.1 (hbd Y (by nlinarith [sq_nonneg X, sq_nonneg (1 - Z)]))
    have hz := hbd (1 - Z) (by nlinarith [sq_nonneg X, sq_nonneg Y])
    have c2 := abs_le.1 hz
    have hεz : |ε / 2 * ((1 - Z) / Dd)| ≤ k := by
      rw [abs_mul, abs_of_pos (half_pos hε)]
      nlinarith [abs_nonneg ((1 - Z) / Dd)]
    have c3 := abs_le.1 hεz
    have hR : 2 / ρ = 2 * k := by rw [hk]; ring
    rw [abs_le, hR]
    fin_cases j <;> simp <;> constructor <;> linarith [c0.1, c0.2, c1.1, c1.2, c2.1, c2.2]

end SkeinStructure.LoopExpansion
