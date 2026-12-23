/-
The sides of a face developed onto the standard ideal triangle.
-/
import Canon.Lemmas.Teichmuller.FaceLifts
import Canon.Lemmas.Teichmuller.StandardFace

/-!
# The sides of a developed face

Let `c` be a continuous parametrisation of the standard ideal triangle by the triangle of
barycentric coordinates, in normal form at the corner `k` (`Teichmuller.IsStandardFace c k`), and
suppose that it sends the side `k` of the triangle into the imaginary axis.  This is what happens
for a developed face of an ideal triangulation whose side `k` is glued to another face: the
neighbour is developed onto the ideal triangle with vertices `0`, `x`, `∞`, which meets the
standard ideal triangle along the imaginary axis only.

Then the side `k` is mapped *onto* the imaginary axis, the height growing with the barycentric
coordinate at the vertex `k + 1`, and every other point of the triangle is mapped to the left of
the axis.  No invariance of domain is needed: the heights along the side form a continuous
injective function on an interval, which tends to `0` at one end and to infinity at the other.

## Main statements

* `Teichmuller.re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle`: the two triangles
  meet in the axis.
* `Teichmuller.IsStandardFace.strictMono_im_sidePoint`: the height grows along the side.
* `Teichmuller.IsStandardFace.exists_sidePoint_eq`: every point of the axis is on the side.
* `Teichmuller.IsStandardFace.re_eq_zero_iff`, `Teichmuller.IsStandardFace.re_neg`: the side is
  the part of the face on the axis, and the rest of the face lies to the left.
* `Teichmuller.IsStandardFace.im_lt_im_iff`: the order of the heights along the side.
-/

open UpperHalfPlane Topology Surface Set Filter

namespace Teichmuller

/-- The standard ideal triangle and the ideal triangle with vertices `0`, `t`, `∞` have only
points of the imaginary axis in common. -/
theorem re_eq_zero_of_mem_standardTriangle_of_mem_shearedTriangle {t : ℝ} (ht : 0 < t) {z : ℍ}
    (h : z ∈ standardTriangle) (h' : z ∈ shearedTriangle t) : z.re = 0 :=
  le_antisymm h.2.1 ((mem_shearedTriangle_iff ht).1 h').1

/-- The point of the side `k` at the parameter `τ` tends to the vertex `k` when `τ` tends
to `0`. -/
theorem tendsto_sidePoint_zero (k : Fin 3) :
    Tendsto (sidePoint k) (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (cornerFilter k) := by
  have hc : Continuous (sideAt k) := by
    refine continuous_pi fun i => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  have h0 : sideAt k 0 = Pi.single k 1 := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [sideAt]
  rw [tendsto_comap_iff, ← h0]
  exact (hc.tendsto 0).comp tendsto_comap

/-- The point of the side `k` at the parameter `τ` tends to the vertex `k + 1` when `τ` tends
to `1`. -/
theorem tendsto_sidePoint_one (k : Fin 3) :
    Tendsto (sidePoint k) (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1))
      (cornerFilter (k + 1)) := by
  have hc : Continuous (sideAt k) := by
    refine continuous_pi fun i => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  have h1 : sideAt k 1 = Pi.single (k + 1) 1 := by
    fin_cases k <;> ext i <;> fin_cases i <;> simp [sideAt]
  rw [tendsto_comap_iff, ← h1]
  exact (hc.tendsto 1).comp tendsto_comap

/-- A point of the side `k` of the ideal triangle is the point of this side at the parameter
given by its barycentric coordinate at the vertex `k + 1`. -/
theorem exists_eq_sidePoint {k : Fin 3} {y : idealTriangle}
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) :
    ∃ τ : Ioo (0 : ℝ) 1, (τ : ℝ) = (y : Fin 3 → ℝ) (k + 1) ∧ y = sidePoint k τ := by
  have e := eq_sideAt y.2 hy
  have h0 : 0 < (y : Fin 3 → ℝ) (k + 1) := by
    rcases (y.2.1.1 (k + 1)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hs : ∑ i, (y : Fin 3 → ℝ) i = 1 := y.2.1.2
      have h3 : (y : Fin 3 → ℝ) k = 1 := by
        have hk : ∑ i, (y : Fin 3 → ℝ) i =
            (y : Fin 3 → ℝ) k + (y : Fin 3 → ℝ) (k + 1) + (y : Fin 3 → ℝ) (k + 2) := by
          fin_cases k <;> simp [Fin.sum_univ_three] <;> ring
        rw [hk, hy, ← h] at hs
        linarith
      exact y.2.2 k h3
  have h1 : (y : Fin 3 → ℝ) (k + 1) < 1 :=
    lt_of_le_of_ne (by
      have hs : ∑ i, (y : Fin 3 → ℝ) i = 1 := y.2.1.2
      calc (y : Fin 3 → ℝ) (k + 1) ≤ ∑ i, (y : Fin 3 → ℝ) i :=
            Finset.single_le_sum (fun i _ => y.2.1.1 i) (Finset.mem_univ _)
        _ = 1 := hs) (y.2.2 (k + 1))
  exact ⟨⟨_, h0, h1⟩, rfl, Subtype.ext e⟩

namespace IsStandardFace

variable {c : idealTriangle → ℍ} {k : Fin 3}

/-- The height of a face in normal form along a side mapped into the imaginary axis is a
strictly increasing function of the parameter of the side. -/
theorem strictMono_im_sidePoint (hc : Continuous c) (h : IsStandardFace c k)
    (hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (c y).re = 0) :
    StrictMono fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im := by
  have hcont : Continuous fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im :=
    UpperHalfPlane.continuous_im.comp (hc.comp (continuous_sidePoint k))
  have hinj : Function.Injective fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im := by
    intro τ τ' e
    have e' : c (sidePoint k τ) = c (sidePoint k τ') := by
      apply UpperHalfPlane.ext
      apply Complex.ext
      · change (c (sidePoint k τ)).re = (c (sidePoint k τ')).re
        rw [hside _ (sidePoint_add_two k τ), hside _ (sidePoint_add_two k τ')]
      · exact e
    have e2 := congrArg (fun y : idealTriangle => (y : Fin 3 → ℝ) (k + 1)) (h.1 e')
    apply Subtype.ext
    simpa [sidePoint] using e2
  have : Inhabited (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  rcases hcont.strictMono_of_inj hinj with hm | ha
  · exact hm
  · exfalso
    have hne : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)).NeBot := by
      rw [← mem_closure_iff_comap_neBot, closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    set τ₁ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
    have ht : Tendsto (fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im)
        (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (𝓝 0) := by
      have h2 := (Complex.continuous_im.tendsto 0).comp
        (h.2.2.1.comp (tendsto_sidePoint_zero k))
      simpa [Function.comp_def] using h2
    have ev1 : ∀ᶠ τ : Ioo (0 : ℝ) 1 in comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0),
        (c (sidePoint k τ)).im < (c (sidePoint k τ₁)).im :=
      ht.eventually (gt_mem_nhds (c (sidePoint k τ₁)).im_pos)
    have ev2 : ∀ᶠ τ : Ioo (0 : ℝ) 1 in comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0),
        (τ : ℝ) < 1 / 2 :=
      (tendsto_comap (f := (Subtype.val : Ioo (0 : ℝ) 1 → ℝ))).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨τ, hτ1, hτ2⟩ := (ev1.and ev2).exists
    have hlt : τ < τ₁ := hτ2
    exact lt_asymm (ha hlt) hτ1

/-- A face in normal form whose side `k` is mapped into the imaginary axis maps this side onto
the axis. -/
theorem exists_sidePoint_eq (hc : Continuous c) (h : IsStandardFace c k)
    (hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (c y).re = 0) {v : ℝ}
    (hv : 0 < v) : ∃ τ : Ioo (0 : ℝ) 1, (c (sidePoint k τ) : ℂ) = v * Complex.I := by
  have hcont : Continuous fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im :=
    UpperHalfPlane.continuous_im.comp (hc.comp (continuous_sidePoint k))
  have hne0 : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)).NeBot := by
    rw [← mem_closure_iff_comap_neBot, closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hne1 : (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)).NeBot := by
    rw [← mem_closure_iff_comap_neBot, closure_Ioo zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have ht0 : Tendsto (fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im)
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 0)) (𝓝 0) := by
    have h2 := (Complex.continuous_im.tendsto 0).comp (h.2.2.1.comp (tendsto_sidePoint_zero k))
    simpa [Function.comp_def] using h2
  have ht1 : Tendsto (fun τ : Ioo (0 : ℝ) 1 => (c (sidePoint k τ)).im)
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 1)) atTop :=
    h.2.2.2.1.comp (tendsto_sidePoint_one k)
  obtain ⟨τ₀, hτ₀⟩ := (ht0.eventually (gt_mem_nhds hv)).exists
  obtain ⟨τ₁, hτ₁⟩ := (ht1.eventually (eventually_gt_atTop v)).exists
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  obtain ⟨τ, hτ⟩ := intermediate_value_univ τ₀ τ₁ hcont ⟨hτ₀.le, hτ₁.le⟩
  refine ⟨τ, ?_⟩
  apply Complex.ext
  · have := hside _ (sidePoint_add_two k τ)
    simpa using this
  · simpa using hτ

/-- The points of a face in normal form that are mapped to the imaginary axis, when the side `k`
is, are the points of this side. -/
theorem re_eq_zero_iff (hc : Continuous c) (h : IsStandardFace c k)
    (hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (c y).re = 0)
    (y : idealTriangle) : (c y).re = 0 ↔ (y : Fin 3 → ℝ) (k + 2) = 0 := by
  refine ⟨fun hy => ?_, hside y⟩
  obtain ⟨τ, hτ⟩ := exists_sidePoint_eq hc h hside (c y).im_pos
  have e : c (sidePoint k τ) = c y := by
    apply UpperHalfPlane.ext
    rw [hτ]
    apply Complex.ext
    · simpa using hy.symm
    · simp
  rw [← h.1 e]
  exact sidePoint_add_two k τ

/-- The points of a face in normal form off the side `k`, when this side is mapped into the
imaginary axis, are mapped to the left of the axis. -/
theorem re_neg (hc : Continuous c) (h : IsStandardFace c k)
    (hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (c y).re = 0)
    {y : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) ≠ 0) : (c y).re < 0 := by
  have hmem : c y ∈ standardTriangle := by
    rw [← h.2.1]
    exact mem_range_self y
  exact lt_of_le_of_ne hmem.2.1 fun e => hy ((re_eq_zero_iff hc h hside y).1 e)

/-- Along the side `k` of a face in normal form, mapped into the imaginary axis, the height
grows with the barycentric coordinate at the vertex `k + 1`. -/
theorem im_lt_im_iff (hc : Continuous c) (h : IsStandardFace c k)
    (hside : ∀ y : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (c y).re = 0)
    {y y' : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) = 0)
    (hy' : (y' : Fin 3 → ℝ) (k + 2) = 0) :
    (c y).im < (c y').im ↔ (y : Fin 3 → ℝ) (k + 1) < (y' : Fin 3 → ℝ) (k + 1) := by
  obtain ⟨τ, hτ, rfl⟩ := exists_eq_sidePoint hy
  obtain ⟨τ', hτ', rfl⟩ := exists_eq_sidePoint hy'
  rw [← hτ, ← hτ']
  exact (strictMono_im_sidePoint hc h hside).lt_iff_lt

end IsStandardFace

end Teichmuller
