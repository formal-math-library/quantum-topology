/-
A map to the sphere horizontal on the ends is moved on the ends without changing its pairing.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal

/-!
# Changing a horizontal map on the ends

A map to the sphere which is horizontal outside a compact set can be turned, inside the horizontal
circle, into any map it is nowhere antipodal to there, and so, in two steps, into any horizontal
map to which it is antipodal only on an open set.  The pairing with a closed one-form does not
change.

## Main results

* `SeibergWitten.Cylinder.exists_eq_outside_compact_of_ne_antipodal`: one step.
* `SeibergWitten.Cylinder.exists_eq_outside_compact`: two steps.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Matrix MeasureTheory

noncomputable section

namespace SeibergWitten.Cylinder

section Vectors

variable {a b : Fin 3 → ℝ}

/-- The square of a combination of two unit vectors. -/
theorem dotProduct_combination (s : ℝ) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) :
    ((1 - s) • a + s • b) ⬝ᵥ ((1 - s) • a + s • b) =
      (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * (a ⬝ᵥ b) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ha,
    hb, dotProduct_comm b a]
  ring

/-- The inner product of two unit vectors lies between `-1` and `1`. -/
theorem abs_dotProduct_le_one (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) : |a ⬝ᵥ b| ≤ 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at ha hb ⊢
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2)],
    by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1), sq_nonneg (a 2 - b 2)]⟩

/-- An affine combination of two unit vectors which are not antipodal is not zero. -/
theorem dotProduct_combination_pos (s : ℝ) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : 1 + a ⬝ᵥ b ≠ 0) : 0 < ((1 - s) • a + s • b) ⬝ᵥ ((1 - s) • a + s • b) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_dotProduct_le_one ha hb)
  rw [dotProduct_combination s ha hb]
  nlinarith [sq_nonneg (2 * s - 1), lt_of_le_of_ne (by linarith : 0 ≤ 1 + a ⬝ᵥ b) hab.symm]

/-- The normalised combination is not antipodal to the first vector. -/
theorem one_add_dotProduct_combination_ne_zero (s : ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : 1 + a ⬝ᵥ b ≠ 0) :
    1 + a ⬝ᵥ ((√(((1 - s) • a + s • b) ⬝ᵥ ((1 - s) • a + s • b)))⁻¹ • ((1 - s) • a + s • b))
      ≠ 0 := by
  set g := ((1 - s) • a + s • b) ⬝ᵥ ((1 - s) • a + s • b) with hg
  have hpos := dotProduct_combination_pos s ha hb hab
  rw [← hg] at hpos
  have hr : √g ^ 2 = g := Real.sq_sqrt hpos.le
  have hr0 : 0 < √g := Real.sqrt_pos.2 hpos
  rw [dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, ha, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_one]
  intro h
  have h' : (1 - s) + s * (a ⬝ᵥ b) = -√g := by
    field_simp at h
    linarith
  have h2 : s ^ 2 * ((1 - a ⬝ᵥ b) * (1 + a ⬝ᵥ b)) = 0 := by
    have h3 : g = ((1 - s) + s * (a ⬝ᵥ b)) ^ 2 := by rw [h', neg_sq, hr]
    rw [hg, dotProduct_combination s ha hb] at h3
    linear_combination h3
  rcases mul_eq_zero.1 h2 with h4 | h4
  · rw [pow_eq_zero_iff two_ne_zero] at h4
    rw [h4] at h'
    linarith
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · rw [show a ⬝ᵥ b = 1 by linarith] at h'
      linarith
    · exact hab h5

/-- Two antipodal unit vectors are opposite. -/
theorem eq_neg_of_one_add_dotProduct_eq_zero (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hab : 1 + a ⬝ᵥ b = 0) : b = -a := by
  have h : (a + b) ⬝ᵥ (a + b) = 0 := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add, ha, hb, dotProduct_comm b a]
    linarith
  exact eq_neg_of_add_eq_zero_right (dotProduct_self_eq_zero.1 h)

end Vectors

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [LocallyCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **One step.**  If `m` is smooth, horizontal and nowhere antipodal to `n` outside a compact
set, some map agrees with `m` outside a larger one and pairs with closed one-forms as `n`. -/
theorem exists_eq_outside_compact_of_ne_antipodal
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n m : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1) {K : Set M}
    (hK : IsCompact K) (hm : ∀ x ∉ K, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ m x)
    (hm1 : ∀ x ∉ K, m x ⬝ᵥ m x = 1) (hne : ∀ x ∉ K, 1 + n x ⬝ᵥ m x ≠ 0)
    (h2 : ∀ x ∉ K, n x 2 = 0) (hm2 : ∀ x ∉ K, m x 2 = 0) :
    ∃ (n' : M → Fin 3 → ℝ) (K' : Set M), ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n' ∧
      (∀ x, n' x ⬝ᵥ n' x = 1) ∧ IsCompact K' ∧ K ⊆ K' ∧ (∀ x ∉ K, n' x 2 = 0) ∧
      (∀ x ∉ K', n' x = m x) ∧
      ∀ η : Fin 3 → M → ℝ, (∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) →
        (∀ k x, frameCurl he η k x = 0) →
        ∫ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x ∂frameVolume e =
          ∫ x, ∑ k, η k x * areaComponent e n' (k + 1) (k + 2) x ∂frameVolume e := by
  classical
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I hK.isClosed
    (isOpen_interior (s := K')).isClosed_compl (disjoint_compl_right_iff_subset.2 hKK')
    (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at hχ0 hχ1
  set g : M → Fin 3 → ℝ := fun y => (1 - χ y) • n y + χ y • m y with hg
  set n' : M → Fin 3 → ℝ := fun y => (√(g y ⬝ᵥ g y))⁻¹ • g y with hn'
  have hin : ∀ x ∈ K, n' x = n x := fun x hx => by
    simp [hn', hg, (hχ0 x hx).self_of_nhds, hn1 x]
  have hs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n' := fun x => by
    by_cases hx : x ∈ K
    · refine (hn x).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 x hx] with y hy
      simp [hn', hg, hy, hn1 y]
    · have hgx : ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ g x :=
        ((contMDiffAt_const.sub (χ.contMDiff x)).smul (hn x)).add
          ((χ.contMDiff x).smul (hm x hx))
      have hpos := dotProduct_combination_pos (χ x) (hn1 x) (hm1 x hx) (hne x hx)
      have hd : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℝ => (√(z ⬝ᵥ z))⁻¹ • z) (g x) := by
        have h := contDiffAt_inv_sqrt_smul (y := g x) (by
          simpa [hg, dotProduct, sq] using hpos.ne')
        simpa [dotProduct, sq] using h
      exact hd.comp_contMDiffAt hgx
  have hu : ∀ x, n' x ⬝ᵥ n' x = 1 := fun x => by
    have hpos : 0 < g x ⬝ᵥ g x := by
      by_cases hx : x ∈ K
      · simp [hg, (hχ0 x hx).self_of_nhds, hn1 x]
      · exact dotProduct_combination_pos (χ x) (hn1 x) (hm1 x hx) (hne x hx)
    simp only [hn', smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨n', K', hs, hu, hK', hKK'.trans interior_subset, fun x hx => ?_,
    fun x hx => ?_, fun η hη hcl => ?_⟩
  · simp [hn', hg, h2 x hx, hm2 x hx]
  · have hxK : x ∉ K := fun h => hx (interior_subset (hKK' h))
    have hχx : χ x = 1 := (hχ1 x fun h => hx (interior_subset h)).self_of_nhds
    simp [hn', hg, hχx, hm1 x hxK]
  · refine integral_sum_mul_areaComponent_eq_of_ne_antipodal he hη hcl hn hs hn1 hu
      (fun x => ?_) hK h2 fun x hx => ?_
    · by_cases hx : x ∈ K
      · rw [hin x hx, hn1 x]
        norm_num
      · exact one_add_dotProduct_combination_ne_zero (χ x) (hn1 x) (hm1 x hx) (hne x hx)
    · simp [hn', hg, h2 x hx, hm2 x hx]

/-- The quarter turn of the horizontal plane. -/
private def quarterTurn (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 1, v 0, 0]

/-- **Two steps.**  If outside a compact set `n` and `n'` are horizontal and the set where they
are antipodal is open, some map agrees with `n'` outside a compact set and pairs with closed
one-forms as `n`. -/
theorem exists_eq_outside_compact
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n n' : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1) {K : Set M} (hK : IsCompact K)
    (h2 : ∀ x ∉ K, n x 2 = 0) (h2' : ∀ x ∉ K, n' x 2 = 0)
    (hopen : IsOpen {x | x ∉ K ∧ 1 + n x ⬝ᵥ n' x = 0}) :
    ∃ (n₁ : M → Fin 3 → ℝ) (K₁ : Set M), ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n₁ ∧
      (∀ x, n₁ x ⬝ᵥ n₁ x = 1) ∧ IsCompact K₁ ∧ (∀ x ∉ K₁, n₁ x = n' x ∧ n' x 2 = 0) ∧
      ∀ η : Fin 3 → M → ℝ, (∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l)) →
        (∀ k x, frameCurl he η k x = 0) →
        ∫ x, ∑ k, η k x * areaComponent e n (k + 1) (k + 2) x ∂frameVolume e =
          ∫ x, ∑ k, η k x * areaComponent e n₁ (k + 1) (k + 2) x ∂frameVolume e := by
  classical
  set A : Set M := {x | x ∉ K ∧ 1 + n x ⬝ᵥ n' x = 0} with hA
  set m : M → Fin 3 → ℝ := fun x => if x ∈ A then quarterTurn (n x) else n x with hm
  have hturn : ∀ x ∈ A, m x ⬝ᵥ m x = 1 ∧ n x ⬝ᵥ m x = 0 := by
    intro x hx
    have h := hn1 x
    simp only [hm, hx, if_true]
    simp [dotProduct, Fin.sum_univ_three, quarterTurn, h2 x hx.1] at h ⊢
    exact ⟨by linarith, by ring⟩
  have hsm : ∀ x ∉ K, ContMDiffAt I 𝓘(ℝ, Fin 3 → ℝ) ∞ m x := by
    intro x hx
    by_cases hxA : x ∈ A
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (eventually_of_mem (hopen.mem_nhds hxA) fun y hy => if_pos hy :
          m =ᶠ[𝓝 x] fun y => quarterTurn (n y))
      have hc := contMDiff_pi_space.1 hn
      exact contMDiffAt_pi_space.2 fun i => by
        fin_cases i <;> simp [quarterTurn]
        · exact ((hc 1) x).neg
        · exact (hc 0) x
        · exact contMDiffAt_const
    · refine (hn x).congr_of_eventuallyEq ?_
      have hne : 1 + n x ⬝ᵥ n' x ≠ 0 := fun h => hxA ⟨hx, h⟩
      filter_upwards [((continuous_const.add (hn.continuous.dotProduct hn'.continuous)).continuousAt
        (x := x)).eventually_ne hne] with y hy
      exact if_neg fun h => hy h.2
  obtain ⟨m₁, K₁, hm₁, hm₁1, hK₁, hKK₁, hm₁2, hm₁m, hint₁⟩ :=
    exists_eq_outside_compact_of_ne_antipodal he hn hn1 hK hsm
      (fun x hx => by
        by_cases hxA : x ∈ A
        · exact (hturn x hxA).1
        · simp [hm, hxA, hn1 x])
      (fun x hx => by
        by_cases hxA : x ∈ A
        · simp [(hturn x hxA).2]
        · simp [hm, hxA, hn1 x])
      h2 (fun x hx => by
        by_cases hxA : x ∈ A <;> simp [hm, hxA, quarterTurn, h2 x hx])
  have hsub : ∀ x ∉ K₁, x ∉ K := fun x hx h => hx (hKK₁ h)
  obtain ⟨n₁, K₂, hn₁, hn₁1, hK₂, hK₁₂, -, hn₁n, hint₂⟩ :=
    exists_eq_outside_compact_of_ne_antipodal he hm₁ hm₁1 hK₁ (fun x _ => hn' x)
      (fun x _ => hn'1 x)
      (fun x hx => by
        rw [hm₁m x hx]
        by_cases hxA : x ∈ A
        · rw [eq_neg_of_one_add_dotProduct_eq_zero (hn1 x) (hn'1 x) hxA.2, dotProduct_neg,
            dotProduct_comm, (hturn x hxA).2]
          norm_num
        · simp only [hm, hxA, if_false]
          exact fun h => hxA ⟨hsub x hx, h⟩)
      (fun x hx => hm₁2 x (hsub x hx)) (fun x hx => h2' x (hsub x hx))
  exact ⟨n₁, K₂, hn₁, hn₁1, hK₂,
    fun x hx => ⟨hn₁n x hx, h2' x (hsub x fun h => hx (hK₁₂ h))⟩,
    fun η hη hcl => (hint₁ η hη hcl).trans (hint₂ η hη hcl)⟩

end SeibergWitten.Cylinder

end
