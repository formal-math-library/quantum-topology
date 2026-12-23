/-
The coordinates of the curves of a Heegaard diagram near a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiagramCorner

/-!
# The corners of a generator

A generator of a Heegaard diagram is a tuple of points in which the curves cross. We compare the
coordinates of the collars of the curves near these points.

## Main result

* `SeibergWitten.HeegaardPlug.IsPlugDiagram.exists_generator_corner`: the difference of the
  one-forms of the collars.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T w δ : ℝ} [RiemannSurface S]

/-- Functions in the coordinates of disjoint sets give one function. -/
private theorem exists_function {J : Type*} {C : J → Set S} {P : J → ℂ → S}
    (hP : ∀ j, IsCollar (C j) w δ (P j)) {D : J → Set ℂ} (hO : ∀ j, IsOpen (D j))
    (hDδ : ∀ j, D j ⊆ {z | |z.im| < δ})
    (hD : ∀ i j, ∀ z ∈ D i, ∀ z' ∈ D j, P i z = P j z' → i = j ∧ z = z') {k : J → ℂ → ℝ}
    (hk : ∀ j, ContDiffOn ℝ ∞ (k j) (D j)) : ∃ k' : S → ℝ,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k' (⋃ j, P j '' D j) ∧ ∀ j, ∀ z ∈ D j, k' (P j z) = k j z ∧
        ∀ v : ℂ, (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k' (P j z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v)) = fderiv ℝ (k j) z v := by
  classical
  let k' (p : S) : ℝ := if h : ∃ q : J × ℂ, q.2 ∈ D q.1 ∧ P q.1 q.2 = p then
    k h.choose.1 h.choose.2 else 0
  have h1 (j : J) (z : ℂ) (hz : z ∈ D j) : k' (P j z) = k j z := by
    have h : ∃ q : J × ℂ, q.2 ∈ D q.1 ∧ P q.1 q.2 = P j z := ⟨(j, z), hz, rfl⟩
    obtain ⟨h2, h3⟩ := hD _ _ _ h.choose_spec.1 z hz h.choose_spec.2
    exact (dif_pos h).trans (by rw [h3, h2])
  have h2 (j : J) (z : ℂ) (hz : z ∈ D j) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k' (P j z) := by
    obtain ⟨f, U, V, hU, hV, hzU, hPU, hf, hfV⟩ := (hP j).exists_leftInvOn (hDδ j hz)
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (k j ∘ f) (P j z) := by
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) _ ?_ (hfV.contMDiffAt (hV.mem_nhds (hPU hzU)))
      rw [hf hzU]
      exact ((hk j).contDiffAt ((hO j).mem_nhds hz)).contMDiffAt
    refine h3.congr_of_eventuallyEq ?_
    rw [Filter.EventuallyEq, ← ((hP j).isLocalDiffeomorphAt (hDδ j hz)).map_nhds_eq',
      Filter.eventually_map]
    filter_upwards [(hO j).mem_nhds hz, hU.mem_nhds hzU] with y hy hyU
    exact (h1 j y hy).trans (congrArg (k j) (hf hyU).symm)
  refine ⟨k', ?_, fun j z hz => ⟨h1 j z hz, fun v => ?_⟩⟩
  · intro p hp
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hp
    exact (h2 j z hz).contMDiffWithinAt
  · have h3 := ((h2 j z hz).mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      (((hP j).isLocalDiffeomorphAt (hDδ j hz)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 : k' ∘ P j =ᶠ[𝓝 z] k j := ((hO j).eventually_mem hz).mono (h1 j)
    have h5 := h4.mfderiv_eq.symm.trans h3.mfderiv
    rw [mfderiv_eq_fderiv] at h5
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h5).symm

/-- **Near a generator**: if the collars of the curves preserve areas, then the difference of their
one-forms `y dx` is the differential of a function `k`, which is small like the squares of the
distances from the two curves. So are the squares of the distances from the generator. -/
theorem IsPlugDiagram.exists_generator_corner (hD : IsPlugDiagram a b c T) (hw : 0 < w)
    (hδ : 0 < δ) {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j))
    (hdis : Pairwise fun i j : Fin g => Disjoint (P (.inl i) '' {z | |z.im| < δ})
      (P (.inl j) '' {z | |z.im| < δ}))
    {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) :
    ∃ O : Set S, IsOpen O ∧ (∀ p ∈ points x, p ∈ O) ∧ ∃ C > 0,
      ((∀ i j : Fin g, ∀ z z' : ℂ, |z.im| < δ → |z'.im| < δ → P (.inl i) z = P (.inr j) z' →
        ∀ u v u' v' : ℂ,
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z u) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) z' u' →
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z v) =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) z' v' → (conj u * v).im = (conj u' * v').im) →
      ∃ k : S → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k O ∧ ∀ p ∈ O, ∃ i j : Fin g, ∃ z z' : ℂ,
        ∃ y y' : ℝ, |z.im| < δ ∧ |z'.im| < δ ∧ P (.inl i) z = p ∧ P (.inr j) z' = p ∧
          P (.inl i) y ∈ points x ∧ P (.inr j) y' ∈ points x ∧
          ‖z - y‖ ^ 2 + ‖z' - y'‖ ^ 2 ≤ C * (z.im ^ 2 + z'.im ^ 2) ∧
          |k p| ≤ C * (z.im ^ 2 + z'.im ^ 2) ∧ ∀ v : ℂ, ∃ u u' : ℂ,
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z u) = v ∧
            (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr j)) z' u') = v ∧
            (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k p v) = z.im * u.re - z'.im * u'.re) := by
  obtain ⟨⟨t, ht, rfl⟩, t', ht', htt⟩ := hx
  -- the two curves through each point
  have h1 (i : Fin g) : ∃ (j : Fin g) (y y' : ℝ), P (.inl i) y = t i ∧ P (.inr j) y' = t i := by
    obtain ⟨j, hj⟩ := mem_points_mk.1
      (htt ▸ mem_points_mk.2 ⟨i, rfl⟩ : t i ∈ points (SymmetricProductSpace.mk t'))
    obtain ⟨z, hz, hzi⟩ := (hP (.inl i)).subset (ht i)
    obtain ⟨z', hz', hzj⟩ := (hP (.inr j)).subset (ht' j)
    refine ⟨j, z.re, z'.re, ?_, ?_⟩
    · rwa [show (z.re : ℂ) = z from Complex.ext rfl hz.symm]
    · rwa [show (z'.re : ℂ) = z' from Complex.ext rfl hz'.symm, ← hj]
  choose j y y' hy hy' using h1
  have h2 (i : Fin g) := hD.exists_corner hδ (hP (.inl i)) (hP (.inr (j i)))
    ((hy i).trans (hy' i).symm)
  choose ρ hρ C f hfy hf hfz hk using h2
  -- the neighbourhood of the points
  let D (i : Fin g) : Set ℂ := ball (y i : ℂ) (min (ρ i) (w / 2))
  have hDρ (i : Fin g) : D i ⊆ ball (y i : ℂ) (ρ i) := ball_subset_ball (min_le_left _ _)
  have hDδ (i : Fin g) : D i ⊆ {z | |z.im| < δ} := fun z hz => (hfz i z (hDρ i hz)).1
  have hyD (i : Fin g) : (y i : ℂ) ∈ D i := mem_ball_self (lt_min (hρ i) (half_pos hw))
  have hD' (i l : Fin g) (z : ℂ) (hz : z ∈ D i) (z' : ℂ) (hz' : z' ∈ D l)
      (h : P (.inl i) z = P (.inl l) z') : i = l ∧ z = z' := by
    by_cases hil : i = l
    · subst hil
      refine ⟨rfl, ?_⟩
      obtain ⟨n, hn⟩ := ((hP (.inl i)).eq_iff z z' (hDδ i hz) (hDδ i hz')).1 h
      have h3 : dist z' z < w := by
        have h3 := (mem_ball.1 hz).trans_le (min_le_right _ _)
        have h4 := (mem_ball.1 hz').trans_le (min_le_right _ _)
        linarith [dist_triangle_right z' z (y i : ℂ)]
      rw [hn, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_intCast,
        Real.norm_of_nonneg hw.le] at h3
      have h4 : |(n : ℝ)| < 1 := by
        by_contra h4
        exact h3.not_ge (le_mul_of_one_le_left hw.le (not_lt.1 h4))
      have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
      rw [hn, h5, Int.cast_zero, zero_mul, add_zero]
    · exact (disjoint_left.1 (hdis hil) ⟨z, hDδ i hz, rfl⟩ ⟨z', hDδ l hz', h.symm⟩).elim
  have hCC (i : Fin g) : |C i| + C i ^ 2 ≤ ∑ i, (|C i| + C i ^ 2) :=
    Finset.single_le_sum (f := fun i => |C i| + C i ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ i)
  have hC0 : 0 ≤ ∑ i, (|C i| + C i ^ 2) := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨⋃ i, P (.inl i) '' D i, isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 ?_, fun p hp => ?_,
    1 + ∑ i, (|C i| + C i ^ 2), by positivity, fun harea => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← ((hP (.inl i)).isLocalDiffeomorphAt (hDδ i hz)).map_nhds_eq']
    exact Filter.image_mem_map (isOpen_ball.mem_nhds hz)
  · obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
    exact mem_iUnion.2 ⟨i, y i, hyD i, hy i⟩
  -- the derivatives of the coordinates
  have h3 (i : Fin g) (z : ℂ) (hz : z ∈ ball (y i : ℂ) (ρ i)) (u : ℂ) :
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inr (j i))) (f i z) (fderiv ℝ (f i) z u) := by
    have h3 : P (.inr (j i)) ∘ f i =ᶠ[𝓝 z] P (.inl i) :=
      (isOpen_ball.eventually_mem hz).mono fun y hy => (hfz i y hy).2.2.1
    have h4 := h3.mfderiv_eq.symm.trans (mfderiv_comp z
      (((hP (.inr (j i))).isLocalDiffeomorphAt (hfz i z hz).2.1).mdifferentiableAt (by simp))
      (((hf i).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)).mdifferentiableAt)
    rw [mfderiv_eq_fderiv] at h4
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h4
  have h4 (i : Fin g) := hk i fun z hz => (harea i (j i) z (f i z) (hfz i z hz).1 (hfz i z hz).2.1
    (hfz i z hz).2.2.1.symm 1 I _ _ (h3 i z hz 1) (h3 i z hz I)).symm.trans (by simp)
  choose k hks hkz using h4
  obtain ⟨k', hk', h5⟩ := exists_function (fun i => hP (.inl i)) (fun i => isOpen_ball) hDδ hD'
    fun i => (hks i).mono (hDρ i)
  refine ⟨k', hk', fun p hp => ?_⟩
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hp
  obtain ⟨h6, h7, h8, h9⟩ := hfz i z (hDρ i hz)
  have h10 : 0 ≤ z.im ^ 2 + (f i z).im ^ 2 := by positivity
  refine ⟨i, j i, z, f i z, y i, y' i, h6, h7, rfl, h8, ?_, ?_, h9.trans ?_, ?_, fun v => ?_⟩
  · exact mem_points_mk.2 ⟨i, (hy i).symm⟩
  · exact mem_points_mk.2 ⟨i, (hy' i).symm⟩
  · exact mul_le_mul_of_nonneg_right (by linarith [hCC i, le_abs_self (C i), sq_nonneg (C i)]) h10
  · rw [(h5 i z hz).1]
    calc |k i z| ≤ C i * ‖z - y i‖ ^ 2 := (hkz i z (hDρ i hz)).1
      _ ≤ |C i| * (|C i| * (z.im ^ 2 + (f i z).im ^ 2)) := by
        have h11 := mul_le_mul_of_nonneg_right (le_abs_self (C i)) h10
        exact mul_le_mul (le_abs_self _) (by linarith [sq_nonneg ‖f i z - y' i‖]) (sq_nonneg _)
          (abs_nonneg _)
      _ = C i ^ 2 * (z.im ^ 2 + (f i z).im ^ 2) := by rw [← mul_assoc, abs_mul_abs_self, sq (C i)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hCC i, abs_nonneg (C i)]) h10
  · let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P (.inl i)) z
    obtain ⟨u, rfl⟩ := (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1
      ((hP (.inl i)).injective_mfderiv z h6) v
    exact ⟨u, fderiv ℝ (f i) z u, rfl, (h3 i z (hDρ i hz) u).symm,
      ((h5 i z hz).2 u).trans ((hkz i z (hDρ i hz)).2 u)⟩

end SeibergWitten.HeegaardPlug
