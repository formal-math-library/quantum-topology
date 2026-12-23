/-
The edges of the pages of a field that follows a holomorphic disc, up to periods.
-/
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarLift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeControl
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedEdges

/-!
# Edges up to periods

The points of a holomorphic disc near its edges lie in collars of the curves of a Heegaard diagram.
Their coordinates are periodic, so two continuous families of coordinates of the same points differ
by a period.

## Main results

* `SeibergWitten.HeegaardPlug.IsEdgeControlled.add_const`: the choice of the periods is harmless.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_curve_eq`: the edges of the pages of a
  field that follows a disc are those of the disc.
-/

open Complex FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric Set SymmetricProductSpace
open Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Control at the edges does not depend on the choice of the periods. -/
theorem IsEdgeControlled.add_const {g : ℕ} {μ ℓ C r : ℝ} {ξ Y ξ' Y' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    (h : IsEdgeControlled μ ℓ C r ξ Y) (hℓ : 0 < ℓ) (hμ : μ ≤ ℓ) (k : Fin g ⊕ Fin g → ℂ)
    (hξ : ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, ξ' j (s, t) = ξ j (s, t) + k j)
    (hY : ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, Y' j (s, t) = Y j (s, t) + k j) :
    IsEdgeControlled μ ℓ C r ξ' Y' := by
  have h1 (j s) (t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) :
      Y' j (s, t) - ξ' j (s, t) = Y j (s, t) - ξ j (s, t) := by
    rw [hξ j s t ht, hY j s t ht, add_sub_add_right_eq_sub]
  have h2 {f f' : ℝ × ℝ → ℂ} {k : ℂ} (hf : ∀ s, ∀ t ∈ Ioo (-ℓ) 0, f' (s, t) = f (s, t) + k) (s)
      (t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) : fderiv ℝ f' (s, t) = fderiv ℝ f (s, t) := by
    have h3 : f' =ᶠ[𝓝 (s, t)] fun x => f x + k := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ s, ht⟩] with x hx
        using hf x.1 x.2 hx.2
    rw [h3.fderiv_eq, fderiv_add_const]
  have hm : MeasurableSet ((univ : Set ℝ) ×ˢ Icc (-ℓ / 2) (-ℓ / 3)) :=
    MeasurableSet.univ.prod measurableSet_Icc
  have h3 (j) : EqOn
      (fun x => (‖Y' j x - ξ' j x‖ ^ 2 +
        ‖fderiv ℝ (Y' j) x (1, 0) - fderiv ℝ (ξ' j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2)
      (fun x => (‖Y j x - ξ j x‖ ^ 2 +
        ‖fderiv ℝ (Y j) x (1, 0) - fderiv ℝ (ξ j) x (1, 0)‖ ^ 2) / Real.cosh (r * x.1) ^ 2)
      (univ ×ˢ Icc (-ℓ / 2) (-ℓ / 3)) := fun x hx => by
    have hx2 : x.2 ∈ Ioo (-ℓ) 0 := ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    simp only [h1 j x.1 x.2 hx2, h2 (hξ j) x.1 x.2 hx2, h2 (hY j) x.1 x.2 hx2]
  have h4 (t : ℝ) (ht : t ∈ Ioo (-μ) 0) :
      ∑ j, ∫ s, ((Y' j (s, t) - ξ' j (s, t)).im / Real.cosh (r * s)) ^ 2 =
        ∑ j, ∫ s, ((Y j (s, t) - ξ j (s, t)).im / Real.cosh (r * s)) ^ 2 := by
    simp only [h1 _ _ t ⟨by linarith [ht.1], ht.2⟩]
  refine ⟨fun j => (h.integrableOn j).congr_fun (h3 j).symm hm, fun t ht => ?_,
    fun t ht h0 j s t' ht' => ?_⟩
  · rw [h4 t ht, Finset.sum_congr rfl fun j _ => setIntegral_congr_fun hm (h3 j)]
    exact h.sum_le t ht
  · rw [hξ j s t' ht', hY j s t' ht', h.eq_of_sum_eq_zero t ht ((h4 t ht).symm.trans h0) j s t' ht']

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {w δ ℓ : ℝ}

/-- The coordinates of the points near the edges of a disc are unique, up to periods. -/
theorem exists_forall_eq_add_period {C : Fin g ⊕ Fin g → Set S} {P : Fin g ⊕ Fin g → ℂ → S}
    (hw : w ≠ 0) (hP : ∀ j, IsCollar (C j) w δ (P j))
    (hPd : ∀ i j, i ≠ j → (zeroSign i : ℝ) = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ}))
    {ξ ξ' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} (hξ : ∀ j, ContinuousOn (ξ j) (univ ×ˢ Ioo (-ℓ) 0))
    (hξ' : ∀ j, ContinuousOn (ξ' j) (univ ×ˢ Ioo (-ℓ) 0))
    (h : ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, |(ξ j (s, t)).im| < δ ∧ |(ξ' j (s, t)).im| < δ ∧
      ∃ i, (zeroSign i : ℝ) = zeroSign j ∧ P j (ξ' j (s, t)) = P i (ξ i (s, t))) :
    ∃ k : Fin g ⊕ Fin g → ℤ, ∀ j s, ∀ t ∈ Ioo (-ℓ) 0, ξ' j (s, t) = ξ j (s, t) + k j * w := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · exact ⟨0, fun j s t ht => by linarith [ht.1, ht.2]⟩
  have h1 (j s) (t : ℝ) (ht : t ∈ Ioo (-ℓ) 0) : P j (ξ j (s, t)) = P j (ξ' j (s, t)) := by
    obtain ⟨h2, h3, i, hij, h4⟩ := h j s t ht
    by_cases h5 : i = j
    · rw [h4, h5]
    · exact ((hPd i j h5 hij).notMem_of_mem_left ⟨_, (h i s t ht).1, rfl⟩ ⟨_, h3, h4⟩).elim
  have h0 : (-ℓ / 2 : ℝ) ∈ Ioo (-ℓ) 0 := ⟨by linarith, by linarith⟩
  choose k hk using fun j => ((hP j).eq_iff _ _ (h j 0 _ h0).1 (h j 0 _ h0).2.1).1 (h1 j 0 _ h0)
  have hconn : IsPreconnected ((univ : Set ℝ) ×ˢ Ioo (-ℓ) 0) :=
    (convex_univ.prod (convex_Ioo _ _)).isPreconnected
  have := isPreconnected_iff_preconnectedSpace.1 hconn
  refine ⟨k, fun j s t ht => ?_⟩
  let f (x : (univ : Set ℝ) ×ˢ Ioo (-ℓ) 0) : ℂ := ξ' j x
  let f' (x : (univ : Set ℝ) ×ˢ Ioo (-ℓ) 0) : ℂ := ξ j x + k j * w
  have h2 : f = f' := by
    refine (hP j).eq_of_comp_eq hw (hξ' j).domRestrict ((hξ j).domRestrict.add continuous_const)
      (fun x => (h j x.1.1 x.1.2 x.2.2).2.1) (fun x => ?_) (fun x => ?_)
      (a := ⟨(0, -ℓ / 2), trivial, h0⟩) (hk j)
    · simpa [f'] using (h j x.1.1 x.1.2 x.2.2).1
    · have h3 := (h j x.1.1 x.1.2 x.2.2).1
      refine (h1 j x.1.1 x.1.2 x.2.2).symm.trans (((hP j).eq_iff _ _ h3 ?_).2 ⟨k j, rfl⟩)
      simpa [f'] using h3
  exact congrFun h2 ⟨(s, t), trivial, ht⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ₁ μ B : ℝ}

/-- **The edges of the pages** of a field that follows a disc are those of the disc, up to
periods. -/
theorem AlignedField.IsGuided.exists_curve_eq {N : AlignedField F A H P ν ε δ μ B}
    {K κ κ' ℓ ℓ' ℓ₁ η l : ℝ} {C C' : ℕ → ℝ} {f f' : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {G : ℝ → ExactField o}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η (fun ζ => stripForm u (ζ.re, ζ.im)) G
      (fun j => (N.guide j (f j)).curve) V)
    (hf : ∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j))
    (hf' : ∀ j, IsEdge (zeroSign j) κ' ℓ' C' (ν j) (f' j))
    (hfu : ∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ r ∈ Ico 0 ℓ', ∀ p,
      p ∈ points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - r), s)) ↔
        ∃ i, zeroSign i = zeroSign j ∧ p = P i (f' i (s, r)))
    (hκ : 0 < κ) (hκ' : 0 < κ') (hw : w ≠ 0)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₁ (P j))
    (hPd : ∀ i j, i ≠ j → (zeroSign i : ℝ) = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ₁}) (P j '' {z | |z.im| < δ₁}))
    (hl : l = 1 - 2 * ε + 2 * μ) (hl2 : 1 / 2 ≤ l) (hμ : μ ∈ Ioo 0 ℓ₁) (hℓ : ℓ₁ < ℓ)
    (hℓ' : 4 * ℓ₁ < ℓ') (hC : |C 1| * (2 * ℓ₁) < δ₁) (hC' : |C' 1| * (4 * ℓ₁) < δ₁) :
    ∃ k : Fin g ⊕ Fin g → ℤ, ∀ j s, ∀ t ∈ Ioo (-ℓ₁) 0,
      (N.guide j (f j)).curve (s, t) = f' j (s / l, (μ - t) / l) + k j * w := by
  have hl0 : 0 < l := by linarith
  have hℓ₁ : 0 < ℓ₁ := hμ.1.trans hμ.2
  have h1 (j) (s t : ℝ) (ht : t ∈ Ioo (-ℓ₁) 0) : (N.guide j (f j)).curve (s, t) = f j (s, μ - t) :=
    N.curve_guide hμ.1 j (f j) s (by linarith [ht.2, hμ.1])
  have h2 {t : ℝ} (ht : t ∈ Ioo (-ℓ₁) 0) : (μ - t) / l ∈ Ioo 0 (4 * ℓ₁) := by
    refine ⟨div_pos (by linarith [ht.2, hμ.1]) hl0, (div_lt_iff₀ hl0).2 ?_⟩
    nlinarith [ht.1, hμ.2]
  refine exists_forall_eq_add_period (ξ := fun j x => f' j (x.1 / l, (μ - x.2) / l)) hw hP hPd
    (fun j => ?_) (fun j => ?_) fun j s t ht => ?_
  · refine (hf' j).contDiffOn.continuousOn.comp (by fun_prop) fun x hx => ⟨trivial, ?_⟩
    have h3 := h2 hx.2
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  · refine ContinuousOn.congr (f := fun x : ℝ × ℝ => f j (x.1, μ - x.2)) ?_
      fun x hx => h1 j x.1 x.2 hx.2
    refine (hf j).contDiffOn.continuousOn.comp (by fun_prop) fun x hx => ⟨trivial, ?_⟩
    exact ⟨by linarith [hx.2.2, hμ.1], by linarith [hx.2.1, hμ.2]⟩
  have h3 := h2 ht
  have h4 : μ - t ∈ Ioo 0 (2 * ℓ₁) := ⟨by linarith [ht.2, hμ.1], by linarith [ht.1, hμ.2]⟩
  have h5 := (hf' j).abs_im_le hκ' (s / l) (r := (μ - t) / l)
    ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have h6 := (hf j).abs_im_le hκ s (r := μ - t) ⟨by linarith [h4.1], by linarith [h4.2]⟩
  rw [abs_of_pos h3.1] at h5
  rw [abs_of_pos h4.1] at h6
  refine ⟨h5.trans_lt ((mul_le_mul_of_nonneg_left h3.2.le (abs_nonneg _)).trans_lt hC'), ?_, ?_⟩
  · rw [h1 j s t ht]
    exact h6.trans_lt ((mul_le_mul_of_nonneg_left h4.2.le (abs_nonneg _)).trans_lt hC)
  · have h7 : narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im))
        ⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩ =
          stripForm u (1 / 2 + zeroSign j * (1 / 2 - (μ - t) / l), s / l) := by
      refine congrArg (stripForm u) (Prod.ext ?_ ?_)
      · rw [div_ofReal_re, sub_re, ofReal_re, ← hl, div_eq_iff hl0.ne']
        have h8 := div_mul_cancel₀ (μ - t) hl0.ne'
        linear_combination zeroSign j * h8 - (1 / 2 + zeroSign j / 2) * hl
      · rw [div_ofReal_im, sub_im, ofReal_im, sub_zero, ← hl]
    have h8 := (h.points_eq j s t ⟨by linarith [ht.1], ht.2.le⟩ _).2 ⟨j, rfl, rfl⟩
    rw [h7] at h8
    exact (hfu j (s / l) _ ⟨h3.1.le, by linarith [h3.2]⟩ _).1 h8

end SeibergWitten.HeegaardPlug
