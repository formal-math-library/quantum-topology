/-
The fields of one turn about a handle are nowhere opposite to the aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BaseFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeUnit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReframedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantMiddle

/-!
# The aligned field along one turn about a handle

On the closed way of one turn the frame changes. We write the aligned field in the frame of each
field of this way, except for the copies. One function grows along all these fields, so in one frame
they are nowhere opposite, and their directions stay away from being opposite.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_le_one_add_exchangeUnit`: the directions of fields
  that are nowhere opposite.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.field_eq_zero_of_mem_segment`: the fields of
  the closed way are nowhere opposite to the aligned field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exists_le_one_add_exchangeUnit`: their
  directions.
-/

open HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Two directions are opposite only if zero lies between the vectors. -/
private theorem one_add_dotProduct_div_pos {u v : Fin 3 → ℝ}
    (h : (0 : Fin 3 → ℝ) ∉ segment ℝ u v) :
    0 < 1 + u ⬝ᵥ v / (√(u ⬝ᵥ u) * √(v ⬝ᵥ v)) := by
  have h0 {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < √(u ⬝ᵥ u) :=
    Real.sqrt_pos.2 (Matrix.dotProduct_self_star_pos_iff.2 hu)
  have h1 (u : Fin 3 → ℝ) : √(u ⬝ᵥ u) * √(u ⬝ᵥ u) = u ⬝ᵥ u :=
    Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hp := h0 fun h0 => h (h0 ▸ left_mem_segment ℝ u v)
  have hq := h0 fun h0 => h (h0 ▸ right_mem_segment ℝ u v)
  have h2 := h1 u
  have h3 := h1 v
  set p := √(u ⬝ᵥ u)
  set q := √(v ⬝ᵥ v)
  by_contra! h4
  rw [one_add_div (mul_pos hp hq).ne', div_le_iff₀ (mul_pos hp hq), zero_mul] at h4
  have h5 : q • u + p • v = 0 := by
    refine dotProduct_self_eq_zero.1
      (le_antisymm ?_ (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← h2,
      ← h3, dotProduct_comm v u]
    nlinarith [mul_pos hp hq]
  refine h ⟨q / (p + q), p / (p + q), by positivity, by positivity, by field_simp; ring, ?_⟩
  rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, h5, smul_zero]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace ExactField

/-- A function that grows along an exact field grows along all fields with the same two-form. -/
theorem gradient_dotProduct_field_pos {G G' : ExactField o} {x : M}
    (h : extDeriv (𝓡 3) G'.form x = extDeriv (𝓡 3) G.form x) {f : M → ℝ}
    (hf : 0 < G.gradient f x ⬝ᵥ G.field x) : 0 < G'.gradient f x ⬝ᵥ G'.field x := by
  obtain ⟨k, hk, h1⟩ := exists_vector_eq_smul_vector h
  rw [gradient_dotProduct] at hf ⊢
  rw [h1]
  exact (mul_pos hk hf).trans_eq (map_smul (mfderiv (𝓡 3) 𝓘(ℝ) f x) k _).symm

/-- The components of a field in another frame. -/
theorem inFrame_field_apply (N G : ExactField o) (x : M) (k : Fin 3) :
    (N.inFrame G).field x k = N.field x ⬝ᵥ
      (frameMatrix N.isFrame G.frame x (k + 1) ⨯₃ frameMatrix N.isFrame G.frame x (k + 2)) := by
  rw [field_apply, ← N.extDeriv_apply, sum_frameMatrix_smul, sum_frameMatrix_smul]
  rfl

end ExactField

namespace AlignedField

variable {N : AlignedField F A H P ν ε δ μ B}

theorem zeroCutoff_mem_Icc (x : M) : N.zeroCutoff x ∈ Icc (0 : ℝ) 1 := by
  have h0 (r : ℝ) : 1 - Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.smoothTransition.le_one r), sub_le_self _ (Real.smoothTransition.nonneg r)⟩
  by_cases h : ∃ j, x ∈ (N.handle j).target
  · obtain ⟨j, h⟩ := h
    rw [← (N.handle j).right_inv h, zeroCutoff,
      N.coreFunction_handle ((N.isScaled j).source_eq ▸ (N.handle j).map_target h)]
    exact h0 _
  · push Not at h
    rw [zeroCutoff, N.coreFunction_eq_zero h, sub_zero]
    exact ⟨zero_le_one, le_rfl⟩

/-- **Fields that are nowhere opposite**: their directions stay away from being opposite. -/
theorem exists_le_one_add_exchangeUnit [CompactSpace M] (hH : H.core < B) {V : Type*}
    [TopologicalSpace V] {C : Set V} (hC : IsCompact C) {v v' : V → M → Fin 3 → ℝ}
    (hv : Continuous fun p : V × M => v p.1 p.2) (hv' : Continuous fun p : V × M => v' p.1 p.2)
    (h : ∀ s ∈ C, ∀ x, (0 : Fin 3 → ℝ) ∈ segment ℝ (v s x) (v' s x) → N.field x = 0) :
    ∃ k > 0, ∀ s ∈ C, ∀ x, k ≤ 1 + N.exchangeUnit (v s) x ⬝ᵥ N.exchangeUnit (v' s) x := by
  have h0 {p : V × M} (hp : p ∈ C ×ˢ tsupport N.zeroCutoff) :
      (0 : Fin 3 → ℝ) ∉ segment ℝ (v p.1 p.2) (v' p.1 p.2) :=
    fun h1 => notMem_tsupport_zeroCutoff (H.core_pos.trans hH) hH (h _ hp.1 _ h1) hp.2
  have h1 {u : Fin 3 → ℝ} (hu : u ≠ 0) : √(u ⬝ᵥ u) ≠ 0 :=
    (Real.sqrt_pos.2 (Matrix.dotProduct_self_star_pos_iff.2 hu)).ne'
  obtain ⟨k, hk, h2⟩ := (hC.prod (isClosed_tsupport N.zeroCutoff).isCompact).exists_forall_le'
    (f := fun p : V × M => 1 + v p.1 p.2 ⬝ᵥ v' p.1 p.2 /
      (√(v p.1 p.2 ⬝ᵥ v p.1 p.2) * √(v' p.1 p.2 ⬝ᵥ v' p.1 p.2)))
    (continuousOn_const.add ((hv.dotProduct hv').continuousOn.div
      ((hv.dotProduct hv).sqrt.mul (hv'.dotProduct hv').sqrt).continuousOn fun p hp => mul_ne_zero
        (h1 fun h1 => h0 hp (h1 ▸ left_mem_segment ℝ _ _))
        (h1 fun h1 => h0 hp (h1 ▸ right_mem_segment ℝ _ _))))
    (a := 0) fun p hp => one_add_dotProduct_div_pos (h0 hp)
  refine ⟨min k 1, lt_min hk one_pos, fun s hs x => ?_⟩
  have h3 : N.exchangeUnit (v s) x ⬝ᵥ N.exchangeUnit (v' s) x = N.zeroCutoff x ^ 2 *
      (v s x ⬝ᵥ v' s x / (√(v s x ⬝ᵥ v s x) * √(v' s x ⬝ᵥ v' s x))) := by
    rw [exchangeUnit, exchangeUnit, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h3]
  by_cases hx : x ∈ tsupport N.zeroCutoff
  · have h4 := pow_le_one₀ (n := 2) (N.zeroCutoff_mem_Icc x).1 (N.zeroCutoff_mem_Icc x).2
    nlinarith [h2 (s, x) ⟨hs, hx⟩, min_le_left k 1, min_le_right k 1, sq_nonneg (N.zeroCutoff x)]
  · simp [image_eq_zero_of_notMem_tsupport hx]

namespace IsTurnWay

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K')
include h

/-- Except for the copies, the one-forms of the closed way are those of its slides. -/
private theorem exists_form_eq {u : ℝ} (hu : u ≤ 3 ∨ 4 ≤ u) : ∃ s,
    (K (u, 0)).form = (partOfWay K 1 s).form ∨ (K (u, 0)).form = (partOfWay K 4 s).form := by
  have hK {k s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : partOfWay K k s = K (k + s, 0) := by
    rw [partOfWay, projIcc_of_mem _ hs]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain hu | hu := hu
  · obtain hu1 | hu1 := le_total u 1
    · refine ⟨0, .inl ?_⟩
      rw [hK h0, add_zero, h.isCopyWay.form_first u hu1, h.isCopyWay.form_first 1 le_rfl]
    obtain hu2 | hu2 := le_total u 2
    · refine ⟨u - 1, .inl ?_⟩
      rw [hK ⟨by linarith, by linarith⟩, add_sub_cancel]
    · refine ⟨1, .inl ?_⟩
      rw [hK h1, one_add_one_eq_two, h.isCopyWay.form_third u ⟨hu2, hu⟩]
  · obtain hu5 | hu5 := le_total u 5
    · refine ⟨u - 4, .inr ?_⟩
      rw [hK ⟨by linarith, by linarith⟩, add_sub_cancel]
    · refine ⟨1, .inr ?_⟩
      rw [hK h1, h.isCopyWay.form_last u hu5]
      norm_num

/-- **The fields of the closed way are nowhere opposite to the aligned field**, if we write it in
the frame of each field. -/
theorem field_eq_zero_of_mem_segment (hT : 6 < T) (hH : H.core < B) {u : ℝ} (hu : u ≤ 3 ∨ 4 ≤ u)
    {z : M} (hz : (0 : Fin 3 → ℝ) ∈
      segment ℝ ((N.inFrame (K (u, 0))).field z) ((K (u, 0)).field z)) : N.field z = 0 := by
  have hV := h.isVariantFamily.isVariant (u, 0)
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hz
  by_cases hzA : z ∈ A
  · obtain ⟨f, -, hf⟩ := h.exists_rising
    have hs : z ∉ interior F.screen := fun h1 =>
      disjoint_left.1 hV.disjoint hzA (F.screen_subset_middle hT (interior_subset h1))
    by_contra hN
    have h0 (j) : N.field (N.handle j 0) = 0 := by
      rw [(N.isScaled j).field_apply 0 (mem_ball_self (H.core_pos.trans hH)), H.field_zero,
        smul_zero]
    have hK : (K (u, 0)).field z ≠ 0 := fun h1 => hN <| by
      obtain ⟨i, rfl | rfl⟩ := hV.eq_of_field_eq_zero z h1
      · simpa using (congrArg N.field (N.handle_zero (.inl i))).symm.trans (h0 _)
      · simpa using (congrArg N.field (N.handle_zero (.inr i))).symm.trans (h0 _)
    have h1 : 0 < (K (u, 0)).gradient f z ⬝ᵥ (N.inFrame (K (u, 0))).field z :=
      ExactField.gradient_dotProduct_field_pos (G := N.toExactField)
        (G' := N.inFrame (K (u, 0))) rfl (hf 0 _ (.inr (.inr (.inr rfl))) z hs hN)
    have h2 : 0 < (K (u, 0)).gradient f z ⬝ᵥ (K (u, 0)).field z := by
      obtain ⟨s, h2 | h2⟩ := h.exists_form_eq hu
      · exact ExactField.gradient_dotProduct_field_pos (by rw [h2]) (hf s _ (.inl rfl) z hs
          fun h3 => hK ((ExactField.field_eq_zero_iff (by rw [h2])).2 h3))
      · exact ExactField.gradient_dotProduct_field_pos (by rw [h2]) (hf s _ (.inr (.inl rfl)) z hs
          fun h3 => hK ((ExactField.field_eq_zero_iff (by rw [h2])).2 h3))
    have h3 := congrArg ((K (u, 0)).gradient f z ⬝ᵥ ·) hz
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h3
    obtain ha | ha := ha.eq_or_lt
    · rw [← ha, zero_add] at hab
      rw [← ha, hab, zero_mul, zero_add, one_mul] at h3
      exact h2.ne' h3
    · nlinarith [mul_pos ha h1, mul_nonneg hb h2.le]
  · have h1 : (K (u, 0)).field z = N.field z := by
      refine (hV.field_eq hzA).trans (ExactField.field_eq_of_eventually ?_ fun k =>
        (N.frame_eq z hzA k).symm)
      filter_upwards [hV.isClosed.isOpen_compl.mem_nhds hzA] with q hq
      refine (N.form_eq q fun j hj => hq ?_).symm
      obtain ⟨p, hp, rfl⟩ := hj
      exact N.handle_subset j ((N.handle j).map_source
        ((N.isScaled j).source_eq ▸ closedBall_subset_ball hH hp))
    rwa [ExactField.inFrame_field_eq fun k => (hV.frame_eq z hzA k).trans (N.frame_eq z hzA k).symm,
      h1, ← add_smul, hab, one_smul] at hz

/-- **Directions along the closed way**: except for the copies, the directions of the fields stay
away from those opposite to the aligned field, in the frame of each field. -/
theorem exists_le_one_add_exchangeUnit [CompactSpace M] (hT : 6 < T) (hH : H.core < B) :
    ∃ k > 0, ∀ u ∈ Icc (0 : ℝ) 3 ∪ Icc 4 6, ∀ z, k ≤
      1 + N.exchangeUnit (N.inFrame (K (u, 0))).field z ⬝ᵥ N.exchangeUnit (K (u, 0)).field z := by
  have h1 : Continuous fun p : ℝ × M => (K (p.1, 0)).field p.2 :=
    (h.isVariantFamily.isMildPath (γ := fun u : ℝ => (u, (0 : ℝ)))
      (contDiff_id.prodMk contDiff_const)).isSmoothFunctionFamily_field.continuous
  have h2 (i j : Fin 3) : Continuous fun p : ℝ × M =>
      frameMatrix N.isFrame (K (p.1, 0)).frame p.2 i j := by
    have h3 (i j : Fin 3) : Continuous fun p : ℝ × M =>
        frameMatrix F.isFrame (K (p.1, 0)).frame p.2 i j := by
      have h4 : Continuous fun p : ℝ × M => ((p.1, (0 : ℝ)), p.2) := by fun_prop
      have h5 := (h.isVariantFamily.contMDiff_frame i j).continuous.comp h4
      exact h5
    refine (continuous_finsetSum Finset.univ fun k _ => (h3 i k).mul ((contMDiff_frameMatrix
      N.isFrame F.isFrame k j).continuous.comp continuous_snd)).congr fun p => ?_
    rw [← frameMatrix_mul N.isFrame F.isFrame, Matrix.mul_apply]
    rfl
  have h3 (i : Fin 3) : Continuous fun p : ℝ × M => N.field p.2 i :=
    (continuous_apply i).comp (N.contMDiff.continuous.comp continuous_snd)
  have h4 : Continuous fun p : ℝ × M => (N.inFrame (K (p.1, 0))).field p.2 := by
    refine continuous_pi fun k => ?_
    simp only [ExactField.inFrame_field_apply, vec3_dotProduct, cross_apply, cons_val_zero,
      cons_val_one, cons_val]
    exact (((h3 0).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _)))).add
      ((h3 1).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))))).add
        ((h3 2).mul (((h2 _ _).mul (h2 _ _)).sub ((h2 _ _).mul (h2 _ _))))
  exact AlignedField.exists_le_one_add_exchangeUnit hH (isCompact_Icc.union isCompact_Icc)
    (v := fun u => (N.inFrame (K (u, 0))).field) (v' := fun u => (K (u, 0)).field) h4 h1
    fun u hu z hz => h.field_eq_zero_of_mem_segment hT hH (hu.imp (·.2) (·.1)) hz

end IsTurnWay

end AlignedField

end SeibergWitten.HeegaardPlug
