/-
The zeros of the fields that follow a holomorphic disc.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField

/-!
# The zeros of guided fields

A field that follows a holomorphic disc makes acute angles with the aligned field. So both have the
same zeros: the centres of the handles.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_handle_eq`: the zeros of an aligned field.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.dotProduct_pos`: the angles are acute.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.dotProduct_self_le_of_mem`: the lengths.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_handle_eq`: the zeros of a guided field.
-/

open Complex HeegaardFloer Manifold Metric Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

namespace AlignedField

/-- The zeros of an aligned field are the centres of its handles. -/
theorem exists_handle_eq (hB : H.core < B) {x : M} (hx : N.field x = 0) :
    ∃ j, N.handle j 0 = x := by
  by_contra! h
  have h1 := N.dotProduct_self x fun j hj => by
    obtain ⟨p, hp, rfl⟩ := hj
    have h2 := (N.isScaled j).field_apply p (closedBall_subset_ball hB hp)
    rw [hx, eq_comm, smul_eq_zero] at h2
    refine h j ?_
    rw [H.eq_zero (h2.resolve_left ?_)]
    obtain i | i := j <;> simp [zeroSign]
  rw [hx, zero_dotProduct] at h1
  exact zero_ne_one h1

/-- Where a guided field is not equal to the aligned field, both have nearly the length one, and the
angle between them is small. -/
theorem IsGuided.field_eq_or (h : N.IsGuided K κ ℓ η q G ξ V) (s : ℝ) (x : M) :
    (G s).field x = N.field x ∨
      N.field x ⬝ᵥ N.field x = 1 ∧ 15 / 16 ≤ (G s).field x ⬝ᵥ N.field x := by
  have hN := N.contMDiff.continuous
  by_cases hxE : x ∈ closure (⋃ j, N.line j '' N.strip η j)
  · have h1 : IsClosed {y | N.field y ⬝ᵥ N.field y = 1 ∧ 15 / 16 ≤ (G s).field y ⬝ᵥ N.field y} :=
      (isClosed_eq (hN.dotProduct hN) continuous_const).inter
        (isClosed_le continuous_const ((G s).contMDiff.continuous.dotProduct hN))
    refine .inr (closure_minimal (iUnion_subset fun j => ?_) h1 hxE)
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨L, hL, hL'⟩ := (h.isLineMap j p hp).exists_coord_eq (h.im_turn_pos j p hp)
    have h2 := congrArg (N.coord (N.line j p)) (h.vector_field j s p hp)
    have h3 : (G s).vector ((G s).field (N.line j p)) (N.line j p) =
        N.vector ((G s).field (N.line j p)) (N.line j p) := by
      simp only [ExactField.vector, h.frame_eq]
    have h4 : zeroSign j * zeroSign j = 1 := by obtain i | i := j <;> simp [zeroSign]
    rw [h3, N.coord_vector, map_smul, hL] at h2
    have h5 : (G s).field (N.line j p) ⬝ᵥ N.field (N.line j p) = (V j (s, p)).2 := by
      rw [h2, smul_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_comm (L _),
        (hL' _ 0).1, (h.isLineMap j p hp).dotProduct_self]
      simp only [smul_eq_mul]
      linear_combination (V j (s, p)).2 * h4
    have h6 := (h.isGuide j).stripNorm_sub_le s p hp
    have h7 : |(V j (s, p)).2 - 1| ≤ 1 / 16 := le_trans (by
      rw [stripNorm]
      have h8 : 0 ≤ √(N.height j p.2) * |(V j (s, p) - (0, 1)).1.re| := by positivity
      have h9 : 0 ≤ |(V j (s, p) - (0, 1)).1.im| / √(N.height j p.2) := by positivity
      exact le_add_of_nonneg_left (add_nonneg h8 h9)) h6
    refine ⟨(h.isLineMap j p hp).dotProduct_self, ?_⟩
    rw [h5]
    linarith [(abs_le.1 h7).1]
  · refine .inl (ExactField.field_eq_of_eventually ?_ fun k => by rw [h.frame_eq s])
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxE] with y hy
    exact h.form_eq s y fun j p hp _ hpy =>
      hy (subset_closure (mem_iUnion.2 ⟨j, p, hp, hpy⟩))

/-- **Guided fields make acute angles** with the aligned field. -/
theorem IsGuided.dotProduct_pos (h : N.IsGuided K κ ℓ η q G ξ V) (s : ℝ) {x : M}
    (hx : N.field x ≠ 0) : 0 < (G s).field x ⬝ᵥ N.field x := by
  obtain h1 | h1 := h.field_eq_or s x
  · rw [h1]
    exact (Finset.sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne fun h0 =>
      hx (dotProduct_self_eq_zero.1 h0.symm)
  · linarith [h1.2]

/-- Vectors between the values of a guided field are nearly as long as the aligned field. -/
theorem IsGuided.dotProduct_self_le_of_mem (h : N.IsGuided K κ ℓ η q G ξ V) {x : M}
    {v : Fin 3 → ℝ} (hv : v ∈ closedConvexHull ℝ (range fun s => (G s).field x)) :
    N.field x ⬝ᵥ N.field x ≤ 2 * (v ⬝ᵥ v) := by
  have h0 : 0 ≤ N.field x ⬝ᵥ N.field x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : v ∈ {u : Fin 3 → ℝ | 15 / 16 * (N.field x ⬝ᵥ N.field x) ≤ u ⬝ᵥ N.field x} := by
    refine closedConvexHull_min (range_subset_iff.2 fun s => ?_) ?_ ?_ hv
    · obtain h1 | ⟨h1, h2⟩ := h.field_eq_or s x
      · rw [mem_ofPred_eq, h1]
        linarith
      · rwa [mem_ofPred_eq, h1, mul_one]
    · intro u hu w hw a b ha hb hab
      have h1 := mul_le_mul_of_nonneg_left hu.out ha
      have h2 := mul_le_mul_of_nonneg_left hw.out hb
      rw [mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul,
        smul_eq_mul]
      refine (le_of_eq ?_).trans (add_le_add h1 h2)
      rw [← add_mul, hab, one_mul]
    · exact isClosed_le continuous_const (continuous_id.dotProduct continuous_const)
  have h2 : 0 ≤ (v - N.field x) ⬝ᵥ (v - N.field x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (N.field x) v] at h2
  linarith [h1.out]

/-- A guided field is nearly as long as the aligned field. -/
theorem IsGuided.dotProduct_self_le (h : N.IsGuided K κ ℓ η q G ξ V) (s : ℝ) (x : M) :
    N.field x ⬝ᵥ N.field x ≤ 2 * ((G s).field x ⬝ᵥ (G s).field x) :=
  h.dotProduct_self_le_of_mem (subset_closedConvexHull (mem_range_self s))

/-- **The zeros of a guided field** are the centres of the handles. -/
theorem IsGuided.exists_handle_eq (h : N.IsGuided K κ ℓ η q G ξ V) (hB : H.core < B) (s : ℝ) {x : M}
    (hx : (G s).field x = 0) : ∃ j, N.handle j 0 = x := by
  refine AlignedField.exists_handle_eq hB (by_contra fun h0 => ?_)
  have h1 := h.dotProduct_pos s h0
  rw [hx, zero_dotProduct] at h1
  exact h1.false

end AlignedField

end SeibergWitten.HeegaardPlug
