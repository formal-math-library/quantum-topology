import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FullSubcomplexRetraction

/-!
# Shells of the weight of some vertices

For a set `D` of vertices of a triangulation the points at which the weight on `D` lies in a given
open interval form a shell about the subcomplex of the other vertices. Rescaling the weights on
`D` and off it deforms such a shell into each thinner one inside it.

## Main definitions

* `Canon.Triangulation.weightShell`

## Main results

* `Canon.Triangulation.exists_deformation_weightShell`
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon.Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The points at which the weight on `D` is between two bounds. -/
def weightShell (D : Finset (Fin T.numVertices)) (a b : ℝ) : Set M :=
  {p | ∑ v ∈ D, T.weights p v ∈ Ioo a b}

theorem continuous_sum_weights (D : Finset (Fin T.numVertices)) :
    Continuous fun p => ∑ v ∈ D, T.weights p v :=
  continuous_finsetSum _ fun v _ => (continuous_apply v).comp T.continuous_weights

/-- A shell deforms, inside itself, into each thinner shell, which is kept. -/
theorem exists_deformation_weightShell (D : Finset (Fin T.numVertices)) {a' b' b : ℝ}
    (ha : 0 ≤ a') (hab : a' < b') (hb' : b' ≤ b) (hb : b ≤ 1) :
    ∃ H : C(I × ↥(T.weightShell D 0 b), ↥(T.weightShell D 0 b)),
      (∀ p, H (0, p) = p) ∧ (∀ p, (H (1, p) : M) ∈ T.weightShell D a' b') ∧
      ∀ (s : I) (p : ↥(T.weightShell D 0 b)), (p : M) ∈ T.weightShell D a' b' →
        (H (s, p) : M) ∈ T.weightShell D a' b' := by
  classical
  have hb0 : 0 < b := (ha.trans_lt hab).trans_le hb'
  let w : M → ℝ := fun p => ∑ v ∈ D, T.weights p v
  let w' : I × ↥(T.weightShell D 0 b) → ℝ := fun q =>
    (1 - (q.1 : ℝ)) * w q.2 + q.1 * (a' + (b' - a') / b * w q.2)
  have hend : ∀ p : ↥(T.weightShell D 0 b), a' + (b' - a') / b * w p ∈ Ioo a' b' := fun p => by
    obtain ⟨h0, h1⟩ := p.2
    have hq : 0 < (b' - a') / b := div_pos (by linarith) hb0
    refine ⟨lt_add_of_pos_right _ (mul_pos hq h0), ?_⟩
    calc a' + (b' - a') / b * w p < a' + (b' - a') / b * b := by gcongr
      _ = b' := by rw [div_mul_cancel₀ _ hb0.ne']; ring
  have hmem : ∀ q, w' q ∈ Ioo 0 b := fun q => by
    obtain ⟨h0, h1⟩ := hend q.2
    exact convex_Ioo 0 b q.2.2 ⟨ha.trans_lt h0, h1.trans_le hb'⟩ (sub_nonneg.2 q.1.2.2) q.1.2.1
      (sub_add_cancel _ _)
  let y : I × ↥(T.weightShell D 0 b) → Fin T.numVertices → ℝ := fun q v =>
    if v ∈ D then w' q / w q.2 * T.weights q.2 v
    else (1 - w' q) / (1 - w q.2) * T.weights q.2 v
  have hw1 : ∀ p : ↥(T.weightShell D 0 b), 0 < w p ∧ 0 < 1 - w p := fun p =>
    ⟨p.2.1, sub_pos.2 (p.2.2.trans_le hb)⟩
  have hsum : ∀ q, ∑ v ∈ D, y q v = w' q := fun q => by
    rw [Finset.sum_congr rfl fun v hv => if_pos hv, ← Finset.mul_sum]
    exact div_mul_cancel₀ _ (hw1 q.2).1.ne'
  have hy : ∀ q, y q ∈ geometricRealization T.complex := fun q => by
    obtain ⟨s, hs, hps⟩ := mem_iUnion₂.1 (T.weights_mem q.2)
    refine mem_iUnion₂.2 ⟨s, hs, ⟨fun v => ?_, ?_⟩, fun v hv => by simp [y, hps.2 v hv]⟩
    · have := hps.1.1 v
      have := (hw1 q.2).1
      have := (hw1 q.2).2
      have := (hmem q).1
      have : 0 ≤ 1 - w' q := by linarith [(hmem q).2]
      simp only [y]
      split_ifs <;> positivity
    · rw [← Finset.sum_add_sum_compl D, hsum,
        Finset.sum_congr rfl fun v hv => if_neg (Finset.mem_compl.1 hv), ← Finset.mul_sum,
        eq_sub_of_add_eq' ((Finset.sum_add_sum_compl D _).trans hps.1.2),
        div_mul_cancel₀ _ (hw1 q.2).2.ne']
      ring
  have hwc : Continuous fun q : I × ↥(T.weightShell D 0 b) => w q.2 :=
    (T.continuous_sum_weights D).comp (continuous_subtype_val.comp continuous_snd)
  have hyc : Continuous y := continuous_pi fun v => by
    have hv : Continuous fun q : I × ↥(T.weightShell D 0 b) => T.weights q.2 v :=
      (continuous_apply v).comp
        (T.continuous_weights.comp (continuous_subtype_val.comp continuous_snd))
    have hw'c : Continuous w' := ((continuous_const.sub (by fun_prop)).mul hwc).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_const.add (continuous_const.mul hwc)))
    simp only [y]
    split_ifs
    · exact (hw'c.div hwc fun q => (hw1 q.2).1.ne').mul hv
    · exact ((continuous_const.sub hw'c).div (continuous_const.sub hwc)
        fun q => (hw1 q.2).2.ne').mul hv
  have hwy : ∀ q, ∑ v ∈ D, T.weights (T.homeo ⟨y q, hy q⟩) v = w' q := fun q => by
    simpa [weights] using hsum q
  refine ⟨⟨fun q => ⟨T.homeo ⟨y q, hy q⟩, show _ ∈ Ioo _ _ by rw [hwy]; exact hmem q⟩,
    (T.homeo.continuous.comp (hyc.subtype_mk _)).subtype_mk _⟩, fun p => Subtype.ext ?_,
    fun p => ?_, fun s p hp => ?_⟩
  · show T.homeo ⟨y (0, p), _⟩ = p.1
    refine (congrArg T.homeo (Subtype.ext ?_)).trans (T.homeo.apply_symm_apply p.1)
    funext v
    show y (0, p) v = T.weights p v
    have h0 : w' (0, p) = w p := by simp [w']
    simp only [y, h0, div_self (hw1 p).1.ne', div_self (hw1 p).2.ne', one_mul, ite_self]
  · show ∑ v ∈ D, T.weights (T.homeo ⟨y (1, p), hy (1, p)⟩) v ∈ Ioo _ _
    rw [hwy]
    simpa [w'] using hend p
  · show ∑ v ∈ D, T.weights (T.homeo ⟨y (s, p), hy (s, p)⟩) v ∈ Ioo _ _
    rw [hwy]
    exact convex_Ioo a' b' hp (hend p) (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)

end Canon.Triangulation

end
