import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Convergence.WordPartner
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PairAlgebra
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The arcs at a critical level

At a critical point one of the two arcs rises and the other falls. A symmetric combination of pairs
of arcs, in which the arcs at each critical point of a level have equal coefficients and which has
no pair of two crossing arcs, is killed between transports that avoid these points.

## Main results

* `Canon.Kontsevich.IsCriticalMesh.goesUp_next_iff`: consecutive arcs go opposite ways.
* `Canon.Kontsevich.IsCriticalMesh.sum_readOff_eq_zero`: the cancellation at a critical level.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {M : Mesh n} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

namespace Mesh

/-- The successor is a bijection of the arcs. -/
lemma next_bijective (M : Mesh n) : Bijective M.next :=
  ⟨M.next_injective, Finite.injective_iff_surjective.1 M.next_injective⟩

/-- The last parameter of an arc is the first of the next, up to a whole turn. -/
lemma exists_start_next_add (M : Mesh n) (b : M.Arc) :
    ∃ k : ℤ, M.start (M.next b) + k = M.stop b := by
  obtain ⟨i, j⟩ := b
  rcases (Nat.succ_le_of_lt j.isLt).lt_or_eq with h | h
  · refine ⟨0, ?_⟩
    simp only [start, stop, next, Int.cast_zero, add_zero]
    exact congrArg (M.point i) (Fin.ext (by simpa using Nat.mod_eq_of_lt h))
  · refine ⟨1, ?_⟩
    simp only [start, stop, next, Int.cast_one]
    rw [show (Fin.castSucc ⟨((j : ℕ) + 1) % M.num i, _⟩) = 0 from
      Fin.ext (by simp [show (j : ℕ) + 1 = M.num i from h]),
      show j.succ = Fin.last _ from Fin.ext (by simpa using h), M.point_zero, M.point_last,
      zero_add]

end Mesh

namespace IsCriticalMesh

variable (h : IsCriticalMesh M γ)

include h

/-- The two values at the ends of an arc differ. -/
lemma value_ne_value_next (b : M.Arc) : M.value γ b ≠ M.value γ (M.next b) := by
  rw [← M.height_stop h.periodic b]
  intro he
  have hl := M.start_lt_stop b
  exact hl.ne (h.injOn b (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) he)

/-- An arc rises if its second value is the greater. -/
lemma goesUp_iff (b : M.Arc) : M.GoesUp γ b ↔ M.value γ b < M.value γ (M.next b) := by
  rw [← M.height_stop h.periodic b]; rfl

/-- Of two consecutive arcs one rises and the other falls. -/
theorem goesUp_next_iff (b : M.Arc) : M.GoesUp γ (M.next b) ↔ ¬M.GoesUp γ b := by
  set g := deriv (height ∘ γ b.1) with hg
  obtain ⟨k, hk⟩ := M.exists_start_next_add b
  have hper : ∀ x, g (x + k) = g x := fun x => by
    simpa [hg] using (periodic_deriv ((h.periodic b.1).comp height)).int_mul k x
  have hl := M.start_lt_stop b
  have hl' := M.start_lt_stop (M.next b)
  have h0 : g (M.stop b) = 0 := (h.critical b.1 _
    ⟨(M.zero_le_start b).trans hl.le, M.stop_le_one b⟩).2 ⟨_, rfl⟩
  have hd2 : deriv g (M.stop b) ≠ 0 := h.morse b.1 _ h0
  -- signs of the slope on both sides of the critical point
  have hL : ∀ᶠ x in 𝓝[<] M.stop b, M.GoesUp γ b ↔ 0 < g x := by
    filter_upwards [Ioo_mem_nhdsLT hl] with x hx
    rcases h.strictMonoOn_or_strictAntiOn b with ⟨hu, -, hp⟩ | ⟨hu, -, hp⟩
    · exact iff_of_true hu (hp x hx)
    · exact iff_of_false hu (hp x hx).not_gt
  have hR : ∀ᶠ x in 𝓝[>] M.stop b, M.GoesUp γ (M.next b) ↔ 0 < g x := by
    filter_upwards [Ioo_mem_nhdsGT (show M.stop b < M.stop (M.next b) + k by linarith)] with x hx
    have hx' : x - k ∈ Ioo (M.start (M.next b)) (M.stop (M.next b)) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have e : deriv (height ∘ γ (M.next b).1) (x - k) = g x := by
      show g (x - k) = g x
      rw [← hper (x - k), sub_add_cancel]
    rcases h.strictMonoOn_or_strictAntiOn (M.next b) with ⟨hu, -, hp⟩ | ⟨hu, -, hp⟩
    · exact iff_of_true hu (e ▸ hp _ hx')
    · exact iff_of_false hu (e ▸ (hp _ hx')).not_gt
  have hsl : ∀ᶠ x in 𝓝[≠] M.stop b, 0 < slope g (M.stop b) x * deriv g (M.stop b) := by
    have hD : HasDerivAt g (deriv g (M.stop b)) (M.stop b) :=
      (((contDiff_infty_iff_deriv.1 (h.contDiff_height b.1)).2.differentiable
        (by simp)) _).hasDerivAt
    exact ((hasDerivAt_iff_tendsto_slope.1 hD).mul_const _).eventually
      (lt_mem_nhds (mul_self_pos.2 hd2))
  obtain ⟨x, ⟨hx, hxs⟩, hxlt⟩ :=
    ((hL.and (hsl.filter_mono (nhdsLT_le_nhdsNE _))).and self_mem_nhdsWithin).exists
  obtain ⟨y, ⟨hy, hys⟩, hygt⟩ :=
    ((hR.and (hsl.filter_mono (nhdsGT_le_nhdsNE _))).and self_mem_nhdsWithin).exists
  rw [slope_def_field, h0, sub_zero] at hxs hys
  rw [hx, hy, not_lt]
  have hx' : x - M.stop b < 0 := sub_neg.2 hxlt
  have hy' : 0 < y - M.stop b := sub_pos.2 hygt
  rcases hd2.lt_or_gt with hd | hd
  · have h1 : g x / (x - M.stop b) < 0 := by nlinarith
    have h2 : g y / (y - M.stop b) < 0 := by nlinarith
    rw [div_neg_iff] at h1 h2
    constructor <;> intro <;>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
  · have h1 : 0 < g x / (x - M.stop b) := by nlinarith
    have h2 : 0 < g y / (y - M.stop b) := by nlinarith
    rw [div_pos_iff] at h1 h2
    constructor <;> intro <;>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

open scoped Classical in
/-- A sum over the arcs with an end at a level is a sum over the critical points there. -/
lemma sum_filter_endsAt {A : Type*} [AddCommMonoid A] (v : ℝ) (f : M.Arc → A) :
    ∑ a ∈ Finset.univ.filter (fun a => M.value γ a = v ∨ M.value γ (M.next a) = v), f a =
      ∑ c ∈ Finset.univ.filter (fun c => M.value γ (M.next c) = v), (f c + f (M.next c)) := by
  rw [Finset.filter_or, Finset.sum_union, Finset.sum_add_distrib, add_comm]
  · congr 1
    simp only [Finset.sum_filter]
    exact ((Equiv.ofBijective _ M.next_bijective).sum_comp
      fun a => if M.value γ a = v then f a else 0).symm
  · refine Finset.disjoint_filter.2 fun a _ h1 h2 => h.value_ne_value_next a ?_
    rw [h1, h2]

/-- A symmetric sum over pairs of arcs without a pair of arcs crossing the level vanishes if it
vanishes at each critical point of the level. -/
lemma sum_sum_eq_zero {A : Type*} [AddCommMonoid A] (v : ℝ) {F : M.Arc → M.Arc → A}
    (hF : ∀ a b, F a b = F b a)
    (h0 : ∀ a b, M.value γ a ≠ v → M.value γ (M.next a) ≠ v → M.value γ b ≠ v →
      M.value γ (M.next b) ≠ v → F a b = 0)
    (hJ : ∀ c, M.value γ (M.next c) = v → ∀ b, F c b + F (M.next c) b = 0) :
    ∑ a, ∑ b, F a b = 0 := by
  classical
  set P : M.Arc → Prop := fun a => M.value γ a = v ∨ M.value γ (M.next a) = v
  have hend : ∀ b, ∑ a ∈ Finset.univ.filter P, F a b = 0 := fun b => by
    rw [h.sum_filter_endsAt v fun a => F a b]
    exact Finset.sum_eq_zero fun c hc => hJ c (Finset.mem_filter.1 hc).2 b
  rw [← Finset.sum_filter_add_sum_filter_not _ P, Finset.sum_comm,
    Finset.sum_eq_zero fun b _ => hend b, zero_add]
  refine Finset.sum_eq_zero fun a ha => ?_
  rw [Finset.sum_congr rfl fun b _ => hF a b, ← Finset.sum_filter_add_sum_filter_not _ P, hend,
    zero_add]
  refine Finset.sum_eq_zero fun b hb => ?_
  obtain ⟨ha1, ha2⟩ := not_or.1 (Finset.mem_filter.1 ha).2
  obtain ⟨hb1, hb2⟩ := not_or.1 (Finset.mem_filter.1 hb).2
  exact h0 b a hb1 hb2 ha1 ha2

/-- Between factors that avoid the critical points of a level, a symmetric combination of pairs of
arcs with equal coefficients for the two arcs at each of these points, and none for two crossing
arcs, reads off as zero. -/
theorem sum_readOff_eq_zero {m : ℕ} (v : ℝ) {X Y : (M.pairMap (M.GoesUp γ) m).Operator}
    (hX : ∀ c, M.value γ (M.next c) = v → M.GoesUp γ c →
      X ∈ Mesh.avoiding (M.GoesUp γ) m c)
    (hY : ∀ c, M.value γ (M.next c) = v → ¬M.GoesUp γ c →
      Y ∈ Mesh.avoiding (M.GoesUp γ) m c)
    {f : M.Arc → M.Arc → ℂ} (hf : ∀ a b, f a b = f b a)
    (h0 : ∀ a b, M.value γ a ≠ v → M.value γ (M.next a) ≠ v → M.value γ b ≠ v →
      M.value γ (M.next b) ≠ v → f a b = 0)
    (hJ : ∀ c, M.value γ (M.next c) = v → ∀ b, b ≠ c → b ≠ M.next c →
      f (M.next c) b = f c b) :
    ∑ a, ∑ b, f a b •
      (M.pairMap (M.GoesUp γ) m).readOff (X * M.pairOp (M.GoesUp γ) m a b * Y) = 0 := by
  refine h.sum_sum_eq_zero v (fun a b => by rw [hf a b, Mesh.pairOp_comm a b])
    (fun a b ha ha' hb hb' => by rw [h0 a b ha ha' hb hb', zero_smul]) fun c hc b => ?_
  have key := fun c' => Mesh.readOff_junction (c := c') (h.goesUp_next_iff c) (hX c hc) (hY c hc)
  rcases eq_or_ne b c with rfl | hbc
  · rw [Mesh.pairOp_self, Mesh.pairOp_comm (M.next b) b, (key b).2]
    simp
  rcases eq_or_ne b (M.next c) with rfl | hbn
  · rw [Mesh.pairOp_self, (key c).2]
    simp
  rw [hJ c hc b hbc hbn, ← smul_add, ← map_add, ← add_mul, ← mul_add, (key b).1 hbc hbn, smul_zero]

end IsCriticalMesh

end Canon.Kontsevich
