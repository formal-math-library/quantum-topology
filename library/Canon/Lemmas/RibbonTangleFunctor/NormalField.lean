/-
Vector fields in space that are normal to the components of a ribbon tangle along their edges.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonTangleFunctor.Edge
import Canon.Lemmas.Tangle.Unfolding
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Normal fields of ribbon tangles

A normal field of a ribbon tangle is a smooth vector field in space that, along the edges of the
tangle, points out of the back of the components, and that is constant near the two levels.  The
framing of a drawing of the tangle is such a field.  Normal fields exist, and they form a convex
set.
-/

open Set Topology RibbonGraphB
open scoped unitInterval ContDiff Manifold

noncomputable section

universe w

namespace ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

open ComparisonTheorems.RibbonTangleFunctor

variable {Lab : Type w} (T : RibbonTangle Lab)

/-- The vector field `N` points out of the back of the components of `T` along their edges, and
near the two levels it is the direction away from the front. -/
structure IsNormalField (N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ N
  det_neg : ∀ z ∈ T.edgeFigure, det3 z.2.1 z.2.2.1 (N z.1) < 0
  levels : ∃ ε > (0 : ℝ), ∀ p : ℝ × ℝ × ℝ, p.2.2 < ε ∨ 1 - ε < p.2.2 → N p = (0, -1, 0)

/-- The determinant of three vectors after rescaling the first two and adding a multiple of the
first one to the second one. -/
theorem det3_cone (a b v : ℝ × ℝ × ℝ) (x y r : ℝ) :
    det3 (x • a) (y • b + r • a) v = x * y * det3 a b v := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
  ring

variable {T} in
/-- The condition of a normal field on the whole edge figure is one on the velocities and the side
vectors of the edges. -/
theorem isNormalField_det_neg_iff {N : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} :
    (∀ z ∈ T.edgeFigure, det3 z.2.1 z.2.2.1 (N z.1) < 0) ↔ ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      det3 (deriv (T.edge c) t) (T.side c t) (N (T.edge c t)) < 0 := by
  constructor
  · intro h c t ht
    have h1 := h _ ⟨c, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
    simpa [det3_cone] using h1
  · rintro h _ ⟨c, t, ht, x, hx, y, hy, r, rfl⟩
    rw [det3_cone]
    exact mul_neg_of_pos_of_neg (mul_pos hx hy) (h c t ht)

/-- At equal points of the edges the components, the velocities and the side vectors are equal. -/
theorem edge_vectors_eq {c c' : Fin T.bands ⊕ Fin T.annuli} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : T.edge c t = T.edge c' t') :
    c = c' ∧ deriv (T.edge c) t = deriv (T.edge c') t' ∧ T.side c t = T.side c' t' := by
  obtain ⟨rfl, rfl | ⟨hc, h1⟩⟩ := T.edge_injective ht ht' h
  · exact ⟨rfl, rfl, rfl⟩
  · rcases c with b | j
    · cases hc
    have hd := T.periodic_deriv_edge j
    refine ⟨rfl, ?_⟩
    rcases (abs_eq one_pos.le).1 h1 with h2 | h2
    · obtain rfl : t = t' + 1 := by linarith
      exact ⟨hd t', T.periodic_side j t'⟩
    · obtain rfl : t' = t + 1 := by linarith
      exact ⟨(hd t).symm, (T.periodic_side j t).symm⟩

/-- Two independent vectors and the negative of their cross product form a negative basis. -/
theorem det3_cross_neg {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) :
    det3 a b (-TangleB.cross a b) < 0 := by
  have h1 : det3 a b (-TangleB.cross a b) =
      -TangleB.dotL (TangleB.cross a b) (TangleB.cross a b) := by
    simp only [det3, TangleB.dotL_apply, TangleB.cross, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [h1]
  exact neg_neg_of_pos (TangleB.dotL_cross_self_pos h)

/-- **Normal fields exist.** -/
theorem exists_isNormalField : ∃ N, T.IsNormalField N := by
  classical
  obtain ⟨ε, hε, hend, hlev⟩ := T.exists_edge_end
  let W : ℝ × ℝ × ℝ → Set (ℝ × ℝ × ℝ) := fun p =>
    {v | (p.2.2 < ε / 2 ∨ 1 - ε / 2 < p.2.2 → v = (0, -1, 0)) ∧ ∀ c, ∀ t ∈ Icc (0 : ℝ) 1,
      T.edge c t = p → det3 (deriv (T.edge c) t) (T.side c t) v < 0}
  have hW : ∀ p, Convex ℝ (W p) := by
    rintro p v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ x y hx hy hxy
    refine ⟨fun h => ?_, fun c t ht hp => ?_⟩
    · rw [hv h, hw h, ← add_smul, hxy, one_smul]
    · have h1 : det3 (deriv (T.edge c) t) (T.side c t) (x • v + y • w) =
          x * det3 (deriv (T.edge c) t) (T.side c t) v +
            y * det3 (deriv (T.edge c) t) (T.side c t) w := by
        rw [det3_add_right, det3_smul_right, det3_smul_right]
      rw [h1]
      rcases hx.eq_or_lt with rfl | hx
      · obtain rfl : y = 1 := by linarith
        simpa using hw' c t ht hp
      · nlinarith [hv' c t ht hp, hw' c t ht hp]
  have hloc : ∀ p, ∃ v, ∀ᶠ q in 𝓝 p, v ∈ W q := by
    intro p
    by_cases hp : p.2.2 < ε ∨ 1 - ε < p.2.2
    · refine ⟨(0, -1, 0), ?_⟩
      have h1 : IsOpen {q : ℝ × ℝ × ℝ | q.2.2 < ε ∨ 1 - ε < q.2.2} :=
        ((isOpen_Iio (a := ε)).union (isOpen_Ioi (a := 1 - ε))).preimage
          (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2)
      filter_upwards [h1.mem_nhds hp] with q hq
      refine ⟨fun _ => rfl, fun c t ht hc => ?_⟩
      obtain ⟨b, e, rfl, hte⟩ := hlev c t ht (by rw [hc]; exact hq)
      obtain ⟨-, h2, h3⟩ := hend b e t ht hte
      rw [h2, h3]
      cases T.endUp b e <;> norm_num [det3, outward]
    · push Not at hp
      obtain ⟨v, hv⟩ : ∃ v, ∀ c, ∀ t ∈ Icc (0 : ℝ) 1, T.edge c t = p →
          det3 (deriv (T.edge c) t) (T.side c t) v < 0 := by
        by_cases h : ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, T.edge c t = p
        · obtain ⟨c, t, ht, rfl⟩ := h
          refine ⟨-TangleB.cross (deriv (T.edge c) t) (T.side c t), fun c' t' ht' h => ?_⟩
          obtain ⟨rfl, h1, h2⟩ := T.edge_vectors_eq ht' ht h
          rw [h1, h2]
          exact det3_cross_neg (T.linearIndependent_edge (T.mem_strip_of_mem ht
            ⟨le_rfl, zero_le_one⟩))
        · exact ⟨0, fun c t ht hc => (h ⟨c, t, ht, hc⟩).elim⟩
      refine ⟨v, ?_⟩
      have h1 : IsOpen {q : ℝ × ℝ × ℝ | ε / 2 < q.2.2 ∧ q.2.2 < 1 - ε / 2} :=
        (isOpen_Ioo (a := ε / 2) (b := 1 - ε / 2)).preimage
          (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.2)
      have h2 : ∀ c, ∀ᶠ q in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1, T.edge c t = q →
          det3 (deriv (T.edge c) t) (T.side c t) v < 0 := by
        intro c
        let K : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | 0 ≤ det3 (deriv (T.edge c) t) (T.side c t) v}
        have hd : Continuous fun t => det3 (deriv (T.edge c) t) (T.side c t) v := by
          have h3 := (T.contDiff_edge c).continuous_deriv (by simp)
          have h4 := (T.contDiff_side c).continuous
          unfold det3
          fun_prop
        have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const hd)
        have h5 : p ∉ T.edge c '' K := by
          rintro ⟨t, ht, h6⟩
          exact (hv c t ht.1 h6).not_ge ht.2
        filter_upwards [(hK.image (T.contDiff_edge c).continuous).isClosed.isOpen_compl.mem_nhds h5]
          with q hq t ht h6
        by_contra h7
        exact hq ⟨t, ⟨ht, not_lt.1 h7⟩, h6⟩
      filter_upwards [h1.mem_nhds ⟨by linarith, by linarith⟩, Filter.eventually_all.2 h2]
        with q hq hq'
      exact ⟨fun h => by rcases h with h | h <;> linarith [hq.1, hq.2], fun c => hq' c⟩
  obtain ⟨N, hN⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) 𝓘(ℝ, ℝ × ℝ × ℝ) hW hloc
  refine ⟨N, contMDiff_iff_contDiff.1 N.contMDiff, isNormalField_det_neg_iff.2
    fun c t ht => (hN _).2 c t ht rfl, ε / 2, half_pos hε, fun p hp => (hN p).1 hp⟩

end ComparisonTheorems.RibbonTangleFunctor.RibbonTangle
