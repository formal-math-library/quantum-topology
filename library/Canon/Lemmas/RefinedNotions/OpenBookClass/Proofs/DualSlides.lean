/-
Slides of the circles of a system off a circle that is dual to one of them.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.Slides
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.DualCircles

/-!
# Slides off a dual circle

A circle that crosses one circle of a system once and misses the others does not separate the
surface cut along the system.  So the other circles slide over each other off it, and every
unimodular change of their winding functionals is made in this way.

## Main results

* `RefinedNotions.OpenBookClass.exists_isSlid_of_dual`: the change of basis off a dual circle.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerTheory.TorsionNonvanishing

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- **Slides off a dual circle**: let `μ` cross the circle `b m` of a system once and miss the
others.  For a unimodular matrix `U` that keeps the coordinate `m`, the other circles are slid off
`μ` such that the winding functionals become, up to signs, `U` applied to the old ones. -/
theorem exists_isSlid_of_dual {n : ℕ} (hS : _root_.Surface.IsOfType S (n + 1) 0 0)
    {a b : Fin (n + 1) → Circle → S} {z : S} (ha : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : IsAttachingFamily b z) {m : Fin (n + 1)}
    (hab : ∀ i s t, a i s = b m t → crossingSign (a i) (b m) s t ≠ 0) {μ : Circle → S}
    (hμ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ) (hone : ∃ p, range (b m) ∩ range μ = {p})
    (hcr : ∀ s t, b m s = μ t → crossingSign (b m) μ s t ≠ 0)
    (hdis : ∀ j, j ≠ m → Disjoint (range (b j)) (range μ))
    {U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hU : IsUnit U.det) (hm : U m = Pi.single m 1)
    (h0 : ∀ j, j ≠ m → U j m = 0) :
    ∃ (b' : Fin (n + 1) → Circle → S) (hb' : IsSlid ({z} ∪ range μ) z m.succAboveEmb b b')
      (s : Fin (n + 1) → ℤ), IsTransversePair a b' ∧ (∀ j, s j * s j = 1) ∧
        ∀ j (u : C(S, Circle)),
          Circle.degree (u.comp ⟨b' j, (hb'.1.1 j).isEmbedding.continuous⟩) =
            s j * ∑ l, U j l * Circle.degree (u.comp ⟨b l, (hb.1 l).isEmbedding.continuous⟩) := by
  have hne {j : Fin (n + 1)} (hj : j ∉ range m.succAboveEmb) : j = m := by
    by_contra h
    exact hj (Fin.exists_succAbove_eq h)
  have hcl : IsClosed (range μ) := (isCompact_range hμ.isEmbedding.continuous).isClosed
  have hTc (c) (hc : IsSlid ({z} ∪ range μ) z m.succAboveEmb b c) :
      IsPreconnected (circleSet c ∪ ({z} ∪ range μ))ᶜ := by
    have hcm : c m = b m := hc.eq m fun ⟨i, hi⟩ => m.succAbove_ne i hi
    have h1 := isPreconnected_compl_union hS hc.1 hμ (hcm ▸ hone) (hcm ▸ hcr) fun j hj => by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      exact (hc.2 i).mono_right subset_union_right
    rw [union_comm {z}, ← union_assoc, compl_union _ {z}, ← sdiff_eq]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp)
      ((isClosed_iUnion_of_finite fun j => (isCompact_range
        (hc.1.1 j).isEmbedding.continuous).isClosed).union hcl).isOpen_compl h1
      (fun x _ => BoundarylessManifold.isInteriorPoint) (finite_singleton z)
  have hdet : U.det = (U.submatrix m.succAbove m.succAbove).det := by
    rw [Matrix.det_succ_row U m, Finset.sum_eq_single m, hm, Pi.single_eq_same, mul_one,
      Even.neg_one_pow ⟨_, rfl⟩, one_mul]
    · intro j _ hj
      rw [hm, Pi.single_eq_of_ne hj, mul_zero, zero_mul]
    · simp
  obtain ⟨b', hb', s, hab', hs, hd⟩ := exists_isSlid_transverse hS ha hb
    (fun i j hj => hne hj ▸ hab i) (isClosed_singleton.union hcl) (.inl rfl)
    (fun i => disjoint_union_right.2 ⟨disjoint_singleton_right.2 fun h =>
      hb.2.2.2 (mem_iUnion.2 ⟨_, h⟩), hdis _ (m.succAbove_ne i)⟩) hTc (hdet ▸ hU)
  refine ⟨b', hb', m.insertNth 1 s, hab', fun j => ?_, fun j u => ?_⟩
  · rcases eq_or_ne j m with rfl | hj
    · simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simpa using hs i
  · rcases eq_or_ne j m with rfl | hj
    · simp only [hm, Fin.insertNth_apply_same, one_mul, Pi.single_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hb'.eq j fun ⟨i, hi⟩ => j.succAbove_ne i hi]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove, Fin.sum_univ_succAbove _ m, h0 _ hj, zero_mul, zero_add]
      exact hd i u

end RefinedNotions.OpenBookClass

end
