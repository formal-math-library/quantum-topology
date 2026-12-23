import Canon.Lemmas.Links5.Connection.Cells
import Canon.Lemmas.Links5.Connection.PerronFrobenius

/-!
# The connection of an automorphism of a graph

## Main results

* `Links5.exists_connection_of_automorphism`: an automorphism of a graph without multiple edges
  gives a connection from the graph to itself.
-/

open scoped ComplexConjugate

noncomputable section

namespace Links5

open Published5

variable {K : PointedGraph}

/-- An automorphism of a graph without multiple edges keeps the quotients of the weights. -/
theorem exists_weight_eq_mul (hK : ∀ x y, Subsingleton (K.Edge x y)) (σ : K.Vertex ≃ K.Vertex)
    (h : ∀ x y, Nonempty (K.Edge x y) ↔ Nonempty (K.Edge (σ x) (σ y))) :
    ∃ r, ∀ x, K.weight (σ x) = r * K.weight x := by
  refine exists_eq_mul_weight fun x => (Eq.trans ?_ (K.sum_weight (σ x)))
  refine (Finset.sum_congr rfl fun y _ => ?_).trans
    (σ.sum_comp fun y => (Fintype.card (K.Edge (σ x) y) : ℝ) * K.weight y)
  have e : Fintype.card (K.Edge x y) = Fintype.card (K.Edge (σ x) (σ y)) := by
    have h1 := hK x y
    have h2 := hK (σ x) (σ y)
    rw [← Fintype.card_le_one_iff_subsingleton] at h1 h2
    have h3 := h x y
    rw [← Fintype.card_pos_iff, ← Fintype.card_pos_iff] at h3
    omega
  rw [e]

/-- **An automorphism of a graph gives a connection**: one vertical edge leads from every vertex to
its image, and all cells have the number `1`. -/
theorem exists_connection_of_automorphism (hK : ∀ x y, Subsingleton (K.Edge x y))
    (σ : K.Vertex ≃ K.Vertex) (h : ∀ x y, Nonempty (K.Edge x y) ↔ Nonempty (K.Edge (σ x) (σ y)))
    (ho : ∀ x, K.odd (σ x) = K.odd x) : ∃ α : Connection K K,
      (∀ x z, Fintype.card (α.Edge x z) = if σ x = z then 1 else 0) ∧
        ∀ {x y z w} (k : K.Edge x y) (m : α.Edge x z) (m' : α.Edge y w) (l : K.Edge z w),
          α.val k m m' l = 1 := by
  classical
  let c (x y z w : K.Vertex) : ℂ := if Nonempty (K.Edge x y) ∧ σ x = z ∧ σ y = w then 1 else 0
  have hc : IsCellFunction (K := K) (L := K) (fun x z => decide (σ x = z)) c := by
    obtain ⟨r, hr⟩ := exists_weight_eq_mul hK σ h
    refine ⟨fun x y z w h' => if_neg fun h'' => h' ?_, fun x y z w => ?_,
      fun x w z z' h1 h2 h3 h4 => ?_, fun x w y y' h1 h2 h3 h4 => ?_⟩
    · obtain ⟨h1, rfl, rfl⟩ := h''
      exact ⟨h1, decide_eq_true rfl, decide_eq_true rfl, (h x y).1 h1⟩
    · by_cases h' : Nonempty (K.Edge x y) ∧ σ x = z ∧ σ y = w
      · have h1 : c x y z w = 1 := if_pos h'
        have h2 : c y x w z = 1 := if_pos ⟨h'.1.map K.rev, h'.2.2, h'.2.1⟩
        have hr0 : r ≠ 0 := fun h0 => (K.weight_pos (σ x)).ne' (by rw [hr, h0, zero_mul])
        have h3 : K.weight x * K.weight w / (K.weight y * K.weight z) = 1 := by
          rw [← h'.2.1, ← h'.2.2, hr, hr]
          have := (K.weight_pos x).ne'
          have := (K.weight_pos y).ne'
          field_simp
        rw [h1, h2, h3, Real.sqrt_one, map_one, mul_one, Complex.ofReal_one]
      · have h1 : c x y z w = 0 := if_neg h'
        have h2 : c y x w z = 0 := if_neg fun h'' => h' ⟨h''.1.map K.rev, h''.2.2, h''.2.1⟩
        rw [h1, h2, map_zero, mul_zero]
    · obtain rfl := of_decide_eq_true h1
      obtain rfl := of_decide_eq_true h3
      obtain ⟨y, rfl⟩ := σ.surjective w
      rw [if_pos rfl, Finset.sum_eq_single y]
      · have e : c x y (σ x) (σ y) = 1 := if_pos ⟨(h x y).2 h2, rfl, rfl⟩
        rw [e, map_one, mul_one]
      · intro y' _ hy
        have e : c x y' (σ x) (σ y) = 0 := if_neg fun h' => hy (σ.injective h'.2.2)
        rw [e, mul_zero]
      · exact fun h' => absurd (Finset.mem_univ y) h'
    · obtain rfl := of_decide_eq_true h2
      obtain rfl := σ.injective (of_decide_eq_true h4)
      rw [if_pos rfl, Finset.sum_eq_single (σ x)]
      · have e : c x y' (σ x) (σ y') = 1 := if_pos ⟨h1, rfl, rfl⟩
        rw [e, map_one, mul_one]
      · intro z _ hz
        have e : c x y' z (σ y') = 0 := if_neg fun h' => hz h'.2.1.symm
        rw [e, zero_mul]
      · exact fun h' => absurd (Finset.mem_univ _) h'
  obtain ⟨α, h1, h2⟩ := (isCellFunction_iff hK hK fun x z hz => by
    rw [← of_decide_eq_true hz, ho]).1 hc
  have hα : ∀ x z, Fintype.card (α.Edge x z) = if σ x = z then 1 else 0 := fun x z =>
    (h1 x z).trans (if_congr decide_eq_true_iff rfl rfl)
  have hE : ∀ x z, Subsingleton (α.Edge x z) := fun x z => by
    rw [← Fintype.card_le_one_iff_subsingleton, hα]
    split_ifs <;> simp
  have hσ : ∀ {x z}, α.Edge x z → σ x = z := fun {x z} m => by
    by_contra h'
    have h3 := hα x z
    rw [if_neg h'] at h3
    exact (Fintype.card_eq_zero_iff.1 h3).false m
  refine ⟨α, hα, fun {x y z w} k m m' l => ?_⟩
  have h3 := h2 x y z w
  have h4 := hK x y
  have h5 := hK z w
  rw [Fintype.sum_subsingleton _ k, Fintype.sum_subsingleton _ m, Fintype.sum_subsingleton _ m',
    Fintype.sum_subsingleton _ l] at h3
  exact h3.symm.trans (if_pos ⟨⟨k⟩, hσ m, hσ m'⟩)

end Links5
