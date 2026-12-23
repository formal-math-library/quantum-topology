/-
The plane as a grid of rectangles between periodic arcs across strips.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.CutLine
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.StripArcs
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Proper.Basic

/-!
# A grid from periodic arcs across a strip

Disjoint arcs across the strip `0 ≤ im ≤ 1` that are periodic by `2` and whose ends are among
their starts, shifted by `d` in the order, repeat in all strips and cut the plane into rectangles.
The squares of the grid of integers go onto them by a homeomorphism of the plane that carries a
lattice of periods of the grid to the periods `(2, 0)` and `(0, 1)`.

## Main definitions

* `Manifold3.SeifertIsotopy.gridPeriod`: the periods of the grid.
* `Manifold3.SeifertIsotopy.IsGridArcs`: periodic arcs across the strip.

## Main results

* `Manifold3.SeifertIsotopy.IsGridArcs.exists_gridMap`
-/

open Complex Set Filter Topology Jordan

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The period of the grid with `M` rectangles in a period and ends shifted by `d`. -/
def gridPeriod (M d : ℤ) (w : ℤ × ℤ) : ℂ := ⟨((M * w.1 - d * w.2 : ℤ) : ℝ), w.2⟩

/-- Disjoint arcs across the strip, periodic by `2`, the end of the arc `j` the start of the arc
`j + d`. -/
structure IsGridArcs (x : ℤ → ℝ) (α : ℤ → ℝ → ℂ) (M d : ℤ) : Prop where
  /-- The arcs cross the strip. -/
  spanning : IsSpanningArcs x (fun j => x (j + d)) α
  /-- There is an arc in a period. -/
  pos : 0 < M
  /-- The starts are periodic. -/
  start_add : ∀ j, x (j + M) = x j + 2
  /-- The arcs are periodic. -/
  arc_add : ∀ j t, α (j + M) t = α j t + gridShift (1, 0)

namespace IsGridArcs

variable {x : ℤ → ℝ} {α : ℤ → ℝ → ℂ} {M d : ℤ} (h : IsGridArcs x α M d)
include h

theorem end_mono : StrictMono fun j => x (j + d) := fun a b hab =>
  h.spanning.mono (by linarith)

theorem arc_add_mul (j q : ℤ) (t : ℝ) : α (j + q * M) t = α j t + gridShift (q, 0) := by
  induction q with
  | zero => simp [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl]
  | succ q ih =>
    rw [add_mul, one_mul, ← add_assoc, h.arc_add, ih, add_assoc, ← gridShift_add]
    rfl
  | pred q ih =>
    have e := h.arc_add (j + ((-q : ℤ) - 1) * M) t
    rw [show j + ((-q : ℤ) - 1) * M + M = j + (-q : ℤ) * M by ring, ih] at e
    have e2 : gridShift ((-q : ℤ), 0) = gridShift ((-q : ℤ) - 1, 0) + gridShift (1, 0) := by
      rw [← gridShift_add]; simp
    rw [e2, ← add_assoc] at e
    exact (add_right_cancel e).symm

theorem start_add_mul (j q : ℤ) : x (j + q * M) = x j + 2 * q := by
  have e := congrArg Complex.re (h.arc_add_mul j q 0)
  simpa [h.spanning.zero] using e

/-- The rectangles are periodic. -/
theorem rim_add (j q : ℤ) :
    h.spanning.rim (j + q * M) = (fun z => z + gridShift (q, 0)) '' h.spanning.rim j := by
  have hseg : ∀ k a b : ℝ, (fun z => z + gridShift (q, 0)) '' levelSegment k a b =
      levelSegment k (a + 2 * q) (b + 2 * q) := by
    intro k a b
    rw [levelSegment, levelSegment, image_image, ← Set.image_add_const_Icc, image_image]
    refine image_congr fun u _ => Complex.ext ?_ ?_ <;> simp
  have harc : ∀ i, (fun z => z + gridShift (q, 0)) '' (α i '' Icc 0 1) =
      α (i + q * M) '' Icc 0 1 := fun i => by
    rw [image_image]
    exact image_congr fun u _ => (h.arc_add_mul i q u).symm
  simp only [IsSpanningArcs.rim, image_union, hseg, harc, h.start_add_mul,
    add_right_comm _ (q * M) 1, add_right_comm _ (q * M) d]

/-- **The grid map.** A homeomorphism of the plane carries the squares of the grid onto the
rectangles and their translates, with chosen points at the middles. -/
theorem exists_gridMap {P : ℤ → ℂ} (hP : ∀ j ∈ Ico 0 M, P j ∈ inside (h.spanning.rim j)) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z w, G (z + gridPeriod M d w) = G z + gridShift w) ∧
      (∀ z, (∃ n : ℤ, (G z).im = n) ↔ ∃ n : ℤ, z.im = n) ∧
      (∀ z, (∃ l, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w, G z = α l t + gridShift w) ↔ ∃ n : ℤ, z.re = n) ∧
      (∀ (j : ℤ) (u v : ℝ), u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
        G ⟨j + u, v⟩ ∈ inside (h.spanning.rim j)) ∧
      ∀ j ∈ Ico 0 M, G ⟨j + 1 / 2, 1 / 2⟩ = P j := by
  classical
  have hA := h.spanning
  have hy := h.end_mono
  -- the squares
  have hone : ∀ j : ℤ, ∃ S : ℂ → ℂ, ContinuousOn S unitSquare ∧ InjOn S unitSquare ∧
      S '' unitSquare = cell (hA.rim j) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S ⟨u, 0⟩ = ⟨x j + u * (x (j + 1) - x j), 0⟩) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, S ⟨0, u⟩ = α j u) ∧ (∀ u ∈ Icc (0 : ℝ) 1, S ⟨1, u⟩ = α (j + 1) u) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        S ⟨u, 1⟩ = ⟨x (j + d) + u * (x (j + 1 + d) - x (j + d)), 1⟩) ∧
      (j ∈ Ico 0 M → S ⟨1 / 2, 1 / 2⟩ = P j) := by
    intro j
    obtain ⟨hJ, hS⟩ := hA.exists_squareMap hy j
    obtain ⟨Q, hQ, hQP⟩ : ∃ Q ∈ inside (hA.rim j), j ∈ Ico 0 M → Q = P j := by
      by_cases hj : j ∈ Ico 0 M
      · exact ⟨P j, hP j hj, fun _ => rfl⟩
      · exact ⟨_, hJ.isConnected_inside.nonempty.some_mem, fun h' => absurd h' hj⟩
    obtain ⟨S, a, b, c, e, f, g, k, m⟩ := hS Q hQ
    exact ⟨S, a, b, c, e, f, g, k, fun hj => m.trans (hQP hj)⟩
  choose S₀ hS0c hS0i hS0im hS0b hS0l hS0r hS0t hS0m using hone
  let S : ℤ → ℂ → ℂ := fun j z => S₀ (j % M) z + gridShift (j / M, 0)
  have hdec : ∀ j : ℤ, j = j % M + j / M * M := fun j => by
    rw [Int.emod_add_ediv_mul]
  have hSc : ∀ j, ContinuousOn (S j) unitSquare := fun j => (hS0c _).add continuousOn_const
  have hSi : ∀ j, InjOn (S j) unitSquare := fun j a ha b hb e =>
    hS0i _ ha hb (add_right_cancel e)
  have hSim : ∀ j, S j '' unitSquare = cell (hA.rim j) := by
    intro j
    conv_rhs => rw [hdec j, h.rim_add]
    rw [show (fun z => z + gridShift (j / M, 0)) = Homeomorph.addRight (gridShift (j / M, 0))
      from rfl]
    simp only [S, cell, inside_image]
    rw [← image_union, ← image_image (fun z => z + gridShift (j / M, 0)) (S₀ (j % M)), hS0im]
    rfl
  have hSl : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, S j ⟨0, u⟩ = α j u := fun j u hu => by
    simp only [S, hS0l _ u hu, ← h.arc_add_mul, ← hdec]
  have hSr : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, S j ⟨1, u⟩ = α (j + 1) u := fun j u hu => by
    simp only [S, hS0r _ u hu, ← h.arc_add_mul, add_right_comm (j % M) 1, ← hdec]
  have hSb : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, S j ⟨u, 0⟩ = ⟨x j + u * (x (j + 1) - x j), 0⟩ :=
    fun j u hu => by
    conv_rhs => rw [hdec j, add_right_comm _ _ (1 : ℤ), h.start_add_mul, h.start_add_mul]
    simp only [S, hS0b _ u hu]
    refine Complex.ext ?_ ?_ <;> simp
    ring
  have hSt : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      S j ⟨u, 1⟩ = ⟨x (j + d) + u * (x (j + 1 + d) - x (j + d)), 1⟩ := fun j u hu => by
    conv_rhs => rw [hdec j, add_right_comm _ _ (1 : ℤ), add_right_comm _ (j / M * M) d,
      add_right_comm _ (j / M * M) d, h.start_add_mul, h.start_add_mul]
    simp only [S, hS0t _ u hu]
    refine Complex.ext ?_ ?_ <;> simp
    ring
  have hSadd : ∀ j q z, S (j + q * M) z = S j z + gridShift (q, 0) := fun j q z => by
    simp only [S, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ h.pos.ne', add_assoc,
      ← gridShift_add, Prod.mk_add_mk, add_zero]
  -- the strip
  let G₀ : ℂ → ℂ := fun z => S ⌊z.re⌋ ⟨z.re - ⌊z.re⌋, z.im⟩
  have hG0 : ∀ (k : ℤ) (u v : ℝ), u ∈ Icc (k : ℝ) (k + 1) → v ∈ Icc (0 : ℝ) 1 →
      G₀ ⟨u, v⟩ = S k ⟨u - k, v⟩ := by
    intro k u v hu hv
    rcases hu.2.lt_or_eq with hlt | rfl
    · simp only [G₀]
      rw [show ⌊u⌋ = k from Int.floor_eq_iff.2 ⟨hu.1, hlt⟩]
    · simp only [G₀, Int.floor_add_one, Int.floor_intCast, Int.cast_add, Int.cast_one, sub_self,
        add_sub_cancel_left, hSl _ v hv, hSr _ v hv]
  have hG0b : ∀ u : ℝ, G₀ ⟨u, 0⟩ = ⟨lineInterp x u, 0⟩ := fun u => by
    simp only [G₀]
    rw [hSb _ _ ⟨sub_nonneg.2 (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩]
    rfl
  let G : ℂ → ℂ := fun z =>
    G₀ ⟨z.re + d * ⌊z.im⌋, z.im - ⌊z.im⌋⟩ + gridShift (0, ⌊z.im⌋)
  let box : ℤ × ℤ → Set ℂ := fun p => re ⁻¹' Icc (p.1 : ℝ) (p.1 + 1) ∩
    im ⁻¹' Icc (p.2 : ℝ) (p.2 + 1)
  have hGbox : ∀ p, ∀ z ∈ box p,
      G z = S (p.1 + d * p.2) ⟨z.re - p.1, z.im - p.2⟩ + gridShift (0, p.2) := by
    rintro ⟨j, n⟩ z ⟨hu, hv⟩
    simp only [mem_preimage] at hu hv
    rcases hv.2.lt_or_eq with hlt | heq
    · simp only [G]
      rw [show ⌊z.im⌋ = n from Int.floor_eq_iff.2 ⟨hv.1, hlt⟩,
        hG0 (j + d * n) _ _ ⟨by push_cast; linarith [hu.1], by push_cast; linarith [hu.2]⟩
          ⟨by linarith [hv.1], by linarith⟩]
      push_cast
      rw [add_sub_add_right_eq_sub]
    · simp only [G, heq, Int.floor_add_one, Int.floor_intCast, Int.cast_add, Int.cast_one,
        sub_self, hG0b, add_sub_cancel_left]
      rw [hSt _ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩,
        lineInterp_of_mem (j := j + d * n + d) ⟨by push_cast; linarith [hu.1],
          by push_cast; linarith [hu.2]⟩]
      refine Complex.ext ?_ ?_
      · simp only [add_re, gridShift_re, Int.cast_zero, mul_zero, add_zero,
          add_right_comm _ d (1 : ℤ)]
        push_cast
        ring
      · simp [add_comm]
  have hcont : Continuous G := by
    refine LocallyFinite.continuous (f := box) (fun z => ?_) ?_ (fun p => ?_) fun p => ?_
    · refine ⟨re ⁻¹' Ioo (z.re - 1) (z.re + 1) ∩ im ⁻¹' Ioo (z.im - 1) (z.im + 1),
        inter_mem (continuous_re.continuousAt (Ioo_mem_nhds (by linarith) (by linarith)))
          (continuous_im.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))),
        ((finite_Icc (⌊z.re⌋ - 2) (⌊z.re⌋ + 2)).prod
          (finite_Icc (⌊z.im⌋ - 2) (⌊z.im⌋ + 2))).subset fun p hp => ?_⟩
      obtain ⟨w, ⟨a, b⟩, c, e⟩ := hp
      simp only [mem_preimage, mem_Icc, mem_Ioo] at a b c e
      have k1 := Int.floor_le z.re
      have k2 := Int.lt_floor_add_one z.re
      have k3 := Int.floor_le z.im
      have k4 := Int.lt_floor_add_one z.im
      have m1 : ((⌊z.re⌋ - 2 : ℤ) : ℝ) < p.1 + 1 ∧ (p.1 : ℝ) < (⌊z.re⌋ + 2 : ℤ) ∧
          ((⌊z.im⌋ - 2 : ℤ) : ℝ) < p.2 + 1 ∧ (p.2 : ℝ) < (⌊z.im⌋ + 2 : ℤ) := by
        push_cast
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      obtain ⟨n1, n2, n3, n4⟩ := m1
      have o1 : ⌊z.re⌋ - 2 < p.1 + 1 := by exact_mod_cast n1
      have o2 : p.1 < ⌊z.re⌋ + 2 := by exact_mod_cast n2
      have o3 : ⌊z.im⌋ - 2 < p.2 + 1 := by exact_mod_cast n3
      have o4 : p.2 < ⌊z.im⌋ + 2 := by exact_mod_cast n4
      exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · exact eq_univ_of_forall fun z => mem_iUnion.2 ⟨(⌊z.re⌋, ⌊z.im⌋),
        ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, Int.floor_le _,
        (Int.lt_floor_add_one _).le⟩
    · exact (isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)
    · refine ContinuousOn.congr (((hSc _).comp (Continuous.continuousOn ?_) ?_).add
        continuousOn_const) (hGbox p)
      · exact Complex.equivRealProdCLM.symm.continuous.comp
          (f := fun z : ℂ => (z.re - p.1, z.im - p.2)) (by fun_prop)
      · rintro z ⟨⟨a, b⟩, c, e⟩
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- where the points of a strip go
  have hopen : ∀ (k : ℤ) (u v : ℝ), u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
      S k ⟨u, v⟩ ∈ inside (hA.rim k) := by
    intro k u v hu hv
    have hmem : (⟨u, v⟩ : ℂ) ∈ unitSquare := ⟨hu.1.le, hu.2.le, hv.1.le, hv.2.le⟩
    rcases (hSim k).subset (mem_image_of_mem _ hmem) with hi | hr
    · exact hi
    exfalso
    have hinj : ∀ w ∈ unitSquare, (w.re = 0 ∨ w.re = 1 ∨ w.im = 0 ∨ w.im = 1) →
        S k w ≠ S k ⟨u, v⟩ := fun w hw hb e => by
      have := hSi k hw hmem e
      subst this
      rcases hb with e' | e' | e' | e' <;> simp only at e' <;>
        linarith [hu.1, hu.2, hv.1, hv.2]
    rcases hr with ((hs | ⟨t, ht, e⟩) | ⟨t, ht, e⟩) | hs
    · obtain ⟨a, b, c⟩ := mem_levelSegment.1 hs
      have hlt : 0 < x (k + 1) - x k := sub_pos.2 (hA.mono (lt_add_one k))
      set t := ((S k ⟨u, v⟩).re - x k) / (x (k + 1) - x k)
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hlt.le, (div_le_one hlt).2 (by linarith)⟩
      refine hinj ⟨t, 0⟩ ⟨ht.1, ht.2, le_rfl, zero_le_one⟩ (Or.inr (Or.inr (Or.inl rfl))) ?_
      rw [hSb k t ht]
      exact Complex.ext (by simp [t, div_mul_cancel₀ _ hlt.ne']) a.symm
    · exact hinj ⟨0, t⟩ ⟨le_rfl, zero_le_one, ht.1, ht.2⟩ (Or.inl rfl) (by rw [hSl k t ht, e])
    · exact hinj ⟨1, t⟩ ⟨zero_le_one, le_rfl, ht.1, ht.2⟩ (Or.inr (Or.inl rfl))
        (by rw [hSr k t ht, e])
    · obtain ⟨a, b, c⟩ := mem_levelSegment.1 hs
      simp only at b c
      have hlt : 0 < x (k + 1 + d) - x (k + d) := sub_pos.2 (hy (lt_add_one k))
      set t := ((S k ⟨u, v⟩).re - x (k + d)) / (x (k + 1 + d) - x (k + d))
      have ht : t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hlt.le, (div_le_one hlt).2 (by linarith)⟩
      refine hinj ⟨t, 1⟩ ⟨ht.1, ht.2, zero_le_one, le_rfl⟩ (Or.inr (Or.inr (Or.inr rfl))) ?_
      rw [hSt k t ht]
      exact Complex.ext (by simp [t, div_mul_cancel₀ _ hlt.ne']) a.symm
  have hclass : ∀ u v : ℝ, v ∈ Ioo (0 : ℝ) 1 →
      (∃ k : ℤ, u = k ∧ G₀ ⟨u, v⟩ = α k v) ∨
        ((∀ k : ℤ, u ≠ k) ∧ G₀ ⟨u, v⟩ ∈ inside (hA.rim ⌊u⌋)) := by
    intro u v hv
    by_cases hk : ∃ k : ℤ, u = k
    · obtain ⟨k, rfl⟩ := hk
      refine Or.inl ⟨k, rfl, ?_⟩
      rw [hG0 k _ _ ⟨le_rfl, by linarith⟩ ⟨hv.1.le, hv.2.le⟩, sub_self,
        hSl k v ⟨hv.1.le, hv.2.le⟩]
    · push Not at hk
      refine Or.inr ⟨hk, hopen _ _ _ ⟨?_, ?_⟩ hv⟩
      · exact sub_pos.2 (lt_of_le_of_ne (Int.floor_le u) fun e => hk _ e.symm)
      · linarith [Int.lt_floor_add_one u]
  have himpos : ∀ u v : ℝ, v ∈ Ioo (0 : ℝ) 1 → (G₀ ⟨u, v⟩).im ∈ Ioo (0 : ℝ) 1 := by
    intro u v hv
    have : G₀ ⟨u, v⟩ ∈ openStrip 0 := by
      rcases hclass u v hv with ⟨k, -, e⟩ | ⟨-, e⟩
      · rw [e]; exact hA.inner k v hv
      · exact inside_subset_openStrip (hA.exists_squareMap hy _).1 (hA.rim_subset _) e
    obtain ⟨a, b⟩ := this
    push_cast at a b
    exact ⟨a, by linarith⟩
  have himG : ∀ z : ℂ, ((z.im = ⌊z.im⌋) → (G z).im = ⌊z.im⌋) ∧
      (z.im ≠ ⌊z.im⌋ → (G z).im ∈ Ioo (⌊z.im⌋ : ℝ) (⌊z.im⌋ + 1)) := by
    intro z
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simp only [G, sub_eq_zero.2 e, hG0b, add_im, gridShift_im, zero_add]
    · have hv : z.im - ⌊z.im⌋ ∈ Ioo (0 : ℝ) 1 :=
        ⟨sub_pos.2 (lt_of_le_of_ne (Int.floor_le _) fun h' => e h'.symm),
          by linarith [Int.lt_floor_add_one z.im]⟩
      have := himpos (z.re + d * ⌊z.im⌋) _ hv
      simp only [G, add_im, gridShift_im]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hfloor : ∀ z : ℂ, ⌊(G z).im⌋ = ⌊z.im⌋ := fun z => by
    by_cases e : z.im = ⌊z.im⌋
    · rw [(himG z).1 e, Int.floor_intCast]
    · obtain ⟨a, b⟩ := (himG z).2 e
      exact Int.floor_eq_iff.2 ⟨a.le, b⟩
  have hint : ∀ z : ℂ, (∃ n : ℤ, (G z).im = n) ↔ ∃ n : ℤ, z.im = n := by
    intro z
    have hz := hfloor z
    constructor
    · rintro ⟨n, hn⟩
      by_contra hne
      push Not at hne
      obtain ⟨a, -⟩ := (himG z).2 (hne _)
      rw [hn, Int.floor_intCast] at hz
      rw [hn, ← hz] at a
      exact lt_irrefl _ a
    · rintro ⟨n, hn⟩
      exact ⟨⌊z.im⌋, (himG z).1 (by rw [hn, Int.floor_intCast])⟩
  -- injective
  have hinj : Function.Injective G := by
    intro z z' e
    have hn : ⌊z.im⌋ = ⌊z'.im⌋ := by rw [← hfloor z, e, hfloor]
    have e0 : G₀ ⟨z.re + d * ⌊z.im⌋, z.im - ⌊z.im⌋⟩ =
        G₀ ⟨z'.re + d * ⌊z.im⌋, z'.im - ⌊z.im⌋⟩ := by
      have := e
      simp only [G, ← hn] at this
      exact add_right_cancel this
    set n := ⌊z.im⌋
    by_cases hv : z.im = n
    · have hv' : z'.im = n := by
        by_contra hne
        have := ((himG z').2 (hn ▸ hne)).1
        rw [← e, (himG z).1 hv, ← hn] at this
        exact lt_irrefl _ this
      rw [hv, hv', sub_self, hG0b, hG0b] at e0
      have := (lineInterp_strictMono hA.mono).injective (congrArg Complex.re e0)
      exact Complex.ext (by linarith) (hv.trans hv'.symm)
    have hv' : z'.im ≠ n := fun h' => by
      have := ((himG z).2 hv).1
      rw [e, (himG z').1 (hn ▸ h'), ← hn] at this
      exact lt_irrefl _ this
    have hI : ∀ w : ℂ, ⌊w.im⌋ = n → w.im ≠ n → w.im - n ∈ Ioo (0 : ℝ) 1 := fun w h1 h2 =>
      ⟨sub_pos.2 (lt_of_le_of_ne (h1 ▸ Int.floor_le _) fun h' => h2 h'.symm),
        by have := Int.lt_floor_add_one w.im; rw [h1] at this; linarith⟩
    have h1 := hI z rfl hv
    have h2 := hI z' hn.symm hv'
    suffices z.re = z'.re ∧ z.im - n = z'.im - n from Complex.ext this.1 (by linarith [this.2])
    rcases hclass (z.re + d * n) _ h1 with ⟨k, hk, ek⟩ | ⟨hk, ek⟩ <;>
      rcases hclass (z'.re + d * n) _ h2 with ⟨k', hk', ek'⟩ | ⟨hk', ek'⟩
    · rw [ek, ek'] at e0
      by_cases hkk : k = k'
      · subst hkk
        exact ⟨by linarith, hA.injOn k (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) e0⟩
      · exact ((hA.disjoint k k' hkk).le_bot ⟨⟨_, Ioo_subset_Icc_self h1, e0⟩,
          ⟨_, Ioo_subset_Icc_self h2, rfl⟩⟩).elim
    · exact ((hA.disjoint_inside_arc hy _ k).le_bot
        ⟨e0 ▸ ek', ⟨_, Ioo_subset_Icc_self h1, ek.symm⟩⟩).elim
    · exact ((hA.disjoint_inside_arc hy _ k').le_bot
        ⟨e0 ▸ ek, ⟨_, Ioo_subset_Icc_self h2, ek'.symm⟩⟩).elim
    · by_cases hkk : ⌊z.re + d * n⌋ = ⌊z'.re + d * n⌋
      · have := e0
        simp only [G₀] at this
        rw [← hkk] at this
        have hw := hSi _ ⟨sub_nonneg.2 (Int.floor_le _),
          by simp only; linarith [Int.lt_floor_add_one (z.re + d * n)], h1.1.le, h1.2.le⟩
          ⟨by simp only [hkk]; exact sub_nonneg.2 (Int.floor_le _),
          by simp only [hkk]; linarith [Int.lt_floor_add_one (z'.re + d * n)], h2.1.le, h2.2.le⟩
          this
        have a := congrArg Complex.re hw
        have b := congrArg Complex.im hw
        simp only at a b
        exact ⟨by linarith, b⟩
      · exact ((hA.disjoint_inside hy hkk).le_bot ⟨e0 ▸ ek, ek'⟩).elim
  -- periodic
  have hper : ∀ z w, G (z + gridPeriod M d w) = G z + gridShift w := by
    intro z w
    simp only [G, gridPeriod, add_im, add_re, Int.floor_add_intCast, Int.cast_add,
      add_sub_add_right_eq_sub]
    set n := ⌊z.im⌋
    have e : z.re + ((M * w.1 - d * w.2 : ℤ) : ℝ) + d * ((n : ℝ) + w.2) =
        z.re + d * n + ((w.1 * M : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    have e2 : ∀ (a v : ℝ) (q : ℤ),
        G₀ ⟨a + ((q * M : ℤ) : ℝ), v⟩ = G₀ ⟨a, v⟩ + gridShift (q, 0) := fun a v q => by
      simp only [G₀, Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub, hSadd]
    rw [e2]
    have key : gridShift (w.1, 0) + gridShift (0, n + w.2) = gridShift (0, n) + gridShift w := by
      rw [← gridShift_add, ← gridShift_add]
      congr 1
      ext <;> simp
    linear_combination key
  -- the upright lines
  have hline : ∀ z, (∃ l, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w, G z = α l t + gridShift w) ↔
      ∃ n : ℤ, z.re = n := by
    intro z
    set n := ⌊z.im⌋ with hn
    constructor
    · rintro ⟨l, t, ht, w, e⟩
      -- bring the point to the bottom or into the strip
      obtain ⟨l, t, w, ht, e⟩ : ∃ l t w, t ∈ Ico (0 : ℝ) 1 ∧ G z = α l t + gridShift w := by
        rcases ht.2.lt_or_eq with hlt | rfl
        · exact ⟨l, t, w, ⟨ht.1, hlt⟩, e⟩
        · refine ⟨l + d, 0, w + (0, 1), ⟨le_rfl, zero_lt_one⟩, ?_⟩
          rw [e, hA.one, hA.zero]
          refine Complex.ext ?_ ?_ <;> simp
          ring
      have hw : w.2 = n := by
        have := hfloor z
        rw [e, add_im, gridShift_im, Int.floor_add_intCast, ← hn] at this
        have h0 : ⌊(α l t).im⌋ = 0 := by
          rcases ht.1.eq_or_lt with rfl | h0
          · simp [hA.zero]
          · obtain ⟨a, b⟩ := hA.inner l t ⟨h0, ht.2⟩
            push_cast at a b
            exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
        omega
      -- the point of the grid with the same image
      obtain ⟨z', hz', e'⟩ : ∃ z' : ℂ, (∃ m : ℤ, z'.re = m) ∧ G z' = α l t + gridShift w := by
        refine ⟨⟨(l : ℝ), t⟩ + gridPeriod M d w, ⟨l + (M * w.1 - d * w.2),
          by simp [gridPeriod]⟩, ?_⟩
        rw [hper]
        congr 1
        simp only [G, show ⌊t⌋ = 0 from Int.floor_eq_iff.2 ⟨by simpa using ht.1,
          by simpa using ht.2⟩, Int.cast_zero, mul_zero, add_zero, sub_zero,
          show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, gridShift_zero]
        rw [hG0 l _ _ ⟨le_rfl, by linarith⟩ ⟨ht.1, ht.2.le⟩, sub_self, hSl l t ⟨ht.1, ht.2.le⟩]
      rw [hinj (e.trans e'.symm)]
      exact hz'
    · rintro ⟨m, hm⟩
      refine ⟨m + d * n, z.im - n, ⟨sub_nonneg.2 (Int.floor_le _), ?_⟩, (0, n), ?_⟩
      · linarith [Int.lt_floor_add_one z.im]
      · simp only [G]
        rw [hm, hG0 (m + d * n) _ _ ⟨by push_cast; linarith, by push_cast; linarith⟩
          ⟨sub_nonneg.2 (Int.floor_le _), by linarith [Int.lt_floor_add_one z.im]⟩]
        push_cast
        rw [sub_self, hSl _ _ ⟨sub_nonneg.2 (Int.floor_le _),
          by linarith [Int.lt_floor_add_one z.im]⟩]
  -- a homeomorphism
  have hopenG : IsOpenMap G := fun U hU =>
    Brouwer.isOpen_image_of_injOn hU hcont.continuousOn hinj.injOn
  have hM : (0 : ℝ) < M := by exact_mod_cast h.pos
  let T : ℂ → ℂ := fun z => ⟨2 * (z.re + d * z.im) / M, z.im⟩
  have hTc : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (2 * (z.re + d * z.im) / M, z.im)) (by fun_prop)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z, ‖G z - T z‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      |>.image (f := fun z => ‖G z - T z‖) (s := Icc (0 : ℝ) M ×ℂ Icc 0 1) (by fun_prop)).bddAbove
    refine ⟨C, fun z => ?_⟩
    set w : ℤ × ℤ := (⌊(z.re + d * ⌊z.im⌋) / M⌋, ⌊z.im⌋)
    set z' := z - gridPeriod M d w
    have hz' : z' ∈ Icc (0 : ℝ) M ×ℂ Icc 0 1 := by
      have a := (le_div_iff₀ hM).1 (Int.floor_le ((z.re + d * ⌊z.im⌋) / M))
      have b := (div_lt_iff₀ hM).1 (Int.lt_floor_add_one ((z.re + d * ⌊z.im⌋) / M))
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [z', w, gridPeriod] <;>
        nlinarith [Int.fract_nonneg z.im, Int.fract_lt_one z.im]
    have e : G z - T z = G z' - T z' := by
      rw [show z = z' + gridPeriod M d w from (sub_add_cancel _ _).symm, hper]
      have : T (z' + gridPeriod M d w) = T z' + gridShift w := by
        refine Complex.ext ?_ ?_ <;> simp [T, gridPeriod]
        field_simp
        ring
      rw [this]
      ring
    rw [e]
    exact hC ⟨z', hz', rfl⟩
  have hclosed : IsClosedMap G := by
    refine ((isProperMap_iff_tendsto_cocompact).2 ⟨hcont, ?_⟩).isClosedMap
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    obtain ⟨c, hc, hTlow⟩ : ∃ c : ℝ, 0 < c ∧ ∀ z, c * ‖z‖ ≤ ‖T z‖ := by
      refine ⟨1 / (M / 2 + |(d : ℝ)| + 2), by positivity, fun z => ?_⟩
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 := Complex.abs_re_le_norm (T z)
      have h3 := Complex.abs_im_le_norm (T z)
      have e : z.re = M / 2 * (T z).re - d * (T z).im := by simp only [T]; field_simp; ring
      have h4 : |z.re| ≤ M / 2 * |(T z).re| + |(d : ℝ)| * |(T z).im| := by
        rw [e]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < M / 2)]
      have h5 : |z.im| = |(T z).im| := rfl
      nlinarith [norm_nonneg (T z), abs_nonneg (d : ℝ)]
    refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-C)
      ((tendsto_norm_cobounded_atTop.const_mul_atTop hc)))
    have := norm_sub_norm_le (T z) (G z)
    have := hC z
    rw [norm_sub_rev] at this
    linarith [hTlow z]
  have hsurj : Function.Surjective G := range_eq_univ.1 <|
    (IsClopen.eq_univ ⟨hclosed.isClosed_range, hopenG.isOpen_range⟩ ⟨G 0, 0, rfl⟩)
  refine ⟨(Equiv.ofBijective G ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopenG, hper,
    hint, hline, fun j u v hu hv => ?_, fun j hj => ?_⟩
  · show G ⟨j + u, v⟩ ∈ _
    rw [hGbox (j, 0) _ ⟨⟨by simp; linarith [hu.1], by simp; linarith [hu.2]⟩,
      by simp; linarith [hv.1], by simp; linarith [hv.2]⟩]
    simpa [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl] using hopen j u v hu hv
  · show G ⟨j + 1 / 2, 1 / 2⟩ = _
    rw [hGbox (j, 0) _ ⟨⟨by simp, by simp; linarith⟩, by simp, by simp; linarith⟩]
    simp only [mul_zero, add_zero, Int.cast_zero, sub_zero, add_sub_cancel_left,
      show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, gridShift_zero, S, Int.emod_eq_of_lt hj.1 hj.2,
      Int.ediv_eq_zero_of_lt hj.1 hj.2, hS0m j hj]

end IsGridArcs

end Manifold3.SeifertIsotopy

end
