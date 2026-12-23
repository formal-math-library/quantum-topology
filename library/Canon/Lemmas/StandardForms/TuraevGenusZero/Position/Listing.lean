/-
The vertex lists of polygons given by a successor, with the places of their points.
-/
import Canon.Lemmas.Diagram.Realization.FreeLoops

/-!
# Listing polygons given by a successor, keeping track of the points

`Diagram.PD.IsDiagramOfCycles.exists_isDiagramOfPolygons` forgets where the points of the listed
polygons are.  The half turn needs them, so the listing is redone here with this information.

* `StandardForms.TuraevGenusZero.exists_listing`: the listed polygons, their passages and points.
-/

open Set Diagram

namespace StandardForms.TuraevGenusZero

variable {W : Type*} [Finite W] {D : PD} {σ : Equiv.Perm W} {P : W → EuclideanSpace ℝ (Fin 3)}
  {a b : D.Crossing → W × ℝ} {out : D.Dart → Bool}

/-- The polygons of a successor on their vertices, listed: the clauses of
`Diagram.PD.IsDiagramOfPolygons` hold for the listed passages, every point of the lists is a point
of the given polygons, every vertex is a given vertex, and the passages are at the given
points. -/
theorem exists_listing (h : D.IsDiagramOfCycles σ P a b out) (f : Fin D.loops → W)
    (hf : ∀ i i', σ.SameCycle (f i) (f i') → i = i')
    (hfa : ∀ i c, ¬σ.SameCycle (f i) (a c).1 ∧ ¬σ.SameCycle (f i) (b c).1)
    (hall : ∀ w, (∃ i, σ.SameCycle (f i) w) ∨
      ∃ c, σ.SameCycle (a c).1 w ∨ σ.SameCycle (b c).1 w) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))
      (a' b' : Fin D.numCrossings → (Σ j : Fin k, Fin (m j + 1)) × ℝ)
      (ε : Fin D.numCrossings → ℤˣ),
      InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      Function.Injective (Sum.elim a' b') ∧
      (∀ c, (a' c).2 ∈ Ioo (0 : ℝ) 1 ∧ (b' c).2 ∈ Ioo (0 : ℝ) 1 ∧
        polygonShadow (polygonPoint v (a' c)) = polygonShadow (polygonPoint v (b' c)) ∧
        polygonTurn v (a' c).1 (b' c).1 ≠ 0 ∧
        (D.oddOver c = true ↔ polygonPoint v (a' c) 2 < polygonPoint v (b' c) 2)) ∧
      (∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
        polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
          ∃ c, (p = a' c ∧ q = b' c) ∨ (p = b' c ∧ q = a' c)) ∧
      (∀ d, (dartPassage a' b' (D.edge d)).1.1 = (dartPassage a' b' d).1.1 ∧
        dartDirection v a' b' ε (D.edge d) = -dartDirection v a' b' ε d ∧
        IsNextOnCircle
          (polygonPlace '' {p | (∃ c, p = a' c ∨ p = b' c) ∧ p.1.1 = (dartPassage a' b' d).1.1})
          (m (dartPassage a' b' d).1.1 + 1) (dartDirection v a' b' ε d)
          (polygonPlace (dartPassage a' b' d)) (polygonPlace (dartPassage a' b' (D.edge d)))) ∧
      D.loops = (Finset.univ.filter fun j : Fin k => ∀ c, (a' c).1.1 ≠ j ∧ (b' c).1.1 ≠ j).card ∧
      (∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∃ q ∈ univ ×ˢ Ico (0 : ℝ) 1,
        polygonPoint v p = cyclePoint σ P q) ∧
      (∀ j i, ∃ w, v j i = P w) ∧
      (∀ c, polygonPoint v (a' c) = cyclePoint σ P (a c) ∧
        polygonPoint v (b' c) = cyclePoint σ P (b c)) := by
  obtain ⟨k, m, φ, hφ⟩ := exists_cycle_enumeration σ
  have hpt := polygonPoint_cycleVertices (P := P) φ hφ
  have hsc := sameCycle_iff_listing φ hφ
  have hlist : ∀ (x : D.Crossing → W × ℝ) (c : D.Crossing),
      polygonPoint (cycleVertices P φ) (listedPassage φ x c) = cyclePoint σ P (x c) :=
    fun x c => by simp [hpt, listedPassage]
  have hmap : ∀ p : (Σ j : Fin k, Fin (m j + 1)) × ℝ, p ∈ univ ×ˢ Ico (0 : ℝ) 1 →
      (φ p.1, p.2) ∈ (univ : Set W) ×ˢ Ico (0 : ℝ) 1 := fun p hp => ⟨mem_univ _, hp.2⟩
  have hφinj : ∀ p q : (Σ j : Fin k, Fin (m j + 1)) × ℝ,
      (φ p.1, p.2) = (φ q.1, q.2) → p = q := fun p q e =>
    Prod.ext (φ.injective (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
  have hback : ∀ (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) (x : D.Crossing → W × ℝ) (c : D.Crossing),
      (φ p.1, p.2) = x c → p = listedPassage φ x c := fun p x c e => by
    simp [listedPassage, ← e]
  refine ⟨k, m, cycleVertices P φ, listedPassage φ a, listedPassage φ b,
    fun c => if out (c, 0) = true then 1 else -1, ?_, ?_,
    fun c => ⟨h.mem_a c, h.mem_b c, ?_, ?_, ?_⟩, ?_, fun d => ?_, ?_,
    fun p hp => ⟨_, hmap p hp, hpt p⟩, fun j i => ⟨φ ⟨j, i⟩, rfl⟩,
    fun c => ⟨hlist a c, hlist b c⟩⟩
  · intro p hp q hq hpq
    rw [hpt, hpt] at hpq
    exact hφinj p q (h.injOn (hmap p hp) (hmap q hq) hpq)
  · intro x y hxy
    refine h.edge_injective ?_
    have e := congrArg (fun p => φ p.1) hxy
    rcases x with c | c <;> rcases y with c' | c' <;> simpa [listedPassage] using e
  · rw [hlist, hlist]
    exact h.shadow_eq c
  · rw [polygonTurn_cycleVertices φ hφ]
    simp only [listedPassage, Equiv.apply_symm_apply]
    intro h0
    exact lt_irrefl (0 : ℝ) (by simpa [h0] using h.turn_pos c)
  · rw [hlist, hlist]
    exact h.over_iff c
  · intro p hp q hq hne hsh
    rw [hpt, hpt] at hsh
    obtain ⟨c, hc⟩ := h.eq_passage _ (hmap p hp) _ (hmap q hq) (fun e => hne (hφinj p q e)) hsh
    exact ⟨c, hc.imp (fun e => ⟨hback p a c e.1, hback q b c e.2⟩)
      (fun e => ⟨hback p b c e.1, hback q a c e.2⟩)⟩
  · rw [h.dartDirection_eq φ hφ, h.dartDirection_eq φ hφ, h.out_edge]
    cases hd : out d
    · have hd' : out (D.edge d) = true := by simp [h.out_edge, hd]
      obtain ⟨h1, h2⟩ := h.isNextOnCircle_listed φ hφ hd'
      rw [D.edge_edge] at h1 h2
      refine ⟨h1.symm, by simp, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      rw [isNextOnCircle_neg_one_iff, h1]
      exact h2
    · obtain ⟨h1, h2⟩ := h.isNextOnCircle_listed φ hφ hd
      exact ⟨h1, by simp, by simpa using h2⟩
  · have hcy : ∀ x w, σ.SameCycle x w ↔ (φ.symm x).1 = (φ.symm w).1 := hsc
    refine (Fintype.card_fin _).symm.trans ?_
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.ofBijective
      (fun i => ⟨(φ.symm (f i)).1, ?_⟩) ⟨fun i i' e => hf i i' ((hcy _ _).2 ?_), fun j => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c =>
       ⟨fun e => (hfa i c).1 ((hcy _ _).2 e.symm),
        fun e => (hfa i c).2 ((hcy _ _).2 e.symm)⟩⟩
    · exact congrArg Subtype.val e
    · obtain ⟨j, hj⟩ := j
      obtain ⟨-, hj⟩ := Finset.mem_filter.1 hj
      have hj0 : (φ.symm (φ ⟨j, 0⟩)).1 = j := by rw [Equiv.symm_apply_apply]
      rcases hall (φ ⟨j, 0⟩) with ⟨i, hi⟩ | ⟨c, hc | hc⟩
      · exact ⟨i, Subtype.ext (((hcy _ _).1 hi).trans hj0)⟩
      · exact absurd (((hcy _ _).1 hc).trans hj0) (hj c).1
      · exact absurd (((hcy _ _).1 hc).trans hj0) (hj c).2

end StandardForms.TuraevGenusZero
