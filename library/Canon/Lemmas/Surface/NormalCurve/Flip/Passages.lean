/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.PantsMinimal
import Canon.Lemmas.Surface.NormalCurve.Flip.SideValue
import Canon.Lemmas.GroupTheory.FreeGroup.PeriodWord
import Canon.Lemmas.QuantumTrace.SLn.Classical.ConjugateWords

/-!
# The crossings of a closed curve with some edges of an ideal triangulation

Let `C` be a set of edges of an ideal triangulation such that every face has at most one side off
`C`. A closed curve without returning pieces is cut by the edges in `C` into passages. A passage is
a piece of the curve in one face, or two consecutive pieces in two faces with a common edge off `C`.
The crossings with the edges in `C` form a cyclically reduced word in the free group on the edges.
Homotopic curves have conjugate words, so that they cross the edges in `C` in the same order, in the
same directions and equally often. This also holds for two ideal triangulations that have the edges
in `C` in common.

## Main definitions

* `Surface.IdealTriangulation.IsPassage`: a list of the pieces that start on an edge in `C`.
* `Surface.IdealTriangulation.sideLetter`: the letter for a crossing into a face through a side.

## Main statements

* `Surface.IdealTriangulation.IsPassage.exists_shift`: homotopic curves cross the edges in `C` in
  the same order and in the same directions.
* `Surface.IdealTriangulation.IsCutStructure.ncard_inter_edgeSet_eq`: homotopic curves have the same
  number of points on every edge in `C`.
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {C : Set E}

variable (lam f a C) in
/-- The increasing sequence `u` lists the pieces of a cut closed curve that start on an edge in `C`.
The curve has `m` pieces in a period, and `M` of them are listed. -/
structure IsPassage (m M : ℕ) (u : ℤ → ℤ) : Prop where
  pos : 0 < M
  strictMono : StrictMono u
  range_eq : range u = {j | lam.side (f j) (a j) ∈ C}
  add : ∀ i, u (i + M) = u i + m

/-- One of two consecutive pieces starts on an edge in `C`. -/
theorem IsCutStructure.side_succ_mem (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l') {j : ℤ}
    (hj : lam.side (f j) (a j) ∉ C) : lam.side (f (j + 1)) (a (j + 1)) ∈ C := by
  by_contra h'
  exact hab j (hC _ _ _ hj (by rwa [h.side_eq]))

/-- The pieces that start on an edge in `C` can be listed. -/
theorem IsCutStructure.exists_isPassage (h : lam.IsCutStructure γ m t f a b y)
    (hab : ∀ j, a j ≠ b j) (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l') :
    ∃ M u, IsPassage lam f a C m M u := by
  obtain ⟨M, u, hM, hu, hr, hadd⟩ := Int.exists_strictMono_range_eq_of_periodic
    (A := {j | lam.side (f j) (a j) ∈ C}) h.pos (fun j => by simp [h.f_add, h.a_add]) <| by
      by_cases h0 : lam.side (f 0) (a 0) ∈ C
      · exact ⟨0, h0⟩
      · exact ⟨0 + 1, h.side_succ_mem hab hC h0⟩
  exact ⟨M, u, hM, hu, hr, hadd⟩

section Word

variable {τ : PathTransport S (FreeGroup E)}

variable (lam τ) in
open Classical in
/-- The letter that a path transport reads when a curve enters a face through a side. -/
noncomputable def sideLetter (p : F × Fin 3) : E × Bool :=
  (lam.side p.1 p.2, decide (lam.sideValue τ p.1 p.2 = .of (lam.side p.1 p.2)))

namespace ReadsCrossings

/-- The value of a transport on a crossing. -/
theorem inv_mul_eq (h : ReadsCrossings lam C τ) {p q : F × Fin 3} (hpq : lam.IsMate q p)
    (hp : lam.side p.1 p.2 ∈ C) :
    (lam.sideValue τ q.1 q.2)⁻¹ * lam.sideValue τ p.1 p.2 = FreeGroup.mk [lam.sideLetter τ p] := by
  classical
  have hne := h.ne p q hpq.symm hp
  have hq := h.value q.1 q.2 (hpq.2 ▸ hp)
  rw [hpq.2] at hq
  rw [sideLetter]
  rcases h.value p.1 p.2 hp with h1 | h1 <;> rcases hq with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2, mul_one, decide_eq_false (FreeGroup.of_ne_one _).symm]
    rfl
  · rw [h1, h2, inv_one, one_mul, decide_eq_true rfl]
    rfl
  · exact absurd (h1.trans h2.symm) hne

/-- The two sides of an edge have opposite letters. -/
theorem sideLetter_eq (h : ReadsCrossings lam C τ) {p q : F × Fin 3} (hpq : lam.IsMate p q)
    (hp : lam.side p.1 p.2 ∈ C) :
    lam.sideLetter τ q = ((lam.sideLetter τ p).1, !(lam.sideLetter τ p).2) := by
  classical
  have hne := h.ne p q hpq hp
  have hq := h.value q.1 q.2 (hpq.2 ▸ hp)
  rw [← hpq.2] at hq
  rw [sideLetter, sideLetter, ← hpq.2]
  refine Prod.ext rfl ?_
  rcases h.value p.1 p.2 hp with h1 | h1 <;> rcases hq with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2, decide_eq_false (FreeGroup.of_ne_one _).symm, decide_eq_true rfl]
    rfl
  · rw [h1, h2, decide_eq_false (FreeGroup.of_ne_one _).symm, decide_eq_true rfl]
    rfl
  · exact absurd (h1.trans h2.symm) hne

/-- Different sides on the edges in `C` have different letters. -/
theorem eq_of_sideLetter_eq (h : ReadsCrossings lam C τ) {p q : F × Fin 3}
    (hp : lam.side p.1 p.2 ∈ C) (he : lam.sideLetter τ p = lam.sideLetter τ q) : p = q := by
  by_contra hne
  have h1 := h.sideLetter_eq ⟨hne, congrArg Prod.fst he⟩ hp
  rw [← he] at h1
  exact Bool.not_ne_self _ (congrArg Prod.snd h1).symm

/-- The value of a side that is not on an edge in `C` is trivial. -/
theorem sideValue_eq_one (h : ReadsCrossings lam C τ) {g : F} {l : Fin 3} (hl : lam.side g l ∉ C) :
    lam.sideValue τ g l = 1 :=
  faceTransport_eq_one h.off fun _ he h1 => hl <| (eq_of_mem_edgeSet h1
    (lam.faceMap_mem_edgeSet (sideAt_add_two l (1 / 2)))) ▸ he

/-- The transport from any point of a side to the centre. -/
theorem faceTransport_eq (h : ReadsCrossings lam C τ) {g : F} {l : Fin 3} {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (l + 2) = 0) :
    lam.faceTransport τ g x triangleCentroid = lam.sideValue τ g l := by
  by_cases hl : lam.side g l ∈ C
  · exact faceTransport_eq_sideValue h.on hl hx
  · rw [h.sideValue_eq_one hl]
    exact faceTransport_eq_one h.off fun _ he h1 =>
      hl (eq_of_mem_edgeSet h1 (lam.faceMap_mem_edgeSet hx) ▸ he)

/-- The value of a transport on a piece of a cut closed curve. -/
theorem alongCurve_eq (h : ReadsCrossings lam C τ) (hc : lam.IsCutStructure γ m t f a b y)
    (hγ : Continuous γ) (j : ℤ) :
    τ.alongCurve hγ (t j) (t (j + 1)) =
      lam.sideValue τ (f j) (a j) * (lam.sideValue τ (f j) (b j))⁻¹ := by
  rw [alongCurve_eq_faceTransport τ hγ (hc.strictMono (lt_add_one j)).le
    (hc.contDiffOn j).continuousOn (hc.lift j), eq_mul_inv_iff_mul_eq]
  have h1 := (hc.lift j (t (j + 1)) ⟨(hc.strictMono (lt_add_one j)).le, le_rfl⟩).1
  rw [← h.faceTransport_eq (x := ⟨_, h1⟩) (hc.stop j), lam.faceTransport_mul,
    h.faceTransport_eq (hc.start j)]

end ReadsCrossings

end Word

namespace IsPassage

variable {M : ℕ} {u : ℤ → ℤ}

/-- The list of the pieces may start at another piece. -/
theorem shift (hu : IsPassage lam f a C m M u) (s : ℤ) :
    IsPassage lam f a C m M fun i => u (i + s) where
  pos := hu.pos
  strictMono i j hij := hu.strictMono (by omega)
  range_eq := by
    rw [← hu.range_eq]
    exact (Equiv.addRight s).surjective.range_comp u
  add i := by rw [add_right_comm, hu.add]

/-- The listed pieces start on edges in `C`. -/
theorem side_mem (hu : IsPassage lam f a C m M u) (i : ℤ) : lam.side (f (u i)) (a (u i)) ∈ C :=
  hu.range_eq.subset (mem_range_self i)

/-- From one listed piece to the next there is at most one piece that starts on an edge off `C`. -/
theorem succ (hu : IsPassage lam f a C m M u) (h : lam.IsCutStructure γ m t f a b y)
    (hab : ∀ j, a j ≠ b j) (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (i : ℤ) : u (i + 1) = u i + 1 ∧ lam.side (f (u i)) (b (u i)) ∈ C ∨
      u (i + 1) = u i + 2 ∧ lam.side (f (u i)) (b (u i)) ∉ C := by
  have h1 := hu.strictMono (lt_add_one i)
  have h2 (j : ℤ) (hj : lam.side (f j) (a j) ∈ C) (hij : u i < j) : u (i + 1) ≤ j := by
    obtain ⟨l, rfl⟩ := hu.range_eq.superset hj
    exact hu.strictMono.monotone (Int.add_one_le_of_lt (hu.strictMono.lt_iff_lt.1 hij))
  by_cases h3 : lam.side (f (u i)) (b (u i)) ∈ C
  · have h5 := h2 (u i + 1) (by rwa [← h.side_eq]) (by omega)
    exact .inl ⟨by omega, h3⟩
  · have h4 := h.side_succ_mem hab hC (by rwa [← h.side_eq])
    have h5 := h2 _ h4 (by omega)
    have h6 : u (i + 1) ≠ u i + 1 := fun e => h3 <| by
      rw [h.side_eq, ← e]
      exact hu.side_mem (i + 1)
    exact .inr ⟨by omega, h3⟩

/-- The number of points on an edge in `C`. -/
theorem ncard_inter_edgeSet (hu : IsPassage lam f a C m M u)
    (h : lam.IsCutStructure γ m t f a b y) (hper : Function.Periodic γ 1)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {e : E} (he : e ∈ C) :
    (range γ ∩ lam.edgeSet e).ncard =
      {i : ℤ | 0 ≤ i ∧ i < M ∧ lam.side (f (u i)) (a (u i)) = e}.ncard := by
  rw [Int.ncard_setOf_enumeration h.pos hu.strictMono hu.range_eq hu.add
    (fun j => lam.side (f j) (a j) = e) fun j => by rw [h.f_add, h.a_add], ncard,
    h.encard_range_inter_edgeSet hper hinj, ENat.toNat_natCast]
  congr 1
  ext j
  simp only [mem_ofPred_eq]
  grind

/-- The number of points on an edge off `C`. -/
theorem ncard_inter_edgeSet_of_notMem (hu : IsPassage lam f a C m M u)
    (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hper : Function.Periodic γ 1) (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {e : E}
    (he : e ∉ C) : (range γ ∩ lam.edgeSet e).ncard =
      {i : ℤ | 0 ≤ i ∧ i < M ∧ lam.side (f (u i)) (b (u i)) = e}.ncard := by
  have h1 := Int.ncard_setOf_enumeration h.pos (e := fun j => j + 1) (A := univ) (n := m)
    (fun i j hij => by simpa using hij) (Equiv.addRight (1 : ℤ)).surjective.range_eq
    (fun j => by omega) (fun j => lam.side (f j) (a j) = e) fun j => by rw [h.f_add, h.a_add]
  rw [Int.ncard_setOf_enumeration h.pos hu.strictMono hu.range_eq hu.add
    (fun j => lam.side (f j) (b j) = e) fun j => by rw [h.f_add, h.b_add], ncard,
    h.encard_range_inter_edgeSet hper hinj, ENat.toNat_natCast]
  simp only [mem_univ, true_and] at h1
  rw [← h1]
  congr 1
  ext j
  have h2 := h.side_eq j
  have h3 := h.side_succ_mem hab hC (j := j)
  simp only [mem_ofPred_eq]
  grind

/-- A passage stays in one face if it does not cross an edge off `C`, and it does not leave through
the side through which it enters. -/
theorem fst_eq_or (hu : IsPassage lam f a C m M u) (h : lam.IsCutStructure γ m t f a b y)
    (hab : ∀ j, a j ≠ b j) (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (i : ℤ) :
    f (u i) = f (u (i + 1) - 1) ∧ a (u i) ≠ b (u (i + 1) - 1) ∧ lam.side (f (u i)) (b (u i)) ∈ C ∨
      f (u i) ≠ f (u (i + 1) - 1) ∧ lam.side (f (u i)) (b (u i)) ∉ C ∧ u (i + 1) - 1 = u i + 1 := by
  rcases hu.succ h hab hC i with ⟨e, h1⟩ | ⟨e, h1⟩
  · rw [e, add_sub_cancel_right]
    exact .inl ⟨rfl, hab _, h1⟩
  · have h2 : u i + 2 - 1 = u i + 1 := by ring
    rw [e, h2]
    refine .inr ⟨fun h3 => h.side_ne (u i) (Prod.ext h3 (hC _ _ _ h1 ?_)), h1, rfl⟩
    rwa [h3, ← h.side_eq]

/-- The side through which a passage ends is glued to the side through which the next one starts. -/
theorem isMate (u : ℤ → ℤ) (h : lam.IsCutStructure γ m t f a b y) (i : ℤ) :
    lam.IsMate (f (u (i + 1) - 1), b (u (i + 1) - 1)) (f (u (i + 1)), a (u (i + 1))) := by
  have h2 := h.side_eq (u (i + 1) - 1)
  have h3 := h.side_ne (u (i + 1) - 1)
  rw [sub_add_cancel] at h2 h3
  exact ⟨h3, h2⟩

section Word

variable {τ : PathTransport S (FreeGroup E)}

/-- The value of a transport on a passage. -/
theorem alongCurve_eq (hu : IsPassage lam f a C m M u) (hτ : ReadsCrossings lam C τ)
    (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l') (hγ : Continuous γ) (i : ℤ) :
    τ.alongCurve hγ (t (u i)) (t (u (i + 1))) = lam.sideValue τ (f (u i)) (a (u i)) *
      (lam.sideValue τ (f (u (i + 1) - 1)) (b (u (i + 1) - 1)))⁻¹ := by
  rcases hu.succ h hab hC i with ⟨e, -⟩ | ⟨e, h1⟩
  · rw [e, add_sub_cancel_right, hτ.alongCurve_eq h]
  · have h2 : u i + 2 = u i + 1 + 1 := by ring
    have h3 := h1
    rw [h.side_eq] at h3
    rw [e, h2, ← τ.alongCurve_mul hγ _ (t (u i + 1)), hτ.alongCurve_eq h, hτ.alongCurve_eq h,
      hτ.sideValue_eq_one h1, hτ.sideValue_eq_one h3, inv_one, mul_one, one_mul,
      add_sub_cancel_right]

/-- The transport along a cut closed curve is conjugate to the word of its passages. -/
theorem isConj_alongCurve (hu : IsPassage lam f a C m M u) (hτ : ReadsCrossings lam C τ)
    (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hγ : Continuous γ) (hper : Function.Periodic γ 1) :
    IsConj (FreeGroup.mk ((List.range M).map fun i : ℕ =>
      lam.sideLetter τ (f (u (i + 1)), a (u (i + 1))))) (τ.alongCurve hγ 0 1) := by
  let v (i : ℤ) : FreeGroup E := lam.sideValue τ (f (u i)) (a (u i))
  have key (n : ℕ) : τ.alongCurve hγ (t (u 0)) (t (u n)) = v 0 *
      FreeGroup.mk ((List.range n).map fun i : ℕ =>
        lam.sideLetter τ (f (u (i + 1)), a (u (i + 1)))) * (v n)⁻¹ := by
    induction n with
    | zero => simp [τ.alongCurve_self, ← FreeGroup.one_eq_mk]
    | succ n ih =>
      have h2 := hτ.inv_mul_eq (isMate u h n) (hu.side_mem _)
      push_cast
      rw [← τ.alongCurve_mul hγ _ (t (u n)), ih, hu.alongCurve_eq hτ h hab hC, List.range_succ,
        List.map_append, List.map_singleton, ← FreeGroup.mul_mk, ← h2]
      simp only [v]
      group
  have h1 := key M
  have h2 := hu.add 0
  rw [zero_add] at h2
  rw [h2, h.t_add] at h1
  have h3 : v M = v 0 := by simp only [v, h2, h.f_add, h.a_add]
  have h4 := τ.isConj_alongCurve_add_one hγ hper (t (u 0)) 0
  rw [zero_add, h1, h3] at h4
  exact (isConj_iff.2 ⟨v 0, rfl⟩).trans h4

/-- The letters of the passages are periodic. -/
theorem periodic (hu : IsPassage lam f a C m M u) (h : lam.IsCutStructure γ m t f a b y) :
    Function.Periodic (fun i => lam.sideLetter τ (f (u (i + 1)), a (u (i + 1)))) (M : ℤ) := by
  intro i
  simp only [add_right_comm i (M : ℤ) 1, hu.add, h.f_add, h.a_add]

/-- The word of the passages of a cut closed curve without returning pieces is cyclically
reduced. -/
theorem isCyclicallyReduced (hu : IsPassage lam f a C m M u)
    (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l') :
    FreeGroup.IsCyclicallyReduced ((List.range M).map fun i : ℕ =>
      lam.sideLetter τ (f (u (i + 1)), a (u (i + 1)))) := by
  refine FreeGroup.isCyclicallyReduced_map_range
    (w := fun i => lam.sideLetter τ (f (u (i + 1)), a (u (i + 1)))) hu.pos (hu.periodic h)
    fun i hi => ?_
  by_contra hne
  have h1 : lam.IsMate (f (u (i + 1)), a (u (i + 1))) (f (u (i + 1 + 1)), a (u (i + 1 + 1))) :=
    ⟨fun e => hne (by rw [e]), hi.symm⟩
  have h2 := h1.symm.unique (isMate u h (i + 1)).symm
  rcases hu.fst_eq_or h hab hC (i + 1) with ⟨-, h3, -⟩ | ⟨h3, -⟩
  · exact h3 (congrArg Prod.snd h2)
  · exact h3 (congrArg Prod.fst h2)

/-- **The crossings of homotopic curves.** Let two ideal triangulations have the edges in `C` in
common. If two cut closed curves without returning pieces are homotopic, then they cross these edges
in the same order and in the same directions. -/
theorem exists_shift (hu : IsPassage lam f a C m M u) (hτ : ReadsCrossings lam C τ)
    (h : lam.IsCutStructure γ m t f a b y) (hab : ∀ j, a j ≠ b j)
    (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hγ : Continuous γ) (hper : Function.Periodic γ 1) {lam' : IdealTriangulation S F E}
    {γ' : ℝ → S} {m' M' : ℕ} {t' : ℤ → ℝ} {f' : ℤ → F} {a' b' : ℤ → Fin 3}
    {y' : ℤ → ℝ → Fin 3 → ℝ} {u' : ℤ → ℤ} (hu' : IsPassage lam' f' a' C m' M' u')
    (hτ' : ReadsCrossings lam' C τ) (h' : lam'.IsCutStructure γ' m' t' f' a' b' y')
    (hab' : ∀ j, a' j ≠ b' j)
    (hC' : ∀ g l l', lam'.side g l ∉ C → lam'.side g l' ∉ C → l = l')
    (hγ' : Continuous γ') (hper' : Function.Periodic γ' 1) (hH : LoopHomotopic γ γ') :
    M' = M ∧ ∃ s, ∀ i, lam'.sideLetter τ (f' (u' i), a' (u' i)) =
      lam.sideLetter τ (f (u (i + s)), a (u (i + s))) := by
  have h1 := (hu.isCyclicallyReduced (τ := τ) h hab hC).isRotated_of_isConj
    (hu'.isCyclicallyReduced h' hab' hC') <| (hu.isConj_alongCurve hτ h hab hC hγ hper).trans <|
      (τ.isConj_alongCurve_of_loopHomotopic hγ hγ' hH).trans
        (hu'.isConj_alongCurve hτ' h' hab' hC' hγ' hper').symm
  obtain ⟨rfl, s, hs⟩ := h1.exists_shift hu.pos
    (w := fun i => lam.sideLetter τ (f (u (i + 1)), a (u (i + 1))))
    (w' := fun i => lam'.sideLetter τ (f' (u' (i + 1)), a' (u' (i + 1))))
    (hu.periodic h) (hu'.periodic h')
  refine ⟨rfl, s, fun i => ?_⟩
  have h2 := hs (i - 1)
  rwa [sub_add_cancel, show i - 1 + s + 1 = i + s by ring] at h2

end Word

end IsPassage

/-- **The points of homotopic curves on common edges.** Let two ideal triangulations have the edges
in `C` in common, and let every face have at most one side off `C`. If two closed curves without
returning pieces are homotopic, then they have the same number of points on each edge in `C`. -/
theorem IsCutStructure.ncard_inter_edgeSet_eq (h : lam.IsCutStructure γ m t f a b y)
    (hab : ∀ j, a j ≠ b j) (hC : ∀ g l l', lam.side g l ∉ C → lam.side g l' ∉ C → l = l')
    (hm : ∀ p : F × Fin 3, lam.side p.1 p.2 ∈ C → ∃ q, lam.IsMate p q) (hγ : Continuous γ)
    (hper : Function.Periodic γ 1) (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K)
    {lam' : IdealTriangulation S F E} (hl : ∀ e ∈ C, lam'.edgeSet e = lam.edgeSet e) {γ' : ℝ → S}
    {m' : ℕ} {t' : ℤ → ℝ} {f' : ℤ → F} {a' b' : ℤ → Fin 3} {y' : ℤ → ℝ → Fin 3 → ℝ}
    (h' : lam'.IsCutStructure γ' m' t' f' a' b' y') (hab' : ∀ j, a' j ≠ b' j)
    (hC' : ∀ g l l', lam'.side g l ∉ C → lam'.side g l' ∉ C → l = l') (hγ' : Continuous γ')
    (hper' : Function.Periodic γ' 1) (hinj' : ∀ s s', γ' s = γ' s' → ∃ K : ℤ, s' = s + K)
    (hH : LoopHomotopic γ γ') {e : E} (he : e ∈ C) :
    (range γ' ∩ lam'.edgeSet e).ncard = (range γ ∩ lam.edgeSet e).ncard := by
  obtain ⟨τ, hτ⟩ := exists_readsCrossings lam C
  obtain ⟨M, u, hu⟩ := h.exists_isPassage hab hC
  obtain ⟨M', u', hu'⟩ := h'.exists_isPassage hab' hC'
  obtain ⟨rfl, s, hs⟩ := hu.exists_shift hτ h hab hC hγ hper hu' (hτ.of_edgeSet_eq hm hl) h' hab'
    hC' hγ' hper' hH
  rw [hu'.ncard_inter_edgeSet h' hper' hinj' he, (hu.shift s).ncard_inter_edgeSet h hper hinj he]
  have h1 (i : ℤ) : lam'.side (f' (u' i)) (a' (u' i)) = lam.side (f (u (i + s))) (a (u (i + s))) :=
    congrArg Prod.fst (hs i)
  simp only [h1]

end IdealTriangulation

end Surface
