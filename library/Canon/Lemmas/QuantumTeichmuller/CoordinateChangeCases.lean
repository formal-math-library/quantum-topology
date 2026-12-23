import Canon.Lemmas.QuantumTeichmuller.CoordinateChangeFamily

/-!
# The coordinate changes of Chekhov and Fock, case by case

Bonahon and Liu describe the coordinate change of a diagonal exchange by a list of cases, according
to which sides of the square of the exchange are the same edge (Theorem 23 of their paper).
`FareySet.IdealTriangulation.IsCoordinateChange` states the formulas uniformly, in terms of the
number of corners between an edge and the diagonal.  This file proves that the two descriptions
agree.

## Main results

* `FareySet.IdealTriangulation.isCoordinateChange_iff_cases`: on a surface without boundary, a
  family of isomorphisms is a family of coordinate changes exactly if it satisfies the conditions
  (a), (b), (c) of Theorem 23 of Bonahon and Liu, with their cases 1 to 5.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R] {κ : Rˣ}
  {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
    T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ}

/-- The values of a coordinate change for a diagonal exchange in the edge `i` on the generator of
another edge `h`, according to the numbers of corners from `h` to `i` and from `i` to `h`. -/
theorem IsCoordinateChange.apply_of_cornerCount (hΘ : IsCoordinateChange κ Θ)
    {T T' : IdealTriangulation G p cusp ι} {i h : ι} (hf : T.IsFlip T' i) (hi : T.IsInnerEdge i)
    (hi' : T'.IsInnerEdge i) (hh : T.IsInnerEdge h) (hh' : T'.IsInnerEdge h) (hne : h ≠ i) :
    (T.cornerCount h i = 0 → T.cornerCount i h = 0 →
      Θ T T' (T'.innerFractionGen κ h hh') = T.innerFractionGen κ h hh) ∧
    (T.cornerCount h i = 1 → T.cornerCount i h = 0 → Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) * T.innerFractionGen κ h hh) ∧
    (T.cornerCount h i = 0 → T.cornerCount i h = 1 → Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh) ∧
    (T.cornerCount h i = 2 → T.cornerCount i h = 0 → Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • T.innerFractionGen κ i hi) * (1 + (κ : R) ^ 3 • T.innerFractionGen κ i hi) *
        T.innerFractionGen κ h hh) ∧
    (T.cornerCount h i = 0 → T.cornerCount i h = 2 → Θ T T' (T'.innerFractionGen κ h hh') =
      (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)⁻¹ *
        (1 + (κ : R) ^ 3 • (T.innerFractionGen κ i hi)⁻¹)⁻¹ * T.innerFractionGen κ h hh) ∧
    (T.cornerCount h i = 1 → T.cornerCount i h = 1 → Θ T T' (T'.innerFractionGen κ h hh') =
      T.innerFractionGen κ i hi * T.innerFractionGen κ h hh) := by
  obtain ⟨a1, a2, a3, a4⟩ := (hΘ.2.2.2 T T' i hi hi' hf).2 h hh hh' hne
  unfold adjacency at a1 a2 a3 a4
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩
  all_goals rw [h1, h2] at a1 a2 a3 a4
  · exact a3 rfl rfl
  · simpa using a1 (by norm_num)
  · simpa using a2 (by norm_num)
  · simpa [List.range_succ] using a1 (by norm_num)
  · have hc : Commute (1 + (κ : R) • (T.innerFractionGen κ i hi)⁻¹)
        (1 + (κ : R) ^ 3 • (T.innerFractionGen κ i hi)⁻¹) :=
      ((Commute.one_left _).add_left (((Commute.one_right _).add_right
        ((Commute.refl _).smul_right _)).smul_left _))
    rw [← mul_inv_rev, ← hc.eq]
    simpa [List.range_succ] using a2 (by norm_num)
  · exact a4 rfl one_ne_zero

/-- **The coordinate changes case by case** (Bonahon–Liu, Theorem 23).  On a surface without
boundary, let `X T h` be the generator of the edge `h` in the fraction algebra of the triangulation
`T`.  A family `Θ` of isomorphisms is a family of Chekhov–Fock coordinate changes exactly if it
satisfies the three conditions of the theorem: composition; re-indexing; and, for a diagonal
exchange in the edge `i` whose square has the sides `j`, `k`, `l`, `m`, the formulas listed for
the cases 1 to 5 according to which sides are the same edge.  The sides are named as in Figure 1
there, clockwise, with the diagonal `i` running from the corner between `j` and `k` to the corner
between `l` and `m`.  The cases 2', 3' and 5' are the inverses of exchanges of the types 2, 3 and 5,
so that the first condition gives their formulas. -/
theorem isCoordinateChange_iff_cases
    (hin : ∀ (T : IdealTriangulation G p cusp ι) (h : ι), T.IsInnerEdge h)
    (X : ∀ T : IdealTriangulation G p cusp ι, ι → T.InnerFractionAlgebra R κ)
    (hX : ∀ T h, X T h = T.innerFractionGen κ h (hin T h)) :
    IsCoordinateChange κ Θ ↔
      (∀ T T' T'' x, Θ T T'' x = Θ T T' (Θ T' T'' x)) ∧
      (∀ T α h, Θ T (T.reindex α) (X (T.reindex α) h) = X T (α h)) ∧
      ∀ (T T' : IdealTriangulation G p cusp ι) (i j k l m : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₂, v₃) = some j → T.label s(v₁, v₂) = some k →
        T.label s(v₄, v₁) = some l → T.label s(v₃, v₄) = some m →
        Θ T T' (X T' i) = (X T i)⁻¹ ∧
        (∀ h ∉ ({i, j, k, l, m} : Set ι), Θ T T' (X T' h) = X T h) ∧
        ([j, k, l, m].Nodup →
          Θ T T' (X T' j) = (1 + (κ : R) • X T i) * X T j ∧
          Θ T T' (X T' k) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * X T k ∧
          Θ T T' (X T' l) = (1 + (κ : R) • X T i) * X T l ∧
          Θ T T' (X T' m) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * X T m) ∧
        (j = l → k ≠ m →
          Θ T T' (X T' j) = (1 + (κ : R) • X T i) * (1 + (κ : R) ^ 3 • X T i) * X T j ∧
          Θ T T' (X T' k) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * X T k ∧
          Θ T T' (X T' m) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * X T m) ∧
        (j = k → l ≠ m →
          Θ T T' (X T' j) = X T i * X T j ∧
          Θ T T' (X T' l) = (1 + (κ : R) • X T i) * X T l ∧
          Θ T T' (X T' m) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * X T m) ∧
        (j = l → k = m →
          Θ T T' (X T' j) = (1 + (κ : R) • X T i) * (1 + (κ : R) ^ 3 • X T i) * X T j ∧
          Θ T T' (X T' k) = (1 + (κ : R) • (X T i)⁻¹)⁻¹ * (1 + (κ : R) ^ 3 • (X T i)⁻¹)⁻¹ * X T k) ∧
        (j = k → l = m →
          Θ T T' (X T' j) = X T i * X T j ∧ Θ T T' (X T' l) = X T i * X T l) := by
  classical
  have hfar : ∀ T : IdealTriangulation G p cusp ι, IsFareyAction G C := fun T => T.isFareyAction
  constructor
  · intro hΘ
    refine ⟨hΘ.2.1, fun T α h => ?_, ?_⟩
    · rw [hX, hX]
      exact hΘ.2.2.1 T α h _ _
    intro T T' i j k l m v₁ v₂ v₃ v₄ hf hq hi hj hk hl hm
    have := hfar T
    have hr := hq.cornerCount_right hi hj hl
    have hs := hq.cornerCount_left hi hk hm
    obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hi
    obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hi hk hj hm hl
    have hji : j ≠ i := fun e => n2 (by rw [hj, e])
    have hki : k ≠ i := fun e => n1 (by rw [hk, e])
    have hli : l ≠ i := fun e => n4 (by rw [hl, e])
    have hmi : m ≠ i := fun e => n3 (by rw [hm, e])
    have val := fun h (hne : h ≠ i) =>
      hΘ.apply_of_cornerCount hf (hin T i) (hin T' i) (hin T h) (hin T' h) hne
    simp only [hr, hs] at val
    simp only [hX]
    refine ⟨(hΘ.2.2.2 T T' i _ _ hf).1, fun h hh => ?_, fun hnd => ?_, fun e1 e2 => ?_,
      fun e1 e2 => ?_, fun e1 e2 => ?_, fun e1 e2 => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hh
      exact (val h hh.1).1 (by simp [hh]) (by simp [hh])
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := hnd
      refine ⟨(val j hji).2.1 ?_ ?_, (val k hki).2.2.1 ?_ ?_, (val l hli).2.1 ?_ ?_,
        (val m hmi).2.2.1 ?_ ?_⟩ <;> simp [*, Ne.symm]
    · subst e1
      have d1 : j ≠ k := fun e => t2 ⟨e.symm, rfl⟩
      have d2 : j ≠ m := fun e => t4 ⟨e.symm, rfl⟩
      refine ⟨(val j hji).2.2.2.1 ?_ ?_, (val k hki).2.2.1 ?_ ?_, (val m hmi).2.2.1 ?_ ?_⟩ <;>
        simp [*, Ne.symm]
    · subst e1
      have d1 : j ≠ l := fun e => t2 ⟨rfl, e⟩
      have d2 : j ≠ m := fun e => t1 ⟨rfl, e⟩
      refine ⟨(val j hji).2.2.2.2.2 ?_ ?_, (val l hli).2.1 ?_ ?_, (val m hmi).2.2.1 ?_ ?_⟩ <;>
        simp [*, Ne.symm]
    · subst e1 e2
      have d1 : j ≠ k := fun e => t2 ⟨e.symm, rfl⟩
      refine ⟨(val j hji).2.2.2.1 ?_ ?_, (val k hki).2.2.2.2.1 ?_ ?_⟩ <;> simp [*, Ne.symm]
    · subst e1 e2
      have d1 : j ≠ l := fun e => t2 ⟨rfl, e⟩
      refine ⟨(val j hji).2.2.2.2.2 ?_ ?_, (val l hli).2.2.2.2.2 ?_ ?_⟩ <;> simp [*, Ne.symm]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨Θ₀, h₀⟩ := exists_isCoordinateChange G p cusp ι R κ
    have hid : ∀ T x, Θ T T x = x := fun T x => (Θ T T).injective (h1 T T T x).symm
    have key : ∀ (T T' : IdealTriangulation G p cusp ι) (i j k l m : ι) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsLiftedSquare v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₂, v₃) = some j → T.label s(v₁, v₂) = some k →
        T.label s(v₄, v₁) = some l → T.label s(v₃, v₄) = some m →
        ([j, k, l, m].Nodup ∨ j = l ∨ j = k) → Θ T T' = Θ₀ T T' := by
      intro T T' i j k l m v₁ v₂ v₃ v₄ hf hq hi hj hk hl hm hgood
      have := hfar T
      have hr := hq.cornerCount_right hi hj hl
      have hs := hq.cornerCount_left hi hk hm
      obtain ⟨n1, n2, n3, n4⟩ := hf.label_side_ne hq hi
      obtain ⟨t1, t2, t3, t4⟩ := hf.not_three_sides hq hi hk hj hm hl
      have hji : j ≠ i := fun e => n2 (by rw [hj, e])
      have hki : k ≠ i := fun e => n1 (by rw [hk, e])
      have hli : l ≠ i := fun e => n4 (by rw [hl, e])
      have hmi : m ≠ i := fun e => n3 (by rw [hm, e])
      have val := fun h (hne : h ≠ i) =>
        h₀.apply_of_cornerCount hf (hin T i) (hin T' i) (hin T h) (hin T' h) hne
      obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := h3 T T' i j k l m v₁ v₂ v₃ v₄ hf hq hi hj hk hl hm
      simp only [hr, hs] at val
      simp only [hX] at c0 c1 c2 c3 c4 c5 c6
      have eq0 : ∀ h, h ∈ ({j, k, l, m} : Set ι) → Θ T T' (T'.innerFractionGen κ h (hin T' h)) =
          Θ₀ T T' (T'.innerFractionGen κ h (hin T' h)) := by
        rcases hgood with hnd | rfl | rfl
        · obtain ⟨b1, b2, b3, b4⟩ := c2 hnd
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true] at hnd
          obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, d6⟩ := hnd
          rintro h (rfl | rfl | rfl | rfl)
          · rw [b1, (val h hji).2.1] <;> simp [*, Ne.symm]
          · rw [b2, (val h hki).2.2.1] <;> simp [*, Ne.symm]
          · rw [b3, (val h hli).2.1] <;> simp [*, Ne.symm]
          · rw [b4, (val h hmi).2.2.1] <;> simp [*, Ne.symm]
        · have d1 : j ≠ k := fun e => t2 ⟨e.symm, rfl⟩
          have d2 : j ≠ m := fun e => t4 ⟨e.symm, rfl⟩
          by_cases e2 : k = m
          · subst e2
            obtain ⟨b1, b2⟩ := c5 rfl rfl
            rintro h (rfl | rfl | rfl | rfl)
            · rw [b1, (val h hji).2.2.2.1] <;> simp [*, Ne.symm]
            · rw [b2, (val h hki).2.2.2.2.1] <;> simp [*, Ne.symm]
            · rw [b1, (val h hji).2.2.2.1] <;> simp [*, Ne.symm]
            · rw [b2, (val h hki).2.2.2.2.1] <;> simp [*, Ne.symm]
          · obtain ⟨b1, b2, b3⟩ := c3 rfl e2
            rintro h (rfl | rfl | rfl | rfl)
            · rw [b1, (val h hji).2.2.2.1] <;> simp [*, Ne.symm]
            · rw [b2, (val h hki).2.2.1] <;> simp [*, Ne.symm]
            · rw [b1, (val h hji).2.2.2.1] <;> simp [*, Ne.symm]
            · rw [b3, (val h hmi).2.2.1] <;> simp [*, Ne.symm]
        · have d1 : j ≠ l := fun e => t2 ⟨rfl, e⟩
          have d2 : j ≠ m := fun e => t1 ⟨rfl, e⟩
          by_cases e2 : l = m
          · subst e2
            obtain ⟨b1, b2⟩ := c6 rfl rfl
            rintro h (rfl | rfl | rfl | rfl)
            · rw [b1, (val h hji).2.2.2.2.2] <;> simp [*, Ne.symm]
            · rw [b1, (val h hji).2.2.2.2.2] <;> simp [*, Ne.symm]
            · rw [b2, (val h hli).2.2.2.2.2] <;> simp [*, Ne.symm]
            · rw [b2, (val h hli).2.2.2.2.2] <;> simp [*, Ne.symm]
          · obtain ⟨b1, b2, b3⟩ := c4 rfl e2
            rintro h (rfl | rfl | rfl | rfl)
            · rw [b1, (val h hji).2.2.2.2.2] <;> simp [*, Ne.symm]
            · rw [b1, (val h hji).2.2.2.2.2] <;> simp [*, Ne.symm]
            · rw [b2, (val h hli).2.1] <;> simp [*, Ne.symm]
            · rw [b3, (val h hmi).2.2.1] <;> simp [*, Ne.symm]
      have : Fintype {i : ι // T'.IsInnerEdge i} := Fintype.ofFinite _
      refine AlgEquiv.coe_toAlgHom_injective (Skein.QuantumTorus.FractionField.algHom_ext_single ?_)
      rintro ⟨h, -⟩
      change Θ T T' (T'.innerFractionGen κ h (hin T' h)) =
        Θ₀ T T' (T'.innerFractionGen κ h (hin T' h))
      by_cases hh : h ∈ ({j, k, l, m} : Set ι)
      · exact eq0 h hh
      by_cases hhi : h = i
      · subst hhi
        rw [c0, (h₀.2.2.2 T T' h _ _ hf).1]
      · have hh2 : h ∉ ({i, j, k, l, m} : Set ι) := fun e => e.elim hhi hh
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hh
        rw [c1 h hh2, (val h hhi).1] <;> simp [hh]
    have hflip : ∀ (T T' : IdealTriangulation G p cusp ι) (i : ι), T.IsFlip T' i →
        Θ T T' = Θ₀ T T' := by
      intro T T' i hf
      have hinv : Θ T' T = Θ₀ T' T → Θ T T' = Θ₀ T T' := by
        intro h
        rw [← h₀.symm_eq T' T, ← h]
        ext x
        apply (Θ T' T).injective
        rw [AlgEquiv.apply_symm_apply, ← h1, hid]
      have := hfar T
      obtain ⟨v₁, v₂, v₃, v₄, a, b, c, d, hq, hq', hi, hi', ⟨ha, hb, hc, hd⟩,
        ⟨ha', hb', hc', hd'⟩⟩ := hf.exists_square
      have hi2 : T.label s(v₄, v₂) = some i := by rw [Sym2.eq_swap, hi]
      have hi2' : T'.label s(v₁, v₃) = some i := by rw [Sym2.eq_swap, hi']
      by_cases e1 : b = d ∨ b = a
      · exact key T T' i b a d c v₁ v₂ v₃ v₄ hf hq hi hb ha hd hc (Or.inr e1)
      by_cases e2 : d = b ∨ d = c
      · exact key T T' i d c b a v₃ v₄ v₁ v₂ hf hq.rotate hi2 hd hc hb ha (Or.inr e2)
      by_cases e3 : c = a ∨ c = b
      · exact hinv (key T' T i c b a d v₂ v₃ v₄ v₁ hf.symm hq' hi' hc' hb' ha' hd' (Or.inr e3))
      by_cases e4 : a = c ∨ a = d
      · exact hinv (key T' T i a d c b v₄ v₁ v₂ v₃ hf.symm hq'.rotate hi2' ha' hd' hc' hb'
          (Or.inr e4))
      refine key T T' i b a d c v₁ v₂ v₃ v₄ hf hq hi hb ha hd hc (Or.inl ?_)
      simp only [not_or] at e1 e2 e3 e4
      simp [e1, e2, e3, e4, Ne.symm]
    refine ⟨hid, h1, fun T α h hi hi' => ?_, fun T T' i hi hi' hf => ?_⟩
    · simpa only [hX] using h2 T α h
    · rw [hflip T T' i hf]
      exact h₀.2.2.2 T T' i hi hi' hf

end IdealTriangulation

end FareySet
