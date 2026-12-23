/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.SLn.SmallVertex
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

/-!
# The number of small vertices

An `n`-triangulation has `n - 1` small vertices inside every edge and `(n - 1).choose 2` inside
every face.

## Main results

* `Surface.IdealTriangulation.ncard_smallVertices`: the count.
-/

noncomputable section

namespace Surface

variable {n : ℕ}

/-- The small vertices strictly inside the triangle, listed by two of their coordinates. -/
private def interiorEquiv (n : ℕ) :
    {b : SmallVertex n // ∀ k, 0 < (b.1 k : ℕ)} ≃ Σ q : Fin (n - 1), Fin q where
  toFun b :=
    ⟨⟨(b.1.1 0 : ℕ) + b.1.1 1 - 1, by have := b.1.2; have := b.2 2; have := b.2 0; omega⟩,
      ⟨(b.1.1 0 : ℕ) - 1, by have := b.2 0; have := b.2 1; dsimp only; omega⟩⟩
  invFun x :=
    ⟨⟨![⟨(x.2 : ℕ) + 1, by have := x.1.2; have := x.2.2; omega⟩,
        ⟨(x.1 : ℕ) - x.2, by have := x.1.2; omega⟩,
        ⟨n - 1 - x.1, by have := x.1.2; omega⟩],
      by have := x.1.2; have := x.2.2; simp; omega⟩,
      fun k => by
        have := x.1.2
        have := x.2.2
        fin_cases k <;> simp⟩
  left_inv b := by
    have h := b.1.2
    have h0 := b.2 0
    have h1 := b.2 1
    refine Subtype.ext (Subtype.ext (funext fun k => Fin.ext ?_))
    fin_cases k <;> simp <;> omega
  right_inv := by
    rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
    simp only at hp
    have e : p + 1 + (q - p) - 1 = q := by omega
    exact Sigma.ext (Fin.ext e) ((Fin.heq_ext_iff (by simpa using e)).2 (by simp))

/-- There are `(n - 1).choose 2` small vertices strictly inside the triangle. -/
theorem SmallVertex.card_interior (n : ℕ) :
    Nat.card {b : SmallVertex n // ∀ k, 0 < (b.1 k : ℕ)} = (n - 1).choose 2 := by
  rw [Nat.card_congr (interiorEquiv n), Nat.card_eq_fintype_card, Fintype.card_sigma,
    Nat.choose_two_right]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

/-- The small vertex with the coordinate `j + 1` at the corner `k` of the side `k`. -/
def SmallVertex.alongSide (k : Fin 3) (j : Fin (n - 1)) : SmallVertex n :=
  ⟨fun i => ⟨if i = k then (j : ℕ) + 1 else if i = k + 1 then n - 1 - j else 0, by
    have := j.2; split_ifs <;> omega⟩, by
    have := j.2
    fin_cases k <;> simp <;> omega⟩

/-- The coordinates of a small vertex of a side. -/
theorem SmallVertex.alongSide_apply (k : Fin 3) (j : Fin (n - 1)) :
    ((SmallVertex.alongSide k j).1 k : ℕ) = j + 1 ∧
      ((SmallVertex.alongSide k j).1 (k + 1) : ℕ) = n - 1 - j ∧
        ((SmallVertex.alongSide k j).1 (k + 2) : ℕ) = 0 := by
  fin_cases k <;> simp [SmallVertex.alongSide]

/-- A small vertex with the opposite coordinate `0` lies on the side. -/
theorem SmallVertex.exists_eq_alongSide (k : Fin 3) (b : SmallVertex n)
    (h : (b.1 (k + 2) : ℕ) = 0) :
    ∃ j, b = SmallVertex.alongSide k j := by
  have hs := b.2
  have h0 := (b.1 0).2
  have h1 := (b.1 1).2
  have h2 := (b.1 2).2
  refine ⟨⟨(b.1 k : ℕ) - 1, ?_⟩, Subtype.ext (funext fun i => Fin.ext ?_)⟩
  · fin_cases k <;> simp at h ⊢ <;> omega
  · fin_cases k <;> fin_cases i <;> simp [SmallVertex.alongSide] at h ⊢ <;> omega

/-- The coordinate `0` of a small vertex of a side singles out the side. -/
theorem SmallVertex.eq_of_alongSide_eq_zero (a k : Fin 3) (i : Fin (n - 1))
    (h : ((SmallVertex.alongSide a i).1 (k + 2) : ℕ) = 0) : k = a := by
  have := i.2
  fin_cases a <;> fin_cases k <;> simp [SmallVertex.alongSide] at h ⊢ <;> omega

/-- A side's small vertices are told apart by their index. -/
theorem SmallVertex.alongSide_injective (k : Fin 3) :
    Function.Injective (SmallVertex.alongSide (n := n) k) := fun i j h => by
  have := congrArg (fun b : SmallVertex n => (b.1 k : ℕ)) h
  simp only [(SmallVertex.alongSide_apply k i).1, (SmallVertex.alongSide_apply k j).1] at this
  exact Fin.ext (by omega)

/-- A coordinate of the point of a small vertex vanishes exactly when the coordinate does. -/
theorem SmallVertex.point_apply_eq_zero_iff (b : SmallVertex n) (k : Fin 3) :
    (b.point : Fin 3 → ℝ) k = 0 ↔ (b.1 k : ℕ) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by
    have := (b.1 k).2
    exact_mod_cast (by omega : n ≠ 0)
  simp [SmallVertex.point, hn]

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The small vertices inside the faces and, for a chosen side of each edge, on that side. -/
private def vertexList (side : E → F × Fin 3) :
    (F × {b : SmallVertex n // ∀ k, 0 < (b.1 k : ℕ)}) ⊕ (E × Fin (n - 1)) → T.smallVertices n :=
  Sum.elim (fun p => T.smallVertex p.1 p.2.1)
    (fun p => T.smallVertex (side p.1).1 (SmallVertex.alongSide (side p.1).2 p.2))

/-- **The number of small vertices.**  There are `n - 1` on every edge and `(n - 1).choose 2`
inside every face. -/
theorem ncard_smallVertices [Finite F] [Finite E] (n : ℕ) :
    (T.smallVertices n).ncard = Nat.card F * (n - 1).choose 2 + Nat.card E * (n - 1) := by
  classical
  have : ∀ e, ∃ p : F × Fin 3, T.side p.1 p.2 = e := fun e => by
    obtain ⟨f, k, h⟩ := T.side_surjective e
    exact ⟨(f, k), h⟩
  choose side hside using this
  have hinj : Function.Injective (T.vertexList (n := n) side) := by
    rintro (⟨f, b⟩ | ⟨e, i⟩) (⟨g, c⟩ | ⟨e', j⟩) h <;>
      simp only [vertexList, Sum.elim_inl, Sum.elim_inr] at h <;>
      rcases T.faceMap_eq_faceMap_iff.1 (congrArg Subtype.val h) with ⟨hf, hx⟩ |
        ⟨k, l, hne, hkl, hk, hl, -, -⟩
    · obtain rfl := hf
      exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext (SmallVertex.point_injective hx)))
    · exact absurd ((SmallVertex.point_apply_eq_zero_iff _ _).1 hk) (b.2 _).ne'
    · exact absurd ((SmallVertex.point_injective hx).symm ▸
        (SmallVertex.alongSide_apply (side e').2 j).2.2) (b.2 _).ne'
    · exact absurd ((SmallVertex.point_apply_eq_zero_iff _ _).1 hk) (b.2 _).ne'
    · exact absurd ((SmallVertex.point_injective hx) ▸
        (SmallVertex.alongSide_apply (side e).2 i).2.2) (c.2 _).ne'
    · exact absurd ((SmallVertex.point_apply_eq_zero_iff _ _).1 hl) (c.2 _).ne'
    · have hx := SmallVertex.point_injective hx
      have hk : (side e).2 = (side e').2 := SmallVertex.eq_of_alongSide_eq_zero _ _ j
        (hx ▸ (SmallVertex.alongSide_apply (side e).2 i).2.2)
      have he : e = e' := by rw [← hside e, ← hside e', hf, hk]
      subst he
      exact congrArg Sum.inr (Prod.ext rfl (SmallVertex.alongSide_injective _ hx))
    · obtain rfl := SmallVertex.eq_of_alongSide_eq_zero _ _ _
        ((SmallVertex.point_apply_eq_zero_iff _ _).1 hk)
      obtain rfl := SmallVertex.eq_of_alongSide_eq_zero _ _ _
        ((SmallVertex.point_apply_eq_zero_iff _ _).1 hl)
      have he : e = e' := by rw [← hside e, ← hside e']; exact hkl
      subst he
      exact absurd rfl hne
  have hsurj : Function.Surjective (T.vertexList (n := n) side) := by
    intro v
    obtain ⟨⟨f, b⟩, hb⟩ := v.2
    by_cases hpos : ∀ k, 0 < (b.1 k : ℕ)
    · exact ⟨Sum.inl (f, ⟨b, hpos⟩), Subtype.ext hb⟩
    obtain ⟨m, hm⟩ := not_forall.1 hpos
    obtain ⟨k, rfl⟩ : ∃ k : Fin 3, k + 2 = m :=
      ⟨m + 1, (by decide : ∀ i : Fin 3, i + 1 + 2 = i) m⟩
    obtain ⟨j, rfl⟩ := SmallVertex.exists_eq_alongSide k b (by omega)
    obtain ⟨⟨g, l⟩, hgl⟩ : ∃ q, side (T.side f k) = q := ⟨_, rfl⟩
    have hside' : T.side g l = T.side f k := by
      have := hside (T.side f k)
      rwa [hgl] at this
    by_cases hfg : (f, k) = (g, l)
    · refine ⟨Sum.inr (T.side f k, j), Subtype.ext ?_⟩
      simp only [vertexList, Sum.elim_inr, hgl, ← (Prod.mk.inj hfg).1, ← (Prod.mk.inj hfg).2]
      exact hb
    · have hj := j.2
      refine ⟨Sum.inr (T.side f k, ⟨n - 2 - j, by omega⟩), Subtype.ext ?_⟩
      simp only [vertexList, Sum.elim_inr, hgl]
      refine Eq.trans ?_ hb
      refine (T.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, hfg, hside'.symm, ?_, ?_, ?_, ?_⟩)).symm
      · exact (SmallVertex.point_apply_eq_zero_iff _ _).2 (SmallVertex.alongSide_apply k j).2.2
      · exact (SmallVertex.point_apply_eq_zero_iff _ _).2 (SmallVertex.alongSide_apply l _).2.2
      · simp only [SmallVertex.point, (SmallVertex.alongSide_apply l _).1,
          (SmallVertex.alongSide_apply k j).2.1]
        congr 2
        omega
      · simp only [SmallVertex.point, (SmallVertex.alongSide_apply l _).2.1,
          (SmallVertex.alongSide_apply k j).1]
        congr 2
        omega
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsurj⟩), Nat.card_sum,
    Nat.card_prod, Nat.card_prod, SmallVertex.card_interior, Nat.card_fin]

end IdealTriangulation

end Surface
