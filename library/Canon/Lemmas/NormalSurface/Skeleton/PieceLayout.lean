/-
The arcs of disjoint pieces in a face, numbered from the corners.
-/
import Canon.Lemmas.NormalSurface.Skeleton.Trace
import Canon.Lemmas.NormalSurface.Skeleton.Arrangement
import Canon.Lemmas.NormalSurface.Gluing.PieceSurfaces

/-!
# Layouts of piece families

Disjoint pieces in given numbers of the ten types leave in a face a layout of arcs with the arc
numbers of the coordinates at the three corners, and they miss the vertices.

## Main results

* `NormalSurface.exists_isArcLayout_pieces`: the layout.
* `NormalSurface.cornerPoint_notMem_iUnion`: the vertices are missed.
-/

open Set Function

namespace NormalSurface

open TetrahedralGluing

variable {τ : Type*} {x : τ × Fin 10 → ℕ} {t : τ}
  {D : (Σ k : Fin 10, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4))}

/-- A piece of one of the ten types is a normal disc or an octagon. -/
theorem isNormalDisc_or_isOctagon {k : Fin 10} {P : Set (stdSimplex ℝ (Fin 4))}
    (h : IsPieceOfType k P) : IsNormalDisc P ∨ IsOctagon P :=
  (lt_or_ge k.val 7).imp (fun hk => isNormalDisc_of_isPieceOfType hk h)
    fun hk => isOctagon_of_isPieceOfType hk h

/-- Pieces miss the vertices. -/
theorem cornerPoint_notMem_iUnion (hD : ∀ p, IsPieceOfType p.1 (D p)) (v : Fin 4) :
    cornerPoint v ∉ ⋃ p, D p := by
  rw [mem_iUnion, not_exists]
  exact fun p => (isNormalDisc_or_isOctagon (hD p)).elim (fun h => h.cornerPoint_notMem v)
    fun h => h.cornerPoint_notMem v

/-- **Disjoint pieces leave a layout of arcs in each face.** -/
theorem exists_isArcLayout_pieces (hD : ∀ p, IsPieceOfType p.1 (D p))
    (hd : Pairwise fun p q => Disjoint (D p) (D q)) (a : Fin 4) :
    ∃ L, IsArcLayout a (fun b => arcSum x (t, a) b) L ∧
      layoutUnion (fun b => arcSum x (t, a) b) L = (⋃ p, D p) ∩ faceSet a := by
  classical
  choose A hA hA0 hAd hAu using fun p => (hD p).exists_trace a
  let ι := Σ b : Fin 4, {p : Σ k : Fin 10, Fin (x (t, k)) // arcNumber p.1 a b = 1}
  obtain ⟨L, hL, hLu, -⟩ := exists_isArcLayout (ι := ι) (fun q => q.1) (fun q => A q.2.1 q.1)
    (fun q => hA _ _ q.2.2) (fun q q' hne => by
      by_cases hp : q.2.1 = q'.2.1
      · have hb : q.1 ≠ q'.1 := fun e => hne (by
          obtain ⟨b, p, hq⟩ := q
          obtain ⟨b', p', hq'⟩ := q'
          obtain rfl : b = b' := e
          obtain rfl : p = p' := hp
          rfl)
        show Disjoint (A q.2.1 q.1) (A q'.2.1 q'.1)
        rw [← hp]
        exact hAd _ hb
      · exact ((hd hp).mono_left fun y hy => ((hAu _).superset (mem_iUnion.2 ⟨_, hy⟩)).1).mono_right
          fun y hy => ((hAu _).superset (mem_iUnion.2 ⟨_, hy⟩)).1)
    (n := fun b => arcSum x (t, a) b) fun b => by
      rw [show {q : ι | q.1 = b} = range (Sigma.mk b) by
          ext q
          refine ⟨fun e => ?_, ?_⟩
          · obtain ⟨b', p⟩ := q
            obtain rfl : b' = b := e
            exact ⟨p, rfl⟩
          · rintro ⟨p, rfl⟩
            rfl,
        ncard_range_of_injective sigma_mk_injective, Nat.card_eq_fintype_card,
        Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma, arcSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show (∑ _y : Fin (x (t, k)), if arcNumber k a b = 1 then 1 else 0) =
        arcNumber k a b * x (t, k)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      congr 1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (arcNumber_le_one k a b) with e | e <;> simp [e]
  refine ⟨L, hL, hLu.trans ?_⟩
  rw [iUnion_inter]
  simp only [hAu]
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨q, hy⟩
    exact ⟨q.2.1, q.1, hy⟩
  · rintro ⟨p, b, hy⟩
    by_cases hb : arcNumber p.1 a b = 1
    · exact ⟨⟨b, p, hb⟩, hy⟩
    · rw [hA0 p b hb] at hy
      exact absurd hy (notMem_empty _)

end NormalSurface
