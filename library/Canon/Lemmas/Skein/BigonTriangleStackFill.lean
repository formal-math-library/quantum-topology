/-
The stack of arcs of the bigon without a point of its right edge is separated, and read in the
bigon it consists of parallel arcs.
-/
import Canon.Lemmas.Skein.BigonTriangleStack
import Canon.Lemmas.Skein.BigonBasis

/-!
# The filling of a stack of arcs of the model triangle

A tangle of ribbons of the model triangle `Skein.BigonTriangle.surface`, the strip without the
point `(1, 1/2)`, is the tangle of the same ribbons of the strip, read in the surface, as soon as
the ribbons form a tangle of the strip.  For the stack of `n` lower arcs below `m` upper arcs
this tangle of the strip can be moved, level by level, to the `n + m` parallel arcs at the levels
`0, …, n + m - 1`: the heights stay where they are.

## Main statements

* `Skein.BigonTriangle.isFill_ribbonTangle`: the tangle of ribbons of the strip is the filling
  of the tangle of the same ribbons of the surface.
* `Skein.BigonTriangle.isSeparated_stackTangle`: in a stack the ends on the upper right edge are
  higher than the ends on the lower right edge.
* `Skein.BigonTriangle.exists_isFill_stackTangle`: the filling of a stack is isotopic to the
  parallel arcs of the bigon with the same states, read upwards.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace BigonTriangle

/-- **Ribbons of the surface, read in the strip.**  If the ribbons of a tangle of the surface
form a tangle of the strip as well, the second is the filling of the first. -/
theorem isFill_ribbonTangle {N : ℕ} {X Y H : Fin N → ℝ → ℝ} (h : IsRibbonFamily X Y H)
    (h' : Bigon.IsRibbonFamily X Y H) (σ : Fin N → Bool → ℤˣ) :
    IsFill (ribbonTangle X Y H h σ) (Bigon.ribbonTangle X Y H h' σ) := by
  have hmem : ∀ (q' : (Icc (0 : ℝ) 1 × ℝ) × ℝ) (j : Fin N), ∀ t ∈ Icc (0 : ℝ) 1,
      (q'.1.1 : ℝ) = X j t → q'.1.2 = Y j t → q'.1 ∈ surface := by
    intro q' j t ht e1 e2
    have e : q'.1 = Bigon.stripCurve (X j) (Y j) t :=
      Prod.ext (Subtype.ext (e1.trans (Bigon.stripCurve_fst_coe _ (h.mem_Icc j t ht)).symm)) e2
    rw [e]
    exact h.stripCurve_mem j ht
  refine ⟨Set.ext fun q' => ⟨fun hq' => ?_, ?_⟩, fun l => Set.ext fun q' => ⟨fun hq' => ?_, ?_⟩⟩
  · obtain ⟨j, t, ht, e1, e2, -⟩ := (Bigon.mem_ribbonTangle_bands h' σ q').1 hq'
    exact ⟨(⟨q'.1, hmem q' j t ht e1 e2⟩, q'.2), (mem_ribbonTangle_bands_iff h h' σ _).2 hq', rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (mem_ribbonTangle_bands_iff h h' σ q).1 hq
  · have hs : q'.1 ∈ surface := by
      obtain ⟨j, ⟨-, e1, e2, -⟩ | ⟨-, e1, e2, -⟩⟩ := (Bigon.mem_ribbonTangle_ends h' σ l q').1 hq'
      · exact hmem q' j 0 (left_mem_Icc.2 zero_le_one) e1 e2
      · exact hmem q' j 1 (right_mem_Icc.2 zero_le_one) e1 e2
    exact ⟨(⟨q'.1, hs⟩, q'.2), (mem_ribbonTangle_ends_iff h h' σ l _).2 hq', rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact (mem_ribbonTangle_ends_iff h h' σ l q).1 hq

/-- The level of an arc of a stack of `n` lower arcs below `m` upper arcs: the first `n` arcs are
lower arcs, the others are upper arcs. -/
theorem stackLevel_apply (n m : ℕ) (k : Fin (n + m)) :
    stackLevel n m k = if (k : ℕ) < n then 0 else 1 := by
  induction k using Fin.addCases with
  | left i => simp [stackLevel]
  | right j => simp [stackLevel]

variable {n m : ℕ}

/-- **A stack is separated.**  In the stack of `n` lower arcs below `m` upper arcs, every end on
the upper right edge is higher than every end on the lower right edge. -/
theorem isSeparated_stackTangle (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    IsSeparated (stackTangle ηD μD ηU μU) := by
  intro p hp p' hp' _ _ hlt hgt
  obtain ⟨k, hk, hk'⟩ := (mem_levelStack_bands _ _ p).1 hp
  obtain ⟨k', hl, hl'⟩ := (mem_levelStack_bands _ _ p').1 hp'
  rw [hk, stackLevel_apply] at hlt
  rw [hl, stackLevel_apply] at hgt
  have h1 : (k : ℕ) < n := by
    by_contra hc
    rw [if_neg hc] at hlt
    norm_num at hlt
  have h2 : n ≤ (k' : ℕ) := by
    by_contra hc
    rw [if_pos (not_le.1 hc)] at hgt
    norm_num at hgt
  have h3 : ((k : ℕ) : ℝ) + 1 ≤ ((k' : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (k : ℕ) + 1 ≤ (k' : ℕ))
  rw [abs_le] at hk' hl'
  linarith [hk'.2, hl'.1]

/-- **The filling of a stack.**  The stack of `n` lower arcs below `m` upper arcs, read in the
strip, is isotopic to the `n + m` parallel arcs of the bigon at the heights `0, …, n + m - 1`,
whose states on the left edge are those of the stack on its left edge, read upwards, and whose
states on the right edge are those of the stack on the lower right edge followed by those on the
upper right edge. -/
theorem exists_isFill_stackTangle (ηD μD : Fin n → ℤˣ) (ηU μU : Fin m → ℤˣ) :
    ∃ T', IsFill (stackTangle ηD μD ηU μU) T' ∧
      T'.IsotopicB (Bigon.arcs.tangle 1 (Fin.append ηD ηU) (Fin.append μD μU)) := by
  set y : Fin (n + m) → ℝ := fun k => (![0, 1] : Fin 2 → ℝ) (stackLevel n m k) with hy
  refine ⟨Bigon.ribbonTangle _ _ _ (Bigon.isRibbonFamily_heights y) _,
    isFill_ribbonTangle (isRibbonFamily_levelStack (stackLevel n m))
      (Bigon.isRibbonFamily_heights y) _, ?_⟩
  have hinj : Function.Injective (Bigon.flat (n + m)) := fun _ _ h =>
    Fin.ext (Nat.cast_injective (R := ℝ) h)
  have hsep : ∀ i j : Fin (n + m), i ≠ j → 1 ≤ |Bigon.flat (n + m) i - Bigon.flat (n + m) j| :=
    fun _ _ h => Bigon.one_le_abs_sub h
  rw [Bigon.arcs_one_eq_levelTangle]
  refine Bigon.isotopic_ribbonTangle_segment (Bigon.isRibbonFamily_heights y)
    (Bigon.isRibbonFamily_level hinj hsep hsep) (fun u _ => ?_) _
  refine (Bigon.isRibbonFamily_heights fun k => (1 - u) * y k + u * ((k : ℕ) : ℝ)).congr ?_ rfl ?_
  · funext k t
    ring
  · funext k t
    simp only [Bigon.flat]
    ring

end BigonTriangle

end Skein
