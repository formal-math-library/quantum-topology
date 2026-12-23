import Canon.Lemmas.Supplements.CobordismAction.CutMotion

/-!
# Positions that grow from zero

Before the collapse of the strand region its points take their positions: these grow from zero,
while no point moves.

## Main definitions

* `Supplements.RegionMotion.rise`: the motion in which the positions at the beginning of another
  one grow from zero.
* `Supplements.riseMotion len`: the one before the collapse.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {J : Cell} {a : ℕ}

/-- The motion in which no point moves and the positions grow from zero to those at the beginning of
another motion. -/
def RegionMotion.rise (D : RegionMotion J a) (hD : ∀ q, D.map 0 q = q) : RegionMotion J a where
  core := D.core
  beads := D.beads
  pos t q := t • D.pos 0 q
  map _ q := q
  inv _ p := p.2
  contDiff_pos := contDiff_fst.smul (D.contDiff_pos.comp (contDiff_const.prodMk contDiff_snd))
  contDiff_map := contDiff_snd
  contDiff_inv := contDiff_snd.comp contDiff_snd
  inv_apply _ _ _ := rfl
  isClosed_core := D.isClosed_core
  isClosed_beads := D.isClosed_beads
  notMem_core := D.notMem_core
  notMem_beads := D.notMem_beads
  isBounded_pos := by
    obtain ⟨R, hR⟩ := D.isBounded_pos.exists_norm_le
    refine isBounded_iff_forall_norm_le.2 ⟨R, ?_⟩
    rintro _ ⟨t, ht, q, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans
      (hR _ ⟨0, Set.left_mem_Icc.2 zero_le_one, q, rfl⟩)
  map_of_notMem _ _ _ _ := rfl
  map_mem _ _ _ h := h
  pos_of_notMem t _ q hq q' hq' :=
    congrArg (t • ·) (D.pos_of_notMem 0 (Set.left_mem_Icc.2 zero_le_one) q hq q' hq')
  fderiv_pos t _ q hq := by
    rw [fderiv_fun_const_smul (D.differentiableAt_pos 0 q), smul_apply,
      D.fderiv_pos 0 (Set.left_mem_Icc.2 zero_le_one) q ((hD q).symm ▸ hq), smul_zero]
  fderiv_map _ _ _ _ := by simp
  height _ _ _ _ _ := Filter.Eventually.of_forall fun _ => rfl
  box _ _ _ _ h := h

/-- The motion in which the points of the strand region of a standard cell take the positions round
its strands and beads. -/
def riseMotion (len : Fin 3 → ℕ) : RegionMotion (Cell.standard len) 7 :=
  (collapseMotion len).rise fun q => by simp [collapseMotion, regionCollapse]

end Supplements
