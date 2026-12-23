import Canon.Lemmas.Supplements.CobordismAction.CutPosition
import Canon.Lemmas.Supplements.CobordismAction.RelationModel

/-!
# The core of the strand region

The collapse of the strand region and the positions of its points rest outside of a tube round the
lines through the centres of the gaps, the core.  It keeps off the intervals of the first two
directions of a standard cell.  Away from the centres of the gaps of the last direction the position
does not depend on the height, and the collapse keeps the height.

## Main definitions

* `Supplements.cutCore`: the core.

## Main results

* `Supplements.notMem_cutCore_of_inSlab`: it keeps off the intervals.
* `Supplements.eventually_height`: the dependence on the height.
-/

open scoped ContDiff Topology
open HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {a b l : ℕ} {len : Fin 3 → ℕ} {E : Set ((Fin a → ℝ) × (Fin 3 → ℝ))}

/-- The core of the strand region, round the lines through the centres of the gaps. -/
def cutCore : Set (Fin 3 → ℝ) :=
  {q | gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 3 / 4}

/-- The core is closed. -/
theorem isClosed_cutCore : IsClosed cutCore :=
  isClosed_le ((continuous_gapOffset_sq.comp (continuous_apply 0)).add
    (continuous_gapOffset_sq.comp (continuous_apply 1))) continuous_const

/-- In the intervals of a standard cell the offset is at least one. -/
theorem one_le_gapOffset_sq {y : SpacePoint (Cell.standard len).dim} {i : Fin 3}
    (h : (Cell.standard len).InSlab i y) : 1 ≤ gapOffset (y.1 i) ^ 2 := by
  obtain ⟨n, hn₁, hn₂⟩ := h
  change 4 * ((n : ℕ) : ℝ) - 3 ≤ y.1 i at hn₁
  change y.1 i ≤ 4 * ((n : ℕ) : ℝ) - 1 at hn₂
  rw [one_le_sq_iff_one_le_abs, gapOffset, le_abs]
  rcases le_or_gt (round (y.1 i / 4)) ((n : ℕ) - 1 : ℤ) with h | h
  · have : (round (y.1 i / 4) : ℝ) ≤ (n : ℕ) - 1 := by exact_mod_cast h
    exact Or.inl (by linarith)
  · have : ((n : ℕ) : ℝ) ≤ round (y.1 i / 4) := by exact_mod_cast (by omega : ((n : ℕ) : ℤ) ≤ _)
    exact Or.inr (by linarith)

/-- The core keeps off the intervals of the first two directions of a standard cell. -/
theorem notMem_cutCore_of_inSlab {y : SpacePoint (Cell.standard len).dim}
    (h : (Cell.standard len).InSlab 0 y ∨ (Cell.standard len).InSlab 1 y) : y.1 ∉ cutCore := by
  intro hc
  change gapOffset (y.1 0) ^ 2 + gapOffset (y.1 1) ^ 2 ≤ 3 / 4 at hc
  rcases h with h | h
  · linarith [one_le_gapOffset_sq h, sq_nonneg (gapOffset (y.1 1))]
  · linarith [one_le_gapOffset_sq h, sq_nonneg (gapOffset (y.1 0))]

/-- The vertical vectors of the relation are the zeros of the derivative of a local equation that
does not see the height over the intervals of the last direction. -/
theorem mem_verticalSpace_constantRelation_iff {p : (Fin a → ℝ) × (Fin 3 → ℝ)}
    {H : (Fin a → ℝ) × (Fin 3 → ℝ) → Fin b → ℝ} (hH : IsLocalEquation E p H) (hp : p ∈ E)
    (hs : 1 ≤ gapOffset (p.2 2) ^ 2 → fderiv ℝ H p (0, Pi.single 2 1) = 0)
    (s : ExtSimplex l) (v : (Fin a → ℝ) × (Fin 3 → ℝ)) :
    v ∈ verticalSpace (constantRelation l E) (p.1, p.2, s) ↔ fderiv ℝ H p v = 0 := by
  have h := isRelationAt_constantRelation (J := Cell.standard 0) (θ := OrderHom.const _ 0) hH s
    fun h => hs (one_le_gapOffset_sq h)
  rw [h.mem_verticalSpace_iff hp]
  have h₁ : HasFDerivAt H (fderiv ℝ H p) p := ((hH.1.differentiable (by simp)) p).hasFDerivAt
  have h₂ : HasFDerivAt (fun e : Ambient a 3 l => H (e.1, e.2.1)) _
      (Total.toAmbient (p.1, p.2, s)) :=
    HasFDerivAt.comp (g := H) (f := fun e : Ambient a 3 l => (e.1, e.2.1)) _ h₁
      (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd))
  rw [h₂.fderiv]
  rfl

/-- Outside of the core the position is constant. -/
theorem cutPosition_of_notMem {q : Fin 3 → ℝ} (h : q ∉ cutCore) :
    cutPosition q = ![1, 1, 1, 0, 0, 0, 0] := by
  have h' : 3 / 4 ≤ gapVector q 0 ^ 2 + gapVector q 1 ^ 2 := (not_le.1 h).le
  rw [cutPosition, offsetPosition, lineWeight_eq_zero h', zero_smul, add_zero]

/-- The collapse preserves the core. -/
theorem regionCollapse_mem_cutCore_iff {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) {q : Fin 3 → ℝ} :
    regionCollapse s q ∈ cutCore ↔ q ∈ cutCore := by
  rcases le_or_gt (1 / 2) (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) with h | h
  · rw [regionCollapse_of_le h]
  · have hq : q ∈ cutCore := show gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 ≤ 3 / 4 by linarith
    refine iff_of_true ?_ hq
    have hg := gapVector_regionCollapse h₀ h₁ q
    obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
    set w := coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
    have e₀ : gapOffset (regionCollapse s q 0) = (1 - s * w) * gapOffset (q 0) := congrFun hg 0
    have e₁ : gapOffset (regionCollapse s q 1) = (1 - s * w) * gapOffset (q 1) := congrFun hg 1
    show gapOffset (regionCollapse s q 0) ^ 2 + gapOffset (regionCollapse s q 1) ^ 2 ≤ 3 / 4
    have h₂ : 0 ≤ s * w := mul_nonneg h₀ w₀
    have h₃ : s * w ≤ 1 := mul_le_one₀ h₁ w₀ w₁
    rw [e₀, e₁, mul_pow, mul_pow, ← mul_add]
    have h₄ : (1 - s * w) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have h₅ : 0 ≤ gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2 := by positivity
    nlinarith

/-- The positions are bounded. -/
theorem exists_abs_cutPosition_le : ∃ R, ∀ q i, |cutPosition q i| ≤ R := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-2 : ℝ) 2) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨R, hR⟩ := (hK.image contDiff_offsetPosition.continuous).isBounded.exists_norm_le
  refine ⟨R, fun q i => (norm_le_pi_norm (cutPosition q) i).trans (hR _ ⟨gapVector q, ?_, rfl⟩)⟩
  intro i _
  have := abs_le.1 (abs_sub_round (q i / 4))
  constructor <;> (rw [gapVector, gapOffset]; linarith)

/-- Away from the beads the position does not see the height, and the collapse keeps it. -/
theorem eventually_height {q : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (q 2) ^ 2) (s : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, cutPosition (q + t • Pi.single 2 1) = cutPosition q ∧
      regionCollapse s (q + t • Pi.single 2 1) = regionCollapse s q + t • Pi.single 2 1 := by
  have hc : Continuous fun t : ℝ => gapOffset (q 2 + t) ^ 2 :=
    continuous_gapOffset_sq.comp (continuous_const.add continuous_id)
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (show 9 / 16 < gapOffset (q 2 + 0) ^ 2 by
    rwa [add_zero]))] with t ht
  have e₀ : (q + t • Pi.single 2 1 : Fin 3 → ℝ) 0 = q 0 := by simp
  have e₁ : (q + t • Pi.single 2 1 : Fin 3 → ℝ) 1 = q 1 := by simp
  have e₂ : (q + t • Pi.single 2 1 : Fin 3 → ℝ) 2 = q 2 + t := by simp
  refine ⟨offsetPosition_eq_of_height (by rw [gapVector, gapVector, e₀])
    (by rw [gapVector, gapVector, e₁]) (by rw [gapVector, e₂]; exact ht.le) h.le, ?_⟩
  have hw : coreWeight (gapOffset (q 2 + t) ^ 2) = 0 := coreWeight_of_le (by linarith)
  have hw' : coreWeight (gapOffset (q 2) ^ 2) = 0 := coreWeight_of_le (by linarith)
  rw [regionCollapse, regionCollapse, coreDisplacement, coreDisplacement, e₀, e₁, e₂, hw, hw',
    zero_mul, zero_mul, add_sub_right_comm]

/-- Away from the beads the position does not change with the height. -/
theorem fderiv_cutPosition_height {q : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (q 2) ^ 2) :
    fderiv ℝ cutPosition q (Pi.single 2 1) = 0 :=
  fderiv_apply_eq_of_hasDerivAt_line (contDiff_cutPosition.differentiable (by simp) q)
    ((hasDerivAt_const 0 (cutPosition q)).congr_of_eventuallyEq
      ((eventually_height h 0).mono fun _ ht => ht.1))

/-- Away from the beads the collapse keeps the vector of the height. -/
theorem fderiv_regionCollapse_height {q : Fin 3 → ℝ} (h : 9 / 16 < gapOffset (q 2) ^ 2) (s : ℝ) :
    fderiv ℝ (regionCollapse s) q (Pi.single 2 1) = Pi.single 2 1 := by
  refine fderiv_apply_eq_of_hasDerivAt_line (((contDiff_regionCollapse.comp
    (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) q)
    (HasDerivAt.congr_of_eventuallyEq ?_ ((eventually_height h s).mono fun _ ht => ht.2))
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 2 1 : Fin 3 → ℝ)).const_add
    (regionCollapse s q)

/-- The offset of the height does not grow under the collapse. -/
theorem gapOffset_regionCollapse_le {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (q : Fin 3 → ℝ) :
    gapOffset (regionCollapse s q 2) ^ 2 ≤ gapOffset (q 2) ^ 2 := by
  have h := congrFun (gapVector_regionCollapse h₀ h₁ q) 2
  obtain ⟨w₀, w₁⟩ := coreWeight_mem (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2)
  obtain ⟨v₀, v₁⟩ := coreWeight_mem (gapOffset (q 2) ^ 2)
  change gapOffset (regionCollapse s q 2) = (1 - s * coreWeight (gapOffset (q 0) ^ 2 +
    gapOffset (q 1) ^ 2) * coreWeight (gapOffset (q 2) ^ 2)) * gapOffset (q 2) at h
  rw [h, mul_pow]
  have h₂ : 0 ≤ s * coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) *
    coreWeight (gapOffset (q 2) ^ 2) := mul_nonneg (mul_nonneg h₀ w₀) v₀
  have h₃ : s * coreWeight (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2) *
    coreWeight (gapOffset (q 2) ^ 2) ≤ 1 := mul_le_one₀ (mul_le_one₀ h₁ w₀ w₁) v₀ v₁
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith) (by linarith))

end Supplements
