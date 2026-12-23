/-
A further point at the scale between a cluster and a larger one.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.ScaleFactor

/-!
# A further point between two scales

Let `S ⊆ T` be clusters of `m` points.  The position of a further point relative to a point of `S`,
in a smooth chart and in units of the scale of `T`, is a smooth function on the compactified
configurations of `m + 1` points where the new point is not far from `T`.  It is the product of the
scale of `S` with the new point relative to `T` with the new point, and a function that does not
vanish where the new point is not close to `S`.

## Main definitions

* `QuantisationTheory.BVBFV.withLast`: a cluster with the last point.
* `QuantisationTheory.BVBFV.newDirection`: the function that does not vanish.
* `QuantisationTheory.BVBFV.newPosition`: the relative position.

## Main results

* `QuantisationTheory.BVBFV.scaleRatio_comp_castSucc`
* `QuantisationTheory.BVBFV.newPosition_blowupMap`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ}

/-- The cluster `S` with the last point. -/
def withLast (S : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (S.image Fin.castSucc)

/-- The scale of `o` relative to `o` with the last point. -/
def oldUnit (o : Option (Finset (Fin m))) (z : BlowupSpace D (m + 1)) : ℝ :=
  o.elim 1 fun T => scaleRatio (some (withLast T)) (T.image Fin.castSucc) z

theorem image_castSucc_subset_withLast (S : Finset (Fin m)) :
    S.image Fin.castSucc ⊆ withLast S := Finset.subset_insert _ _

theorem card_image_castSucc (S : Finset (Fin m)) : (S.image Fin.castSucc).card = S.card :=
  Finset.card_image_of_injective _ (Fin.castSucc_injective m)

theorem card_lt_card_withLast (S : Finset (Fin m)) : S.card < (withLast S).card := by
  rw [withLast, Finset.card_insert_of_notMem (by simp [(Fin.castSucc_lt_last _).ne]),
    card_image_castSucc]
  exact Nat.lt_succ_self _

theorem withLast_subset {S T : Finset (Fin m)} (h : S ⊆ T) : withLast S ⊆ withLast T :=
  Finset.insert_subset_insert _ (Finset.image_subset_image h)

variable {o : Option (Finset (Fin m))} {S : Finset (Fin m)}

theorem withLast_subset_of_mem (ho : ∀ T ∈ o, S ⊆ T) : ∀ T ∈ o.map withLast, withLast S ⊆ T :=
  fun T hT => by
    obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hT
    exact withLast_subset (ho U hU)

theorem oldUnit_blowupMap (ho : ∀ T ∈ o, 1 < T.card) {x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)}
    (hx : Injective x) : oldUnit o (blowupMap x) =
      unitScale o (x ∘ Fin.castSucc) / unitScale (o.map withLast) x := by
  rcases o with _ | T
  · exact (div_one 1).symm
  · have hT : 1 < T.card := ho T rfl
    refine (scaleRatio_blowupMap (o := some (withLast T)) (by rwa [card_image_castSucc]) ?_
      hx).trans ?_
    · rintro _ ⟨⟩
      exact image_castSucc_subset_withLast T
    · show _ = clusterScale (x ∘ Fin.castSucc) T / _
      rw [clusterScale_comp (Fin.castSucc_injective m), Finset.map_eq_image]
      rfl

theorem oldUnit_blowupMap_pos (ho : ∀ T ∈ o, 1 < T.card)
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    0 < oldUnit o (blowupMap x) := by
  rw [oldUnit_blowupMap ho hx]
  refine div_pos (unitScale_pos ho (hx.comp (Fin.castSucc_injective m)))
    (unitScale_pos (fun T hT => ?_) hx)
  obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hT
  exact (ho U hU).trans (card_lt_card_withLast U)

/-- **The relative scale of the first points** is the one with the last point times a function. -/
theorem scaleRatio_comp_castSucc (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T)
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)} (hx : Injective x) :
    scaleRatio o S (blowupMap (x ∘ Fin.castSucc)) =
      scaleRatio (o.map withLast) (withLast S) (blowupMap x) *
        (scaleRatio (some (withLast S)) (S.image Fin.castSucc) (blowupMap x) /
          oldUnit o (blowupMap x)) := by
  have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
  have ho1 : ∀ T ∈ o, 1 < T.card := fun T hT => hS.trans_le (Finset.card_le_card (ho T hT))
  have ho' := withLast_subset_of_mem ho
  have hx' : Injective (x ∘ Fin.castSucc) := hx.comp (Fin.castSucc_injective m)
  rw [scaleRatio_blowupMap hS ho hx', scaleRatio_blowupMap hS' ho' hx, oldUnit_blowupMap ho1 hx,
    scaleRatio_blowupMap (o := some (withLast S)) (by rwa [card_image_castSucc]) (by
      rintro _ ⟨⟩
      exact image_castSucc_subset_withLast S) hx, clusterScale_comp (Fin.castSucc_injective m),
    Finset.map_eq_image]
  have h1 := (clusterScale_pos hS' hx).ne'
  have h2 := (unitScale_pos ho1 hx').ne'
  have h3 := (unitScale_pos (o := o.map withLast) (fun T hT =>
    hS'.trans_le (Finset.card_le_card (ho' T hT))) hx).ne'
  show clusterScale x (S.image Fin.castSucc) / _ = _ / _ * (_ / clusterScale x (withLast S) / _)
  field_simp

variable (H : EuclideanSpace ℝ (Fin D) × ℝ × EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n))
  (K : ℝ) (s : Fin m)

/-- The position of the last point relative to the point `s` in units of the scale of `S` with the
last point, in a chart whose relative positions are given by `H`. -/
def newDisplacement (S : Finset (Fin m)) (z : BlowupSpace D (m + 1)) : EuclideanSpace ℝ (Fin n) :=
  H (z.1 s.castSucc, scaleRatio none (withLast S) z,
    z.2 (withLast S) (Fin.last m) - z.2 (withLast S) s.castSucc)

/-- A multiple of it that is finite where the last point is not far from `o`. -/
def newDirection (o : Option (Finset (Fin m))) (S : Finset (Fin m)) (z : BlowupSpace D (m + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  (K / oldUnit o z) • newDisplacement H s S z

/-- The position of the last point relative to the point `s`, in units of the scale of `o`. -/
def newPosition (o : Option (Finset (Fin m))) (S : Finset (Fin m)) (z : BlowupSpace D (m + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  scaleRatio (o.map withLast) (withLast S) z • newDirection H K s o S z

theorem contDiff_oldUnit (o : Option (Finset (Fin m))) : ContDiff ℝ ∞ (oldUnit (D := D) o) := by
  rcases o with _ | T
  · exact contDiff_const
  · exact contDiff_scaleRatio _ _

variable {H s}

theorem contDiff_newDisplacement (hH : ContDiff ℝ ∞ H) (S : Finset (Fin m)) :
    ContDiff ℝ ∞ (newDisplacement H s S) :=
  hH.comp ((show ContDiff ℝ ∞ fun z : BlowupSpace D (m + 1) => z.1 s.castSucc by fun_prop).prodMk
    ((contDiff_scaleRatio none _).prodMk (by fun_prop)))

theorem contDiffAt_newDirection (hH : ContDiff ℝ ∞ H) {z : BlowupSpace D (m + 1)}
    (hz : oldUnit o z ≠ 0) : ContDiffAt ℝ ∞ (newDirection H K s o S) z :=
  (contDiffAt_const.div (contDiff_oldUnit o).contDiffAt hz).smul
    (contDiff_newDisplacement hH S).contDiffAt

theorem contDiffAt_newPosition (hH : ContDiff ℝ ∞ H) {z : BlowupSpace D (m + 1)}
    (hz : oldUnit o z ≠ 0) : ContDiffAt ℝ ∞ (newPosition H K s o S) z :=
  (contDiff_scaleRatio _ _).contDiffAt.smul (contDiffAt_newDirection K hH hz)

/-- The position relative to `s` in units of the scale of `S` with the last point. -/
theorem newDisplacement_blowupMap {P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin D))}
    (hP : ∀ e t v, e ∈ O → e + t • v ∈ O → P (e + t • v) = P e + t • H (e, t, v))
    (hs : s ∈ S) {x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)} (hx : Injective x)
    (hxs : x s.castSucc ∈ O) (hxl : x (Fin.last m) ∈ O) :
    clusterScale x (withLast S) • newDisplacement H s S (blowupMap x) =
      P (x (Fin.last m)) - P (x s.castSucc) := by
  have hS' : 1 < (withLast S).card :=
    (Nat.succ_le_of_lt (Finset.card_pos.2 ⟨s, hs⟩)).trans_lt (card_lt_card_withLast S)
  have h := add_smul_sub_blowupMap_snd hx hS' (l := s.castSucc) (i := Fin.last m)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)) (Finset.mem_insert_self _ _)
  have h' := hP (x s.castSucc) (clusterScale x (withLast S)) _ hxs (by rw [h]; exact hxl)
  rw [h] at h'
  rw [h', newDisplacement, show scaleRatio none (withLast S) (blowupMap x) = _ from
    clusterPairing_blowupMap hx hS', add_sub_cancel_left]
  rfl

/-- **The position of the last point** relative to `s`. -/
theorem newPosition_blowupMap {P : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin n)}
    {O : Set (EuclideanSpace ℝ (Fin D))}
    (hP : ∀ e t v, e ∈ O → e + t • v ∈ O → P (e + t • v) = P e + t • H (e, t, v))
    (hs : s ∈ S) (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T)
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin D)} (hx : Injective x)
    (hxs : x s.castSucc ∈ O) (hxl : x (Fin.last m) ∈ O) :
    newPosition H K s o S (blowupMap x) =
      (K / unitScale o (x ∘ Fin.castSucc)) • (P (x (Fin.last m)) - P (x s.castSucc)) := by
  have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
  have ho1 : ∀ T ∈ o, 1 < T.card := fun T hT => hS.trans_le (Finset.card_le_card (ho T hT))
  have ho' := withLast_subset_of_mem ho
  have h2 := (unitScale_pos ho1 (hx.comp (Fin.castSucc_injective m))).ne'
  have h3 := (unitScale_pos (o := o.map withLast) (fun T hT =>
    hS'.trans_le (Finset.card_le_card (ho' T hT))) hx).ne'
  rw [← newDisplacement_blowupMap hP hs hx hxs hxl, newPosition, newDirection,
    scaleRatio_blowupMap hS' ho' hx, oldUnit_blowupMap ho1 hx, smul_smul, smul_smul]
  congr 1
  field_simp

/-- Where the relative scale of a cluster vanishes the normalised positions agree on it. -/
theorem eq_of_scaleRatio_nonpos {z : BlowupSpace D m} (hz : IsBlowupLimit z) {U W : Finset (Fin m)}
    (hW : 1 < W.card) (hWU : W ⊆ U) (h : scaleRatio (some U) W z ≤ 0) {i j : Fin m} (hi : i ∈ W)
    (hj : j ∈ W) : z.2 U i = z.2 U j := by
  obtain ⟨h0, hc⟩ := hz.nested W U hW hWU
  rw [← sub_eq_zero, ← centredPositions_sub _ hi hj, hc, hc,
    show clusterPairing (z.2 U) (z.2 W) W = 0 from le_antisymm h h0, zero_smul, zero_smul, sub_zero]

variable {K} in
/-- **The last point is between the two scales**: if its relative position is bounded by the unit,
not much smaller than `S` and than its normalised position, it does not vanish at limits of
configurations, and neither does the relative unit. -/
theorem newDisplacement_ne_zero {z : BlowupSpace D (m + 1)} (hz : IsBlowupLimit z) (hs : s ∈ S)
    (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T) {C : ℝ} (hK : 0 < K)
    (h₁ : scaleRatio (some (withLast S)) (S.image Fin.castSucc) z ≤ C * ‖newDisplacement H s S z‖)
    (h₂ : ‖z.2 (withLast S) (Fin.last m) - z.2 (withLast S) s.castSucc‖ ≤
      C * ‖newDisplacement H s S z‖)
    (h₃ : scaleRatio (o.map withLast) (withLast S) z * (K * ‖newDisplacement H s S z‖) ≤
      oldUnit o z) :
    newDisplacement H s S z ≠ 0 ∧ oldUnit o z ≠ 0 := by
  have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
  have hsS : s.castSucc ∈ S.image Fin.castSucc := Finset.mem_image_of_mem _ hs
  have hne : newDisplacement H s S z ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero] at h₁ h₂
    obtain ⟨i, hi, j, hj, hij⟩ := hz.exists_ne hS'
    have key : ∀ l ∈ withLast S, z.2 (withLast S) l = z.2 (withLast S) s.castSucc := fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact sub_eq_zero.1 (norm_le_zero_iff.1 h₂)
      · exact eq_of_scaleRatio_nonpos hz (by rwa [card_image_castSucc])
          (image_castSucc_subset_withLast S) h₁ hl hsS
    exact hij ((key i hi).trans (key j hj).symm)
  refine ⟨hne, fun h0 => ?_⟩
  rcases o with _ | T
  · exact one_ne_zero h0
  · have hST : S ⊆ T := ho T rfl
    have hT' : 1 < (withLast T).card :=
      (hS.trans_le (Finset.card_le_card hST)).trans (card_lt_card_withLast T)
    have h4 : scaleRatio (some (withLast T)) (withLast S) z ≤ 0 := by
      rw [h0] at h₃
      exact nonpos_of_mul_nonpos_left h₃ (mul_pos hK (norm_pos_iff.2 hne))
    obtain ⟨i, hi, j, hj, hij⟩ := hz.exists_ne hT'
    have key : ∀ l ∈ withLast T, z.2 (withLast T) l = z.2 (withLast T) s.castSucc := fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact eq_of_scaleRatio_nonpos hz hS' (withLast_subset hST) h4 (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem hsS)
      · exact eq_of_scaleRatio_nonpos hz (by
          rw [card_image_castSucc]
          exact hS.trans_le (Finset.card_le_card hST)) (image_castSucc_subset_withLast T)
          (le_of_eq h0) hl (Finset.mem_image_of_mem _ (hST hs))
    exact hij ((key i hi).trans (key j hj).symm)

end QuantisationTheory.BVBFV

end
