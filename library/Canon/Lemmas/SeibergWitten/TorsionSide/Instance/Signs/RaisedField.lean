/-
Outward fields read from a greater height.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.GlueParity

/-!
# Outward fields read from a greater height

An outward field read from a greater height has the same sign in every closing, once parities are
constant along segments.  This is the first step towards signs of fillings and gluings.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.OutwardField.raise`: the field, from a greater height.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Closing.fieldSign_raise`: it has the same sign.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The segment from a vector to itself is constant. -/
private theorem segment_self {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V) (s : ℝ) :
    (1 - s) • a + s • a = a := by
  rw [← add_smul, sub_add_cancel, one_smul]

namespace TorusManifold

variable {M : TorusManifold}

/-- The same field, read from a greater height. -/
def OutwardField.raise (Q : M.OutwardField) (b : ℝ) (h : Q.bound ≤ b) : M.OutwardField :=
  { Q with bound := b, apply_torusEnd := fun i p hp => Q.apply_torusEnd i p (h.trans hp) }

namespace Closing

variable (κ : M.Closing) (Q : M.OutwardField)

/-- A solid torus meets the image of the piece off its core. -/
theorem tube_eq_incl {i : Fin M.numEnds} {q : Circle × ℂ} {y : M.carrier}
    (h : κ.tubes.tube i q = κ.incl y) :
    ∃ a, y = M.torusEnd i (a, -Real.log ‖q.2‖) ∧ q.2 ≠ 0 := by
  have hq : q.2 ≠ 0 := fun h0 =>
    κ.range_incl.le (mem_range_self y) (h ▸ (κ.tubes.tube_mem_coreSet_iff i q).2 h0)
  obtain ⟨⟨b, t⟩, rfl⟩ := range_coreCoordinates.ge hq
  obtain ⟨a, rfl⟩ := (κ.coord i).surjective b
  refine ⟨a, κ.isOpenEmbedding_incl.injective ?_, hq⟩
  rw [norm_snd_coreCoordinates, Real.log_exp, neg_neg]
  exact h.symm.trans (κ.incl_torusEnd i (a, t)).symm

/-- On the image of the piece, away from the cores, the field of a closing is the image of the
field. -/
theorem capField_incl {y : M.carrier}
    (h : ∀ i q, κ.tubes.tube i q = κ.incl y → (capBump Q).rOut ≤ ‖q.2‖) :
    κ.capField Q (κ.incl y) = mfderiv (𝓡 3) (𝓡 3) κ.incl y (Q.toFun y) := by
  have h0 : ∑ i, pushFieldZero (I := 𝓡 3) (κ.tubes.tube i) (coreField (capBump Q)) (κ.incl y) =
      0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : κ.incl y ∈ range (κ.tubes.tube i)
    · obtain ⟨q, hq⟩ := hi
      rw [← hq, pushFieldZero_apply (κ.tubes.isOpenEmbedding_tube i).injective]
      have := h i q hq
      simp [coreField, (capBump Q).zero_of_le_dist (by rwa [dist_zero_right])]
      exact map_zero _
    · exact pushFieldZero_of_notMem_range _ hi
  rw [capField, h0, add_zero, pushFieldZero_apply κ.isOpenEmbedding_incl.injective]

/-- Near a core the field of a closing in the coordinates of the solid torus. -/
theorem capField_tube (i : Fin M.numEnds) {q : Circle × ℂ}
    (hq : ‖q.2‖ < Real.exp (-Q.bound)) :
    κ.capField Q (κ.tubes.tube i q) = mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q
      (((0, -q.2) : EuclideanSpace ℝ (Fin 1) × ℂ) +
        @id (EuclideanSpace ℝ (Fin 1) × ℂ) (coreField (capBump Q) q)) := by
  rw [capField, κ.sum_coreField_eq_single Q i q, κ.pushFieldZero_tube Q i hq]
  exact (map_add (mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q) _ _).symm

/-- The parities of the field from two heights agree when parities are constant along segments. -/
theorem fieldSign_raise
    (hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X')
    (b : ℝ) (hb : Q.bound ≤ b) : κ.fieldSign (Q.raise b hb) = κ.fieldSign Q := by
  rw [fieldSign, fieldSign, hseg _ _ (κ.contMDiff_capField Q)
    (κ.contMDiff_capField (Q.raise b hb)) fun s x => ?_]
  by_cases h : ∃ i q, ‖q.2‖ < Real.exp (-b) ∧ κ.tubes.tube i q = x
  · obtain ⟨i, q, hq, rfl⟩ := h
    have hq' : ‖q.2‖ < Real.exp (-Q.bound) := hq.trans_le (Real.exp_le_exp.2 (neg_le_neg hb))
    rw [κ.capField_tube Q i hq', κ.capField_tube (Q.raise b hb) i hq]
    set D := mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q
    intro h0
    have hinj : Injective D :=
      ((κ.tubes.isLocalDiffeomorph_tube i q).mfderivToContinuousLinearEquiv (by simp)).injective
    let u : EuclideanSpace ℝ (Fin 1) × ℂ := (0, -q.2)
    let v : EuclideanSpace ℝ (Fin 1) × ℂ := coreField (capBump Q) q
    let w : EuclideanSpace ℝ (Fin 1) × ℂ := coreField (capBump (Q.raise b hb)) q
    have h1 : (1 - s) • (u + v) + s • (u + w) = 0 := hinj
      (((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _) (map_smul D _ _))).trans
        (h0.trans (map_zero D).symm))
    have hz : q.2 = 0 := by
      have h2 := congrArg Prod.snd h1
      simp only [u, v, w, coreField, Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h2
      have h3 : (1 - s) • (-q.2) + s • (-q.2) = 0 := by simpa using h2
      rwa [← add_smul, sub_add_cancel, one_smul, neg_eq_zero] at h3
    have h2 := congrArg Prod.fst h1
    simp only [u, v, w, coreField, hz, Prod.fst_add, Prod.smul_fst, Prod.fst_zero,
      (capBump Q).one_of_mem_closedBall (Metric.mem_closedBall_self (capBump Q).rIn_pos.le),
      (capBump (Q.raise b hb)).one_of_mem_closedBall
        (Metric.mem_closedBall_self (capBump (Q.raise b hb)).rIn_pos.le), one_smul] at h2
    rw [← add_smul, sub_add_cancel, one_smul] at h2
    exact circleDirection_ne_zero q.1 ((zero_add _).symm.trans h2)
  by_cases hx : x ∈ range κ.incl
  · obtain ⟨y, rfl⟩ := hx
    by_cases hQ : ∀ i q, κ.tubes.tube i q = κ.incl y → (capBump Q).rOut ≤ ‖q.2‖
    · rw [κ.capField_incl Q hQ, κ.capField_incl (Q.raise b hb) fun i q hq =>
        le_trans (by
          show Real.exp (-b) / 2 ≤ Real.exp (-Q.bound) / 2
          linarith [Real.exp_le_exp.2 (neg_le_neg hb)]) (hQ i q hq)]
      intro h0
      refine Q.ne_zero y (((κ.isLocalDiffeomorph_incl y).mfderivToContinuousLinearEquiv
        (by simp)).injective (Eq.trans ?_ (map_zero _).symm))
      exact (segment_self _ s).symm.trans h0
    · push Not at hQ
      obtain ⟨i, q, hqy, hlt⟩ := hQ
      have hq' : ‖q.2‖ < Real.exp (-Q.bound) := hlt.trans (by
        show Real.exp (-Q.bound) / 2 < Real.exp (-Q.bound)
        linarith [Real.exp_pos (-Q.bound)])
      obtain ⟨a, rfl, hq0⟩ := κ.tube_eq_incl hqy
      have hb' : (capBump (Q.raise b hb)).rOut ≤ dist q.2 0 := by
        have : Real.exp (-b) ≤ ‖q.2‖ := le_of_not_gt fun hq => h ⟨i, q, hq, hqy⟩
        show Real.exp (-b) / 2 ≤ _
        rw [dist_zero_right]
        linarith [Real.exp_pos (-b)]
      rw [← hqy, κ.capField_tube Q i hq', capField,
        κ.sum_coreField_eq_single (Q.raise b hb) i q]
      have hw : pushFieldZero κ.incl (Q.raise b hb).toFun (κ.tubes.tube i q) =
          mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q
            ((0, -q.2) : EuclideanSpace ℝ (Fin 1) × ℂ) := κ.pushFieldZero_tube Q i hq'
      rw [hw]
      set D := mfderiv tubeModel (𝓡 3) (κ.tubes.tube i) q
      intro h0
      have hinj : Injective D :=
        ((κ.tubes.isLocalDiffeomorph_tube i q).mfderivToContinuousLinearEquiv (by simp)).injective
      let u : EuclideanSpace ℝ (Fin 1) × ℂ := (0, -q.2)
      let v : EuclideanSpace ℝ (Fin 1) × ℂ := coreField (capBump Q) q
      let w : EuclideanSpace ℝ (Fin 1) × ℂ := coreField (capBump (Q.raise b hb)) q
      have h1 : (1 - s) • (u + v) + s • (u + w) = 0 := hinj
        (((map_add D _ _).trans (congrArg₂ (· + ·) (map_smul D _ _)
          ((map_smul D _ _).trans (congrArg (s • ·) (map_add D _ _))))).trans
          (h0.trans (map_zero D).symm))
      refine hq0 ?_
      have h2 := congrArg Prod.snd h1
      simp only [u, v, w, coreField, Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h2
      have h3 : (1 - s) • (-q.2) + s • (-q.2) = 0 := by simpa using h2
      rwa [← add_smul, sub_add_cancel, one_smul, neg_eq_zero] at h3
  · rw [κ.range_incl, notMem_compl_iff] at hx
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact absurd ⟨i, q, by simp [show q.2 = 0 from hq, Real.exp_pos], rfl⟩ h

end Closing

end TorusManifold

end SeibergWitten.TorsionSide

end
