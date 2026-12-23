/-
The sign of a zero on the solid torus of a filling.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CappingLeaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusSign
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.ReversedCore
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.FillingCoreField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.FillingLocality
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.Proofs.ZeroSignChange
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.SignRules

/-!
# The signs on the solid torus of a filling

Narrowed to a turn around the core, the field glued from outward fields of a filled manifold and
of its solid torus changes only inside the solid torus when the second field changes, so the
product of the signs of a closing against two glued fields is that against the two fields of the
solid torus.  Glued to the field which runs along the core near it, it is joined to the field
completed along the core when the sense is that of the core, and to the reversed one otherwise.
As reversing the core reverses parities, every zero of the datum of coordinates of the solid
torus has against the chosen field minus the turn of the coordinates about the core times the
signs of the gluing and of the filling.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.chosenSign_capData`: the sign of a zero.
* `SeibergWitten.TorsionSide.Comparison.hasCapSigns_chosenSign`: the signs on all solid tori.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold Bundle

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

open TorusManifold

/-- A vector is zero only if its radial and its turning part are. -/
private theorem radial_add_turn_ne_zero {w : ℂ} (hw : w ≠ 0) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    a • -w + b • (Complex.I * w) ≠ 0 := fun h0 => by
  have h1 : ((-a : ℝ) + b * Complex.I : ℂ) * w = 0 := by
    rw [← h0, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have h2 := (mul_eq_zero.1 h1).resolve_right hw
  have ha : a = 0 := by simpa using congrArg Complex.re h2
  have hb : b = 0 := by simpa using congrArg Complex.im h2
  exact h.elim (· ha) (· hb)

/-- A combination of two images with a part which is not zero. -/
private theorem combination_image_ne_zero {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {S : Circle × ℂ → W}
    (hS : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ S) {q : Circle × ℂ}
    {u v : EuclideanSpace ℝ (Fin 3)} {a a' : ℝ} {z z' : ℂ} (hu : u = coreImage S q a z)
    (hv : v = coreImage S q a' z') {s : ℝ}
    (h : (1 - s) * a + s * a' ≠ 0 ∨ (1 - s) • z + s • z' ≠ 0) : (1 - s) • u + s • v ≠ 0 := by
  rw [hu, hv, coreImage_combination]
  exact coreImage_ne_zero hS q h

/-- The weight of the turn around the core: positive strictly between two radii. -/
private def turnWeight (w : ℂ) : ℝ :=
  Real.smoothTransition (Complex.normSq w - Real.exp (-(3 / 2))) *
    Real.smoothTransition (Real.exp (3 / 2) - Complex.normSq w)

private theorem contDiff_turnWeight : ContDiff ℝ ∞ turnWeight :=
  (Real.smoothTransition.contDiff.comp (SolidTorus.contDiff_normSq.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub SolidTorus.contDiff_normSq))

private theorem normSq_eq_exp {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : t = -Real.log ‖w‖) :
    Complex.normSq w = Real.exp (-(2 * t)) := by
  rw [Complex.normSq_eq_norm_sq, ht, mul_neg, neg_neg, two_mul, Real.exp_add,
    Real.exp_log (norm_pos_iff.2 hw), sq]

/-- It vanishes outside the heights below three quarters. -/
private theorem turnWeight_eq_zero {w : ℂ}
    (h : ‖w‖ ≤ Real.exp (-(3 / 4)) ∨ Real.exp (3 / 4) ≤ ‖w‖) : turnWeight w = 0 := by
  have he : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x * Real.exp x := fun x => by
    rw [← Real.exp_add, two_mul]
  rcases h with h | h
  · refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
    rw [Complex.normSq_eq_norm_sq, show -(3 / 2 : ℝ) = 2 * -(3 / 4) by norm_num, he, sub_nonpos,
      sq]
    exact mul_self_le_mul_self (norm_nonneg w) h
  · refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
    rw [Complex.normSq_eq_norm_sq, show (3 / 2 : ℝ) = 2 * (3 / 4) by norm_num, he, sub_nonpos, sq]
    exact mul_self_le_mul_self (Real.exp_pos _).le h

/-- It is positive at the heights below three quarters. -/
private theorem turnWeight_pos {w : ℂ} (hw : w ≠ 0) {t : ℝ} (ht : t = -Real.log ‖w‖)
    (h : |t| < 3 / 4) : 0 < turnWeight w := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  refine mul_pos (Real.smoothTransition.pos_of_pos ?_) (Real.smoothTransition.pos_of_pos ?_) <;>
    rw [sub_pos, normSq_eq_exp hw ht, Real.exp_lt_exp] <;> linarith

/-- The turn around the core. -/
private def meridianTurn (k : ℝ) (q : Circle × ℂ) : TangentSpace tubeModel q :=
  ((0, (turnWeight q.2 * k) • (Complex.I * q.2)) : EuclideanSpace ℝ (Fin 1) × ℂ)

private theorem contMDiff_meridianTurn (k : ℝ) :
    ContMDiff tubeModel tubeModel.tangent ∞
      fun q => (⟨q, meridianTurn k q⟩ : TangentBundle tubeModel (Circle × ℂ)) := by
  have h2 : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ)).tangent ∞ fun w : ℂ =>
      (⟨w, (turnWeight w * k) • (Complex.I * w)⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    contMDiff_vectorSpace_iff_contDiff.2
      ((contDiff_turnWeight.mul contDiff_const).smul (contDiff_const.mul contDiff_id))
  exact contMDiff_equivTangentBundleProd_symm.comp
    (((contMDiff_zeroSection ℝ (TangentSpace (𝓡 1))).comp contMDiff_fst).prodMk
      (h2.comp contMDiff_snd))

private theorem mfderiv_meridianTurn {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W] {S : Circle × ℂ → W} (k : ℝ) (q : Circle × ℂ) :
    (mfderiv tubeModel (𝓡 3) S q (meridianTurn k q) : EuclideanSpace ℝ (Fin 3)) =
      coreImage S q 0 ((turnWeight q.2 * k) • (Complex.I * q.2)) :=
  congrArg (mfderiv tubeModel (𝓡 3) S q) (Prod.ext (zero_smul ℝ _).symm rfl)

namespace TorusFilling

variable {E M : TorusManifold} (f : TorusFilling E M) (hf : f.IsSlopeStandard)

/-- The gluing of the solid torus. -/
private abbrev torusGluing : TorusGluing E f.solidPiece M :=
  (f.fillingTorus hf.isLinear).gluing

/-- The middle of the solid torus, where the glued field turns. -/
private def middle : Set M.carrier :=
  f.solidTorus '' {q | Real.exp (-1) ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ Real.exp 1}

/-- The glued field, turning around the core only, as a function. -/
private def turnedFun (k : ℝ) (Q : E.OutwardField) (R : f.solidPiece.OutwardField) : M.Field :=
  fun y => (f.torusGluing hf).sidePart Q y + (f.torusGluing hf).symm.sidePart R y +
    pushFieldZero f.solidTorus (meridianTurn k) y

private theorem pushFieldZero_meridianTurn {k : ℝ} {y : M.carrier} (hy : y ∉ f.middle) :
    pushFieldZero (I := 𝓡 3) f.solidTorus (meridianTurn k) y = 0 := by
  by_cases hr : y ∈ range f.solidTorus
  · obtain ⟨q, rfl⟩ := hr
    have hq : turnWeight q.2 = 0 := turnWeight_eq_zero <| by
      by_contra h
      push Not at h
      exact hy ⟨q, ⟨((Real.exp_le_exp.2 (by norm_num)).trans h.1.le),
        h.2.le.trans (Real.exp_le_exp.2 (by norm_num))⟩, rfl⟩
    rw [pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective]
    refine (mfderiv_meridianTurn k q).trans ?_
    rw [hq, zero_mul, zero_smul, coreImage_zero]
    rfl
  · exact pushFieldZero_of_notMem_range _ hr

/-- The glued and the turned field differ in the middle only. -/
private theorem turnedFun_eq_seamFun (k : ℝ) (Q : E.OutwardField)
    (R : f.solidPiece.OutwardField) {y : M.carrier} (hy : y ∉ f.middle) :
    f.turnedFun hf k Q R y = (f.torusGluing hf).seamFun Q R y := by
  have hseam : (f.torusGluing hf).seamPart y = 0 :=
    (f.torusGluing hf).seamPart_eq_zero fun i p hp => by
      obtain ⟨φ, -, hφ⟩ := hf.isLinear
      by_contra h
      refine hy ⟨coreCoordinates (φ p.1, p.2), ?_, ((hφ p).symm.trans hp)⟩
      rw [mem_ofPred_eq, norm_snd_coreCoordinates, Real.exp_le_exp, Real.exp_le_exp]
      have := abs_lt.1 (not_le.1 h)
      constructor <;> linarith
  rw [turnedFun, TorusGluing.seamFun, f.pushFieldZero_meridianTurn hy, hseam]

private theorem contMDiff_turnedFun (k : ℝ) (Q : E.OutwardField)
    (R : f.solidPiece.OutwardField) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, f.turnedFun hf k Q R y⟩ : TangentBundle (𝓡 3) M.carrier) :=
  (((f.torusGluing hf).contMDiff_sidePart Q).add_section
    ((f.torusGluing hf).symm.contMDiff_sidePart R)).add_section
      (contMDiff_pushFieldZero f.isLocalDiffeomorph_solidTorus
        f.isOpenEmbedding_solidTorus.injective (contMDiff_meridianTurn k)
        (K := (univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) (Real.exp 1))
        (isCompact_univ.prod (isCompact_closedBall _ _)) fun p hp => by
          have hp' : Real.exp 1 < ‖p.2‖ :=
            not_le.1 fun h => hp ⟨trivial, mem_closedBall_zero_iff.2 h⟩
          show ((0, (turnWeight p.2 * k) • (Complex.I * p.2)) : EuclideanSpace ℝ (Fin 1) × ℂ) = 0
          rw [turnWeight_eq_zero (Or.inr ((Real.exp_le_exp.2 (by norm_num)).trans hp'.le)),
            zero_mul, zero_smul]
          rfl)

/-- The weight of the field along the end on the seam. -/
private def seamWeight (t : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - t) - Real.smoothTransition (1 / 2 + t)

private theorem seamWeight_of_le {t : ℝ} (h : t ≤ -(1 / 2)) : seamWeight t = 1 := by
  rw [seamWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

private theorem seamWeight_ne_zero {t : ℝ} (h : 1 / 2 ≤ |t|) : seamWeight t ≠ 0 := by
  rcases le_abs.1 h with h | h
  · rw [seamWeight, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num
  · rw [seamWeight_of_le (by linarith)]
    norm_num

variable {Q : E.OutwardField} {R : f.solidPiece.OutwardField} (hQ : Q.bound ≤ -1)
  (hR : R.bound ≤ -1)

include hQ hR in
/-- The two fields in the middle, for the constants of the filled end. -/
private theorem exists_middle_eq :
    ∃ m k : ℝ, (m ≠ 0 ∨ k ≠ 0) ∧ ∀ (k' : ℝ) (q : Circle × ℂ), Real.exp (-1) ≤ ‖q.2‖ →
      ‖q.2‖ ≤ Real.exp 1 →
      ((f.torusGluing hf).seamFun Q R (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
          coreImage f.solidTorus q (seamBump (-Real.log ‖q.2‖) * m)
            (seamWeight (-Real.log ‖q.2‖) • -q.2 +
              (seamBump (-Real.log ‖q.2‖) * k) • (Complex.I * q.2)) ∧
        (f.turnedFun hf k' Q R (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
          coreImage f.solidTorus q 0 (seamWeight (-Real.log ‖q.2‖) • -q.2 +
            (turnWeight q.2 * k') • (Complex.I * q.2)) := by
  obtain ⟨m, k, hmk, h⟩ := f.exists_mfderiv_coreImage hf
  refine ⟨m, k, hmk, fun k' q h1 h2 => ?_⟩
  obtain ⟨p, hp, ht, he, hd⟩ := h q (norm_pos_iff.1 ((Real.exp_pos _).trans_le h1))
  have hp1 : |p.2| ≤ 1 := by
    have e1 := Real.log_le_log (Real.exp_pos _) h1
    have e2 := Real.log_le_log ((Real.exp_pos _).trans_le h1) h2
    rw [Real.log_exp] at e1 e2
    rw [ht, abs_neg, abs_le]
    exact ⟨e1, e2⟩
  set c : Torus × ℝ → M.carrier := (f.torusGluing hf).seamChart (0 : Fin 1) with hc
  have hcp : c p = f.solidTorus q := hp
  have hseam : ((f.torusGluing hf).seamPart (c p) : EuclideanSpace ℝ (Fin 3)) =
      coreImage f.solidTorus q (seamBump p.2 * m)
        ((seamBump p.2 * k) • (Complex.I * q.2)) := by
    refine ((f.torusGluing hf).seamPart_seamChart (0 : Fin 1) p).trans ?_
    refine ((mfderiv endModel (𝓡 3) c p).map_smul (seamBump p.2) _).trans ?_
    refine (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => seamBump p.2 • v) hd).trans ?_
    refine (coreImage_smul q (seamBump p.2) m (k • (Complex.I * q.2))).symm.trans ?_
    rw [smul_smul]
  have hwhole : ((f.torusGluing hf).seamFun Q R (c p) : EuclideanSpace ℝ (Fin 3)) =
      coreImage f.solidTorus q (seamBump p.2 * m)
        (seamWeight p.2 • -q.2 + (seamBump p.2 * k) • (Complex.I * q.2)) := by
    refine ((f.torusGluing hf).seamFun_seamChart Q R hQ hR (0 : Fin 1) hp1).trans ?_
    refine ((mfderiv endModel (𝓡 3) c p).map_add _ _).trans ?_
    refine (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
      (((mfderiv endModel (𝓡 3) c p).map_smul (seamWeight p.2) _).trans
        (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => seamWeight p.2 • v) he))
      (((f.torusGluing hf).seamPart_seamChart (0 : Fin 1) p).symm.trans hseam)).trans ?_
    refine (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
      (coreImage_smul q (seamWeight p.2) 0 (-q.2)).symm rfl).trans ?_
    rw [← coreImage_add, mul_zero, zero_add]
  rw [← ht]
  refine ⟨hcp ▸ hwhole, ?_⟩
  have hμ : (pushFieldZero (I := 𝓡 3) f.solidTorus (meridianTurn k') (f.solidTorus q) :
      EuclideanSpace ℝ (Fin 3)) = coreImage f.solidTorus q 0
        ((turnWeight q.2 * k') • (Complex.I * q.2)) :=
    (pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective _ q).trans
      (mfderiv_meridianTurn k' q)
  have hsplit : (f.turnedFun hf k' Q R (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
      (f.torusGluing hf).seamFun Q R (f.solidTorus q) -
          (f.torusGluing hf).seamPart (f.solidTorus q) +
        pushFieldZero f.solidTorus (meridianTurn k') (f.solidTorus q) := by
    show (f.torusGluing hf).sidePart Q _ + (f.torusGluing hf).symm.sidePart R _ + _ =
      (f.torusGluing hf).sidePart Q _ + (f.torusGluing hf).symm.sidePart R _ +
        (f.torusGluing hf).seamPart _ - (f.torusGluing hf).seamPart _ + _
    rw [add_sub_cancel_right]
  refine hsplit.trans ((congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
    (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u - v) (hcp ▸ hwhole) (hcp ▸ hseam))
    hμ).trans ?_)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (coreImage _ q _ _),
    ← coreImage_smul, ← coreImage_add, ← coreImage_add]
  congr 1
  · ring
  · module

include hQ hR in
/-- For a suitable sense of the turn the glued and the turned field are joined by fields without
zeros. -/
private theorem exists_turn :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      (1 - s) • (f.torusGluing hf).seamFun Q R y + s • f.turnedFun hf k Q R y ≠ 0 := by
  obtain ⟨m, k, hmk, hmid⟩ := f.exists_middle_eq hf hQ hR
  refine ⟨if 0 ≤ k then 1 else -1, by split_ifs <;> norm_num, fun s hs y => ?_⟩
  set k' : ℝ := if 0 ≤ k then 1 else -1 with hk'
  by_cases hy : y ∈ f.middle
  swap
  · rw [f.turnedFun_eq_seamFun hf k' Q R hy, ← add_smul, sub_add_cancel, one_smul]
    exact (f.torusGluing hf).seamFun_ne_zero Q R hQ hR y
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hy
  obtain ⟨hs1, hs2⟩ := hmid k' q h1 h2
  have hw : q.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)
  set t := -Real.log ‖q.2‖ with ht
  refine combination_image_ne_zero f.isLocalDiffeomorph_solidTorus hs1 hs2 ?_
  by_cases hlam : seamWeight t = 0
  swap
  · refine Or.inr ?_
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, sub_add_cancel, one_smul, smul_smul,
      smul_smul, ← add_smul]
    exact radial_add_turn_ne_zero hw (Or.inl hlam)
  have htl : |t| < 1 / 2 := not_le.1 fun hge => seamWeight_ne_zero hge hlam
  have hb := turnWeight_pos hw ht (htl.trans (by norm_num))
  have hβ : seamBump t = 1 := seamBump.one_of_mem_closedBall (by simpa [seamBump] using htl.le)
  rw [hlam, hβ, one_mul, one_mul, zero_smul, zero_add, zero_add, smul_smul, smul_smul, ← add_smul,
    mul_zero, add_zero]
  rcases eq_or_ne s 1 with rfl | hs'
  · refine Or.inr (smul_ne_zero ?_ (mul_ne_zero Complex.I_ne_zero hw))
    rw [sub_self, zero_mul, zero_add, one_mul]
    refine mul_ne_zero hb.ne' ?_
    simp only [hk']
    split_ifs <;> norm_num
  · have h1s : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne hs.2 hs')
    rcases hmk with hm | hk
    · exact Or.inl (mul_ne_zero h1s.ne' hm)
    · refine Or.inr (smul_ne_zero (fun h0 => ?_) (mul_ne_zero Complex.I_ne_zero hw))
      simp only [hk'] at h0
      split_ifs at h0 with hk0
      · nlinarith [mul_pos h1s (lt_of_le_of_ne hk0 (Ne.symm hk)), mul_nonneg hs.1 hb.le]
      · nlinarith [mul_pos h1s (neg_pos.2 (not_le.1 hk0)), mul_nonneg hs.1 hb.le]

variable {k : ℝ} (hk : k ≠ 0)

include hQ hR hk in
private theorem turnedFun_ne_zero (y : M.carrier) : f.turnedFun hf k Q R y ≠ 0 := by
  by_cases hy : y ∈ f.middle
  swap
  · rw [f.turnedFun_eq_seamFun hf k Q R hy]
    exact (f.torusGluing hf).seamFun_ne_zero Q R hQ hR y
  obtain ⟨q, ⟨h1, h2⟩, rfl⟩ := hy
  obtain ⟨m, k₀, -, hmid⟩ := f.exists_middle_eq hf hQ hR
  have hw : q.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)
  intro h
  refine coreImage_ne_zero f.isLocalDiffeomorph_solidTorus q (Or.inr ?_)
    ((hmid k q h1 h2).2.symm.trans h)
  refine radial_add_turn_ne_zero hw ?_
  by_cases hlam : seamWeight (-Real.log ‖q.2‖) = 0
  · exact Or.inr (mul_ne_zero (turnWeight_pos hw rfl
      ((not_le.1 fun hge => seamWeight_ne_zero hge hlam).trans
        (by norm_num : (1 : ℝ) / 2 < 3 / 4))).ne'
        hk)
  · exact Or.inl hlam

private theorem torusEnd_notMem_middle (j : Fin M.numEnds) (p : Torus × ℝ) :
    M.torusEnd j p ∉ f.middle := by
  rintro ⟨q, -, h⟩
  exact disjoint_left.1 (f.disjoint_solidTorus_torusEnd j) ⟨q, rfl⟩ ⟨p, h.symm⟩

/-- The glued field, turning around the core only. -/
private def turnedField : M.OutwardField where
  toFun := f.turnedFun hf k Q R
  contMDiff := f.contMDiff_turnedFun hf k Q R
  ne_zero := f.turnedFun_ne_zero hf hQ hR hk
  bound := -1
  apply_torusEnd j p hp := by
    rw [f.turnedFun_eq_seamFun hf k Q R (f.torusEnd_notMem_middle j p)]
    exact ((f.torusGluing hf).seamField Q R hQ hR).apply_torusEnd j p ((max_le hQ hR).trans hp)

/-- Deep in the solid torus the turned field is the field of the solid torus. -/
private theorem turnedFun_solidTorus {q : Circle × ℂ} (hq : ‖q.2‖ < Real.exp (-(3 / 4))) :
    (f.turnedFun hf k Q R (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 3) (𝓡 3) f.solidPieceIncl (f.solidPieceMap q)
        (R.toFun (f.solidPieceMap q)) := by
  have hhigh : ∀ p : Torus × ℝ, f.solidPiece.torusEnd ⟨0, Nat.one_pos⟩ p = f.solidPieceMap q →
      p.2 < -(3 / 4) := fun p hp => by
    obtain rfl : awayCoordinates p = q := f.bijective_solidPieceMap.1 hp
    rwa [norm_snd_awayCoordinates, Real.exp_lt_exp] at hq
  have hside : (f.torusGluing hf).sidePart Q (f.solidTorus q) = 0 := by
    by_cases hr : f.solidTorus q ∈ range f.incl
    · obtain ⟨z, hz⟩ := hr
      obtain ⟨i, p, hpz, hpq⟩ := (f.torusGluing hf).exists_seam_of_incl_eq
        (y := z) (z := f.solidPieceMap q) hz
      have := hhigh _ hpq
      rw [← hz, ← hpz]
      refine ((f.torusGluing hf).sidePart_incl₁ Q _).trans ?_
      rw [E.endCutoff_torusEnd, Real.smoothTransition.zero_of_nonpos
        (show 1 / 2 - p.2 ≤ 0 by simp only at this; linarith), zero_smul]
      rfl
    · exact pushFieldZero_of_notMem_range _ hr
  have hcut : f.solidPiece.endCutoff (f.torusGluing hf).symm.slot₁ (f.solidPieceMap q) = 1 := by
    by_cases hr : f.solidPieceMap q ∈ range (f.solidPiece.torusEnd ⟨0, Nat.one_pos⟩)
    · obtain ⟨p, hp⟩ := hr
      have := hhigh p hp
      rw [← hp]
      refine ((f.solidPiece.endCutoff_torusEnd (f.torusGluing hf).symm.slot₁ (0 : Fin 1) p).trans
        ?_)
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · exact f.solidPiece.endCutoff_eq_one _ fun i ⟨p, _, hp⟩ => hr ⟨p, hp⟩
  have hμ : pushFieldZero (I := 𝓡 3) f.solidTorus (meridianTurn k) (f.solidTorus q) = 0 := by
    rw [pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective]
    refine (mfderiv_meridianTurn k q).trans ?_
    rw [turnWeight_eq_zero (Or.inl hq.le), zero_mul, zero_smul, coreImage_zero]
    rfl
  rw [turnedFun, hside, hμ, zero_add, add_zero]
  refine ((f.torusGluing hf).symm.sidePart_incl₁ R (f.solidPieceMap q)).trans ?_
  rw [hcut, one_smul]
  rfl

include hR in
/-- Beyond the middle height the turned field sees of the field of the solid torus only its
direction along the end. -/
private theorem turnedFun_congr {R' : f.solidPiece.OutwardField} (hR' : R'.bound ≤ -1)
    {y : M.carrier}
    (hy : y ∉ f.solidTorus '' (univ ×ˢ Metric.closedBall 0 (Real.exp (-1)))) :
    f.turnedFun hf k Q R y = f.turnedFun hf k Q R' y := by
  have h : (f.torusGluing hf).symm.sidePart R y = (f.torusGluing hf).symm.sidePart R' y := by
    by_cases hr : y ∈ range (f.torusGluing hf).symm.incl₁
    · obtain ⟨x, rfl⟩ := hr
      obtain ⟨q, rfl⟩ := f.bijective_solidPieceMap.2 x
      have hq : Real.exp (-1) < ‖q.2‖ := not_le.1 fun h =>
        hy ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, rfl⟩
      obtain ⟨p, rfl⟩ := range_awayCoordinates.ge
        (norm_pos_iff.1 ((Real.exp_pos _).trans hq) : q.2 ≠ 0)
      rw [norm_snd_awayCoordinates, Real.exp_lt_exp] at hq
      rw [TorusGluing.sidePart_incl₁, TorusGluing.sidePart_incl₁]
      have hp : ∀ (P : f.solidPiece.OutwardField), P.bound ≤ -1 →
          P.toFun (f.solidPieceMap (awayCoordinates p)) =
            mfderiv endModel (𝓡 3) (f.solidPiece.torusEnd ⟨0, Nat.one_pos⟩) p (endDirection p) :=
        fun P hP => P.apply_torusEnd ⟨0, Nat.one_pos⟩ p (hP.trans hq.le)
      rw [hp R hR, hp R' hR']
    · rw [TorusGluing.sidePart, TorusGluing.sidePart, pushFieldZero_of_notMem_range _ hr,
        pushFieldZero_of_notMem_range _ hr]
  rw [turnedFun, turnedFun, h]

include hQ in
/-- The signs against two turned fields are those against the two fields of the solid torus. -/
private theorem fieldSign_turnedField_mul {R' : f.solidPiece.OutwardField} (hR' : R'.bound ≤ -1)
    (κ : M.Closing) (κP : f.solidPiece.Closing) :
    κ.fieldSign (f.turnedField hf hQ hR hk) * κ.fieldSign (f.turnedField hf hQ hR' hk) =
      κP.fieldSign R * κP.fieldSign R' := by
  have hseg : ∀ {Y : TorusManifold} (X X' : Y.Field),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) Y.carrier)) →
      (∀ (s : ℝ) x, (1 - s) • X x + s • X' x ≠ 0) → Y.closedParity X = Y.closedParity X' :=
    fun X X' => closedParity_eq_of_segment X X'
  rw [← κP.fieldSign_raise R hseg (-1) hR, ← κP.fieldSign_raise R' hseg (-1) hR']
  simp only [Closing.fieldSign, mul_mul_mul_comm, Int.units_mul_self, one_mul]
  symm
  set T : Circle × ℂ → κP.space.carrier := κP.incl ∘ f.solidPieceMap with hT
  have hTo : IsOpenMap T :=
    (κP.isOpenEmbedding_incl.comp (f.tubes.isOpenEmbedding_solidLift 0)).isOpenMap
  have hTc : Continuous T := κP.incl.continuous.comp f.solidPieceMap.continuous
  obtain ⟨x₀⟩ : Nonempty f.solidPiece.carrier := ⟨f.solidPieceMap (1, 0)⟩
  let G : κP.space.carrier → κ.space.carrier :=
    extend κP.incl (κ.incl ∘ f.solidPieceIncl) fun _ => κ.incl (f.solidPieceIncl x₀)
  have hG : ∀ y, G (κP.incl y) = κ.incl (f.solidPieceIncl y) := fun y =>
    κP.isOpenEmbedding_incl.injective.extend_apply _ _ y
  have hG' : G ∘ κP.incl = κ.incl ∘ f.solidPieceIncl := funext hG
  have hloc : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (κ.incl ∘ f.solidPieceIncl) y := fun y =>
    IsLocalDiffeomorphAt.comp (𝓡 3) κ.space.carrier (f.isLocalDiffeomorph_solidPieceIncl y)
      (κ.isLocalDiffeomorph_incl _)
  have hGd : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (κP.incl y) := fun y =>
    isLocalDiffeomorphAt_of_comp_right (κP.isLocalDiffeomorph_incl y) (hG'.symm ▸ hloc y)
  refine closedParity_mul_closedParity_eq κP.numEnds_eq κ.numEnds_eq G
    (T '' (univ ×ˢ Metric.ball 0 (Real.exp (-(3 / 4)))))
    (T '' (univ ×ˢ Metric.closedBall 0 (Real.exp (-1))))
    (hTo _ (isOpen_univ.prod Metric.isOpen_ball)) ?_ ?_ ?_
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hTc)
    (image_mono (prod_mono_right
      (Metric.closedBall_subset_ball (Real.exp_lt_exp.2 (by norm_num)))))
    _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    rw [hT, comp_apply, comp_apply, hG, hG] at h
    rw [hT, comp_apply, comp_apply,
      f.isOpenEmbedding_solidPieceIncl.injective (κ.isOpenEmbedding_incl.injective h)]
  · rintro _ ⟨a, -, rfl⟩
    exact hGd _
  · rintro _ ⟨a, -, rfl⟩
    refine Orientation.PreservesAt.of_comp_right (j := κP.incl) (w := f.solidPieceMap a)
      (κP.preserves_incl (f.solidPieceMap a)) ?_
      ((hGd (f.solidPieceMap a)).mdifferentiableAt (by simp))
      ((κP.isLocalDiffeomorph_incl (f.solidPieceMap a)).mdifferentiableAt (by simp))
    rw [hG']
    exact κ.preserves_incl.comp f.preserves_solidPieceIncl
      (κ.isLocalDiffeomorph_incl.mdifferentiable (by simp))
      (f.isLocalDiffeomorph_solidPieceIncl.mdifferentiable (by simp)) _
  · simp [κP.contMDiff_capField, κP.capField_ne_zero]
  · simp [κ.contMDiff_capField, κ.capField_ne_zero]
  · intro x hx
    refine κP.capField_congr ?_ fun y hy => ?_
    · rfl
    obtain ⟨q, rfl⟩ := f.bijective_solidPieceMap.2 y
    have hq : Real.exp (-1) < ‖q.2‖ := not_le.1 fun h =>
      hx ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 h⟩, hy⟩
    obtain ⟨p, rfl⟩ := range_awayCoordinates.ge
      (norm_pos_iff.1 ((Real.exp_pos _).trans hq) : q.2 ≠ 0)
    rw [norm_snd_awayCoordinates, Real.exp_lt_exp] at hq
    exact (R.apply_torusEnd ⟨0, Nat.one_pos⟩ p (hR.trans hq.le)).trans
      (R'.apply_torusEnd ⟨0, Nat.one_pos⟩ p (hR'.trans hq.le)).symm
  · intro x hx
    refine κ.capField_congr ?_ fun y hy => f.turnedFun_congr hf hR hR' fun h => hx ?_
    · rfl
    obtain ⟨q, hq, he⟩ := h
    refine ⟨T q, mem_image_of_mem T hq, ?_⟩
    rw [hT, comp_apply, hG, ← hy, ← he]
    rfl
  · rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    rw [mem_ball_zero_iff] at hq
    have key : ∀ {P : f.solidPiece.OutwardField} (hP : P.bound ≤ -1),
        mfderiv (𝓡 3) (𝓡 3) G (T q) (κP.capField (P.raise (-1) hP) (T q)) =
          κ.capField (f.turnedField hf hQ hP hk) (G (T q)) := fun {P} hP => by
      have hfar : ∀ i q', κP.tubes.tube i q' = κP.incl (f.solidPieceMap q) →
          (Closing.capBump (P.raise (-1) hP)).rOut ≤ ‖q'.2‖ := fun i q' h => by
        obtain ⟨a, he, hq0⟩ := κP.tube_eq_incl h
        have hn : ‖q.2‖ = Real.exp (-Real.log ‖q'.2‖) := by
          rw [f.bijective_solidPieceMap.1 (he : f.solidPieceMap q = f.solidPieceMap
            (awayCoordinates (a, -Real.log ‖q'.2‖))), norm_snd_awayCoordinates]
        rw [hn, Real.exp_lt_exp, neg_lt_neg_iff] at hq
        have := Real.exp_lt_exp.2 hq
        rw [Real.exp_log (norm_pos_iff.2 hq0)] at this
        show Real.exp (- (-1 : ℝ)) / 2 ≤ _
        rw [neg_neg]
        linarith [Real.add_one_le_exp (3 / 4 : ℝ), Real.exp_one_lt_d9]
      rw [hT, comp_apply, κP.capField_incl _ hfar]
      have hd := mfderiv_comp (f.solidPieceMap q) ((hGd _).mdifferentiableAt (by simp))
        ((κP.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
      rw [hG', mfderiv_comp (f.solidPieceMap q)
        ((κ.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
        ((f.isLocalDiffeomorph_solidPieceIncl _).mdifferentiableAt (by simp))] at hd
      refine (DFunLike.congr_fun hd (P.toFun (f.solidPieceMap q))).symm.trans ?_
      have h1 : (κ.capField (f.turnedField hf hQ hP hk) (κ.incl (f.solidTorus q)) :
          EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) κ.incl (f.solidTorus q)
            (f.turnedFun hf k Q P (f.solidTorus q)) :=
        κ.capField_incl _ fun i q' h => by
          obtain ⟨a, he, -⟩ := κ.tube_eq_incl h
          exact absurd ⟨_, he.symm⟩
            (disjoint_left.1 (f.disjoint_solidTorus_torusEnd i) (mem_range_self q))
      rw [hG]
      refine Eq.trans ?_ h1.symm
      rw [f.turnedFun_solidTorus hf hq]
      rfl
    exact ⟨key hR, key hR'⟩

variable (δ : ℤˣ)

/-- The completed field with the field along the core in the sense `δ`, as a function. -/
private def signedFun (Q : E.OutwardField) : M.Field := fun y =>
  pushFieldZero f.incl Q.toFun y + pushFieldZero f.solidTorus
    (coreField fun w => ((δ : ℤ) : ℝ) * Closing.capBump Q w) y

private theorem contMDiff_signedFun (hf : f.IsSlopeStandard) (Q : E.OutwardField) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, f.signedFun δ Q y⟩ : TangentBundle (𝓡 3) M.carrier) := by
  have hpush : ∀ c : ℝ, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, pushFieldZero f.solidTorus
      (coreField fun w => c * Closing.capBump Q w) y⟩ : TangentBundle (𝓡 3) M.carrier) := fun c =>
    contMDiff_pushFieldZero f.isLocalDiffeomorph_solidTorus f.isOpenEmbedding_solidTorus.injective
      (contMDiff_coreField (contDiff_const.mul (Closing.capBump Q).contDiff))
      (K := (univ : Set Circle) ×ˢ Metric.closedBall (0 : ℂ) (Closing.capBump Q).rOut)
      (isCompact_univ.prod (isCompact_closedBall _ _)) fun p hp => by
        have hp' : (Closing.capBump Q).rOut ≤ dist p.2 0 :=
          le_of_not_ge fun h => hp ⟨trivial, h⟩
        simp [coreField, (Closing.capBump Q).zero_of_le_dist hp']
        rfl
  have hfill : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, pushFieldZero f.incl Q.toFun y +
      pushFieldZero f.solidTorus (coreField fun w => 1 * Closing.capBump Q w) y⟩ :
        TangentBundle (𝓡 3) M.carrier) :=
    ((f.fillField hf.isLinear Q).contMDiff).congr fun y => congrArg _ (by
      show _ = pushFieldZero f.incl Q.toFun y + pushFieldZero f.solidTorus _ y
      simp only [one_mul])
  refine ((hfill.sub_section (hpush 1)).add_section (hpush ((δ : ℤ) : ℝ))).congr fun y =>
    congrArg _ ?_
  show f.signedFun δ Q y = _
  simp only [signedFun, Pi.add_apply, Pi.sub_apply, add_sub_cancel_right]

/-- Near the core. -/
private theorem signedFun_solidTorus (hf : f.IsSlopeStandard) (hQ : Q.bound ≤ -1) {q : Circle × ℂ}
    (hq : ‖q.2‖ ≤ Real.exp 1) :
    (f.signedFun δ Q (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
      coreImage f.solidTorus q (((δ : ℤ) : ℝ) * Closing.capBump Q q.2) (-q.2) := by
  have hcore : (pushFieldZero (I := 𝓡 3) f.solidTorus
      (coreField fun w => ((δ : ℤ) : ℝ) * Closing.capBump Q w) (f.solidTorus q) :
        EuclideanSpace ℝ (Fin 3)) =
      coreImage f.solidTorus q (((δ : ℤ) : ℝ) * Closing.capBump Q q.2) 0 :=
    (pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective _ q).trans (mfderiv_coreField _ q)
  have hrad : (pushFieldZero (I := 𝓡 3) f.incl Q.toFun (f.solidTorus q) :
      EuclideanSpace ℝ (Fin 3)) = coreImage f.solidTorus q 0 (-q.2) := by
    by_cases hw : q.2 = 0
    · rw [pushFieldZero_of_notMem_range _ (by
        rw [f.range_incl_eq_compl, notMem_compl_iff]
        exact ⟨q, hw, rfl⟩), hw, neg_zero, coreImage_zero]
      rfl
    · obtain ⟨m, k, -, h⟩ := f.exists_mfderiv_coreImage hf
      obtain ⟨p, hp, ht, he, -⟩ := h q hw
      have hp1 : -1 ≤ p.2 := by
        have e2 := Real.log_le_log (norm_pos_iff.2 hw) hq
        rw [Real.log_exp] at e2
        linarith
      rw [← hp, pushFieldZero_apply f.isOpenEmbedding_incl.injective,
        Q.apply_torusEnd f.slot p (hQ.trans hp1)]
      refine Eq.trans ?_ he
      exact (DFunLike.congr_fun (mfderiv_comp p
        ((f.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
        ((E.isLocalDiffeomorph_torusEnd _ p).mdifferentiableAt (by simp))) _).symm
  refine (congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v) hrad hcore).trans ?_
  rw [← coreImage_add, zero_add, add_zero]

/-- Outside a large solid torus the completed field is the image of the field. -/
private theorem exists_signedFun_eq (hf : f.IsSlopeStandard) (hb : Q.bound = -1) {y : M.carrier}
    (hy : y ∉ f.solidTorus '' {q | ‖q.2‖ ≤ Real.exp 1}) :
    ∃ z, f.incl z = y ∧ (∀ p, -1 < p.2 → E.torusEnd f.slot p ≠ z) ∧
      (f.signedFun δ Q y : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) f.incl z (Q.toFun z) := by
  obtain ⟨z, rfl⟩ : y ∈ range f.incl := by
    rw [f.range_incl_eq_compl]
    rintro ⟨q, hq, rfl⟩
    exact hy ⟨q, by simp [show q.2 = 0 from hq, (Real.exp_pos 1).le], rfl⟩
  refine ⟨z, rfl, fun p hp he => ?_, ?_⟩
  · obtain ⟨φ, -, hφ⟩ := hf.isLinear
    refine hy ⟨coreCoordinates (φ p.1, p.2), ?_, (hφ p).symm.trans (congrArg f.incl he)⟩
    rw [mem_ofPred_eq, norm_snd_coreCoordinates, Real.exp_le_exp]
    linarith
  · have hcore : pushFieldZero (I := 𝓡 3) f.solidTorus
        (coreField fun w => ((δ : ℤ) : ℝ) * Closing.capBump Q w) (f.incl z) = 0 := by
      by_cases hr : f.incl z ∈ range f.solidTorus
      · obtain ⟨q, hq⟩ := hr
        have hlt : Real.exp 1 < ‖q.2‖ := not_le.1 fun h => hy ⟨q, h, hq⟩
        rw [← hq, pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective]
        refine (mfderiv_coreField _ q).trans ?_
        rw [(Closing.capBump Q).zero_of_le_dist, mul_zero, coreImage_zero]
        · rfl
        rw [dist_zero_right]
        show Real.exp (-Q.bound) / 2 ≤ _
        rw [hb, neg_neg]
        linarith [Real.exp_pos (1 : ℝ)]
      · exact pushFieldZero_of_notMem_range _ hr
    rw [signedFun, hcore, add_zero, pushFieldZero_apply f.isOpenEmbedding_incl.injective]

private theorem signedFun_ne_zero (hf : f.IsSlopeStandard) (hb : Q.bound = -1) (y : M.carrier) :
    f.signedFun δ Q y ≠ 0 := by
  by_cases hy : y ∈ f.solidTorus '' {q | ‖q.2‖ ≤ Real.exp 1}
  · obtain ⟨q, hq, rfl⟩ := hy
    intro h
    refine coreImage_ne_zero f.isLocalDiffeomorph_solidTorus q ?_
      ((f.signedFun_solidTorus δ hf hb.le hq).symm.trans h)
    by_cases hw : q.2 = 0
    · refine Or.inl ?_
      rw [hw, (Closing.capBump Q).one_of_mem_closedBall
        (Metric.mem_closedBall_self (Closing.capBump Q).rIn_pos.le)]
      simp [Units.ne_zero]
    · exact Or.inr (neg_ne_zero.2 hw)
  · obtain ⟨z, rfl, -, h⟩ := f.exists_signedFun_eq δ hf hb hy
    intro h0
    exact Q.ne_zero z (((f.isLocalDiffeomorph_incl z).mfderivToContinuousLinearEquiv
      (by simp)).injective ((h.symm.trans h0).trans (map_zero _).symm))

/-- The completed field with the field along the core in the sense `δ`. -/
private def signedField (hf : f.IsSlopeStandard) (hb : Q.bound = -1) : M.OutwardField where
  toFun := f.signedFun δ Q
  contMDiff := f.contMDiff_signedFun δ hf Q
  ne_zero := f.signedFun_ne_zero δ hf hb
  bound := -1
  apply_torusEnd j p hp := by
    refine Eq.trans ?_ ((f.fillField hf.isLinear Q).apply_torusEnd j p (hb.le.trans hp))
    show pushFieldZero f.incl Q.toFun _ + pushFieldZero f.solidTorus _ _ =
      pushFieldZero f.incl Q.toFun _ + pushFieldZero f.solidTorus _ _
    have hn : M.torusEnd j p ∉ range f.solidTorus :=
      disjoint_right.1 (f.disjoint_solidTorus_torusEnd j) (mem_range_self p)
    rw [pushFieldZero_of_notMem_range _ hn, pushFieldZero_of_notMem_range _ hn]

/-- **Turned along the core the glued field has the sign of the completed one in that sense.** -/
private theorem fieldSign_turnedField_coreOutward (hb : Q.bound = -1) (κ : M.Closing) :
    κ.fieldSign (f.turnedField hf hb.le (R := f.coreOutward δ) le_rfl hk) =
      κ.fieldSign (f.signedField δ hf hb) := by
  have hd : ((δ : ℤ) : ℝ) * ((δ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or δ with rfl | rfl <;> norm_num
  refine κ.fieldSign_eq_of_segment_Icc _ _ fun s hs y => ?_
  show (1 - s) • f.turnedFun hf k Q (f.coreOutward δ) y + s • f.signedFun δ Q y ≠ 0
  rcases eq_or_ne s 0 with rfl | hs0
  · rw [sub_zero, one_smul, zero_smul, add_zero]
    exact f.turnedFun_ne_zero hf hb.le le_rfl hk y
  have hsp : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
  by_cases hy : y ∈ f.solidTorus '' {q | ‖q.2‖ ≤ Real.exp 1}
  swap
  · obtain ⟨z, rfl, hz, h⟩ := f.exists_signedFun_eq δ hf hb hy
    have hm : f.incl z ∉ f.middle := fun ⟨q, hq, he⟩ => hy ⟨q, hq.2, he⟩
    have ht : f.turnedFun hf k Q (f.coreOutward δ) (f.incl z) = f.signedFun δ Q (f.incl z) :=
      ((f.turnedFun_eq_seamFun hf k Q _ hm).trans ((f.torusGluing hf).seamFun_incl₁ Q _
        fun i ⟨p, hp, he⟩ => hz p hp he)).trans h.symm
    rw [ht, ← add_smul, sub_add_cancel, one_smul]
    exact f.signedFun_ne_zero δ hf hb _
  obtain ⟨q, hq, rfl⟩ := hy
  have hsig := f.signedFun_solidTorus δ hf hb.le hq
  intro h
  by_cases h1 : ‖q.2‖ < Real.exp (-1)
  · have hm : f.solidTorus q ∉ f.middle := fun ⟨q', hq', he⟩ => by
      rw [f.isOpenEmbedding_solidTorus.injective he] at hq'
      linarith [hq'.1]
    have ht : (f.turnedFun hf k Q (f.coreOutward δ) (f.solidTorus q) : EuclideanSpace ℝ (Fin 3)) =
        coreImage f.solidTorus q (((δ : ℤ) : ℝ) * coreBump q.2) q.2 := by
      rw [f.turnedFun_solidTorus hf (k := k) (Q := Q)
        (h1.trans (Real.exp_lt_exp.2 (by norm_num))), f.coreOutward_apply δ q]
      exact mfderiv_coreImage rfl
        ((f.isLocalDiffeomorph_solidPieceIncl _).mdifferentiableAt (by simp))
        ((f.isLocalDiffeomorph_solidPieceMap _).mdifferentiableAt (by simp)) _ _
    refine combination_image_ne_zero f.isLocalDiffeomorph_solidTorus ht hsig (Or.inl fun h0 => ?_) h
    have h3 : (1 - s) * coreBump q.2 + s * Closing.capBump Q q.2 = 0 := by
      linear_combination ((δ : ℤ) : ℝ) * h0 -
        ((1 - s) * coreBump q.2 + s * Closing.capBump Q q.2) * hd
    have h4 : 0 < Closing.capBump Q q.2 := (Closing.capBump Q).pos_of_mem_ball <| by
      rw [mem_ball_zero_iff]
      show _ < Real.exp (-Q.bound) / 2
      rw [hb, neg_neg]
      linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_one_iff.2 (by norm_num : (-1 : ℝ) ≤ 0)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (coreBump.nonneg (x := q.2)), mul_pos hsp h4]
  · obtain ⟨m, k₀, -, hmid⟩ := f.exists_middle_eq hf hb.le (R := f.coreOutward δ) le_rfl
    obtain ⟨-, ht⟩ := hmid k q (not_lt.1 h1) hq
    have hw : q.2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans_le (not_lt.1 h1))
    set t := -Real.log ‖q.2‖ with htdef
    refine combination_image_ne_zero f.isLocalDiffeomorph_solidTorus ht hsig ?_ h
    by_cases hχ : Closing.capBump Q q.2 = 0
    swap
    · refine Or.inl ?_
      rw [mul_zero, zero_add]
      exact mul_ne_zero hs0 (mul_ne_zero (by simp [Units.ne_zero]) hχ)
    refine Or.inr ?_
    -- far from the core
    have hneg : t < 0 := by
      have : Real.exp 1 / 2 ≤ ‖q.2‖ := not_lt.1 fun hlt =>
        ((Closing.capBump Q).pos_of_mem_ball (by
          rw [mem_ball_zero_iff]
          show _ < Real.exp (-Q.bound) / 2
          rwa [hb, neg_neg])).ne' hχ
      rw [htdef, neg_neg_iff_pos]
      refine Real.log_pos (lt_of_lt_of_le ?_ this)
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    rw [smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul]
    refine radial_add_turn_ne_zero hw ?_
    by_cases hlt : |t| < 3 / 4
    · rcases eq_or_ne s 1 with rfl | hs1
      · simp
      · exact Or.inr (mul_ne_zero (sub_ne_zero.2 hs1.symm)
          (mul_ne_zero (turnWeight_pos hw htdef hlt).ne' hk))
    · refine Or.inl ?_
      rw [seamWeight_of_le (by
        rcases le_abs.1 (not_lt.1 hlt) with h2 | h2 <;> linarith)]
      simp

/-- The sense of the field along the core multiplies the sign of the completed field. -/
private theorem fieldSign_signedField (hb : Q.bound = -1) (κ : M.Closing) :
    κ.fieldSign (f.signedField δ hf hb) = δ * κ.fieldSign (f.fillField hf.isLinear Q) := by
  have hone : κ.fieldSign (f.signedField 1 hf hb) = κ.fieldSign (f.fillField hf.isLinear Q) :=
    κ.fieldSign_eq_of_toFun_eq <| funext fun y => by
      show f.signedFun 1 Q y = _
      simp only [signedFun, Units.val_one, Int.cast_one, one_mul]
      rfl
  rcases Int.units_eq_one_or δ with rfl | rfl
  · rw [hone, one_mul]
  rw [← hone, neg_one_mul, Closing.fieldSign, Closing.fieldSign, ← mul_neg]
  refine congrArg _ ?_
  have hloc : IsLocalDiffeomorph tubeModel (𝓡 3) ∞ (κ.incl ∘ f.solidTorus) := fun q =>
    IsLocalDiffeomorphAt.comp (𝓡 3) κ.space.carrier (f.isLocalDiffeomorph_solidTorus q)
      (κ.isLocalDiffeomorph_incl _)
  have hcap : ∀ (σ : ℤˣ) (q : Circle × ℂ), ‖q.2‖ < Real.exp 1 →
      (κ.capField (f.signedField σ hf hb) (κ.incl (f.solidTorus q)) :
          EuclideanSpace ℝ (Fin 3)) =
        coreImage (κ.incl ∘ f.solidTorus) q (((σ : ℤ) : ℝ) * Closing.capBump Q q.2) (-q.2) :=
    fun σ q hq => by
      refine (κ.capField_incl _ fun i q' h => ?_).trans ?_
      · obtain ⟨a, he, -⟩ := κ.tube_eq_incl h
        exact absurd ⟨_, he.symm⟩
          (disjoint_left.1 (f.disjoint_solidTorus_torusEnd i) (mem_range_self q))
      · refine (congrArg (mfderiv (𝓡 3) (𝓡 3) κ.incl (f.solidTorus q))
          (f.signedFun_solidTorus σ hf hb.le hq.le)).trans ?_
        exact mfderiv_coreImage rfl ((κ.isLocalDiffeomorph_incl _).mdifferentiableAt (by simp))
          ((f.isLocalDiffeomorph_solidTorus q).mdifferentiableAt (by simp)) _ _
  refine closedParity_eq_neg_of_reversedCore κ.numEnds_eq hloc
    (κ.isOpenEmbedding_incl.injective.comp f.isOpenEmbedding_solidTorus.injective)
    (g := fun w => ((((-1 : ℤˣ)) : ℤ) : ℝ) * Closing.capBump Q w)
    (contDiff_const.mul (Closing.capBump Q).contDiff) ?_ (r := Real.exp 1 / 2) (R := Real.exp 1)
    (fun w hw => ?_) (half_lt_self (Real.exp_pos 1)) (κ.contMDiff_capField _)
    (κ.contMDiff_capField _) (κ.capField_ne_zero _) (κ.capField_ne_zero _)
    (fun q hq => hcap (-1) q hq) (fun q hq => (hcap 1 q hq).trans ?_) fun x hx => ?_
  · rw [(Closing.capBump Q).one_of_mem_closedBall
      (Metric.mem_closedBall_self (Closing.capBump Q).rIn_pos.le)]
    simp
  · rw [(Closing.capBump Q).zero_of_le_dist, mul_zero]
    rw [dist_zero_right]
    show Real.exp (-Q.bound) / 2 ≤ _
    rwa [hb, neg_neg]
  · show coreImage _ q _ _ = coreImage _ q (-(((((-1 : ℤˣ)) : ℤ) : ℝ) * _)) _
    congr 1
    simp
  · refine κ.capField_congr ?_ fun y hy => ?_
    · rfl
    show f.signedFun (-1) Q y = f.signedFun 1 Q y
    rw [signedFun, signedFun]
    refine congrArg _ ?_
    by_cases hr : y ∈ range f.solidTorus
    · obtain ⟨q, rfl⟩ := hr
      have hz : Closing.capBump Q q.2 = 0 := (Closing.capBump Q).zero_of_le_dist <| by
        rw [dist_zero_right]
        refine le_of_not_gt fun hlt => hx ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩, hy⟩
        have hr : (Closing.capBump Q).rOut = Real.exp 1 / 2 := by
          show Real.exp (-Q.bound) / 2 = _
          rw [hb, neg_neg]
        exact (hlt.trans_eq hr).le
      rw [pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective,
        pushFieldZero_apply f.isOpenEmbedding_solidTorus.injective]
      simp [coreField, hz]
    · rw [pushFieldZero_of_notMem_range _ hr, pushFieldZero_of_notMem_range _ hr]

/-- **The sign of a zero on the solid torus of a filling**: against the chosen field it is minus
the sign of the turn of the coordinates about the core times those of the gluing and of the
filling. -/
theorem chosenSign_capData {g s : ℤˣ} (hs : f.HasSign s)
    (hg : (f.fillingTorus hs.isLinear).gluing.HasSign g) {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hA : IsCapCoordinates A) (hpos : f.IsPositiveCoordinates A) {r : ℝ} (hr : 0 < r)
    (b₀ : Basis (Fin 1) ℤ f.solidPiece.H) (hb₀ : b₀ 0 = f.solidPieceCore) {δ : ℤˣ}
    (hδ : 0 < ((δ : ℤ) : ℝ) * A (Pi.single 0 1) 0)
    (z : ((f.capData hA hpos hr b₀ hb₀).changeBasis f.solidPiece.basisH).Zero) :
    ((f.capData hA hpos hr b₀ hb₀).changeBasis f.solidPiece.basisH).chosenSign z =
      -((δ : ℤ) * ((g * s : ℤˣ) : ℤ)) := by
  have hf : f.IsSlopeStandard := hs.isSlopeStandard
  obtain ⟨κ⟩ := M.nonempty_closing
  obtain ⟨κP⟩ := f.solidPiece.nonempty_closing
  obtain ⟨Q₀, hQ₀, hlow, hhigh⟩ :=
    f.exists_outwardField_zeroSign_capData hA hpos hr b₀ hb₀ f.solidPiece.basisH
  have h₁ := hg.exists_field₁
  have h₂ : ∃ R : f.solidPiece.OutwardField, R.bound ≤ -1 := hg.exists_field₂
  set Q := h₁.choose.raise (-1) h₁.choose_spec
  have hb : Q.bound = -1 := rfl
  obtain ⟨k, hk, hseg⟩ := f.exists_turn hf hb.le h₂.choose_spec
  have hglue : κ.fieldSign (f.turnedField hf hb.le h₂.choose_spec hk) =
      -(g * s * κ.fieldSign (f.fillField hf.isLinear Q)) := by
    rw [← κ.fieldSign_eq_of_segment_Icc ((f.torusGluing hf).seamField Q h₂.choose hb.le
      h₂.choose_spec) (f.turnedField hf hb.le h₂.choose_spec hk) hseg]
    refine ((f.fillingTorus hs.isLinear).fieldSign_seamField hb.le hg hs h₂ κ).trans ?_
    rw [f.fieldSign_comp hs.isLinear κ Q, mul_neg]
  have hcore : κ.fieldSign (f.turnedField hf hb.le (R := f.coreOutward δ) le_rfl hk) =
      δ * κ.fieldSign (f.fillField hf.isLinear Q) :=
    (f.fieldSign_turnedField_coreOutward hf hk δ hb κ).trans
      (f.fieldSign_signedField hf δ hb κ)
  have hprod : κP.fieldSign h₂.choose * κP.fieldSign Q₀ = -(δ * (g * s)) := by
    rw [f.fieldSign_coreOutward hA hδ hlow hhigh κP,
      ← f.fieldSign_turnedField_mul hf hb.le h₂.choose_spec hk (R' := f.coreOutward δ) le_rfl κ κP,
      hglue, hcore, neg_mul, mul_mul_mul_comm, Int.units_mul_self, mul_one, mul_comm]
  show ((f.capData hA hpos hr b₀ hb₀).changeBasis f.solidPiece.basisH).zeroSign h₂.choose z = _
  rw [Data.zeroSign_eq_fieldSign_mul_zeroSign _ h₂.choose Q₀ z κP, hQ₀, mul_one, hprod,
    Units.val_neg, Units.val_mul]

end TorusFilling

namespace Comparison

/-- **The signs on the solid tori of all fillings**, from the signs of their gluings. -/
theorem hasCapSigns_chosenSign
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (g : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece},
      (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M → ℤˣ)
    (hg : ∀ {E M : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Piece}
      (f : (ofDegree (fun {_ _} f σ => TorusFilling.HasSign f σ) glueSign).Fill E M),
      (Capping.linearTorus (fun {_ _} _ _ h => h.isLinear) f).gluing.HasSign (g f)) :
    HasCapSigns (fun _ d z => d.chosenSign z) (fun f => g f * f.sign) :=
  fun f _ hA hpos _ hr b₀ hb₀ _ hδ z =>
    f.filling.chosenSign_capData f.isComparison.2 (hg f) hA hpos hr b₀ hb₀ hδ z

end Comparison

end SeibergWitten.TorsionSide

end
