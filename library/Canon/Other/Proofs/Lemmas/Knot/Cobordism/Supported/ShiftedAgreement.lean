import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.SurfaceAgreement
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Shifted
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Supported.Agrees
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerAdditivity

/-!
# Moved surfaces that agree over a disc

One small shift moves cobordisms that agree over a disc to cobordisms with the same positive
frames over every disc about the centre that is smaller by more than twice the shift.

## Main results

* `Canon.LinkCobordism.AgreesOver.agreeOn_of_isShifted`.
-/

noncomputable section

open Set

namespace Canon

variable {L₀ L₁ M₀ M₁ : Link} {S G : LinkCobordism L₀ L₁} {S' G' : LinkCobordism M₀ M₁}
  {v : SpaceTime → SpaceTime} {ε r r₁ : ℝ} {c : ℝ × ℝ}

/-- A point that a small shift brings over a disc is over every disc about the centre bigger by
more than twice the shift. -/
theorem IsSmallShift.shadowPoint_mem (hv : IsSmallShift ε v) (hr₁ : 0 ≤ r₁)
    (hle : r₁ + 2 * ε < r) {p : SpaceTime} (hp : shadowPoint (p + v p) ∈ roundDisc c r₁) :
    shadowPoint p ∈ openRoundDisc c r := by
  have h1 := (norm_fst_le _).trans (hv.norm_le p)
  have h0 : ∀ i, |(v p).1 i| ≤ ε := fun i =>
    (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le _ i).trans h1)
  have hε := hv.nonneg
  have hq : (p.1 0 + (v p).1 0 - c.1) ^ 2 + (p.1 1 + (v p).1 1 - c.2) ^ 2 ≤ r₁ ^ 2 := hp
  have hx : |p.1 0 + (v p).1 0 - c.1| ≤ r₁ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 1 + (v p).1 1 - c.2)]) hr₁
  have hy : |p.1 1 + (v p).1 1 - c.2| ≤ r₁ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p.1 0 + (v p).1 0 - c.1)]) hr₁
  have h := fun i => abs_le.1 (h0 i)
  show (p.1 0 - c.1) ^ 2 + (p.1 1 - c.2) ^ 2 < r ^ 2
  nlinarith [mul_le_mul hx (h0 0) (abs_nonneg _) hr₁, mul_le_mul hy (h0 1) (abs_nonneg _) hr₁,
    neg_abs_le ((p.1 0 + (v p).1 0 - c.1) * (v p).1 0),
    neg_abs_le ((p.1 1 + (v p).1 1 - c.2) * (v p).1 1),
    abs_mul (p.1 0 + (v p).1 0 - c.1) ((v p).1 0), abs_mul (p.1 1 + (v p).1 1 - c.2) ((v p).1 1),
    sq_le_sq' (h 0).1 (h 0).2, sq_le_sq' (h 1).1 (h 1).2]

namespace LinkCobordism

/-- One small shift moves surfaces that agree over a disc to surfaces that agree over the closed
discs sufficiently inside. -/
theorem AgreesOver.agreeOn_of_isShifted (hag : S.AgreesOver S' c r) (hG : S.IsShifted v G)
    (hG' : S'.IsShifted v G') (hv : IsSmallShift ε v) (hε : ε ≤ 1 / 2) (hr₁ : 0 ≤ r₁)
    (hle : r₁ + 2 * ε < r) : AgreeOn G G' (roundDisc c r₁) (Icc 0 1) := by
  intro q u w _ hq
  constructor <;> intro h
  · obtain ⟨p, a, b, hp, rfl, rfl, rfl⟩ := hG.exists_of_isPositiveFrame hv hε h
    exact hG'.isPositiveFrame p a b
      ((hag.isPositiveFrame_iff p a b (hv.shadowPoint_mem hr₁ hle hq)).1 hp)
  · obtain ⟨p, a, b, hp, rfl, rfl, rfl⟩ := hG'.exists_of_isPositiveFrame hv hε h
    exact hG.isPositiveFrame p a b
      ((hag.isPositiveFrame_iff p a b (hv.shadowPoint_mem hr₁ hle hq)).2 hp)

/-- A cobordism moved by a small shift keeps its Euler characteristic. -/
theorem IsShifted.hasEulerChar (hG : S.IsShifted v G) (hv : IsSmallShift ε v) (hε : ε ≤ 1 / 2)
    {χ : ℤ} (h : HasEulerChar G.carrier χ) : HasEulerChar S.carrier χ := by
  obtain ⟨e, he, hs, hs'⟩ := hv.exists_equiv hε
  let φ : SpaceTime ≃ₜ SpaceTime := ⟨e, hs.continuous, hs'.continuous⟩
  have himg : φ '' S.carrier = G.carrier := by
    rw [hG.carrier_eq]
    exact congrArg (· '' S.carrier) he
  exact (h.of_homeomorph (Homeomorph.setCongr himg.symm)).of_homeomorph (φ.image S.carrier).symm

end LinkCobordism

end Canon

end
