/-
On long necks of a cut manifold the stretched form is off the wall and in the positive chamber.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedChamber
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.CircleMaps
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedPerturbation

/-!
# The chamber of the stretched form of a cut manifold

Let a real class `x` of a closed cut manifold pull back to the classes of matched data of its
pieces, and let `κ` be the one-form of the manifold which is `r` times the direction along the
seams.  The maps to the circle of the coordinates of first homology combine by `x` to that
direction on the seams, so their pairings with the stretched form of `κ` combine to a number which
grows with the necks.  So on long necks the form is off the wall for every field without zeros,
and for first Betti number one in the positive chamber of the classes on which `x` is positive.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.eventually_stretchedForm_mem`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut.Neck

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  (N : C.Neck d)

/-- **The stretched form on long necks** is off the wall, and for first Betti number one in the
positive chamber of the periods. -/
theorem eventually_stretchedForm_mem [CompactSpace M.carrier] [ConnectedSpace M.carrier]
    (h : C.IsMatched d r) (hseam : 0 < C.numSeams) {nM : ℕ} (bM : Basis (Fin nM) ℤ M.H)
    (x : Fin nM → ℝ)
    (hx : ∀ a l, (d a).periods l = bM.constr ℤ x (TorusManifold.mapH (C.incl a) (b a l)))
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z) {v : M.Field}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun z => (⟨z, v z⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ z, v z ≠ 0) :
    ∀ᶠ a : ℝ in atTop,
      (∀ k, stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile a) ∈
          restrictedPerturbations
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) v k) ∧
      (nM = 1 → ∀ t : integralH1 M.carrier,
        0 < ∑ j, (bM.coord j (M.classMap t) : ℝ) * x j →
        ∀ k, stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
            (frameTwoForm N.isFrame κ) κ (cappedProfile a) ∈
          IsChamberInvariant.positiveChamber M.orientation
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) v k t) := by
  obtain ⟨F, hF, hFw, -, hFsum⟩ := h.exists_circleMaps bM x hx
  let k₀ : Fin C.numSeams := ⟨0, hseam⟩
  have hr : 0 < r :=
    (d (C.side (k₀, false)).1).strength_pos.trans_eq (h.strength_eq _)
  have hne : (C.seamRegion d 1 ∩ C.seamHeight d ⁻¹' Ioo (-(1 / 2)) (1 / 2)).Nonempty := by
    have h0 : (0 : Fin 3 → ℝ) ∈ slab 1 := by simp [mem_slab]
    refine ⟨C.seamCollar d k₀ 0, mem_iUnion.2 ⟨k₀, mem_image_of_mem _ h0⟩, ?_⟩
    rw [mem_preimage, h.seamHeight_seamCollar k₀ h0]
    norm_num
  have hθ : ∀ z ∈ C.seamRegion d 1, κ z 2 = 0 := fun z hz => by
    simp [hκU z hz, N.isRotatedFlatRegion.direction_two z hz]
  have hw : ∀ z ∈ C.seamRegion d 1,
      r ≤ ∑ j, x j * ∑ i, angularForm (𝓡 3) (F j) z (fun _ => N.frame i z) * κ z i := fun z hz => by
    refine le_of_eq (Eq.symm ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, N.sum_angularForm_eq_direction hFsum hz, hκU z hz,
      Pi.smul_apply, smul_eq_mul]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Finset.mul_sum _ _ r).symm.trans (by
        rw [N.isRotatedFlatRegion.sum_direction_sq z hz, mul_one]))
    ring
  have hθs : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun z => κ z i) (C.seamRegion d 1) :=
    fun i => (contMDiff_pi_space.1 hκ.1 i).contMDiffOn
  have hη := fun k => SeibergWitten.frameTwoForm_mem_closedTwoForms (he := N.isFrame) hκ k
  have hz0 : ∀ k, (0 : M.TwoForm) ∈
      closedTwoForms N.isFrame k := fun k => by
    simpa using smul_add_smul_mem_closedTwoForms 0 0 (hη k) (hη k)
  have hC : -(0 : ℝ) ≤ ∑ j, x j * Manifold.integral (𝓡 3) M.orientation
      (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (F j)) (0 : M.TwoForm)) := by
    simp [integral_wedgeOne_angularForm_eq M.orientation N.isFrame N.orientation_eq (hF _)
      (hz0 0)]
  have hoff := (N.isCollar h).eventually_stretchedForm_mem_restrictedPerturbations
    isNeckProfile_cappedProfile tendsto_integral_cappedProfile_sub_one hne M.orientation
    N.orientation_eq x hF hθs hθ (fun z _ => hκ.2 z) hr hw hη hv hv0 (fun j => (hFw j).2.1) 0
  by_cases hn : nM = 1
  · have hb : bettiNumber 1 M.carrier = 1 := by
      rw [TorusManifold.bettiNumber_one_eq bM, hn, Nat.cast_one]
    filter_upwards [hoff, (N.isCollar h).eventually_stretchedForm_mem_positiveChamber
      isNeckProfile_cappedProfile tendsto_integral_cappedProfile_sub_one hne M.orientation
      N.orientation_eq x hF hθs hθ (fun z _ => hκ.2 z) hr hw hη hv hv0 hb hFw 0] with a h1 h2
    refine ⟨fun k => by simpa using h1 k 0 (hz0 k) hC, fun _ t ht k => ?_⟩
    have hpos : 0 < ∑ j, x j * (bM.coord j (M.classMap t) : ℝ) := by
      simpa only [mul_comm] using ht
    have htor : ¬ IsOfFinAddOrder t := fun h0 => by
      rw [show M.classMap t = 0 from (QuotientAddGroup.eq_zero_iff t).2 h0] at hpos
      simp at hpos
    simpa using h2 k 0 (hz0 k) hC t htor hpos
  · filter_upwards [hoff] with a h1
    exact ⟨fun k => by simpa using h1 k 0 (hz0 k) hC, fun h' => absurd h' hn⟩

end SeibergWitten.TorsionSide.TorusCut.Neck

end
