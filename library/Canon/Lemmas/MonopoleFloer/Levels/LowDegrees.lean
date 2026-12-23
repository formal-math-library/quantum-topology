/-
The data of monopole Floer theory are regular in low degrees.
-/
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Levels.HighClasses
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Limits.FlowLines
import Canon.Lemmas.MonopoleFloer.Push.LimitDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines

/-!
# Low degrees

The degree falls along trajectories.  So if all reducible classes have high degrees, then the
trajectories from the classes in lower degrees run between irreducible classes.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.HasHighReducibles.isRegular_upTo`: the data up to a
  degree are regular.
-/

open Manifold MonopoleFloer Set
open FarTopology.InstantonClosed (zero_mem_symmOps)
open SeibergWitten (contMDiff_direction imQCLM spinorSMul)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- Flow lines start at zeros of the gradient. -/
private theorem isStationary_of_isFlowLine
    (hD : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation)
    {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z) :
    IsStationary D.isLocalFrameOn D.field D.perturbation x := by
  have hs := isSmoothField_slice hz.smooth
  let D' : SliceDatum := { D with allowed := ∅, gaugeField_mem := fun _ _ _ h => h }
  have h : D'.IsRegular :=
    { isMorse := isMorse_of_isNondegenerate D.contMDiff_field D.field_ne_zero D.isTame hD.1
      spinor_ne_zero := fun h => h.elim
      isRegular := fun a b => hD.2.1 a b
      mem_allowed := fun h => h.elim }
  refine h.isStationary_of_tendsToField (σ := -1) (T := 0) (by norm_num) (z := fun t => z (-t))
    ⟨?_, fun t _ => ?_⟩ (hz.tendsto_atBot.isSmoothField D.isLocalFrameOn hs)
    ⟨fun w ε hε => Filter.tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.1 w ε hε),
      fun w ε hε => Filter.tendsto_neg_atTop_atBot.eventually (hz.tendsto_atBot.2 w ε hε)⟩
  · simpa using hz.smooth
  · simpa using hz.flow t

/-- **Near data are regular in low degrees**, if all reducible zeros have higher ones. -/
theorem HasHighReducibles.isRegular_upTo {m : ℤ} (h : D.HasHighReducibles m)
    {c : D.Slice → Fin 3 → ℝ} (hc : D.perturbation = fun _ => (c, 0))
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hch : D.IsSmallChange (3 + ‖imQCLM‖)⁻¹ q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) :
    ((D.perturb hq).upTo m).IsRegular where
  isMorse := isMorse_of_isNondegenerate D.contMDiff_field D.field_ne_zero hq ha.1
  spinor_ne_zero := by
    rintro x ⟨g, hg, k, hk, hx⟩ h0 h1
    have hn := contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero
    refine (h.lt_of_hasDegree hc hq hch ha (IsStationary.gaugeField hq D.field_ne_zero hn hg h0) ?_
      hx).not_ge hk
    funext y
    change spinorSMul _ (g y) (x.2 y) = 0
    rw [h1]
    exact zero_mul _
  isRegular a b := ha.2.1 a.1 b.1
  mem_allowed := by
    rintro x y z ⟨g, hg, k, hk, hx⟩ (hz : IsFlowLine D.isLocalFrameOn D.field q x y z)
    have hu := D.contMDiff_field
    have hu0 := D.field_ne_zero
    have hs := isSmoothField_slice hz.smooth
    replace hz := hz.gaugeField hu hu0 hq (hz.tendsto_atBot.isSmoothField D.isLocalFrameOn hs)
      (hz.tendsto_atTop.isSmoothField D.isLocalFrameOn hs) hg
    replace hs := isSmoothField_slice hz.smooth
    have hx' := isStationary_of_isFlowLine (D := D.perturb hq) ha hz
    have hy := hz.tendsto_atTop.isSmoothField D.isLocalFrameOn hs
    obtain ⟨l, hl⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D.perturb hq) hy)
    refine ⟨g, hg, l, ?_, hl⟩
    have hx0 : (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g x).2 ≠ 0 := fun h0 =>
      (h.lt_of_hasDegree hc hq hch ha hx' h0 hx).not_ge hk
    obtain ⟨a, b, c', hγ, haR, hbR, hcy⟩ := exists_isTrajectory_blowUp hu hu0 hq ha.1 hz hx0
    have h1 := hz.spinor_ne_zero hu hu0 hq hx0
    have haO : a ∈ irreducibleClasses D.isLocalFrameOn D.field q :=
      ⟨_, haR, (isConfiguration_blowUp D.isLocalFrameOn hx'.smooth hx0).2⟩
    obtain hr | hr := eq_or_ne c'.radius 0
    · -- the end is reducible
      by_cases hf : HasFlatConnection D.isLocalFrameOn D.field
      swap
      · exact absurd hr (ha.2.2 hf c' hbR.1)
      have hbO : b ∉ irreducibleClasses D.isLocalFrameOn D.field q := fun ⟨c, hc, h0⟩ =>
        h0.ne' ((hc.rate_eq hu hu0 hq hbR).1.symm.trans hr)
      have hbS : b ∈ stableClasses D.isLocalFrameOn D.field q := by
        have h2 : rate D.isLocalFrameOn D.field q c' ≠ 0 := by
          have h2 : c' = ⟨c'.form, 0, c'.spinor⟩ := BlownUp.ext rfl hr rfl
          have h3 := hbR.1
          have h4 := ha.1 c' h3
          rw [h2] at h3 h4 ⊢
          exact ((isNondegenerate_reducible_iff hu hu0 hq h3).1 h4).2.1
        refine ⟨c', hbR, hr, h2.lt_or_gt.resolve_left fun h3 => ?_⟩
        exact (isConfiguration_blowUp D.isLocalFrameOn (hs 0) (h1 0)).2.ne'
          (radius_eq_zero_of_isTrajectory (D := D.perturb hq) hγ (.inr ⟨c', hbR, hr, h3⟩) 0)
      obtain ⟨deg, hdeg, hlift⟩ := exists_isDegree_lifts (D := D.perturb hq) hf ha
      have h2 := degree_le_of_isFirstLift (D := D.perturb hq) hf ha
        fun P x a hk => (hlift P x a hk).1
      obtain ⟨k₀, hk₀⟩ := exists_hasFlow (D := D) (T := 0) zero_mem_symmOps
      obtain ⟨n, -, h3, -⟩ := exists_sub_eq (D := D.perturb hq) ha hdeg hγ fun h =>
        (disjoint_classes (D.perturb hq)).1.notMem_of_mem_left haO h.1
      have h4 := h.lt_degree hc hf hq hch ha hk₀ hbO
      have h5 := hasDegree_blowDown (D := D.perturb hq) hf hk₀ haR
      rw [blowDown_blowUp D.isLocalFrameOn hx'.smooth hx0] at h5
      have h6 := hx.eq h5
      have h7 := (h2 a).1 haO
      have h8 := (h2 b).2 hbS
      omega
    · -- both ends are irreducible
      have hy0 : (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g y).2 ≠ 0 :=
        hcy ▸ ((isCriticalPoint_iff hbR.1.1 hr).1 hbR.1).spinor_ne_zero
      have hb : b.IsRepresentedBy _ _ _ (blowUp D.frame
          (MonopoleFloer.gaugeField D.isLocalFrameOn D.field g y)) := by
        rwa [← hcy, blowUp_blowDown hbR.1.1 hr]
      obtain ⟨⟨n, hn⟩, -⟩ := exists_hasDimension hu hu0 hq hγ ha.1
      rw [hasDimension_iff_flow (D := D.perturb hq) ha hγ haO
        ⟨_, hb, (isConfiguration_blowUp D.isLocalFrameOn hy hy0).2⟩ haR
        (tendsToPoint_blowUp D.isLocalFrameOn hs hx'.smooth hx0 hz.tendsto_atBot) hb
        (tendsToPoint_blowUp D.isLocalFrameOn hs hy hy0 hz.tendsto_atTop),
        blowDown_blowUp D.isLocalFrameOn hx'.smooth hx0, blowDown_blowUp D.isLocalFrameOn hy hy0,
        ← HasDegree.sub_eq_flow hx hl hx'.smooth hy] at hn
      omega

end FurtherProofs.MonopoleKnot.SliceDatum
