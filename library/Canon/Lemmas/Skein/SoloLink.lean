/-
A link on a single arc, and the crossing of the two bent strands of the plane.
-/
import Canon.Lemmas.Skein.MoveModels
import Canon.Skein.MulticurveLinkRelations

/-!
# One arc as a link

An arc which does not meet itself is a link. The directions in which a link leaves a point depend
only on its curves, and the two bent strands of the plane leave one of their crossings in a
direction of each.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.MoveModels

open HomotopicMulticurves

section Solo

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S} {c : MarkedCurve I S M}

open Classical in
/-- The strands of one arc which does not meet itself through one point are equal. -/
theorem subsingleton_strands (hl : c.loop = false) (hi : InjOn c.toFun (Icc 0 1)) (p : S) :
    (multicurveStrands ({c} : Multiset (MarkedCurve I S M)) p).Subsingleton := by
  intro a ha b hb
  have hac : a.1.1 = c := Multiset.mem_singleton.1 Multiset.coe_mem
  have hbc : b.1.1 = c := Multiset.mem_singleton.1 Multiset.coe_mem
  have hab : a.1 = b.1 := by
    obtain ⟨⟨x, i⟩, _⟩ := a
    obtain ⟨⟨y, j⟩, _⟩ := b
    dsimp only at hac hbc ⊢
    subst hac hbc
    have hi' := i.isLt
    have hj := j.isLt
    simp only [Multiset.count_singleton_self] at hi' hj
    congr
    exact Fin.ext (by omega)
  refine Prod.ext hab ?_
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  rw [hac] at ha1 ha2
  rw [hbc] at hb1 hb2
  simp only [MarkedCurve.params, hl] at ha1 hb1
  exact hi ha1 hb1 (ha2.trans hb2.symm)

open Classical in
/-- The link on one arc which does not meet itself. -/
def soloLink (hl : c.loop = false) (hi : InjOn c.toFun (Icc 0 1)) : MulticurveLink I M where
  curves := {c}
  transverse p := ⟨fun _ ha _ hb hne => absurd (subsingleton_strands hl hi p ha hb) hne,
    fun _ => (Set.encard_le_one_iff.2 fun _ _ ha hb => subsingleton_strands hl hi p ha hb).trans
      one_le_two⟩
  Over a b := ∃ p, a ∈ multicurveStrands _ p ∧
    b ∈ multicurveStrands _ p
  mem_of_over _ _ h := h
  over_total p _ ha _ hb := Or.inl ⟨p, ha, hb⟩
  over_trans _ _ _ := by
    rintro ⟨p, ha, hb⟩ ⟨q, hb', hx⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hx⟩
  over_antisymm p _ _ ha _ hb _ _ := subsingleton_strands hl hi p ha hb

open Classical in
/-- A direction of a link is one of any link holding the same strand. -/
theorem hasDirection_congr {L L' : MulticurveLink I M} {p : S} {a : L.curves × ℝ}
    {a' : L'.curves × ℝ} {v : E} (h : a'.1.1 = a.1.1) (ht : a'.2 = a.2)
    (hd : L.HasDirection p a v) : L'.HasDirection p a' v := by
  simpa [MulticurveLink.HasDirection, multicurveStrands, h, ht] using hd

end Solo

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

open Classical in
/-- The bent strands cross at a point that is not marked and leave it in a direction of each, the
lower strand not being at or above the upper one. -/
theorem exists_planeLink_crossing :
    ∃ p, p ∉ planeMarked ∧ ∃ a b : (planeLink true).curves × ℝ, ∃ v w,
      a.1.1 = planeArc true true ∧ b.1.1 = planeArc true false ∧
        (planeLink true).HasDirection p a v ∧ (planeLink true).HasDirection p b w ∧
        ¬(planeLink true).Above p w v := by
  set u := Real.sqrt (3 / 2)
  have hu : u * u = 3 / 2 := Real.mul_self_sqrt (by norm_num)
  have hu2 : u < 2 := by nlinarith [Real.sqrt_nonneg (3 / 2 : ℝ)]
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h0 : bend true u = 0 := by
    simp only [bend, bump, hu, if_true]
    norm_num [smoothTransition_half]
  set t := (u + 3) / 6 with htdef
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rw [htdef]; linarith⟩
  have htu : CrossingModel.param t = u := by simp [CrossingModel.param, htdef]; ring
  have hout : ∀ first : Bool, (planeArc true first).outward t =
      (6 : ℝ) • (⟨1, side first * (8 * u)⟩ : ℂ) := fun first => by
    rw [CrossingModel.outward_of_path rfl (fun _ => planeArc_apply _ _)
      (contDiff_planePath _ _) (Ioo_subset_Icc_self ht), if_neg ht.2.ne, htu, deriv_planePath,
      (deriv_bend h0).2]
  have hne : ∀ first : Bool, (planeArc true first).outward t ≠ 0 := fun first => by
    rw [hout]
    exact smul_ne_zero (by norm_num) fun h => one_ne_zero (congrArg Complex.re h)
  have hp : ∀ first : Bool, (planeArc true first).toFun t = ⟨u, 0⟩ := fun first => by
    rw [planeArc_apply _ _ (Ioo_subset_Icc_self ht), htu]
    simp [planePath, h0]
  have key : ∀ first : Bool, ∃ a : (planeLink true).curves × ℝ,
      a.1.1 = planeArc true first ∧
        (planeLink true).HasDirection ⟨u, 0⟩ a ((planeArc true first).outward t) := fun first => by
    obtain ⟨x, hx⟩ := PlaneMarkedCurve.exists_coe_eq
      (show planeArc true first ∈ (planeLink true).curves by
        cases first <;> simp [planeLink, pairLink])
    refine ⟨(x, t), hx, ⟨?_, ?_⟩, hne first, Or.inl ?_⟩
    · rw [hx]; exact Ioo_subset_Icc_self ht
    · rw [hx]; exact hp first
    · rw [hx]; exact SameRay.refl _
  obtain ⟨a, ha, hv⟩ := key true
  obtain ⟨b, hb, hw⟩ := key false
  refine ⟨⟨u, 0⟩, fun h => by simpa [planeMarked] using h.2, a, b, _, _, ha, hb, hv, hw, ?_⟩
  -- a direction of one strand is none of the other, as their slopes are opposite
  have uniq : ∀ (f : Bool) (c : (planeLink true).curves × ℝ),
      (planeLink true).HasDirection ⟨u, 0⟩ c ((planeArc true f).outward t) →
        c.1.1 = planeArc true f := by
    intro f c hc
    by_contra hcf
    have hc' : c.1.1 = planeArc true (!f) := by
      rcases CrossArcs.eq_or_eq_of_pair c.1 with e | e <;> cases f <;> first
        | exact e
        | exact absurd e hcf
    obtain ⟨⟨hc1, hc2⟩, -, hray⟩ := hc
    rw [hc'] at hc1 hc2 hray
    have hct : c.2 = t :=
      injOn_planeArc true (!f) hc1 (Ioo_subset_Icc_self ht) (hc2.trans (hp _).symm)
    rw [hct, hout, hout] at hray
    have hu1 : 0 < u := Real.sqrt_pos.2 (by norm_num)
    have hslope : side f * (8 * u) ≠ side (!f) * (8 * u) := by
      cases f <;> simp [side] <;> linarith
    rcases hray with h | ⟨-, h⟩ <;>
      obtain ⟨r, hr, e⟩ := h.exists_pos_left
        (smul_ne_zero (by norm_num) fun h => one_ne_zero (congrArg Complex.re h))
        (by simp [Complex.ext_iff]) <;>
      simp [Complex.ext_iff] at e <;> obtain ⟨e1, e2⟩ := e
    · subst e1; exact hslope (by linarith)
    · linarith
  rintro ⟨c, d, hc, hd, hcd⟩
  exact planeArc_ne true ((hcd.2 (uniq true d hd)).symm.trans (uniq false c hc))

end Plane

end Skein.MoveModels

end
