/-
The index at a charge is the index at its peripheral class.
-/
import Canon.Lemmas.ThreeDIndex.Homology.Linear
import Canon.Lemmas.ThreeDIndex.Homology.Turning
import Canon.Lemmas.ThreeDIndex.Homology.Fitted

/-!
# Charges and peripheral classes

For meridians `μ` and longitudes `λ` the row of turning numbers of the charge `(m, e)` differs
from that of every essential multicurve of the class `∑ (e μ - m λ)` by a shift of the edge
weights, since turnings are linear in the class.  So the index at the charge is the index at the
class.

## Main results

* `TuraevViro.GluedTetrahedra.IsTorusCusped.isIndexSum_chargeTurning_iff`: the index at a charge.
-/

noncomputable section

open Finset Equiv HahnSeries

namespace TuraevViro.GluedTetrahedra

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The flux of a multicurve on the dart surface of the cusps. -/
theorem flux_turn_toCurves (h : T.IsOrientedIdeal) (γ : T.NormalMulticurve) (s : T.Wedge) :
    (cuspDarts h).flux (γ.toCurves h).turn s =
      T.sideFlux γ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) := by
  rw [sideFlux_eq _ _ _ s.2.2]
  simp only [DartSurface.flux]
  rw [NormalMulticurve.turn_toCurves, NormalMulticurve.turn_toCurves]
  simp [cuspDarts, turnWedge, Perm.mul_apply]

/-- The boundaries of the cusps are those of the dart surface. -/
theorem mem_peripheralBoundaries_iff (h : T.IsOrientedIdeal) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : ∀ t a, φ t a a = 0) :
    φ ∈ T.peripheralBoundaries ↔
      (cuspDarts h).IsBoundary fun s => φ s.1 (s.2.1 0) (s.2.1 1) := by
  have key : ∀ u (s : T.Wedge), T.sideFlux (T.vertexWeight u) s.1 (s.2.1 0) (s.2.1 1) =
      (cuspDarts h).flux (fun c => u ((cuspDarts h).vert c)) s := fun u s => by
    rw [sideFlux_eq _ _ _ s.2.2]
    simp [DartSurface.flux, vertexWeight, cuspDarts, turnWedge, Wedge.corner, Perm.mul_apply]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, key u⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, funext fun t => funext fun a => funext fun b => ?_⟩
    by_cases hab : a = b
    · subst hab
      rw [hφ]
      refine sum_eq_zero fun π hπ => ?_
      simp only [mem_filter, mem_univ, true_and] at hπ
      exact absurd (π.injective (hπ.2.1.trans hπ.2.2.symm)) (by decide)
    obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    exact (key u (t, ⟨π, hπ⟩)).trans (hu (t, ⟨π, hπ⟩)).symm

/-- Every cycle of the dart surface is the flux of a multicurve. -/
theorem exists_toCurves_flux_eq (h : T.IsOrientedIdeal) {F : T.Wedge → ℤ}
    (hF : (cuspDarts h).IsCycle F) :
    ∃ γ : T.NormalMulticurve, (cuspDarts h).flux (γ.toCurves h).turn = F := by
  classical
  set A := DartSurface.coherentCurves hF
  have hfit : IsFitted not (cornerList A.arcs) :=
    (isFitted_iff h (fun b => Bool.not_not b) _).2 (by
      simpa only [cornerList_wedge] using A.arcs_glue)
  refine ⟨hfit.toMulticurve h (fun t a => by simp [cornerList]), ?_⟩
  have e : ((hfit.toMulticurve h (fun t a => by simp [cornerList])).toCurves h).turn = A.turn :=
    funext fun s => by
      simp only [DartSurface.Curves.turn, NormalMulticurve.toCurves, IsFitted.toMulticurve,
        cornerList_wedge]
  rw [e, DartSurface.turn_coherentCurves, hF.flux_coherent]

open Classical in
/-- The corner numbers of a charge differ by balanced weights from those of every essential
multicurve of its class. -/
theorem IsTorusCusped.chargeCorners_sub_mem_balanced (hT : T.IsTorusCusped)
    {μ lam : T.Cusp → T.NormalMulticurve} (hb : T.IsPeripheralBasis μ lam) (m e : T.Cusp → ℤ)
    {γ : T.NormalMulticurve} (hγ : γ.IsEssential)
    (hx : γ.homologyClass = ∑ h, (e h • (μ h).homologyClass - m h • (lam h).homologyClass)) :
    (∑ h, (e h • ((μ h).toCurves hT.1).turn - m h • ((lam h).toCurves hT.1).turn)) -
        (γ.toCurves hT.1).turn ∈ DartSurface.balanced (cuspDarts hT.1) := by
  set K := cuspDarts hT.1
  set cz : T.Tet × Fin 4 → T.Cusp := fun x => T.cuspAt x.1 x.2
  have hflat := hT.isFlat_cuspDarts
  have hcz : ∀ s, cz (K.tri (K.glue s)) = cz (K.tri s) := fun s => by
    have hv : ∀ c, CuspVertex.cusp T (K.vert c) = cz (K.tri c) := fun c => rfl
    have := congrArg (CuspVertex.cusp T) (K.vert_glue s)
    rwa [hv, hv, K.tri_next, K.tri_next, K.tri_next] at this
  let fl : T.NormalMulticurve → T.Wedge → ℤ := fun δ => K.flux (δ.toCurves hT.1).turn
  have hcyc : ∀ δ, K.IsCycle (fl δ) := fun δ => (δ.toCurves hT.1).isCycle_flux
  have hoff : ∀ {δ : T.NormalMulticurve} {h : T.Cusp}, δ.LiesOn h →
      ∀ s, cz (K.tri s) ≠ h → fl δ s = 0 := fun {δ h} hl s hs => by
    have h0 : ∀ c, δ.arcs s.1 (s.2.1 0) c = [] :=
      fun c => not_not.1 fun hne => hs (hl _ _ _ hne)
    show K.flux (δ.toCurves hT.1).turn s = 0
    rw [flux_turn_toCurves, sideFlux_eq _ _ _ s.2.2]
    simp [NormalMulticurve.cornerTurning, h0, signedCount]
  have hfl : ∀ δ s, fl δ s = T.sideFlux δ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) :=
    fun δ s => flux_turn_toCurves hT.1 δ s
  -- combinations of the basis
  let comb : (T.Cusp → ℤ × ℤ) → T.Wedge → ℤ := fun c =>
    ∑ h, ((c h).1 • fl (μ h) + (c h).2 • fl (lam h))
  have hclass : ∀ (c : T.Cusp → ℤ × ℤ) (δ : T.NormalMulticurve),
      δ.homologyClass = ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass) ↔
        K.IsBoundary (fl δ - comb c) := by
    intro c δ
    let cy : T.NormalMulticurve → T.peripheralCycles := fun δ =>
      ⟨T.sideFlux δ.cornerTurning, δ.sideFlux_mem_peripheralCycles⟩
    have e1 : ∑ h, ((c h).1 • (μ h).homologyClass + (c h).2 • (lam h).homologyClass) =
        QuotientAddGroup.mk' _ (∑ h, ((c h).1 • cy (μ h) + (c h).2 • cy (lam h))) := by
      simp only [map_sum, map_add, map_zsmul]
      rfl
    rw [e1, show δ.homologyClass = QuotientAddGroup.mk' _ (cy δ) from rfl,
      eq_comm, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf, mem_peripheralBoundaries_iff hT.1
        (fun t a => (-∑ h, ((c h).1 • cy (μ h) + (c h).2 • cy (lam h)) + cy δ).2.1 t a)]
    refine iff_of_eq (congrArg _ (funext fun s => ?_))
    simp only [comb, hfl, cy, AddSubgroup.coe_add, AddSubgroup.coe_neg,
      AddSubgroup.val_finsetSum, AddSubgroup.coe_zsmul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply]
    ring
  have hcomb : ∀ c, K.IsCycle (comb c) := fun c => by
    refine Finset.sum_induction _ (fun F => K.IsCycle F) (fun _ _ => DartSurface.IsCycle.add)
      DartSurface.IsCycle.zero fun h _ => ((hcyc _).smul _).add ((hcyc _).smul _)
  have hpart : ∀ c h, K.onPart cz h (comb c) = (c h).1 • fl (μ h) + (c h).2 • fl (lam h) :=
      fun c h => funext fun s => by
    simp only [DartSurface.onPart, comb, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hs
    · refine sum_eq_single h (fun h' _ hne => ?_) (by simp)
      rw [hoff (hb.1 h').2.2.1 s (hs ▸ hne.symm), hoff (hb.1 h').2.2.2 s (hs ▸ hne.symm)]
      ring
    · rw [hoff (hb.1 h).2.2.1 s hs, hoff (hb.1 h).2.2.2 s hs]
      ring
  have hspan : ∀ h F, K.IsCycle F → (∀ s, cz (K.tri s) ≠ h → F s = 0) →
      ∃! c : ℤ × ℤ, K.IsBoundary (F - (c.1 • fl (μ h) + c.2 • fl (lam h))) := by
    intro h F hF hFh
    obtain ⟨δ, hδ⟩ := exists_toCurves_flux_eq hT.1 hF
    obtain ⟨c, hc⟩ := hb.2.2 δ.homologyClass
    have h1 := ((hclass c δ).1 hc.symm).onPart hcz h
    have e : K.onPart cz h (fl δ - comb c) = F - ((c h).1 • fl (μ h) + (c h).2 • fl (lam h)) := by
      rw [← hpart c h]
      funext s
      simp only [DartSurface.onPart, Pi.sub_apply, show fl δ = F from hδ]
      split_ifs with hs
      · rfl
      · simp [hFh s hs]
    rw [e] at h1
    refine ⟨c h, h1, fun d hd => ?_⟩
    let c' : T.Cusp → ℤ × ℤ := fun h' => if h' = h then d else 0
    have e' : comb c' = d.1 • fl (μ h) + d.2 • fl (lam h) :=
      (sum_eq_single h (fun h' _ hne => by simp [c', if_neg hne]) (by simp)).trans (by simp [c'])
    let c'' : T.Cusp → ℤ × ℤ := fun h' => if h' = h then c h else 0
    have e'' : comb c'' = (c h).1 • fl (μ h) + (c h).2 • fl (lam h) :=
      (sum_eq_single h (fun h' _ hne => by simp [c'', if_neg hne]) (by simp)).trans (by simp [c''])
    have hd' : δ.homologyClass = _ := (hclass c' δ).2 (by rw [e', show fl δ = F from hδ]; exact hd)
    have hc'' : δ.homologyClass = _ :=
      (hclass c'' δ).2 (by rw [e'', show fl δ = F from hδ]; exact h1)
    simpa [c', c''] using congrFun (hb.2.1 (hd'.symm.trans hc'')) h
  have hcl : ∀ δ : T.NormalMulticurve, δ.IsEssential →
      (QuotientAddGroup.mk (δ.toCurves hT.1).turn : _ ⧸ DartSurface.balanced K) =
        K.classTurning (fl δ) := fun δ hδ =>
    DartSurface.mk_turn_eq_classTurning hflat (hδ.isEssential_toCurves hT.1) (hcyc δ) (by
      rw [sub_self]; exact DartSurface.IsBoundary.zero)
  set c₀ : T.Cusp → ℤ × ℤ := fun h => (e h, -m h)
  have hγ₀ : K.IsBoundary (fl γ - comb c₀) := (hclass c₀ γ).1 (hx.trans (sum_congr rfl fun h _ => by
    simp [c₀, sub_eq_add_neg]))
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero, hcl γ hγ,
    DartSurface.classTurning_congr hflat (hcyc γ) (hcomb c₀) hγ₀,
    DartSurface.classTurning_eq_sum_onPart hflat hcz (hcomb c₀), QuotientAddGroup.mk_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [hpart, DartSurface.classTurning_smul_add_smul hflat hcz (hcyc _) (hcyc _)
      (hoff (hb.1 h).2.2.1) (hoff (hb.1 h).2.2.2) (hspan h), ← hcl _ (hb.1 h).1,
    ← hcl _ (hb.1 h).2.1, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul,
    QuotientAddGroup.mk_zsmul]
  simp [c₀, sub_eq_add_neg]
  rfl

open Classical in
/-- The summands at a charge are those of any essential multicurve of its class, shifted. -/
theorem IsTorusCusped.exists_indexSummand_chargeTurning_eq (hT : T.IsTorusCusped)
    {μ lam : T.Cusp → T.NormalMulticurve} (hb : T.IsPeripheralBasis μ lam) (m e : T.Cusp → ℤ)
    {γ : T.NormalMulticurve} (hγ : γ.IsEssential)
    (hx : γ.homologyClass = ∑ h, (e h • (μ h).homologyClass - m h • (lam h).homologyClass)) :
    ∃ K : T.Edge → ℤ, ∀ k,
      T.indexSummand (T.chargeTurning μ lam m e) k = T.indexSummand γ.turningNumber (k + K) := by
  obtain ⟨u, κ, hw, hbal⟩ := hT.chargeCorners_sub_mem_balanced hb m e hγ hx
  have hcorner : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 →
      ∑ h, (e h * (μ h).cornerTurning t (π 0) (π 1) - m h * (lam h).cornerTurning t (π 0) (π 1)) =
        γ.cornerTurning t (π 0) (π 1) + (T.vertexWeight u t (π 0) (π 1) + κ (t, π 0)) :=
      fun t π hπ => by
    have := hw (t, ⟨π, hπ⟩)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      NormalMulticurve.turn_toCurves] at this
    change _ = u (T.vertexAt (Wedge.corner T (t, ⟨π, hπ⟩))) + κ (t, π 0) at this
    simp only [Wedge.corner] at this
    rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 1))]
    linarith
  refine ⟨fun e => ∑ v with CuspVertex.edge T v = e, u v, fun k => ?_⟩
  set K : T.Edge → ℤ := fun e => ∑ v with CuspVertex.edge T v = e, u v
  have hrow : ∀ t j, T.weightedRow k (T.chargeTurning μ lam m e) t j =
      T.weightedRow (k + K) γ.turningNumber t j + ∑ a, κ (t, a) := fun t j => by
    have hc : T.chargeTurning μ lam m e t j = γ.turningNumber t j +
        (∑ x, K x * (T.edgeCount x t j : ℤ) + ∑ a, κ (t, a)) := by
      rw [← sum_cornerWeight_eq hT.1 u κ]
      simp only [chargeTurning, NormalMulticurve.turningNumber, mul_sum, ← sum_sub_distrib]
      rw [sum_comm, ← sum_add_distrib]
      exact sum_congr rfl fun π hπ => hcorner t π (mem_filter.1 hπ).2.1
    simp only [weightedRow, hc, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  simp only [indexSummand, hrow, symmetricIndex_add, prod_mul_distrib, prod_negVarPow]
  rw [← mul_assoc, ← negVarPow_add]
  congr 2
  have hK : ∑ e, K e = ∑ v, u v := sum_fiberwise _ _ _
  rw [sum_neg_distrib, ← Fintype.sum_prod_type' (fun t a => κ (t, a))]
  simp only [Pi.add_apply, sum_add_distrib, hK, Prod.mk.eta]
  linarith

/-- **The index at a charge is the index at its class:** for meridians and longitudes, the index
sum at the turning numbers of `(m, e)` is the index at the peripheral class `∑ (e μ - m λ)`. -/
theorem IsTorusCusped.isIndexSum_chargeTurning_iff (hT : T.IsTorusCusped)
    {μ lam : T.Cusp → T.NormalMulticurve} (hb : T.IsPeripheralBasis μ lam) (m e : T.Cusp → ℤ)
    (I : LaurentSeries ℤ) :
    T.IsIndexSum (T.chargeTurning μ lam m e) I ↔ T.IsPeripheralIndex
      (∑ h, (e h • (μ h).homologyClass - m h • (lam h).homologyClass)) I := by
  refine ⟨fun hI => ⟨exists_essential_homologyClass hT.1 _, fun γ hγ hx => ?_⟩, fun hI => ?_⟩
  · obtain ⟨K, hK⟩ := hT.exists_indexSummand_chargeTurning_eq hb m e hγ hx
    exact hI.of_shift (K := -K) fun k => by rw [hK, neg_add_cancel_right]
  · obtain ⟨⟨γ, hγ, hx⟩, hall⟩ := hI
    obtain ⟨K, hK⟩ := hT.exists_indexSummand_chargeTurning_eq hb m e hγ hx
    exact (hall γ hγ hx).of_shift hK

end TuraevViro.GluedTetrahedra

end
