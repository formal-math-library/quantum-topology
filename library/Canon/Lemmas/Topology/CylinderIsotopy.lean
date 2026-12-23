/-
Isotopies of a solid cylinder that keep its axis.
-/
import Canon.Lemmas.Topology.SupportedIsotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isotopies of a solid cylinder

Isotopies of a solid cylinder that rest on its boundary change the parameter of its axis.

## Main results

* `DefectTQFT.exists_restrict_isotopy`: isotopies of a space restrict to subspaces.
* `DefectTQFT.exists_orderIso_of_forall_mem_range`: the parameter of an embedded interval.
* `DefectTQFT.exists_axis_isotopy`: the change of the parameter of the axis.
-/

open Set Topology Function Metric DecompositionSpace
open scoped unitInterval

noncomputable section

namespace DefectTQFT

/-- An isotopy of a space whose support lies in a subspace is one of the subspace. -/
theorem exists_restrict_isotopy {W E : Type*} [TopologicalSpace W] [TopologicalSpace E] {j : W → E}
    (hj : IsEmbedding j) {C : Set E} {O : Set W} (hC : C ⊆ j '' O) (Φ : SupportedIsotopy E C) :
    ∃ Ψ : SupportedIsotopy W O, ∀ t w, j (Ψ.slice t w) = Φ.slice t (j w) := by
  have h1 (t : I) (x : E) (hx : x ∈ range j) : Φ.slice t x ∈ range j := by
    by_cases h : Φ.slice t x ∈ C
    · exact image_subset_range _ _ (hC h)
    · have := Φ.slice_of_notMem t h
      rwa [(Φ.slice t).injective this]
  have h2 (t : I) (x : E) (hx : x ∈ range j) : (Φ.slice t).symm x ∈ range j := by
    by_cases h : (Φ.slice t).symm x ∈ C
    · exact image_subset_range _ _ (hC h)
    · rwa [← Φ.slice_of_notMem t h, Homeomorph.apply_symm_apply]
  choose k hk using fun q : I × W => h1 q.1 (j q.2) ⟨q.2, rfl⟩
  choose l hl using fun q : I × W => h2 q.1 (j q.2) ⟨q.2, rfl⟩
  have hkc : Continuous k := hj.isInducing.continuous_iff.2 <|
    (Φ.track.continuous.snd.comp (continuous_fst.prodMk (hj.continuous.comp continuous_snd))).congr
      fun q => (hk q).symm
  have hlc : Continuous l := hj.isInducing.continuous_iff.2 <|
    (Φ.track.symm.continuous.snd.comp
      (continuous_fst.prodMk (hj.continuous.comp continuous_snd))).congr fun q => (hl q).symm
  refine ⟨⟨⟨⟨fun q => (q.1, k q), fun q => (q.1, l q), fun q => Prod.ext rfl (hj.injective ?_),
    fun q => Prod.ext rfl (hj.injective ?_)⟩, continuous_fst.prodMk hkc, continuous_fst.prodMk hlc⟩,
    fun q => rfl, fun w => Prod.ext rfl (hj.injective ?_),
    fun t w hw => Prod.ext rfl (hj.injective ?_)⟩, fun t w => hk (t, w)⟩
  · rw [hl, hk, Homeomorph.symm_apply_apply]
  · rw [hk, hl, Homeomorph.apply_symm_apply]
  · exact (hk _).trans (Φ.slice_zero _)
  · refine (hk _).trans (Φ.slice_of_notMem t fun h => hw ?_)
    obtain ⟨w', hw', h⟩ := hC h
    exact (show w' = w from hj.injective h) ▸ hw'

/-- Two embedded intervals with the same ends, one of them in the other, are the same up to an
increasing change of the parameter. -/
theorem exists_orderIso_of_forall_mem_range {X : Type*} [TopologicalSpace X] [T2Space X]
    {γ γ' : I → X} (hγ : Continuous γ) (hi : Injective γ) (hγ' : Continuous γ') (hi' : Injective γ')
    (h0 : γ 0 = γ' 0) (h1 : γ 1 = γ' 1) (h : ∀ s, γ s ∈ range γ') :
    ∃ μ : I ≃o I, ∀ s, γ (μ s) = γ' s := by
  choose ν hν using h
  have hνc : Continuous ν := (hγ'.isClosedEmbedding hi').isInducing.continuous_iff.2
    (hγ.congr fun s => (hν s).symm)
  have hν0 : ν 0 = 0 := hi' ((hν 0).trans h0)
  have hν1 : ν 1 = 1 := hi' ((hν 1).trans h1)
  have hνm : StrictMono ν := hνc.strictMono_of_inj_boundedOrder (by
    change ν 0 ≤ ν 1
    rw [hν0]
    exact (ν 1).2.1) fun s s' hs => hi (by rw [← hν s, hs, hν])
  have hνs : Surjective ν := fun s => mem_range_of_exists_le_of_exists_ge hνc
    ⟨0, hν0.trans_le bot_le⟩ ⟨1, le_top.trans_eq hν1.symm⟩
  refine ⟨(hνm.orderIsoOfSurjective ν hνs).symm, fun s => ?_⟩
  rw [← hν]
  exact congrArg γ' ((hνm.orderIsoOfSurjective ν hνs).apply_symm_apply s)

/-- The part of the solid cylinder where isotopies may move points. -/
def cylinderInterior : Set (closedBall (0 : ℂ) 1 × I) :=
  {w | ‖(w.1 : ℂ)‖ < 1 ∧ w.2 ≠ 0 ∧ w.2 ≠ 1}

/-- Increasing homeomorphisms of the axis of a solid cylinder are ends of isotopies. -/
theorem exists_axis_isotopy (μ : I ≃o I) : ∃ Φ : SupportedIsotopy _ cylinderInterior,
    (∀ t w, (Φ.slice t w).1 = w.1) ∧ ∀ w, (w.1 : ℂ) = 0 → (Φ.slice 1 w).2 = μ w.2 := by
  let κ (q : I × closedBall (0 : ℂ) 1) : I := ⟨q.1 * (1 - ‖(q.2 : ℂ)‖),
    mul_nonneg q.1.2.1 (sub_nonneg.2 (mem_closedBall_zero_iff.1 q.2.2)),
    mul_le_one₀ q.1.2.2 (sub_nonneg.2 (mem_closedBall_zero_iff.1 q.2.2))
      (sub_le_self _ (norm_nonneg _))⟩
  let m (r s : I) : I := ⟨(1 - r) * s + r * μ s, by
    have h1 := sub_nonneg.2 r.2.2
    exact ⟨add_nonneg (mul_nonneg h1 s.2.1) (mul_nonneg r.2.1 (μ s).2.1),
      by nlinarith [mul_le_mul_of_nonneg_left s.2.2 h1, mul_le_mul_of_nonneg_left (μ s).2.2 r.2.1]⟩⟩
  have hκ : Continuous κ := .subtype_mk (by fun_prop) _
  have hm : Continuous fun q : I × I => m q.1 q.2 := by
    have := μ.continuous
    exact .subtype_mk (by fun_prop) _
  have h0 : μ 0 = 0 := μ.map_bot
  have h1 : μ 1 = 1 := μ.map_top
  have hm0 (r) : m r 0 = 0 := Subtype.ext (by simp [m, h0])
  have hm1 (r) : m r 1 = 1 := Subtype.ext (by simp [m, h1])
  have hmono (r : I) : StrictMono (m r) := fun s s' h => by
    have := convex_Ioi (0 : ℝ) (mem_Ioi.2 (sub_pos.2 h)) (mem_Ioi.2 (sub_pos.2 (μ.strictMono h)))
      (sub_nonneg.2 r.2.2) r.2.1 (sub_add_cancel _ _)
    rw [mem_Ioi, smul_eq_mul, smul_eq_mul] at this
    exact Subtype.mk_lt_mk.2 (by linarith)
  have hsurj (r : I) : Surjective (m r) := fun s =>
    mem_range_of_exists_le_of_exists_ge (hm.comp (Continuous.prodMk_right r))
      ⟨0, by rw [hm0]; exact s.2.1⟩ ⟨1, by rw [hm1]; exact s.2.2⟩
  let T (q : I × closedBall (0 : ℂ) 1 × I) : I × closedBall (0 : ℂ) 1 × I :=
    (q.1, q.2.1, m (κ (q.1, q.2.1)) q.2.2)
  have hT : Continuous T := by fun_prop
  have hb : Bijective T := by
    refine ⟨fun q q' h => ?_, fun q => ?_⟩
    · obtain ⟨t, z, s⟩ := q
      obtain ⟨t', z', s'⟩ := q'
      obtain rfl : t = t' := congrArg Prod.fst h
      obtain rfl : z = z' := congrArg (fun q => q.2.1) h
      exact congrArg (fun s => (t, z, s)) ((hmono _).injective (congrArg (fun q => q.2.2) h))
    · obtain ⟨s, hs⟩ := hsurj (κ (q.1, q.2.1)) q.2.2
      exact ⟨(q.1, q.2.1, s), Prod.ext rfl (Prod.ext rfl hs)⟩
  have hκ0 (z) : κ (0, z) = 0 := Subtype.ext (by simp [κ])
  have hm00 (s) : m 0 s = s := Subtype.ext (by simp [m])
  refine ⟨⟨hT.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T hb), fun q => rfl,
    fun w => Prod.ext rfl (Prod.ext rfl ?_), fun t w hw => Prod.ext rfl (Prod.ext rfl ?_)⟩,
    fun t w => rfl, fun w hw => ?_⟩
  · exact (congrArg (m · w.2) (hκ0 _)).trans (hm00 _)
  · change m (κ (t, w.1)) w.2 = w.2
    by_cases h1 : w.2 = 0
    · rw [h1, hm0]
    by_cases h2 : w.2 = 1
    · rw [h2, hm1]
    · have h3 : ‖(w.1 : ℂ)‖ = 1 := (mem_closedBall_zero_iff.1 w.1.2).antisymm
        (not_lt.1 fun h => hw ⟨h, h1, h2⟩)
      rw [show κ (t, w.1) = 0 from Subtype.ext (by simp [κ, h3]), hm00]
  · change m (κ (1, w.1)) w.2 = μ w.2
    rw [show κ (1, w.1) = 1 from Subtype.ext (by simp [κ, hw])]
    exact Subtype.ext (by simp [m])

end DefectTQFT
