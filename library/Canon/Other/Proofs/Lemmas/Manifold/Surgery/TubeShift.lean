import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Moving cores of solid tori to sections

In a disc the map `w ↦ w + (1 - ‖w‖) v` with `‖v‖ < 1` is a bijection which fixes the boundary
and moves the centre to `v`. So disjoint solid tori with open interiors in a compact space carry a
homeomorphism, homotopic to the identity, which fixes the rest and moves each core to a given
section while keeping every meridian disc.

## Main results

* `Canon.exists_homeomorph_sections`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

/-- The point `w + (1 - ‖w‖) v`. -/
def discPush (v w : ℂ) : ℂ := w + (1 - ‖w‖) • v

theorem norm_discPush_le {v w : ℂ} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) : ‖discPush v w‖ ≤ 1 :=
  calc ‖discPush v w‖ ≤ ‖w‖ + ‖(1 - ‖w‖) • v‖ := norm_add_le _ _
    _ = ‖w‖ + (1 - ‖w‖) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hw)]
    _ ≤ 1 := by nlinarith

theorem norm_discPush_lt {v w : ℂ} (hv : ‖v‖ < 1) (hw : ‖w‖ < 1) : ‖discPush v w‖ < 1 :=
  calc ‖discPush v w‖ ≤ ‖w‖ + ‖(1 - ‖w‖) • v‖ := norm_add_le _ _
    _ = ‖w‖ + (1 - ‖w‖) * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hw.le)]
    _ < 1 := by nlinarith

theorem discPush_injective {v : ℂ} (hv : ‖v‖ < 1) : Function.Injective (discPush v) := by
  intro a b h
  have h' : a - b = (‖a‖ - ‖b‖) • v := by
    simp only [discPush] at h
    rw [sub_smul]
    linear_combination (norm := module) h
  have : ‖a - b‖ ≤ ‖a - b‖ * ‖v‖ :=
    calc ‖a - b‖ = |‖a‖ - ‖b‖| * ‖v‖ := by rw [h', norm_smul, Real.norm_eq_abs]
      _ ≤ ‖a - b‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (norm_nonneg v)
  by_contra hne
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne)]

theorem exists_discPush_eq {v u : ℂ} (hv : ‖v‖ < 1) (hu : ‖u‖ ≤ 1) :
    ∃ w, ‖w‖ ≤ 1 ∧ discPush v w = u := by
  have hc : ContractingWith ⟨‖v‖, norm_nonneg v⟩ fun w => u - (1 - ‖w‖) • v :=
    ⟨hv, LipschitzWith.of_dist_le_mul fun a b => by
      rw [dist_eq_norm, dist_eq_norm,
        show u - (1 - ‖a‖) • v - (u - (1 - ‖b‖) • v) = (‖a‖ - ‖b‖) • v by module,
        norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le a b) (norm_nonneg v)).trans
        (mul_comm _ _).le⟩
  obtain ⟨w, hw, -, -⟩ := hc.exists_fixedPoint u (edist_ne_top _ _)
  have hwu : discPush v w = u := by
    have : u - (1 - ‖w‖) • v = w := hw
    rw [discPush]
    linear_combination (norm := module) -this
  refine ⟨w, le_of_not_gt fun h1 => ?_, hwu⟩
  have h2 : ‖w‖ ≤ ‖u‖ + (‖w‖ - 1) * ‖v‖ :=
    calc ‖w‖ = ‖u + (‖w‖ - 1) • v‖ := by rw [← hwu, discPush]; congr 1; module
      _ ≤ ‖u‖ + (‖w‖ - 1) * ‖v‖ := (norm_add_le _ _).trans_eq (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith)])
  nlinarith [mul_lt_mul_of_pos_left hv (show (0 : ℝ) < ‖w‖ - 1 by linarith)]

/-- The shift of a solid torus along a section. -/
def sectionShift (f : Circle → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1) (p : SolidTorus) : SolidTorus :=
  (p.1, ⟨discPush (f p.1) p.2,
    mem_closedBall_zero_iff.2 (norm_discPush_le (hf _) (mem_closedBall_zero_iff.1 p.2.2))⟩)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type*} [Finite ι]

/-- The cores of disjoint solid tori with open interiors move to sections by a homeomorphism
homotopic to the identity. -/
theorem exists_homeomorph_sections {h : ι → SolidTorus → X} (hh : ∀ i, IsClosedEmbedding (h i))
    (hdisj : ∀ i j p q, h i p = h j q → i = j) (ho : ∀ i, IsOpen (h i '' SolidTorus.openPart))
    {f : ι → Circle → ℂ} (hfc : ∀ i, Continuous (f i)) (hf : ∀ i a, ‖f i a‖ < 1) :
    ∃ Φ : X ≃ₜ X, (Φ : C(X, X)).Homotopic (ContinuousMap.id X) ∧
      (∀ i p, Φ (h i p) = h i (sectionShift (f i) (fun a => (hf i a).le) p)) ∧
      ∀ x, (∀ i, x ∉ h i '' SolidTorus.openPart) → Φ x = x := by
  classical
  have hfs : ∀ i (s : I) (a : Circle), ‖(s : ℝ) • f i a‖ < 1 := fun i s a => by
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    nlinarith [hf i a, s.2.2, s.2.1, norm_nonneg (f i a)]
  let G : I × X → X := fun q => if hx : ∃ i p, h i p = q.2 then
      h hx.choose (sectionShift (fun a => (q.1 : ℝ) • f hx.choose a)
        (fun a => (hfs _ q.1 a).le) hx.choose_spec.choose)
    else q.2
  have hG : ∀ (s : I) i p, G (s, h i p) =
      h i (sectionShift (fun a => (s : ℝ) • f i a) (fun a => (hfs i s a).le) p) := by
    intro s i p
    have hx : ∃ j q, h j q = h i p := ⟨i, p, rfl⟩
    have key : ∀ j q, h j q = h i p →
        h j (sectionShift (fun a => (s : ℝ) • f j a) (fun a => (hfs j s a).le) q) =
          h i (sectionShift (fun a => (s : ℝ) • f i a) (fun a => (hfs i s a).le) p) := fun j q e =>
              by
      obtain rfl := hdisj _ _ _ _ e
      rw [(hh j).injective e]
    simp only [G, dif_pos hx]
    exact key _ _ hx.choose_spec.choose_spec
  let O : Set X := ⋃ i, h i '' SolidTorus.openPart
  have hfix : ∀ s x, x ∉ O → G (s, x) = x := by
    intro s x hx
    by_cases he : ∃ i p, h i p = x
    · obtain ⟨i, p, rfl⟩ := he
      rw [hG]
      have hp : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2)
        (not_lt.1 fun hlt => hx (mem_iUnion.2 ⟨i, p, hlt, rfl⟩))
      exact congrArg (h i) (Prod.ext rfl (Subtype.ext (by simp [sectionShift, discPush, hp])))
    · simp only [G, dif_neg he]
  have hGc : Continuous G := by
    let A : Option ι → Set (I × X) := fun o =>
      o.elim (univ ×ˢ Oᶜ) fun i => univ ×ˢ range (h i)
    refine (locallyFinite_of_finite A).continuous (iUnion_eq_univ_iff.2 fun q => ?_) (fun o => ?_)
      fun o => ?_
    · by_cases hq : q.2 ∈ O
      · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hq
        exact ⟨some i, mem_univ _, p, hp⟩
      · exact ⟨none, mem_univ _, hq⟩
    · cases o with
      | none => exact isClosed_univ.prod (isOpen_iUnion ho).isClosed_compl
      | some i => exact isClosed_univ.prod (hh i).isClosed_range
    · cases o with
      | none => exact continuousOn_snd.congr fun q hq => hfix q.1 q.2 hq.2
      | some i =>
        have hemb : IsClosedEmbedding (Prod.map (id : I → I) (h i)) :=
          IsClosedEmbedding.id.prodMap (hh i)
        have hrange : A (some i) = range (Prod.map (id : I → I) (h i)) := by
          rw [range_prodMap, range_id]
          rfl
        rw [hrange, ← image_univ, hemb.isEmbedding.isInducing.continuousOn_image_iff,
          continuousOn_univ]
        rw [show G ∘ Prod.map id (h i) = fun r : I × SolidTorus => h i (sectionShift
          (fun a => (r.1 : ℝ) • f i a) (fun a => (hfs i r.1 a).le) r.2) from
          funext fun r => hG r.1 i r.2]
        refine (hh i).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          (Continuous.subtype_mk ?_ _))
        simp only [discPush]
        exact (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).add
          ((continuous_const.sub (continuous_subtype_val.comp
            (continuous_snd.comp continuous_snd)).norm).smul
            ((continuous_subtype_val.comp continuous_fst).smul
              ((hfc i).comp (continuous_fst.comp continuous_snd))))
  let Φ₀ : X → X := fun x => G (1, x)
  have hΦ : ∀ i p, Φ₀ (h i p) = h i (sectionShift (f i) (fun a => (hf i a).le) p) := fun i p => by
    simp only [Φ₀, hG, Set.Icc.coe_one, one_smul]
  have hmem : ∀ i p, Φ₀ (h i p) ∈ h i '' SolidTorus.openPart ↔
      p ∈ SolidTorus.openPart := fun i p => by
    rw [hΦ, (hh i).injective.mem_set_image]
    refine ⟨fun hlt => show ‖(p.2 : ℂ)‖ < 1 from not_le.1 fun h1 => ?_, fun hp => norm_discPush_lt
        (hf i _) hp⟩
    have hp : ‖(p.2 : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 p.2.2) h1
    simp [SolidTorus.openPart, sectionShift, discPush, hp] at hlt
  have hfix' : ∀ x ∉ O, Φ₀ x = x := hfix 1
  have hbij : Function.Bijective Φ₀ := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ O
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
        have himg := (hmem i p).2 hp
        by_cases hy : y ∈ O
        · obtain ⟨j, q, -, rfl⟩ := mem_iUnion.1 hy
          rw [hΦ, hΦ] at hxy
          obtain rfl := hdisj _ _ _ _ hxy
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hh _).injective hxy)
          have h2' := congrArg Subtype.val h2
          simp only [sectionShift] at h1 h2'
          rw [← h1] at h2'
          exact congrArg (h _) (Prod.ext h1 (Subtype.ext (discPush_injective (hf _ _) h2')))
        · rw [hxy, hfix' y hy] at himg
          exact (hy (mem_iUnion.2 ⟨i, himg⟩)).elim
      · by_cases hy : y ∈ O
        · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hy
          have himg := (hmem j q).2 hq
          rw [← hxy, hfix' x hx] at himg
          exact (hx (mem_iUnion.2 ⟨j, himg⟩)).elim
        · rw [← hfix' x hx, ← hfix' y hy]
          exact hxy
    · intro y
      by_cases hy : y ∈ O
      · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨w, hw, hwq⟩ := exists_discPush_eq (hf i q.1) (mem_closedBall_zero_iff.1 q.2.2)
        refine ⟨h i (q.1, ⟨w, mem_closedBall_zero_iff.2 hw⟩), ?_⟩
        rw [hΦ]
        exact congrArg (h i) (Prod.ext rfl (Subtype.ext hwq))
      · exact ⟨y, hfix 1 y hy⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ₀ hbij)
    (hGc.comp (Continuous.prodMk_right 1)), ?_, hΦ, fun x hx => hfix 1 x ?_⟩
  · refine ⟨ContinuousMap.Homotopy.symm
      { toContinuousMap := ⟨G, hGc⟩, map_zero_left := fun x => ?_, map_one_left := fun x => rfl }⟩
    by_cases hx : x ∈ O
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      show G (0, h i p) = h i p
      rw [hG]
      exact congrArg (h i) (Prod.ext rfl (Subtype.ext (by simp [sectionShift, discPush])))
    · exact hfix 0 x hx
  · simpa [O] using hx

end Canon

end
