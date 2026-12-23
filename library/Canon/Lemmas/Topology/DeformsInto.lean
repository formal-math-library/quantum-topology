/-
Deformations of a subset of a space into a smaller one, which stays fixed.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.UnitInterval

/-!
# Deformations into a subset

For subsets `T` and `Q` of a space, `Q` deforms into `T` if there is a homotopy of the inclusion
of `Q` through maps into `Q` which fixes the points of `T` and ends in `T`.  For `T ⊆ Q` this
says that `T` is a strong deformation retract of `Q`.  These deformations are glued from
deformations of closed pieces, carried along embeddings and multiplied.

## Main results

* `Set.DeformsInto.image`, `Set.DeformsInto.union`, `Set.DeformsInto.prod`: the operations.
* `Set.deformsInto_Iio_zero`, `Set.deformsInto_radial`: half-open intervals and radial pieces.
* `Set.DeformsInto.exists_homotopyEquiv`: the inclusion is a homotopy equivalence.
* `Set.isOpen_union_image`: a piece with an open part of the closed other one is open.
-/

open Set Function Topology
open scoped unitInterval

namespace Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The set `Q` deforms into the set `T`: a homotopy of the inclusion of `Q` stays in `Q`, fixes
the points of `T` and ends in `T`. -/
def DeformsInto (Q T : Set X) : Prop :=
  ∃ H : C(I × Q, X), (∀ x, H (0, x) = x) ∧ (∀ p, H p ∈ Q) ∧
    (∀ t (x : Q), x.1 ∈ T → H (t, x) = x) ∧ ∀ x, H (1, x) ∈ T

/-- A set deforms into every set containing it. -/
theorem deformsInto_of_subset {Q T : Set X} (h : Q ⊆ T) : DeformsInto Q T :=
  ⟨⟨fun p => p.2, by fun_prop⟩, fun _ => rfl, fun p => p.2.2, fun _ _ _ => rfl,
    fun x => h x.2⟩

/-- Deformations are carried along embeddings. -/
theorem DeformsInto.image {Q T : Set X} (h : DeformsInto Q T) {f : X → Y} (hf : IsEmbedding f) :
    DeformsInto (f '' Q) (f '' T) := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  let e : Q ≃ₜ ↥(f '' Q) := (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  have he : ∀ x, (e x : Y) = f x := fun _ => rfl
  have he' : ∀ y, f (e.symm y) = y := fun y => by rw [← he, e.apply_symm_apply]
  refine ⟨⟨fun p => f (H (p.1, e.symm p.2)), hf.continuous.comp (by fun_prop)⟩,
    fun y => ?_, fun p => mem_image_of_mem f (hQ _), fun t y hy => ?_,
    fun y => mem_image_of_mem f (h1 _)⟩
  · show f (H (0, e.symm y)) = y
    rw [h0, he']
  · obtain ⟨x, hx, hxy⟩ := hy
    show f (H (t, e.symm y)) = y
    rw [hT t _ (hf.injective (hxy.trans (he' y).symm) ▸ hx), he']

/-- Deformations of two pieces lying in closed sets glue, if the two smaller sets contain the
common part of the pieces. -/
theorem DeformsInto.union {Q Q' T T' A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hQA : Q ⊆ A) (hQ'B : Q' ⊆ B) (hTQ : T ⊆ Q) (hTQ' : T' ⊆ Q')
    (hAB : A ∩ B ∩ (Q ∪ Q') ⊆ T ∩ T') (h : DeformsInto Q T) (h' : DeformsInto Q' T') :
    DeformsInto (Q ∪ Q') (T ∪ T') := by
  classical
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  obtain ⟨H', h0', hQ', hT', h1'⟩ := h'
  let S : Set X := Q ∪ Q'
  have hback : ∀ x ∈ S, x ∈ A → x ∈ Q := fun x hx hxA =>
    hx.elim id fun hx' => hTQ (hAB ⟨⟨hxA, hQ'B hx'⟩, hx⟩).1
  have hback' : ∀ x ∈ S, x ∈ B → x ∈ Q' := fun x hx hxB =>
    hx.elim (fun hx' => hTQ' (hAB ⟨⟨hQA hx', hxB⟩, hx⟩).2) id
  let F : I × S → X := fun p =>
    if hp : p.2.1 ∈ Q then H (p.1, ⟨p.2, hp⟩) else H' (p.1, ⟨p.2, p.2.2.resolve_left hp⟩)
  have hFQ : ∀ p (hp : p.2.1 ∈ Q), F p = H (p.1, ⟨p.2, hp⟩) := fun p hp => dif_pos hp
  have hFQ' : ∀ p (hp : p.2.1 ∈ Q'), F p = H' (p.1, ⟨p.2, hp⟩) := by
    intro p hp
    by_cases hp' : p.2.1 ∈ Q
    · obtain ⟨hpT, hpT'⟩ := hAB ⟨⟨hQA hp', hQ'B hp⟩, p.2.2⟩
      rw [hFQ p hp', hT _ _ hpT, hT' _ _ hpT']
    · exact dif_neg hp'
  let P : Set (I × S) := {p | p.2.1 ∈ A}
  let P' : Set (I × S) := {p | p.2.1 ∈ B}
  have hP : ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : P => H (p.1.1, ⟨p.1.2, hback _ p.1.2.2 p.2⟩) := by fun_prop
    exact this.congr fun p => (hFQ p.1 _).symm
  have hP' : ContinuousOn F P' := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun p : P' => H' (p.1.1, ⟨p.1.2, hback' _ p.1.2.2 p.2⟩) := by fun_prop
    exact this.congr fun p => (hFQ' p.1 _).symm
  have hPP' : P ∪ P' = univ := eq_univ_of_forall fun p =>
    p.2.2.imp (fun h => hQA h) fun h => hQ'B h
  have hF : Continuous F := continuousOn_univ.1 (hPP' ▸ hP.union_of_isClosed hP'
    (hA.preimage (by fun_prop)) (hB.preimage (by fun_prop)))
  refine ⟨⟨F, hF⟩, fun x => ?_, fun p => ?_, fun t x hx => ?_, fun x => ?_⟩
  · rcases x.2 with hx | hx
    · exact (hFQ (0, x) hx).trans (h0 _)
    · exact (hFQ' (0, x) hx).trans (h0' _)
  · rcases p.2.2 with hx | hx
    · exact Or.inl (show F p ∈ Q by rw [hFQ p hx]; exact hQ _)
    · exact Or.inr (show F p ∈ Q' by rw [hFQ' p hx]; exact hQ' _)
  · rcases hx with hx | hx
    · exact (hFQ (t, x) (hTQ hx)).trans (hT _ _ hx)
    · exact (hFQ' (t, x) (hTQ' hx)).trans (hT' _ _ hx)
  · rcases x.2 with hx | hx
    · exact Or.inl (show F (1, x) ∈ T by rw [hFQ (1, x) hx]; exact h1 _)
    · exact Or.inr (show F (1, x) ∈ T' by rw [hFQ' (1, x) hx]; exact h1' _)

/-- Deformations multiply. -/
theorem DeformsInto.prod {Q T : Set X} {Q' T' : Set Y} (h : DeformsInto Q T)
    (h' : DeformsInto Q' T') : DeformsInto (Q ×ˢ Q') (T ×ˢ T') := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  obtain ⟨H', h0', hQ', hT', h1'⟩ := h'
  refine ⟨⟨fun p => (H (p.1, ⟨p.2.1.1, p.2.2.1⟩), H' (p.1, ⟨p.2.1.2, p.2.2.2⟩)), by fun_prop⟩,
    fun x => Prod.ext (h0 _) (h0' _), fun p => ⟨hQ _, hQ' _⟩,
    fun t x hx => Prod.ext (hT _ _ hx.1) (hT' _ _ hx.2), fun x => ⟨h1 _, h1' _⟩⟩

/-- The half-open interval deforms into its bottom. -/
theorem deformsInto_Iio_zero : DeformsInto {t : I | (t : ℝ) < 1} {0} := by
  refine ⟨⟨fun p => σ p.1 * p.2.1, continuous_induced_rng.2 (by
    have : Continuous fun p : I × {t : I | (t : ℝ) < 1} =>
      ((σ p.1 : I) : ℝ) * ((p.2.1 : I) : ℝ) := by fun_prop
    exact this)⟩, fun x => ?_, fun p => ?_, fun t x hx => ?_, fun x => ?_⟩
  · show σ 0 * x.1 = x.1
    rw [unitInterval.symm_zero, one_mul]
  · show ((σ p.1 * p.2.1 : I) : ℝ) < 1
    exact lt_of_le_of_lt (Subtype.coe_le_coe.2 unitInterval.mul_le_right) p.2.2
  · rw [mem_singleton_iff] at hx
    show σ t * x.1 = x.1
    rw [hx, mul_zero]
  · show σ 1 * x.1 = 0
    rw [unitInterval.symm_one, zero_mul]

/-- A radial piece of the plane deforms by shrinking or stretching the vectors: `r` gives the
factor of the end of the deformation. -/
theorem deformsInto_radial {Q T : Set ℂ} {r : ℂ → ℝ} (hr : ContinuousOn r Q)
    (hQ : ∀ v ∈ Q, ∀ t : I, ((1 - (t : ℝ)) + t * r v) • v ∈ Q)
    (hT : ∀ v ∈ Q, v ∈ T → r v = 1) (h1 : ∀ v ∈ Q, r v • v ∈ T) : DeformsInto Q T := by
  have hc : Continuous fun v : Q => r v := continuousOn_iff_continuous_domRestrict.1 hr
  refine ⟨⟨fun p => ((1 - (p.1 : ℝ)) + p.1 * r p.2.1) • p.2.1, ?_⟩, fun x => ?_,
    fun p => hQ _ p.2.2 _, fun t x hx => ?_, fun x => ?_⟩
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_fst).mul (hc.comp continuous_snd))).smul
        (continuous_subtype_val.comp continuous_snd)
  · simp
  · simp [hT _ x.2 hx]
  · simpa using h1 _ x.2

/-- An open disc round the unit disc deforms into it. -/
theorem deformsInto_ball_two : DeformsInto {v : ℂ | ‖v‖ < 2} {v | ‖v‖ ≤ 1} := by
  refine deformsInto_radial (r := fun v => (max 1 ‖v‖)⁻¹)
    (Continuous.continuousOn (Continuous.inv₀ (by fun_prop) fun v => by positivity))
    (fun v (hv : ‖v‖ < 2) t => ?_) (fun v _ (hv : ‖v‖ ≤ 1) => by simp [max_eq_left hv])
    fun v _ => ?_
  · show ‖_‖ < 2
    have h0 : 0 ≤ (max 1 ‖v‖)⁻¹ := by positivity
    have h1 : (max 1 ‖v‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left _ _)
    have ht := t.2.1
    have ht1 := t.2.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ?_) hv
    nlinarith
  · show ‖_‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _

/-- An annulus on one side of the unit circle deforms into it. -/
theorem deformsInto_sphere {Q : Set ℂ} (h0 : (0 : ℂ) ∉ Q)
    (hQ : ∀ v ∈ Q, ∀ t : I, ((1 - (t : ℝ)) + t * ‖v‖⁻¹) • v ∈ Q) :
    DeformsInto Q {v | ‖v‖ = 1} := by
  refine deformsInto_radial (r := fun v => ‖v‖⁻¹) (continuous_norm.continuousOn.inv₀
    fun v hv => norm_ne_zero_iff.2 fun h => h0 (h ▸ hv)) hQ (fun v _ (hv : ‖v‖ = 1) => by simp [hv])
    fun v hv => ?_
  show ‖_‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
  exact norm_ne_zero_iff.2 fun h => h0 (h ▸ hv)

/-- A segment between a vector and the unit vector on its ray, measured by the norm. -/
private theorem norm_convex_smul {v : ℂ} (hv : v ≠ 0) (t : I) :
    ‖((1 - (t : ℝ)) + t * ‖v‖⁻¹) • v‖ = (1 - (t : ℝ)) * ‖v‖ + t := by
  have h : 0 < ‖v‖ := norm_pos_iff.2 hv
  have ht := t.2.1
  have ht1 := t.2.2
  rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (by linarith) (mul_nonneg ht (inv_nonneg.2 h.le))), add_mul,
    mul_assoc, inv_mul_cancel₀ h.ne', mul_one]

/-- The outer annulus deforms into the unit circle. -/
theorem deformsInto_outer : DeformsInto {v : ℂ | 1 ≤ ‖v‖ ∧ ‖v‖ < 2} {v | ‖v‖ = 1} := by
  have h0 : ∀ v : ℂ, 1 ≤ ‖v‖ → v ≠ 0 := fun v hv h => by norm_num [h] at hv
  refine deformsInto_sphere (fun h => h0 _ h.1 rfl) fun v hv t => ?_
  show 1 ≤ ‖_‖ ∧ ‖_‖ < 2
  rw [norm_convex_smul (h0 v hv.1)]
  have ht := t.2.1
  have ht1 := t.2.2
  constructor <;> nlinarith [hv.1, hv.2]

/-- The inner annulus deforms into the unit circle. -/
theorem deformsInto_inner : DeformsInto {v : ℂ | 1 / 2 < ‖v‖ ∧ ‖v‖ ≤ 1} {v | ‖v‖ = 1} := by
  have h0 : ∀ v : ℂ, 1 / 2 < ‖v‖ → v ≠ 0 := fun v hv h => by norm_num [h] at hv
  refine deformsInto_sphere (fun h => h0 _ h.1 rfl) fun v hv t => ?_
  show 1 / 2 < ‖_‖ ∧ ‖_‖ ≤ 1
  rw [norm_convex_smul (h0 v hv.1)]
  have ht := t.2.1
  have ht1 := t.2.2
  constructor <;> nlinarith [hv.1, hv.2]

/-- If `Q` deforms into its subset `T`, the inclusion is a homotopy equivalence. -/
theorem DeformsInto.exists_homotopyEquiv {Q T : Set X} (h : DeformsInto Q T) (hTQ : T ⊆ Q) :
    ∃ e : ContinuousMap.HomotopyEquiv T Q, e.toFun = ⟨inclusion hTQ, continuous_inclusion hTQ⟩ := by
  obtain ⟨H, h0, hQ, hT, h1⟩ := h
  let j : C(T, Q) := ⟨inclusion hTQ, continuous_inclusion hTQ⟩
  let r : C(Q, T) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  refine ⟨⟨j, r, ?_, ?_⟩, rfl⟩
  · rw [show r.comp j = ContinuousMap.id T from
      ContinuousMap.ext fun x => Subtype.ext (hT 1 (j x) x.2)]
  · exact ⟨({ toFun := fun p => ⟨H p, hQ p⟩
              continuous_toFun := by fun_prop
              map_zero_left := fun x => Subtype.ext (h0 x)
              map_one_left := fun x => rfl } :
      ContinuousMap.Homotopy (ContinuousMap.id Q) (j.comp r)).symm⟩

/-- A set together with an open part of the closed piece covering the rest, which contains the
common part, is open. -/
theorem isOpen_union_image {R : Set Y} {e : X → Y} (he : IsClosedEmbedding e)
    (hcov : R ∪ range e = univ) {Q : Set X} (hQ : IsOpen Q) (hmeet : e ⁻¹' R ⊆ Q) :
    IsOpen (R ∪ e '' Q) := by
  have hc : (R ∪ e '' Q)ᶜ = e '' Qᶜ := by
    ext y
    simp only [mem_compl_iff, mem_union, not_or]
    constructor
    · rintro ⟨hy, hyQ⟩
      obtain ⟨x, rfl⟩ : y ∈ range e :=
        ((hcov.symm.subset (mem_univ y)).resolve_left hy)
      exact ⟨x, fun hx => hyQ (mem_image_of_mem e hx), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun h => hx (hmeet h), fun ⟨x', hx', h⟩ => hx (he.injective h ▸ hx')⟩
  exact isClosed_compl_iff.1 (hc ▸ he.isClosedMap _ hQ.isClosed_compl)

end Set
