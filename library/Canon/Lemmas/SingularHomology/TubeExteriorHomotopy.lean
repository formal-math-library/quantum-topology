/-
The exterior of finitely many tubes is a deformation retract of the complement of their cores.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Exteriors of tubes and complements of cores

Let `t i : B × ℂ → X` be open embeddings with disjoint images in a Hausdorff space, for a compact
space `B`, and `S` a finite set of indices.  Pushing the open unit tubes, without their cores,
radially onto their boundaries deforms the complement of the cores of `S` onto the exterior of the
unit tubes of `S`.

## Main definitions

* `coresCompl`, `exterior`: the two spaces.
* `push`: the deformation.

## Main results

* `exists_homotopyEquiv`: the inclusion of the exterior in the complement of the cores is a
  homotopy equivalence.
-/

noncomputable section

open Set Topology

namespace SingularHomology.TubeRemoval

variable {X B : Type*} {ι : Type*} (t : ι → B × ℂ → X) (S : Set ι)

/-- The complement of the cores of the tubes of `S`. -/
def coresCompl : Set X :=
  (⋃ i ∈ S, t i '' {p | p.2 = 0})ᶜ

/-- The exterior of the open unit tubes of `S`. -/
def exterior : Set X :=
  (⋃ i ∈ S, t i '' {p | ‖p.2‖ < 1})ᶜ

/-- The push of a point of the punctured tube towards its boundary, at time `s`. -/
def pushTube (s : ℝ) (p : B × ℂ) : B × ℂ :=
  (p.1, ((1 - s) + s * max 1 ‖p.2‖⁻¹) • p.2)

open Classical in
/-- The deformation of the complement of the cores onto the exterior. -/
def push (s : ℝ) (x : X) : X :=
  if h : ∃ i p, i ∈ S ∧ t i p = x then t h.choose (pushTube s h.choose_spec.choose) else x

theorem exterior_subset_coresCompl : exterior t S ⊆ coresCompl t S :=
  compl_subset_compl.2 (iUnion₂_mono fun _ _ => image_mono fun p (hp : p.2 = 0) =>
    show ‖p.2‖ < 1 by simp [hp])

@[simp] theorem pushTube_zero (p : B × ℂ) : pushTube 0 p = p := by
  simp [pushTube]

theorem pushTube_of_one_le (s : ℝ) {p : B × ℂ} (h : 1 ≤ ‖p.2‖) : pushTube s p = p := by
  rw [pushTube, max_eq_left (inv_le_one_of_one_le₀ h), mul_one, sub_add_cancel, one_smul]

theorem pushTube_snd_ne_zero {s : ℝ} (hs : s ∈ unitInterval) {p : B × ℂ} (h : p.2 ≠ 0) :
    (pushTube s p).2 ≠ 0 := by
  refine smul_ne_zero ?_ h
  have h₁ : s * 1 ≤ s * max 1 ‖p.2‖⁻¹ := mul_le_mul_of_nonneg_left (le_max_left _ _) hs.1
  linarith

theorem one_le_norm_pushTube_one {p : B × ℂ} (h : p.2 ≠ 0) : 1 ≤ ‖(pushTube 1 p).2‖ := by
  show 1 ≤ ‖((1 - (1 : ℝ)) + 1 * max 1 ‖p.2‖⁻¹) • p.2‖
  rw [sub_self, zero_add, one_mul, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
  calc (1 : ℝ) = ‖p.2‖⁻¹ * ‖p.2‖ := (inv_mul_cancel₀ (norm_ne_zero_iff.2 h)).symm
    _ ≤ max 1 ‖p.2‖⁻¹ * ‖p.2‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

theorem continuousOn_pushTube [TopologicalSpace B] :
    ContinuousOn (fun q : ℝ × (B × ℂ) => pushTube q.1 q.2) {q | q.2.2 ≠ 0} := by
  unfold pushTube
  fun_prop (disch := simp)

variable [TopologicalSpace X] [TopologicalSpace B] (ht : ∀ i, IsOpenEmbedding (t i))
  (hd : Pairwise fun i j => Disjoint (range (t i)) (range (t j)))

include ht hd in
theorem push_tube (s : ℝ) {i : ι} (hi : i ∈ S) (p : B × ℂ) :
    push t S s (t i p) = t i (pushTube s p) := by
  have h : ∃ j q, j ∈ S ∧ t j q = t i p := ⟨i, p, hi, rfl⟩
  rw [push, dif_pos h]
  obtain ⟨q, hq⟩ : ∃ q, q = h.choose_spec.choose := ⟨_, rfl⟩
  have he : t h.choose q = t i p := hq ▸ h.choose_spec.choose_spec.2
  rw [← hq]
  have hj : h.choose = i := hd.eq (not_disjoint_iff.2 ⟨t i p, ⟨q, he⟩, p, rfl⟩)
  rw [hj] at he ⊢
  rw [(ht i).injective he]

omit [TopologicalSpace X] [TopologicalSpace B] in
theorem push_of_notMem (s : ℝ) {x : X} (h : ∀ i ∈ S, x ∉ range (t i)) : push t S s x = x :=
  dif_neg fun ⟨i, p, hi, hp⟩ => h i hi ⟨p, hp⟩

include ht hd in
theorem apply_mem_coresCompl_iff {i : ι} (hi : i ∈ S) {p : B × ℂ} :
    t i p ∈ coresCompl t S ↔ p.2 ≠ 0 := by
  simp only [coresCompl, mem_compl_iff, mem_iUnion₂, not_exists]
  refine ⟨fun h hp => h i hi ⟨p, hp, rfl⟩, fun hp j hj ⟨q, hq, hqp⟩ => hp ?_⟩
  obtain rfl : j = i := hd.eq (not_disjoint_iff.2 ⟨t i p, ⟨q, hqp⟩, p, rfl⟩)
  obtain rfl := (ht j).injective hqp
  exact hq

include ht hd in
theorem apply_mem_exterior_iff {i : ι} (hi : i ∈ S) {p : B × ℂ} :
    t i p ∈ exterior t S ↔ 1 ≤ ‖p.2‖ := by
  simp only [exterior, mem_compl_iff, mem_iUnion₂, not_exists]
  refine ⟨fun h => not_lt.1 fun hp => h i hi ⟨p, hp, rfl⟩, fun hp j hj ⟨q, hq, hqp⟩ => ?_⟩
  obtain rfl : j = i := hd.eq (not_disjoint_iff.2 ⟨t i p, ⟨q, hqp⟩, p, rfl⟩)
  obtain rfl := (ht j).injective hqp
  exact (not_lt.2 hp) hq

include ht hd in
theorem push_mem {s : ℝ} (hs : s ∈ unitInterval) {x : X} (hx : x ∈ coresCompl t S) :
    push t S s x ∈ coresCompl t S := by
  by_cases h : ∃ i p, i ∈ S ∧ t i p = x
  · obtain ⟨i, p, hi, rfl⟩ := h
    rw [push_tube t S ht hd s hi, apply_mem_coresCompl_iff t S ht hd hi]
    exact pushTube_snd_ne_zero hs ((apply_mem_coresCompl_iff t S ht hd hi).1 hx)
  · rwa [push_of_notMem t S s fun i hi ⟨p, hp⟩ => h ⟨i, p, hi, hp⟩]

include ht hd in
theorem push_one_mem {x : X} (hx : x ∈ coresCompl t S) : push t S 1 x ∈ exterior t S := by
  by_cases h : ∃ i p, i ∈ S ∧ t i p = x
  · obtain ⟨i, p, hi, rfl⟩ := h
    rw [push_tube t S ht hd 1 hi, apply_mem_exterior_iff t S ht hd hi]
    exact one_le_norm_pushTube_one ((apply_mem_coresCompl_iff t S ht hd hi).1 hx)
  · rw [push_of_notMem t S 1 fun i hi ⟨p, hp⟩ => h ⟨i, p, hi, hp⟩, exterior]
    simp only [mem_compl_iff, mem_iUnion₂, not_exists]
    exact fun i hi ⟨p, _, hp⟩ => h ⟨i, p, hi, hp⟩

include ht hd in
theorem push_of_mem_exterior (s : ℝ) {x : X} (hx : x ∈ exterior t S) : push t S s x = x := by
  by_cases h : ∃ i p, i ∈ S ∧ t i p = x
  · obtain ⟨i, p, hi, rfl⟩ := h
    rw [push_tube t S ht hd s hi,
      pushTube_of_one_le s ((apply_mem_exterior_iff t S ht hd hi).1 hx)]
  · exact push_of_notMem t S s fun i hi ⟨p, hp⟩ => h ⟨i, p, hi, hp⟩

include ht hd in
theorem push_zero (x : X) : push t S 0 x = x := by
  by_cases h : ∃ i p, i ∈ S ∧ t i p = x
  · obtain ⟨i, p, hi, rfl⟩ := h
    rw [push_tube t S ht hd 0 hi, pushTube_zero]
  · exact push_of_notMem t S 0 fun i hi ⟨p, hp⟩ => h ⟨i, p, hi, hp⟩

include ht hd in
theorem continuousOn_push [T2Space X] [CompactSpace B] (hS : S.Finite) :
    ContinuousOn (fun q : ℝ × X => push t S q.1 q.2) (univ ×ˢ coresCompl t S) := by
  let C : Set X := ⋃ i ∈ S, t i '' {p | ‖p.2‖ ≤ 1}
  have hC : IsClosed C := hS.isClosed_biUnion fun i _ => by
    refine (IsCompact.image ?_ (ht i).continuous).isClosed
    have : {p : B × ℂ | ‖p.2‖ ≤ 1} = univ ×ˢ Metric.closedBall (0 : ℂ) 1 := by
      ext
      simp
    rw [this]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨s, x⟩ := q
  replace hq : x ∈ coresCompl t S := hq.2
  by_cases h : ∃ i p, i ∈ S ∧ t i p = x
  · obtain ⟨i, p, hi, rfl⟩ := h
    have hp := (apply_mem_coresCompl_iff t S ht hd hi).1 hq
    have hmap : IsOpenEmbedding (Prod.map (id : ℝ → ℝ) (t i)) :=
      IsOpenEmbedding.id.prodMap (ht i)
    refine (hmap.continuousAt_iff (x := (s, p))).1 ?_
    refine ContinuousAt.congr (f := fun q : ℝ × (B × ℂ) => t i (pushTube q.1 q.2)) ?_
      (Filter.Eventually.of_forall fun q => (push_tube t S ht hd q.1 hi q.2).symm)
    refine (ht i).continuous.continuousAt.comp (continuousOn_pushTube.continuousAt ?_)
    exact (isOpen_ne_fun (continuous_snd.snd) continuous_const).mem_nhds hp
  · have hx : x ∉ C := fun hx => by
      obtain ⟨i, hi, p, -, hp⟩ := mem_iUnion₂.1 hx
      exact h ⟨i, p, hi, hp⟩
    refine continuous_snd.continuousAt.congr ?_
    filter_upwards [(continuous_snd.tendsto (s, x)).eventually (hC.isOpen_compl.mem_nhds hx)]
      with q hq'
    refine (push_of_mem_exterior t S ht hd q.1 ?_).symm
    refine fun hmem => hq' ?_
    obtain ⟨i, hi, p, (hp : ‖p.2‖ < 1), hp'⟩ := mem_iUnion₂.1 hmem
    exact mem_iUnion₂.2 ⟨i, hi, p, hp.le, hp'⟩

include ht hd in
/-- **The inclusion of the exterior of the unit tubes in the complement of the cores is a homotopy
equivalence.** -/
theorem exists_homotopyEquiv [T2Space X] [CompactSpace B] (hS : S.Finite) :
    ∃ e : ContinuousMap.HomotopyEquiv (exterior t S) (coresCompl t S), ∀ x, (e x : X) = x := by
  have hc := continuousOn_push t S ht hd hS
  let r : C(coresCompl t S, exterior t S) :=
    ⟨fun x => ⟨push t S 1 x, push_one_mem t S ht hd x.2⟩,
      (hc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨mem_univ _, x.2⟩).subtype_mk _⟩
  let j : C(exterior t S, coresCompl t S) :=
    ⟨inclusion (exterior_subset_coresCompl t S), continuous_inclusion _⟩
  refine ⟨⟨j, r, ?_, ?_⟩, fun _ => rfl⟩
  · have e : r.comp j = ContinuousMap.id (exterior t S) := by
      ext x
      exact push_of_mem_exterior t S ht hd 1 x.2
    rw [e]
  · refine ContinuousMap.Homotopic.symm ⟨
      { toFun := fun q => ⟨push t S q.1 q.2, push_mem t S ht hd q.1.2 q.2.2⟩
        continuous_toFun := (hc.comp_continuous
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd)) fun q =>
              ⟨mem_univ _, q.2.2⟩).subtype_mk _
        map_zero_left := fun x => Subtype.ext (push_zero t S ht hd x)
        map_one_left := fun x => rfl }⟩

end SingularHomology.TubeRemoval

end
