import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.TangentPlanes
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Vector fields tangent to a cobordism

A field tangent to a cobordism exists with prescribed derivatives of two functions on two closed
parts of it, as soon as these can be prescribed at each point.

## Main statements

* `LinkCobordism.exists_tangentField`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology ContDiff Manifold

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (S : LinkCobordism L₀ L₁)

/-- A smooth field tangent to the cobordism with given derivatives of two functions on two closed
sets, if tangent vectors with given derivatives exist at every point. -/
theorem exists_tangentField {Z : Fin 2 → Set SpaceTime} (hZ : ∀ i, IsClosed (Z i))
    {g : Fin 2 → SpaceTime → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hreg : ∀ p ∈ S.carrier, ∀ c : Fin 2 → ℝ, ∃ v ∈ tangentSpan S.carrier p,
      ∀ i, p ∈ Z i → fderiv ℝ (g i) p v = c i)
    (c : Fin 2 → ℝ) :
    ∃ V : SpaceTime → SpaceTime, ContDiff ℝ ∞ V ∧ ∀ x ∈ S.carrier,
      V x ∈ tangentSpan S.carrier x ∧ ∀ i, x ∈ Z i → fderiv ℝ (g i) x (V x) = c i := by
  classical
  set t : SpaceTime → Set SpaceTime := fun x => {v | x ∈ S.carrier →
    v ∈ tangentSpan S.carrier x ∧ ∀ i, x ∈ Z i → fderiv ℝ (g i) x v = c i}
  have ht : ∀ x, Convex ℝ (t x) := fun x v hv w hw a b ha hb hab hx => by
    refine ⟨add_mem (Submodule.smul_mem _ a (hv hx).1) (Submodule.smul_mem _ b (hw hx).1),
      fun i hi => ?_⟩
    simp [(hv hx).2 i hi, (hw hx).2 i hi, ← add_mul, hab]
  suffices hloc : ∀ p, ∃ N ∈ 𝓝 p, ∃ V : SpaceTime → SpaceTime,
      ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, SpaceTime) (⊤ : ℕ∞) V N ∧ ∀ y ∈ N, V y ∈ t y by
    obtain ⟨V, hV⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime) ht hloc
    exact ⟨V, contMDiff_iff_contDiff.1 V.contMDiff, fun x hx => hV x hx⟩
  intro p
  by_cases hp : p ∈ S.carrier
  swap
  · exact ⟨S.carrierᶜ, S.isCompact.isClosed.isOpen_compl.mem_nhds hp, fun _ => 0,
      contMDiffOn_const, fun y hy hy' => absurd hy' hy⟩
  obtain ⟨U, P, hU, hpU, hP, hPv⟩ := S.exists_planeProjection hp
  choose u hu hgu using fun k => hreg p hp fun i => if i = k then 1 else 0
  set K : Fin 2 → SpaceTime → SpaceTime := fun k x => P x (u k)
  set M : Fin 2 → Fin 2 → SpaceTime → ℝ := fun i k x =>
    if p ∈ Z i then fderiv ℝ (g i) x (K k x) else if i = k then 1 else 0
  have hK : ∀ k, ContDiffOn ℝ ∞ (K k) U := fun k => hP.clm_apply contDiffOn_const
  have hM : ∀ i k, ContDiffOn ℝ ∞ (M i k) U := fun i k => by
    by_cases h : p ∈ Z i <;> simp only [M, h, if_true, if_false]
    · exact (((hg i).fderiv_right (by simp)).contDiffOn).clm_apply (hK k)
    · exact contDiffOn_const
  set d : SpaceTime → ℝ := fun x => M 0 0 x * M 1 1 x - M 0 1 x * M 1 0 x
  have hMp : ∀ i k, M i k p = if i = k then 1 else 0 := fun i k => by
    by_cases h : p ∈ Z i
    · simp [M, h, K, (hPv p hpU hp _).2 (hu k), hgu k i h]
    · simp [M, h]
  have hd : ContDiffOn ℝ ∞ d U := ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  set N := (U ∩ {x | d x ≠ 0}) ∩ ⋂ i, {x | p ∈ Z i ∨ x ∉ Z i}
  have hN : N ∈ 𝓝 p := inter_mem
    (inter_mem (hU.mem_nhds hpU) ((hd.continuousOn.continuousAt (hU.mem_nhds hpU)).eventually_ne
      (by simp [d, hMp])))
    (iInter_mem.2 fun i => by
      by_cases h : p ∈ Z i
      · simp [h]
      · simp only [h, false_or]
        exact (hZ i).isOpen_compl.mem_nhds h)
  refine ⟨N, hN, fun x => ((M 1 1 x * c 0 - M 0 1 x * c 1) / d x) • K 0 x +
    ((M 0 0 x * c 1 - M 1 0 x * c 0) / d x) • K 1 x, ?_, fun y hy hyS => ⟨?_, fun i hi => ?_⟩⟩
  · rw [contMDiffOn_iff_contDiffOn]
    have hNU : N ⊆ U := fun x hx => hx.1.1
    have hdiv : ∀ (a b a' b' : Fin 2) (r r' : ℝ),
        ContDiffOn ℝ ∞ (fun x => (M a b x * r - M a' b' x * r') / d x) N := fun a b a' b' r r' =>
      ((((hM a b).mono hNU).mul contDiffOn_const).sub
        (((hM a' b').mono hNU).mul contDiffOn_const)).div (hd.mono hNU) fun x hx => hx.1.2
    exact ((hdiv 1 1 0 1 _ _).smul ((hK 0).mono hNU)).add
      ((hdiv 0 0 1 0 _ _).smul ((hK 1).mono hNU))
  · exact add_mem (Submodule.smul_mem _ _ (hPv y hy.1.1 hyS _).1)
      (Submodule.smul_mem _ _ (hPv y hy.1.1 hyS _).1)
  · have hpi : p ∈ Z i := (mem_iInter.1 hy.2 i).resolve_right (not_not_intro hi)
    have hd0 : d y ≠ 0 := hy.1.2
    have e : ∀ k, fderiv ℝ (g i) y (K k y) = M i k y := fun k => (if_pos hpi).symm
    simp only [map_add, map_smul, e, smul_eq_mul]
    field_simp
    fin_cases i <;> simp [d] <;> ring

end Canon.LinkCobordism
