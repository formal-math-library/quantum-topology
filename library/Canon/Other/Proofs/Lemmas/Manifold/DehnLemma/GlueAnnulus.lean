import Canon.Other.Proofs.Lemmas.Topology.RadialExtension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# A disc and an annulus along its rim

An embedded disc and an embedded annulus which meet exactly in the rim of the disc, an end circle
of the annulus, form an embedded disc whose rim is the other end circle, with its parametrisation.

## Main results

* `Canon.exists_disc_union_annulus`
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval

namespace Canon

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev D2 : Set E2 := closedBall 0 1
private abbrev S1 : Set E2 := sphere 0 1

/-- An embedded disc and an embedded annulus which meet exactly in the rim of the disc and one end
circle of the annulus form an embedded disc, on whose rim the other end circle is read as it is. -/
theorem exists_disc_union_annulus {M : Type*} [TopologicalSpace M] [T2Space M] {φ : D2 → M}
    (hφ : Continuous φ) (hφi : Function.Injective φ) {B : S1 × I → M} (hB : Continuous B)
    (hBi : Function.Injective B)
    (hrim : φ '' {p | ‖(p : E2)‖ = 1} = B '' {x | x.2 = 1})
    (hmeet : range φ ∩ range B ⊆ B '' {x | x.2 = 1}) :
    ∃ g : D2 → M, Continuous g ∧ Function.Injective g ∧ range g = range φ ∪ range B ∧
      ∀ u : S1, g ⟨u, sphere_subset_closedBall u.2⟩ = B (u, 0) := by
  classical
  have : CompactSpace D2 := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace S1 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  -- the change of parameter on the common circle
  have hex : ∀ u : S1, ∃ v : S1, φ ⟨v, sphere_subset_closedBall v.2⟩ = B (u, 1) := fun u ↦ by
    obtain ⟨p, hp, h⟩ := hrim.superset ⟨(u, 1), rfl, rfl⟩
    exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, h⟩
  choose turn hturn using hex
  have hturnc : Continuous turn :=
    (IsEmbedding.inclusion sphere_subset_closedBall).continuous_iff.2
      ((hφ.isClosedEmbedding hφi).isEmbedding.continuous_iff.2 (by
        simpa only [Function.comp_def, Set.inclusion, hturn] using
          (show Continuous fun u ↦ B (u, 1) from hB.comp (by fun_prop))))
  have hturnb : Function.Bijective turn := by
    refine ⟨fun u v h ↦ congrArg Prod.fst (hBi ((hturn u).symm.trans (h ▸ hturn v))), fun v ↦ ?_⟩
    obtain ⟨⟨u, t⟩, (rfl : t = 1), h⟩ := hrim.subset
      (mem_image_of_mem φ (show ‖((⟨v, sphere_subset_closedBall v.2⟩ : D2) : E2)‖ = 1 from
        mem_sphere_zero_iff_norm.1 v.2))
    exact ⟨u, Subtype.ext (congrArg (fun p : D2 ↦ (p : E2)) (hφi ((hturn u).trans h)))⟩
  let turn' : S1 ≃ₜ S1 := hturnc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective turn hturnb)
  -- the two halves
  let u₀ : S1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let dir : E2 → S1 := fun z ↦
    if h : z = 0 then u₀ else ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩
  have hdir : ∀ z, z ≠ 0 → ((dir z : S1) : E2) = ‖z‖⁻¹ • z := fun z hz ↦ by simp [dir, hz]
  let ret : E2 → D2 := fun w ↦ ⟨(max 1 ‖w‖)⁻¹ • w, mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (zero_le_one.trans (le_max_left _ _)))⟩
  have hretc : Continuous ret :=
    (((continuous_const.max continuous_norm).inv₀ fun w ↦
      (zero_lt_one.trans_le (le_max_left _ _)).ne').smul continuous_id).subtype_mk _
  have hret : ∀ w, ‖w‖ ≤ 1 → ((ret w : D2) : E2) = w := fun w hw ↦ by simp [ret, max_eq_left hw]
  let τ : E2 → I := fun z ↦ projIcc 0 1 zero_le_one (2 - 2 * ‖z‖)
  let g : D2 → M := fun z ↦
    if ‖(z : E2)‖ ≤ 1 / 2 then φ (ret (radialMap turn ((2 : ℝ) • (z : E2))))
    else B (dir z, τ z)
  have hn2 : ∀ z : E2, ‖z‖ ≤ 1 / 2 → ‖radialMap turn ((2 : ℝ) • z)‖ ≤ 1 := fun z hz ↦ by
    rw [norm_radialMap, norm_smul, Real.norm_two]
    linarith
  have hin : Continuous fun z : D2 ↦ φ (ret (radialMap turn ((2 : ℝ) • (z : E2)))) :=
    hφ.comp (hretc.comp ((continuous_radialMap hturnc).comp (by fun_prop)))
  have hgc : Continuous g := by
    refine continuous_if_le (f := fun z : D2 ↦ ‖(z : E2)‖) (g := fun _ ↦ 1 / 2)
      (f' := fun z : D2 ↦ φ (ret (radialMap turn ((2 : ℝ) • (z : E2)))))
      (g' := fun z : D2 ↦ B (dir z, τ z))
      (continuous_subtype_val.norm) continuous_const hin.continuousOn ?_ fun z hz ↦ ?_
    · refine hB.comp_continuousOn (ContinuousOn.prodMk ?_
        (continuous_projIcc.comp (continuous_const.sub
          (continuous_const.mul continuous_subtype_val.norm))).continuousOn)
      have hne : ∀ z ∈ {z : D2 | 1 / 2 ≤ ‖(z : E2)‖}, (z : E2) ≠ 0 := fun z hz h ↦ by
        norm_num [h] at hz
      refine continuousOn_iff_continuous_domRestrict.2 ?_
      refine (IsEmbedding.subtypeVal).continuous_iff.2 ?_
      have : (Subtype.val ∘ {z : D2 | 1 / 2 ≤ ‖(z : E2)‖}.domRestrict fun z ↦ dir z) =
          fun z : {z : D2 | 1 / 2 ≤ ‖(z : E2)‖} ↦ ‖(z.1 : E2)‖⁻¹ • (z.1 : E2) :=
        funext fun z ↦ hdir _ (hne z.1 z.2)
      rw [this]
      exact ((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀ fun z ↦
        norm_ne_zero_iff.2 (hne z z.2)).smul (continuous_subtype_val.comp continuous_subtype_val)
    · have h0 : (z : E2) ≠ 0 := fun h ↦ by norm_num [h] at hz
      have ht : τ z = 1 := by
        simp only [τ, hz]
        norm_num
      rw [ht, ← hturn]
      congr 1
      refine Subtype.ext ((hret _ (hn2 _ hz.le)).trans ?_)
      have h2 : (2 : ℝ) • (z : E2) = (dir z : E2) := by
        rw [hdir _ h0, hz]
        norm_num
      rw [h2, radialMap_coe]
  refine ⟨g, hgc, ?_, ?_, fun u ↦ ?_⟩
  · have hout : ∀ z : D2, ¬ ‖(z : E2)‖ ≤ 1 / 2 → (τ z : ℝ) = 2 - 2 * ‖(z : E2)‖ := fun z hz ↦ by
      have := mem_closedBall_zero_iff.1 z.2
      exact congrArg Subtype.val
        (projIcc_of_mem zero_le_one ⟨by linarith, by linarith [not_le.1 hz]⟩)
    have hcross : ∀ a b : D2, ¬ ‖(b : E2)‖ ≤ 1 / 2 → ∀ w, φ w ≠ B (dir b, τ b) :=
        fun a b hb w h ↦ by
      obtain ⟨⟨u, t⟩, (rfl : t = 1), ht⟩ := hmeet ⟨⟨w, rfl⟩, ⟨_, h.symm⟩⟩
      have h1 := congrArg (fun x : S1 × I ↦ (x.2 : ℝ)) (hBi (ht.trans h))
      simp only [Icc.coe_one, hout b hb] at h1
      linarith [not_le.1 hb]
    intro a b hab
    by_cases ha : ‖(a : E2)‖ ≤ 1 / 2 <;> by_cases hb : ‖(b : E2)‖ ≤ 1 / 2 <;>
      simp only [g, ha, hb, if_true, if_false] at hab
    · have h := congrArg (fun p : D2 ↦ (p : E2)) (hφi hab)
      simp only [hret _ (hn2 _ ha), hret _ (hn2 _ hb)] at h
      exact Subtype.ext (smul_right_injective E2 two_ne_zero
        ((radialHomeomorph turn').injective h))
    · exact absurd hab (hcross a b hb _)
    · exact absurd hab.symm (hcross b a ha _)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hBi hab)
      have hn : ‖(a : E2)‖ = ‖(b : E2)‖ := by
        have := congrArg Subtype.val h2
        rw [hout a ha, hout b hb] at this
        linarith
      have ha0 : (a : E2) ≠ 0 := fun h ↦ ha (by norm_num [h])
      have hb0 : (b : E2) ≠ 0 := fun h ↦ hb (by norm_num [h])
      have h := congrArg Subtype.val h1
      rw [hdir _ ha0, hdir _ hb0, hn] at h
      exact Subtype.ext (smul_right_injective E2 (inv_ne_zero (norm_ne_zero_iff.2 hb0)) h)
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨z, rfl⟩
      show g z ∈ _
      by_cases hz : ‖(z : E2)‖ ≤ 1 / 2
      · exact .inl ⟨_, (if_pos hz).symm⟩
      · exact .inr ⟨_, (if_neg hz).symm⟩
    · rintro _ ⟨p, rfl⟩
      set q : E2 := (radialHomeomorph turn').symm (p : E2)
      have hq : radialMap turn q = p := (radialHomeomorph turn').apply_symm_apply _
      have hqn : ‖q‖ = ‖(p : E2)‖ := by rw [← hq, norm_radialMap]
      have hp := mem_closedBall_zero_iff.1 p.2
      refine ⟨⟨(2 : ℝ)⁻¹ • q, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_two, hqn]
        linarith [norm_nonneg (p : E2)]
      · have hz : ‖(2 : ℝ)⁻¹ • q‖ ≤ 1 / 2 := by
          rw [norm_smul, norm_inv, Real.norm_two, hqn]
          linarith
        simp only [g, if_pos hz, smul_inv_smul₀ (two_ne_zero' ℝ), hq]
        exact congrArg φ (Subtype.ext (hret _ hp))
    · rintro _ ⟨⟨u, t⟩, rfl⟩
      by_cases ht : (t : ℝ) = 1
      · obtain ⟨z, hz⟩ : φ ⟨turn u, sphere_subset_closedBall (turn u).2⟩ ∈ range g := by
          refine ⟨⟨(2 : ℝ)⁻¹ • (u : E2), mem_closedBall_zero_iff.2 (by
            rw [norm_smul, norm_inv, Real.norm_two, norm_eq_of_mem_sphere]; norm_num)⟩, ?_⟩
          have hz : ‖(2 : ℝ)⁻¹ • (u : E2)‖ ≤ 1 / 2 := by
            rw [norm_smul, norm_inv, Real.norm_two, norm_eq_of_mem_sphere]; norm_num
          simp only [g, if_pos hz, smul_inv_smul₀ (two_ne_zero' ℝ), radialMap_coe]
          exact congrArg φ (Subtype.ext (hret _ (norm_eq_of_mem_sphere _).le))
        exact ⟨z, hz.trans ((hturn u).trans (by rw [show t = 1 from Subtype.ext ht]))⟩
      · have hlt : (t : ℝ) < 1 := t.2.2.lt_of_ne ht
        have hpos : (0 : ℝ) < 1 - t / 2 := by linarith
        have hn : ‖(1 - (t : ℝ) / 2) • (u : E2)‖ = 1 - t / 2 := by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hpos.le]
        refine ⟨⟨(1 - (t : ℝ) / 2) • (u : E2), mem_closedBall_zero_iff.2 (by
          rw [hn]; linarith [t.2.1])⟩, ?_⟩
        have hd : dir ((1 - (t : ℝ) / 2) • (u : E2)) = u := Subtype.ext (by
          rw [hdir _ (fun h => hpos.ne' (by rw [← hn, h, norm_zero])), hn,
            inv_smul_smul₀ hpos.ne'])
        have hτ : τ ((1 - (t : ℝ) / 2) • (u : E2)) = t := by
          simp only [τ, hn]
          rw [show 2 - 2 * (1 - (t : ℝ) / 2) = t by ring, projIcc_val]
        simp only [g, if_neg (show ¬ ‖(1 - (t : ℝ) / 2) • (u : E2)‖ ≤ 1 / 2 by rw [hn]; linarith),
          hd, hτ]
  · have hu := mem_sphere_zero_iff_norm.1 u.2
    have h0 : (u : E2) ≠ 0 := fun h ↦ by simp [h] at hu
    have ht : τ u = 0 := by
      simp only [τ, hu]
      norm_num
    have hd : dir u = u := Subtype.ext (by rw [hdir _ h0, hu]; simp)
    simp only [g]
    rw [if_neg (by rw [hu]; norm_num), hd, ht]

end Canon
