import Canon.Other.Proofs.Lemmas.Analysis.BirthJet
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.GenericPair.Chart
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Pairs

/-!
# Generic pairs of heights

In a level chart the second height of a surgery pair is a family of functions on the plane,
parametrised by the time, and a tangency of the two levels is a critical point in space. The pair
is generic over a set of values when the tangencies over it form a compact set of nondegenerate
critical points and births, a birth is the only tangency over its values, and no three tangencies
lie over the same values.

## Main definitions

* `Canon.GordonLuecke.SurgeryPair.levelFamily`
* `Canon.GordonLuecke.SurgeryPair.IsGenericOver`

## Main results

* `Canon.GordonLuecke.SurgeryPair.levelPoint_mem_tangencies_iff`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke.SurgeryPair

open ThinPosition BirthJet

variable {S : SurgeryPair}

variable (S) in
/-- The height of the image, read in a level chart. -/
def levelFamily (b : Bool) (q : ℝ × ℂ) : ℝ := (S.map (levelPoint b q)).1 3

/-- The heights in a level chart. -/
theorem heights_levelPoint (b : Bool) (q : ℝ × ℂ) :
    S.heights (levelPoint b q) = (levelHeight q.1, S.levelFamily b q) := by
  simp [heights, levelFamily]

/-- The part of a level chart off the core is open. -/
theorem isOpen_levelPoint_offCore (S : SurgeryPair) (b : Bool) :
    IsOpen (levelPoint b ⁻¹' (coreCircle S.tube)ᶜ) :=
  (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl.preimage
      (contMDiff_levelPoint b).continuous

/-- The second height is smooth in a level chart off the core. -/
theorem contDiffOn_levelFamily (b : Bool) :
    ContDiffOn ℝ ∞ (S.levelFamily b) (levelPoint b ⁻¹' (coreCircle S.tube)ᶜ) := by
  have h := (S.contMDiffOn_heights.comp (contMDiff_levelPoint b).contMDiffOn fun _ hq => hq)
  exact (h.contDiffOn.congr fun q _ => (heights_levelPoint b q).symm).snd

/-- A point of a level chart is a tangency exactly when it is critical in space. -/
theorem levelPoint_mem_tangencies_iff {b : Bool} {q : ℝ × ℂ}
    (hq : levelPoint b q ∉ coreCircle S.tube) :
    levelPoint b q ∈ S.tangencies ↔ spaceD (S.levelFamily b) q = 0 := by
  have hU := S.isOpen_levelPoint_offCore b
  have hG : HasFDerivAt (S.levelFamily b) (fderiv ℝ (S.levelFamily b) q) q :=
    ((S.contDiffOn_levelFamily b).differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hq) |>.hasFDerivAt
  have hL : HasFDerivAt (fun y : ℝ × ℂ => levelHeight y.1)
      ((fderiv ℝ levelHeight q.1).comp (.fst ℝ ℝ ℂ)) q :=
    ((contDiff_levelHeight.differentiable (by simp)) q.1).hasFDerivAt.comp q hasFDerivAt_fst
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ) (S.heights ∘ levelPoint b) q
      (((fderiv ℝ levelHeight q.1).comp (.fst ℝ ℝ ℂ)).prod (fderiv ℝ (S.levelFamily b) q)) := by
    rw [show S.heights ∘ levelPoint b = fun y => (levelHeight y.1, S.levelFamily b y) from
      funext (heights_levelPoint b)]
    exact (hL.prodMk hG).hasMFDerivAt
  have hopen : IsOpen (coreCircle S.tube)ᶜ :=
    (isCompact_range (S.seifert.1.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl
  have h2 := ((S.contMDiffOn_heights.contMDiffAt (hopen.mem_nhds hq)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.comp q
      ((contMDiff_levelPoint b).mdifferentiableAt (x := q) (by simp)).hasMFDerivAt
  have he := hasMFDerivAt_unique h2 h1
  have hiff : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) S.heights (levelPoint b q)) ↔
      Surjective (((fderiv ℝ levelHeight q.1).comp (.fst ℝ ℝ ℂ)).prod
        (fderiv ℝ (S.levelFamily b) q) : ℝ × ℂ →L[ℝ] ℝ × ℝ) := by
    rw [show (((fderiv ℝ levelHeight q.1).comp (.fst ℝ ℝ ℂ)).prod
      (fderiv ℝ (S.levelFamily b) q) : ℝ × ℂ → ℝ × ℝ) = _ from congrArg (⇑) he.symm]
    exact ⟨fun h => h.comp (bijective_mfderiv_levelPoint b q).2,
      fun h w => (h w).elim fun v hv => ⟨_, hv⟩⟩
  have ha : fderiv ℝ levelHeight q.1 (1 : ℝ) ≠ 0 := by
    rw [fderiv_apply_one_eq_deriv]; exact (deriv_levelHeight_pos _).ne'
  simp only [tangencies, mem_ofPred_eq, hq, not_false_eq_true, true_and, hiff]
  constructor
  · intro h
    by_contra h0
    obtain ⟨u, hu⟩ : ∃ u, spaceD (S.levelFamily b) q u ≠ 0 :=
      not_forall.1 fun hu => h0 (ContinuousLinearMap.ext hu)
    refine h fun ⟨c, d⟩ => ?_
    set G := fderiv ℝ (S.levelFamily b) q
    set L := fderiv ℝ levelHeight q.1
    set a := c / L (1 : ℝ)
    set e := (d - a * G ((1 : ℝ), (0 : ℂ))) / G ((0 : ℝ), u)
    refine ⟨a • ((1 : ℝ), (0 : ℂ)) + e • ((0 : ℝ), u), Prod.ext ?_ ?_⟩
    · show L.comp (.fst ℝ ℝ ℂ) _ = c
      rw [map_add, map_smul, map_smul, show L.comp (.fst ℝ ℝ ℂ) ((0 : ℝ), u) = L 0 from rfl,
        map_zero, smul_zero, add_zero]
      exact div_mul_cancel₀ c ha
    · show G _ = d
      have hu' : G ((0 : ℝ), u) ≠ 0 := hu
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hu']
      ring
  · intro h hsurj
    obtain ⟨⟨a, u⟩, hw⟩ := hsurj (0, 1)
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', Prod.mk.injEq] at hw
    obtain rfl : a = 0 := by
      rw [show (a : ℝ) = a • (1 : ℝ) by simp, map_smul] at hw
      exact (smul_eq_zero.1 hw.1).resolve_right ha
    have hu : fderiv ℝ (S.levelFamily b) q ((0 : ℝ), u) = 0 := DFunLike.congr_fun h u
    linarith [hw.2]

variable (S) in
/-- Over the values in `W` the tangencies of the two levels form a compact set; each is in some
level chart a nondegenerate critical point or a birth, and if a birth then the only tangency over
its values; and over no values lie three tangencies. -/
structure IsGenericOver (W : Set (ℝ × ℝ)) : Prop where
  isCompact : IsCompact (S.tangencies ∩ S.heights ⁻¹' W)
  exists_chart : ∀ x ∈ S.tangencies, S.heights x ∈ W → ∃ b q, levelPoint b q = x ∧
    ¬ IsBadJet (S.levelFamily b) q ∧
    ∀ v, IsDegenerateJet (S.levelFamily b) q v → ∀ y ∈ S.tangencies,
      S.heights y = S.heights x → y = x
  eq_or_eq_or_eq : ∀ x ∈ S.tangencies, ∀ y ∈ S.tangencies, ∀ z ∈ S.tangencies,
    S.heights x ∈ W → S.heights x = S.heights y → S.heights y = S.heights z →
      x = y ∨ y = z ∨ x = z

/-- Genericity passes to compact parts of the set of values. -/
theorem IsGenericOver.mono {W W' : Set (ℝ × ℝ)} (h : S.IsGenericOver W) (hW' : W' ⊆ W)
    (hc : IsClosed W') : S.IsGenericOver W' where
  isCompact := by
    obtain ⟨Z, hZ, he⟩ := continuousOn_iff_isClosed.1
      (S.contMDiffOn_heights.continuousOn.mono
        (show S.tangencies ∩ S.heights ⁻¹' W ⊆ (coreCircle S.tube)ᶜ from fun _ hx => hx.1.1)) W' hc
    convert h.isCompact.inter_right hZ using 1
    rw [inter_comm (S.tangencies ∩ S.heights ⁻¹' W) Z, ← he]
    ext x
    simp only [mem_inter_iff, mem_preimage]
    exact ⟨fun hx => ⟨hx.2, hx.1, hW' hx.2⟩, fun hx => ⟨hx.2.1, hx.1⟩⟩
  exists_chart := fun x hx hh => h.exists_chart x hx (hW' hh)
  eq_or_eq_or_eq := fun x hx y hy z hz hh => h.eq_or_eq_or_eq x hx y hy z hz (hW' hh)

end Canon.GordonLuecke.SurgeryPair

end
