/-
The microlocal Morse lemma for segments between two functions that differ in a compact set.
-/
import Canon.Lemmas.MicrolocalSheaf.Estimates.Restrictions
import Canon.Lemmas.MicrolocalSheaf.Estimates.Strips
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Convex deformations of sublevel sets

A system is non-characteristic on a set `C` of covectors when restriction to a sublevel set is
acyclic on germs at the boundary points where the differential lies in `C`. If the sublevel sets
of two functions differ in a compact set and the segment between the functions has its
differentials in `C` at its zeros there, restriction between the sublevel sets is bijective.

## Main definitions

* `TopCat.CohomologicalSystem.IsNonCharacteristic`.

## Main results

* `TopCat.CohomologicalSystem.IsNonCharacteristic.resBijective_of_segment`.
-/

universe w u

open TopologicalSpace Set Filter Topology Microlocal.Estimates

noncomputable section

namespace TopCat.CohomologicalSystem

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For every test function of class `N` on an open set, at every zero with differential in `C`
restriction to the sublevel set is acyclic on germs. -/
def IsNonCharacteristic (A : CohomologicalSystem.{w} E) (N : WithTop ℕ∞)
    (C : Set (E × (E →L[ℝ] ℝ))) : Prop :=
  ∀ (O : Opens E) (ψ : E → ℝ), ContDiffOn ℝ N ψ O → ∀ x ∈ O, ψ x = 0 →
    (x, fderiv ℝ ψ x) ∈ C → A.RestrictionAcyclicAt (below O ψ) x

theorem IsNonCharacteristic.mono {A : CohomologicalSystem.{w} E} {N : WithTop ℕ∞}
    {C C' : Set (E × (E →L[ℝ] ℝ))} (h : A.IsNonCharacteristic N C) (hC : C' ⊆ C) :
    A.IsNonCharacteristic N C' :=
  fun O ψ hψ x hx h0 hd => h O ψ hψ x hx h0 (hC hd)

/-- **Microlocal Morse lemma for a segment.** -/
theorem IsNonCharacteristic.resBijective_of_segment {A : CohomologicalSystem.{w} E}
    {N : WithTop ℕ∞} {C : Set (E × (E →L[ℝ] ℝ))} (hA : A.IsDeformationInvariant)
    (hC : A.IsNonCharacteristic N C) (hN : N ≠ 0) {B : Opens E} {K : Set E} (hK : IsCompact K)
    (hKB : K ⊆ B) {φ₀ φ₁ : E → ℝ} (h₀ : ContDiffOn ℝ N φ₀ B) (h₁ : ContDiffOn ℝ N φ₁ B)
    (hmono : ∀ x ∈ B, φ₀ x < 0 → φ₁ x < 0) (hdiff : ∀ x ∈ B, 0 ≤ φ₀ x → φ₁ x < 0 → x ∈ K)
    (hseg : ∀ x ∈ K, ∀ c ∈ Icc (0 : ℝ) 1, (1 - c) * φ₀ x + c * φ₁ x = 0 →
      (x, (1 - c) • fderiv ℝ φ₀ x + c • fderiv ℝ φ₁ x) ∈ C) :
    ∃ h : below B φ₀ ≤ below B φ₁, A.ResBijective h := by
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclm : Monotone cl := fun a b h => max_le_max le_rfl (min_le_min le_rfl h)
  have hclc : Continuous cl := by fun_prop
  have hcl : ∀ s, cl s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let φ : ℝ → E → ℝ := fun s x => (1 - cl s) * φ₀ x + cl s * φ₁ x
  have hφd : ∀ s, ContDiffOn ℝ N (φ s) B := fun s =>
    (contDiffOn_const.mul h₀).add (contDiffOn_const.mul h₁)
  let U : ℝ → Opens E := fun s => below B (φ s)
  have hmem : ∀ {s x}, x ∈ U s ↔ x ∈ B ∧ φ s x < 0 := fun {s x} => mem_below (hφd s).continuousOn
  have hneg : ∀ {s x}, x ∈ B → φ s x < 0 → ∀ t, s ≤ t → φ t x < 0 := by
    intro s x hx h t hst
    have hs := hcl s
    have ht := hcl t
    have hle := hclm hst
    simp only [φ] at h ⊢
    by_cases h0 : φ₀ x < 0
    · nlinarith [hmono x hx h0, ht.1, ht.2, mul_nonneg ht.1 (neg_pos.2 (hmono x hx h0)).le,
        mul_nonneg (sub_nonneg.2 ht.2) (neg_pos.2 h0).le]
    · have h1 : φ₁ x < 0 := by
        by_contra h1
        nlinarith [mul_nonneg hs.1 (not_lt.1 h1), mul_nonneg (sub_nonneg.2 hs.2) (not_lt.1 h0)]
      nlinarith [mul_nonneg (sub_nonneg.2 hle) (show (0 : ℝ) ≤ φ₀ x - φ₁ x by linarith [not_lt.1 h0])]
  have hU : Monotone U := fun s t hst x hx => by
    obtain ⟨hxB, h⟩ := hmem.1 hx
    exact hmem.2 ⟨hxB, hneg hxB h t hst⟩
  have hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s := by
    intro t x hx
    obtain ⟨hxB, h⟩ := hmem.1 hx
    have hcont : Continuous fun s => φ s x := by fun_prop
    obtain ⟨s, hs, hst⟩ : ∃ s, φ s x < 0 ∧ s < t :=
      ((((hcont.tendsto t).eventually_lt_const h).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Iio t ∈ 𝓝[<] t)).exists
    exact Opens.mem_iSup.2 ⟨⟨s, hst⟩, hmem.2 ⟨hxB, hs⟩⟩
  -- the growth lies in `K`
  have hsub : ∀ s t, (U t : Set E) \ U s ⊆ K := by
    rintro s t x ⟨hxt, hxs⟩
    obtain ⟨hxB, ht⟩ := hmem.1 hxt
    have hs : 0 ≤ φ s x := not_lt.1 fun h => hxs (hmem.2 ⟨hxB, h⟩)
    have hcs := hcl s
    have hct := hcl t
    have h0 : 0 ≤ φ₀ x := by
      by_contra h0
      simp only [φ] at hs
      nlinarith [hmono x hxB (not_le.1 h0), mul_nonneg hcs.1
          (neg_pos.2 (hmono x hxB (not_le.1 h0))).le,
        mul_nonneg (sub_nonneg.2 hcs.2) (neg_pos.2 (not_le.1 h0)).le]
    have h1 : φ₁ x < 0 := by
      by_contra h1
      simp only [φ] at ht
      nlinarith [mul_nonneg hct.1 (not_lt.1 h1), mul_nonneg (sub_nonneg.2 hct.2) h0]
    exact hdiff x hxB h0 h1
  have hbij := hA U hU hleft
    (fun s t _ => hK.of_isClosed_subset isClosed_closure (closure_minimal (hsub s t) hK.isClosed))
    fun s t hst x hx hxt => ?_
  · suffices ∀ V V', U 0 = V → U 1 = V' → ∃ h : V ≤ V', A.ResBijective h from
      this _ _ (by simp [U, φ, cl]) (by simp [U, φ, cl])
    rintro V V' rfl rfl
    exact ⟨_, hbij 0 1 zero_le_one⟩
  -- a limit point is a zero of every later function
  have hxK : x ∈ K := closure_minimal (hsub s (s + 1)) hK.isClosed (hx (s + 1) (by linarith))
  have hxB : x ∈ B := hKB hxK
  have hle : ∀ r > s, φ r x ≤ 0 := by
    intro r hr
    by_contra h
    obtain ⟨y, hy, hyr⟩ := mem_closure_iff.1 (hx r hr) ((B : Set E) ∩ φ r ⁻¹' Ioi 0)
      ((hφd r).continuousOn.isOpen_inter_preimage B.isOpen isOpen_Ioi) ⟨hxB, not_le.1 h⟩
    exact absurd (hmem.1 hyr.1).2 (not_lt.2 (le_of_lt hy.2))
  have hge : 0 ≤ φ t x := not_lt.1 fun h => hxt (hmem.2 ⟨hxB, h⟩)
  have hles : φ s x ≤ 0 := by
    have hcont : Continuous fun r => φ r x := by fun_prop
    exact le_of_tendsto ((hcont.tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s)))
      (eventually_nhdsWithin_of_forall hle)
  have hzero : φ t x = 0 := by
    refine le_antisymm ?_ hge
    rcases hst.eq_or_lt with rfl | hlt
    · exact hles
    · exact hle t hlt
  have hd : fderiv ℝ (φ t) x = (1 - cl t) • fderiv ℝ φ₀ x + cl t • fderiv ℝ φ₁ x :=
    ((((h₀.differentiableOn hN).differentiableAt (B.isOpen.mem_nhds hxB)).hasFDerivAt.const_mul
      (1 - cl t)).add (((h₁.differentiableOn hN).differentiableAt
        (B.isOpen.mem_nhds hxB)).hasFDerivAt.const_mul (cl t))).fderiv
  exact hC B (φ t) (hφd t) x hxB hzero (hd ▸ hseg x hxK _ (hcl t) hzero)

end TopCat.CohomologicalSystem
