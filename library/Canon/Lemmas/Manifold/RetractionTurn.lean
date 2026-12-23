/-
Turning a field along the image of a retraction.
-/
import Canon.Lemmas.Manifold.GermExtension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Turning a field along the image of a retraction

Let a smooth map `P`, defined near the compact set `K`, fix the points of the closed set `A` and
send those of the closed set `B` into `K`, as the retraction to a submanifold `A` does that crosses
the submanifold `B` in `K`.  Two smooth fields that agree on `K` and are not kept by the
differential of `P` there are carried to each other near `K`, at the points of `A`, by an isotopy
that fixes the points of both sets.

## Main results

* `Manifold.exists_supportedFamily_turning_of_retraction`: the isotopy.
-/

open Set Function Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A field along the image of a retraction is turned into another one** that agrees with it on
the compact set `K`, by an isotopy that fixes the image and a set that the retraction sends to
`K`. -/
theorem exists_supportedFamily_turning_of_retraction {K W O A B : Set E} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hO : IsOpen O) (hKO : K ⊆ O) {P n m : E → E}
    (hP : ContDiffOn ℝ ∞ P W) (hn : ContDiffOn ℝ ∞ n W) (hm : ContDiffOn ℝ ∞ m W) (hA : IsClosed A)
    (hB : IsClosed B) (hKA : K ⊆ A) (hPA : ∀ x ∈ A ∩ W, P x = x) (hPB : ∀ x ∈ B ∩ W, P x ∈ K)
    (heq : ∀ x ∈ K, n x = m x) (hoff : ∀ x ∈ K, fderiv ℝ P x (n x) ≠ n x) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily O Θ ∧ (∀ t, ∀ x ∈ A ∪ B, Θ t x = x) ∧
      ∀ᶠ x in 𝓝ˢ K, x ∈ A → fderiv ℝ (Θ 1) x (n x) = m x := by
  let V : Set E := W ∩ P ⁻¹' W
  have hV : IsOpen V := hP.continuousOn.isOpen_inter_preimage hW hW
  have hVW : V ⊆ W := inter_subset_left
  have hKV : K ⊆ V := fun x hx =>
    ⟨hKW hx, (congrArg (· ∈ W) (hPA x ⟨hKA hx, hKW hx⟩)).mpr (hKW hx)⟩
  let b : E → E := fun x => n x - fderiv ℝ P x (n x)
  have hb : ContDiffOn ℝ ∞ b V :=
    (hn.sub ((hP.fderiv_of_isOpen hW le_rfl).clm_apply hn)).mono hVW
  let W' : Set E := V ∩ b ⁻¹' {0}ᶜ
  have hW' : IsOpen W' := hb.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have hKW' : K ⊆ W' := fun x hx => ⟨hKV hx, sub_ne_zero.2 (hoff x hx).symm⟩
  let c : E → ℝ := fun x => (‖b x‖ ^ 2)⁻¹
  have hc : ContDiffOn ℝ ∞ c W' := ((hb.mono inter_subset_left).norm_sq ℝ).inv
    fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2)
  let q : E → ℝ := fun x => ⟪b x, x - P x⟫
  have hq : ContDiffOn ℝ ∞ q V := hb.inner ℝ (contDiffOn_id.sub (hP.mono hVW))
  let D : E → E := fun x => m (P x) - n (P x)
  have hD : ContDiffOn ℝ ∞ D V := (hm.comp (hP.mono hVW) fun x hx => hx.2).sub
    (hn.comp (hP.mono hVW) fun x hx => hx.2)
  let h : E → E := fun x => (c x * q x) • D x
  have hh : ContDiffOn ℝ ∞ h W' :=
    (hc.mul (hq.mono inter_subset_left)).smul (hD.mono inter_subset_left)
  have hqA : ∀ x ∈ A ∩ W, q x = 0 := fun x hx => by simp [q, hPA x hx]
  have hh0 : ∀ x ∈ (A ∪ B) ∩ W, h x = 0 := fun x hx => by
    rcases hx.1 with hA | hB
    · simp [h, hqA x ⟨hA, hx.2⟩]
    · simp [h, D, heq _ (hPB x ⟨hB, hx.2⟩)]
  -- the differential on the image of the retraction
  have hhd : ∀ x ∈ A ∩ W', ∀ v, fderiv ℝ h x v =
      (c x * ⟪b x, v - fderiv ℝ P x v⟫) • (m x - n x) := fun x hx v => by
    have d : ∀ {F : E → E}, ContDiffOn ℝ ∞ F V → HasFDerivAt F (fderiv ℝ F x) x := fun hF =>
      ((hF.contDiffAt (hV.mem_nhds hx.2.1)).differentiableAt (by simp)).hasFDerivAt
    have dc := ((hc.contDiffAt (hW'.mem_nhds hx.2)).differentiableAt (by simp)).hasFDerivAt
    have dq := (d hb).inner ℝ ((hasFDerivAt_id x).sub (d (hP.mono hVW)))
    have hPx := hPA x ⟨hx.1, hx.2.1.1⟩
    have key : HasFDerivAt h _ x := (dc.mul dq).smul (d hD)
    rw [key.fderiv]
    simp [hPx, D]
  let f : ℝ → E → E := fun s x => x + s • h x
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W') := contDiff_snd.contDiffOn.add
    (contDiff_fst.contDiffOn.smul (hh.comp contDiff_snd.contDiffOn fun x hx => hx.2))
  have hfd : ∀ s, ∀ x ∈ A ∩ W', ∀ v, fderiv ℝ (f s) x v =
      v + s • (c x * ⟪b x, v - fderiv ℝ P x v⟫) • (m x - n x) := fun s x hx v => by
    have dh := ((hh.contDiffAt (hW'.mem_nhds hx.2)).differentiableAt (by simp)).hasFDerivAt
    have key : HasFDerivAt (f s) _ x := (hasFDerivAt_id x).add (dh.const_smul s)
    rw [key.fderiv]
    simp [hhd x hx]
  have hfix : ∀ s, ∀ x ∈ (A ∪ B) ∩ W', f s x = x := fun s x hx => by
    simp [f, hh0 x ⟨hx.1, hx.2.1.1⟩]
  have hfK : ∀ s, ∀ x ∈ K, f s x = x := fun s x hx => hfix s x ⟨Or.inl (hKA hx), hKW' hx⟩
  obtain ⟨Θ, τ, hΘ, -, -, hΘf, -, -, hτ1, -, hag⟩ :=
    exists_supportedFamily_extending_fixing hK hW' hKW' hf (fun y _ => by simp [f]) hO isOpen_empty
      (fun _ y hy => hy.1.elim) (fun s _ x hx y hy e => by rwa [hfK s x hx, hfK s y hy] at e)
      (fun s _ x hx => by
        have e : ⇑(fderiv ℝ (f s) x) = id := funext fun v => by
          rw [hfd s x ⟨hKA hx, hKW' hx⟩, heq x hx]
          simp
        rw [e]
        exact bijective_id)
      (fun s _ x hx => Or.inl (by rw [hfK s x hx]; exact hKO hx)) (hA.union hB)
      (fun s _ => hfix s) fun _ _ _ hx _ => Or.inl (hKA hx)
  refine ⟨Θ, hΘ, hΘf, ?_⟩
  obtain ⟨N, hN, hKN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hag
  filter_upwards [(hN.inter hW').mem_nhdsSet.2 (subset_inter hKN hKW')] with x hx hxA
  have e : Θ 1 =ᶠ[𝓝 x] f 1 := by
    filter_upwards [hN.mem_nhds hx.1] with y hy
    rw [hNe y hy 1, hτ1]
  have hbx : ‖b x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx.2.2)
  rw [e.fderiv_eq, hfd 1 x ⟨hxA, hx.2⟩, show n x - fderiv ℝ P x (n x) = b x from rfl,
    real_inner_self_eq_norm_sq, inv_mul_cancel₀ hbx]
  simp

end Manifold

end
