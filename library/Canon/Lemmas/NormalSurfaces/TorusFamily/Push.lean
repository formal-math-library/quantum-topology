/-
Pushing a regular level along a flow.
-/
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Pushing a regular level

A compact set in the interior of a compact manifold with boundary which is a regular zero level of
a smooth function is carried onto each nearby level by a smooth family of diffeomorphisms: the
flow of a field supported in the interior along which the function rises at unit speed.

## Main results

* `NormalSurfaces.TorusFamily.exists_push`: the family.
-/

open Set Filter
open scoped Manifold ContDiff Topology

namespace NormalSurfaces.TorusFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A function that rises at unit speed along a curve while it stays in a set rises by the time. -/
theorem eq_add_of_unit_speed {v : (x : M) → TangentSpace I x} {F : M → ℝ}
    (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) {K : Set M}
    (hv : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) F x (v x) = (1 : ℝ)) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ v) {s : ℝ} (hK : ∀ t ∈ uIcc 0 s, γ t ∈ K) :
    F (γ s) = F (γ 0) + s := by
  have hd : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t => F (γ t)) 1 t := fun t ht => by
    have h := Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((hF.contMDiffAt).mdifferentiableAt (by simp)) (hγ t)
    rwa [hv _ (hK t ht)] at h
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
  simp at h
  linarith

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The time maps of a smooth flow are diffeomorphisms. -/
theorem exists_diffeomorph_of_flow {Θ : ℝ → M → M}
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => Θ p.1 p.2) (h0 : ∀ x, Θ 0 x = x)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) :
    ∃ ψ : ℝ → M ≃ₘ⟮I, I⟯ M, ∀ t, ⇑(ψ t) = Θ t :=
  ⟨fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs.comp (contMDiff_const.prodMk contMDiff_id) }, fun _ => rfl⟩

variable [CompactSpace M]

/-- **Pushing a regular level**: a regular zero level in the interior is carried onto each nearby
level by a smooth family of diffeomorphisms starting at the identity. -/
theorem exists_push {S U : Set M} {F : M → ℝ} (hS : IsCompact S) (hint : S ⊆ I.interior M)
    (hU : IsOpen U) (hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F) (hSU : S = {x ∈ U | F x = 0})
    (hreg : ∀ x ∈ S, mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0) :
    ∃ (W : Set M) (δ : ℝ) (ψ : ℝ → M ≃ₘ⟮I, I⟯ M), IsOpen W ∧ S ⊆ W ∧ 0 < δ ∧
      (∀ x ∈ W, I.IsInteriorPoint x ∧ mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl I M ∞ ∧
      (∃ K, IsCompact K ∧ K ⊆ I.interior M ∧ ∀ t, EqOn (ψ t) id Kᶜ) ∧
      ∀ s, |s| < δ → ψ s '' S = {x ∈ W | F x = s} := by
  have := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hi : IsOpen (I.interior M) := ModelWithCorners.isOpen_interior (I := I) (n := ∞) (by simp)
  set O := U ∩ I.interior M ∩ {x | mfderiv I 𝓘(ℝ, ℝ) F x ≠ 0}
  have hO : IsOpen O := (hU.inter hi).inter (Manifold.isOpen_setOf_mfderiv_ne_zero hF)
  have hSO : S ⊆ O := fun x hx => ⟨⟨(hSU.le hx).1, hint hx⟩, hreg x hx⟩
  obtain ⟨K₀, hK₀, hSK₀, hK₀O⟩ := exists_compact_between hS hO hSO
  obtain ⟨K₂, hK₂, hK₀K₂, hK₂i⟩ := exists_compact_between hK₀ hi fun x hx => (hK₀O hx).1.2
  obtain ⟨K₁, hK₁, hSK₁, hK₁K₀⟩ := exists_compact_between hS isOpen_interior hSK₀
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hF hK₀.isClosed
    fun x hx => (hK₀O hx).2
  obtain ⟨w, hw1, hw0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hK₀.isClosed hK₀K₂
  let Z : (x : M) → TangentSpace I x := fun x => w x • Y x
  obtain ⟨Θ, hΘ, h0, hcurve, hadd, hoff, -, -⟩ := Manifold.exists_contMDiff_flow (v := Z)
    (w.contMDiff.smul_section hY) hK₂ hK₂i fun x hx => by simp [Z, hw0 x hx]
  have hZ : ∀ x ∈ K₀, mfderiv I 𝓘(ℝ, ℝ) F x (Z x) = (1 : ℝ) := fun x hx => by
    simp only [Z]
    rw [hw1.self_of_nhdsSet x hx, one_smul]
    exact hY1 x hx
  -- small times keep the two neighbourhoods, far points keep away from the small levels
  have hevK : ∀ {A B : Set M}, IsCompact A → IsOpen B → A ⊆ B →
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ A, Θ t x ∈ B := fun {A B} hA hB hAB =>
    hA.eventually_forall_of_forall_eventually fun x hx =>
      (hΘ.continuous.tendsto ((0 : ℝ), x)).eventually_mem
        (hB.mem_nhds (by rw [h0]; exact hAB hx))
  have hfar : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K₀ \ interior K₁, F x ≠ t :=
    (hK₀.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx =>
      ((hF.continuous.comp continuous_snd).continuousAt.ne_iff_eventually_ne
        continuous_fst.continuousAt).1 fun h => hx.2 (hSK₁ (hSU ▸ ⟨(hK₀O hx.1).1.1, h⟩))
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1
    (((hevK hK₁ isOpen_interior hK₁K₀).and (hevK hS isOpen_interior hSK₁)).and hfar)
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_flow hΘ h0 hadd
  refine ⟨interior K₁, δ, ψ, isOpen_interior, hSK₁, hδ,
    fun x hx => ?_, ?_, Diffeomorph.ext fun x => by simp [hψ, h0],
    ⟨K₂, hK₂, hK₂i, fun t x hx => by rw [hψ]; exact hoff t x hx⟩, fun s hs => ?_⟩
  · have h := hK₀O (interior_subset (hK₁K₀ (interior_subset hx)))
    exact ⟨h.1.2, h.2⟩
  · simpa only [hψ] using hΘ
  have hrise : ∀ x ∈ K₁, ∀ t, |t| < δ → F (Θ t x) = F x + t := fun x hx t ht => by
    refine (eq_add_of_unit_speed hF hZ (hcurve x) fun τ hτ => interior_subset
      ((hall (y := τ) ?_).1.1 x hx)).trans (by rw [h0])
    rw [Real.dist_eq, sub_zero]
    refine lt_of_le_of_lt ?_ ht
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hτ; rw [abs_of_nonneg hτ.1, abs_of_nonneg h]; exact hτ.2
    · rw [uIcc_of_ge h] at hτ; rw [abs_of_nonpos hτ.2, abs_of_nonpos h]; exact neg_le_neg hτ.1
  have hs' : dist s 0 < δ := by rwa [Real.dist_eq, sub_zero]
  ext x
  rw [hψ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(hall hs').1.2 y hy, ?_⟩
    rw [hrise y (interior_subset (hSK₁ hy)) s hs, (hSU.le hy).2, zero_add]
  · rintro ⟨hxW, hxs⟩
    have hns : |-s| < δ := by rwa [abs_neg]
    refine ⟨Θ (-s) x, hSU ▸ ⟨(hK₀O (interior_subset ((hall (y := -s) ?_).1.1 x
      (interior_subset hxW)))).1.1, ?_⟩, by rw [← hadd, add_neg_cancel, h0]⟩
    · rwa [Real.dist_eq, sub_zero]
    · rw [hrise x (interior_subset hxW) (-s) hns, hxs, add_neg_cancel]

end NormalSurfaces.TorusFamily
