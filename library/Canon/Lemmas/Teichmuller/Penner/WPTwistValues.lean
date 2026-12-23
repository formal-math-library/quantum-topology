/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.TwistValues
import Canon.Lemmas.Teichmuller.Penner.WPClosedGeodesic
import Canon.Lemmas.Teichmuller.Penner.WPFaceOrder
import Canon.Lemmas.Teichmuller.Penner.WPSeamTransport

/-!
# The twist values in a model

In the projection of a model by vectors, with a coordinate along the axis of the deck
transformation of each curve, the twist values are the differences of the logarithms of seam feet
on the two sides of the axis.

## Main statements

* `Teichmuller.IsSeamFoot.of_coord`: seam feet in other coordinates along the same axis.
* `Teichmuller.IsVectorModel.mem_twistValues_iff`: the twist values in a model.
-/

open UpperHalfPlane Topology Filter Set FareySet FareySet.IdealTriangulation
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- Seam feet in other coordinates along the same axis. -/
theorem IsSeamFoot.of_coord {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} {q q' : ℍ → S} {U : Set S} {ε e : ℝ} {k : SL(2, ℝ)}
    {σ : {R : ℝ // 0 < R} ≃ {R : ℝ // 0 < R}}
    (hk : ∀ R s, k • radialPoint R s = radialPoint (σ R) (e * s))
    (hq : ∀ z, q' z = q (k • z)) {R : {R : ℝ // 0 < R}} (hR : IsSeamFoot ι q' U ε R) :
    IsSeamFoot ι q U (e * ε) (σ R) := by
  have key : ∀ R s, q (radialPoint (σ R) (e * ε * s)) = q' (radialPoint R (ε * s)) := fun R s => by
    rw [hq, hk, mul_assoc]
  rcases hR with ⟨hinj, hU, v, hv, hlim⟩ | ⟨L, hL, hinj, hU, ⟨a, ha, hend⟩, hback⟩
  · exact Or.inl ⟨by simpa only [key] using hinj, by simpa only [key] using hU, v, hv,
      by simpa only [key] using hlim⟩
  · refine Or.inr ⟨L, hL, by simpa only [key] using hinj, by simpa only [key] using hU,
      ⟨k * a, fun r => by simpa [mul_smul, ← hq] using ha r, fun s => ?_⟩, fun ⟨R', hR'⟩ => ?_⟩
    · rw [mul_smul, hend, hk, mul_assoc]
    · refine hback ⟨σ.symm R', fun s hs => ?_⟩
      have := hR' s hs
      rw [← σ.apply_symm_apply R', key, key] at this
      exact this

/-- Multiplying the height by a positive number. -/
def scaleHeight (t : ℝ) : {R : ℝ // 0 < R} ≃ {R : ℝ // 0 < R} where
  toFun R := ⟨Real.exp (2 * t) * R, mul_pos (Real.exp_pos _) R.2⟩
  invFun R := ⟨Real.exp (-(2 * t)) * R, mul_pos (Real.exp_pos _) R.2⟩
  left_inv R := Subtype.ext (by simp [← mul_assoc, ← Real.exp_add])
  right_inv R := Subtype.ext (by simp [← mul_assoc, ← Real.exp_add])

/-- Inverting the height. -/
def invHeight : {R : ℝ // 0 < R} ≃ {R : ℝ // 0 < R} where
  toFun R := ⟨(R : ℝ)⁻¹, inv_pos.2 R.2⟩
  invFun R := ⟨(R : ℝ)⁻¹, inv_pos.2 R.2⟩
  left_inv R := Subtype.ext (inv_inv (R : ℝ))
  right_inv R := Subtype.ext (inv_inv (R : ℝ))

/-- The whole axis is run over by the constant speed parametrisation. -/
theorem range_geodesic_loop {S : Type*} [TopologicalSpace S] {γ : C(Circle, S)} {q : ℍ → S}
    {g : SL(2, ℝ)} {L : ℝ} (hL : L ≠ 0)
    (hγ : ∀ s : ℝ, γ (Circle.exp (2 * Real.pi * s)) =
      q (g • radialPoint ⟨Real.exp (L * s), Real.exp_pos _⟩ 0)) :
    range γ = range fun r => q (g • radialPoint r 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    obtain ⟨s, rfl⟩ : ∃ s, 2 * Real.pi * s = θ := ⟨θ / (2 * Real.pi), by field_simp⟩
    exact ⟨_, (hγ s).symm⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨_, (hγ (Real.log r / L)).trans ?_⟩
    congr 3
    simp [mul_div_cancel₀ _ hL, Real.exp_log r.2]

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}
  {Sbar : Type*} [TopologicalSpace Sbar] {j : S → Sbar} {T : IdealTriangulation G p cusp ι}
  {n : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι} {π : C × C × C → Fin n × Fin 3}
  {F K κ : Type*} {T₁ : Surface.IdealTriangulation S F K} {u : C → ℝ × ℝ} {Φ : E ≃ₜ ℍ}
  {x : DecoratedSpace j} {c : κ → C(Circle, S)}

/-- **The twist values in a model.**  Along coordinates `g k` of the axes of deck elements `M k`
of lifts `l k` of the curves, the twist values are the differences of the logarithms of the seam
feet, the seams ending on the images of all the axes. -/
theorem IsVectorModel.mem_twistValues_iff {gg nn : ℕ} (hS : Surface.IsPuncturedSurface j gg nn)
    (hx : IsVectorModel T j u Φ x) (hu : ∀ a b c, sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (hπ : IsCornerMap G T.label T₀.side π) (hL : HasFaceLifts p cusp T.label T₀ π)
    (ε : F ≃ Fin n) (hε : ∀ f z, T₁.faceMap f z = T₀.faceMap (ε f) z)
    {Δ : Subgroup SL(2, ℝ)} (hΔ : IsUniformization Δ (p ∘ Φ.symm))
    {l : κ → C(ℝ, ℍ)} (hl : ∀ k s, p (Φ.symm (l k s)) = c k (Circle.exp (2 * Real.pi * s)))
    {M g : κ → SL(2, ℝ)} (hM : ∀ k, M k ∈ Δ) (hMl : ∀ k, M k • l k 0 = l k 1) {L : κ → ℝ}
    (hL0 : ∀ k, 0 < L k) (hg : ∀ k (z : ℍ), M k • g k • z = g k • dil (L k / 2) • z)
    (i : κ) (t : ℝ) :
    t ∈ twistValues j T₁ c i x.forget ↔ t ∈ twistDisplacements j (fun z => p (Φ.symm (g i • z)))
      (⋃ k, range fun r => p (Φ.symm (g k • radialPoint r 0))) := by
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨hq, hforget⟩ := hx.forget_eq
  constructor
  · rintro ⟨p', hp', hmk, hord, γ, hγ, a, ha, Rr, Rl, hr, hl', rfl⟩
    obtain ⟨h, N, hh, hN⟩ := hx.exists_smul_of_preservesFaceOrder hS hu hπ hL ε hε hmk hord
    have hback : ∀ z, h.symm (p' z) = p (Φ.symm (N • z)) := fun z => by
      rw [hN, h.symm_apply_apply]
    have hrange : ∀ k, h.symm '' range (γ k) =
        range fun r => p (Φ.symm (g k • radialPoint r 0)) := by
      intro k
      obtain ⟨hhom, g', L', hL', hγk⟩ := hγ k
      have hhom' : ((⟨h.symm, h.symm.continuous⟩ : C(S, S)).comp (γ k)).Homotopic (c k) :=
        (Surface.homotopic_comp_of_isotopicB (isotopicB_symm_refl hh) _).trans hhom
      have hγ' : ∀ s : ℝ, ((⟨h.symm, h.symm.continuous⟩ : C(S, S)).comp (γ k))
          (Circle.exp (2 * Real.pi * s)) =
            (p ∘ Φ.symm) ((N * g') • radialPoint ⟨Real.exp (L' * s), Real.exp_pos _⟩ 0) :=
        fun s => by simp [hγk, hback, mul_smul]
      obtain ⟨-, δ, hδ, τ, hτ⟩ := hΔ.exists_eq_of_geodesic_loop hhom' (hl k) (hM k) (hMl k)
        (hL0 k) hL' (hg k) hγ'
      rw [← range_comp, show ⇑h.symm ∘ ⇑(γ k) =
        ⇑((⟨h.symm, h.symm.continuous⟩ : C(S, S)).comp (γ k)) from rfl,
        range_geodesic_loop hL'.ne' hγ']
      have e : ∀ r, (p ∘ Φ.symm) ((N * g') • radialPoint r 0) =
          p (Φ.symm (g k • radialPoint (scaleHeight τ r) 0)) := fun r => by
        rw [hτ, hΔ.apply_smul hδ, dil_smul_radialPoint]
        rfl
      simp only [e]
      exact (scaleHeight τ).surjective.range_comp
        fun r => p (Φ.symm (g k • radialPoint r 0))
    have hU : h.symm '' (⋃ k, range (γ k)) =
        ⋃ k, range fun r => p (Φ.symm (g k • radialPoint r 0)) := by
      simp only [image_iUnion, hrange]
    obtain ⟨δ, hδ, τ, hτ⟩ := hΔ.exists_eq_of_line_subset (g := g i) (a := N * a) fun r => by
      have h1 : h.symm (p' (a • radialPoint r 0)) ∈ h.symm '' range (γ i) :=
        mem_image_of_mem _ (ha r)
      rw [hrange, hback] at h1
      obtain ⟨r', hr'⟩ := h1
      exact ⟨r', by simpa [mul_smul] using hr'.symm⟩
    have hr1 := hr.homeomorph_comp hS h.symm
    have hl1 := hl'.homeomorph_comp hS h.symm
    rw [hU] at hr1 hl1
    have ea : ∀ z, (⇑h.symm ∘ fun z => p' (a • z)) z = p (Φ.symm ((N * a) • z)) := fun z => by
      simp [hback, mul_smul]
    rcases hτ with hτ | hτ
    · refine ⟨scaleHeight τ Rr, scaleHeight τ Rl, ?_, ?_, ?_⟩
      · simpa using hr1.of_coord (q := fun z => p (Φ.symm (g i • z))) (e := 1) (k := dil τ)
          (σ := scaleHeight τ) (fun R s => by rw [one_mul, dil_smul_radialPoint]; rfl)
          fun z => (ea z).trans (by rw [hτ]; exact hΔ.apply_smul hδ _)
      · simpa using hl1.of_coord (q := fun z => p (Φ.symm (g i • z))) (e := 1) (k := dil τ)
          (σ := scaleHeight τ) (fun R s => by rw [one_mul, dil_smul_radialPoint]; rfl)
          fun z => (ea z).trans (by rw [hτ]; exact hΔ.apply_smul hδ _)
      · simp [scaleHeight, Real.log_mul, (Real.exp_pos _).ne', Rr.2.ne', Rl.2.ne']
    · have hk : ∀ R s, (axisFlip * dil τ) • radialPoint R s =
          radialPoint (((scaleHeight τ).trans invHeight) R) (-1 * s) := fun R s => by
        rw [mul_smul, dil_smul_radialPoint, axisFlip_smul_radialPoint, neg_one_mul]
        rfl
      have hq' : ∀ z, (⇑h.symm ∘ fun z => p' (a • z)) z =
          p (Φ.symm (g i • (axisFlip * dil τ) • z)) := fun z =>
        (ea z).trans (by rw [hτ, mul_smul axisFlip]; exact hΔ.apply_smul hδ _)
      refine ⟨((scaleHeight τ).trans invHeight) Rl, ((scaleHeight τ).trans invHeight) Rr, ?_, ?_,
        ?_⟩
      · simpa using hl1.of_coord (q := fun z => p (Φ.symm (g i • z))) hk hq'
      · simpa using hr1.of_coord (q := fun z => p (Φ.symm (g i • z))) hk hq'
      · simp [scaleHeight, invHeight, Real.log_mul, (Real.exp_pos _).ne', Rr.2.ne', Rl.2.ne']
        ring
  · rintro ⟨Rr, Rl, hr, hl', rfl⟩
    choose γ hγc hγ using fun k => hΔ.exists_geodesic_loop (hl k) (hM k) (hMl k) (hg k)
    have hrange : ∀ k, range (γ k) = range fun r => p (Φ.symm (g k • radialPoint r 0)) :=
      fun k => range_geodesic_loop (q := p ∘ Φ.symm) (hL0 k).ne' (hγ k)
    refine ⟨_, hq, hforget.symm, hx.preservesFaceOrder hu hπ hL ε hε, γ,
      fun k => ⟨hγc k, g k, L k, hL0 k, hγ k⟩, g i, fun r => by
        rw [hrange]; exact ⟨r, rfl⟩, Rr, Rl, ?_, ?_, rfl⟩
    · simpa only [hrange, Function.comp_apply] using hr
    · simpa only [hrange, Function.comp_apply] using hl'

end Teichmuller
