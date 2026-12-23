/-
Local sections of the spinor line bundle along the lines of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CurveSection
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionOffSurface

/-!
# Sections along the lines of a generator

A field that follows a tuple of points on the curves of a Heegaard diagram does not move. Its lines
through these points run from zero to zero. Near each point of these lines, except the zeros, there
is a section of the spinor line bundle whose zeros are the lines.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.surface_eq_prod`: the surface is the cylinder over the
  lines.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_isSectionAt`: these sections.
-/

open Complex Filter HeegaardFloer Manifold Set SeibergWitten.VortexLine SeibergWitten.VortexSurface
open SymmetricProductSpace Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The direction of a field is smooth off the zeros of the field. -/
theorem ExactField.contMDiffAt_unit {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (G : ExactField o) {y : M} (hy : G.field y ≠ 0) :
    let v (y : M) : Fin 3 → ℝ := (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y
    0 < √(G.field y ⬝ᵥ G.field y) ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v y ∧ v y ⬝ᵥ v y = 1 := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => G.field z ⬝ᵥ G.field z := .sum fun k _ =>
    (contMDiff_pi_space.1 G.contMDiff k).mul (contMDiff_pi_space.1 G.contMDiff k)
  have h2 : 0 < G.field y ⬝ᵥ G.field y := lt_of_le_of_ne
    (Finset.sum_nonneg fun k _ => mul_self_nonneg _) (dotProduct_self_eq_zero.ne.2 hy).symm
  have h3 : ContDiffAt ℝ ∞ (fun s : ℝ => (√s)⁻¹) (G.field y ⬝ᵥ G.field y) :=
    (Real.contDiffAt_sqrt h2.ne').inv (Real.sqrt_pos.2 h2).ne'
  refine ⟨Real.sqrt_pos.2 h2, (h3.contMDiffAt.comp y h1.contMDiffAt).smul G.contMDiff.contMDiffAt,
    ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
    Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']

namespace AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B}

/-- The field has no zeros on the axis of a handle, except the origin. -/
theorem field_axis_ne_zero (j : Fin g ⊕ Fin g) {r : ℝ} (hr : 0 < r)
    (hrB : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source) :
    N.field (N.handle j (spacePoint (r, 0))) ≠ 0 := by
  rw [(N.isScaled j).field_apply _ ((N.isScaled j).source_eq ▸ hrB)]
  refine smul_ne_zero (by obtain h | h := zeroSign_eq j <;> simp [h]) fun h => hr.ne' ?_
  simpa [spacePoint] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) (H.eq_zero h)

variable {x : SymmetricProductSpace S g} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  (hξ : ∀ j s, ∀ t ∈ Ico 0 (N.delay j), ξ j (s, t) = ξ j (0, t))
include hξ

/-- **The surface of a tuple that does not move** is the cylinder over a set of lines. -/
theorem surface_eq_prod : N.surface (fun _ => x) ξ =
    univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ} := by
  have h1 (s s' : ℝ) (y : M) (h : (s, y) ∈ N.surface (fun _ => x) ξ) :
      (s', y) ∈ N.surface (fun _ => x) ξ := by
    obtain (⟨ζ, hζ, p, hp, hpc, h⟩ | ⟨j, t, ht, h⟩) | h := h
    · have h' : F.page (p, 2 - ζ.re) = y := congrArg Prod.snd h
      exact .inl (.inl ⟨⟨ζ.re, s' + F.height p⟩, hζ, p, hp, hpc,
        Prod.ext (add_sub_cancel_right _ _) h'⟩)
    · exact .inl (.inr ⟨j, t, ht, by rwa [hξ j s' t ht, ← hξ j s t ht]⟩)
    · exact .inr h
  exact ext fun ⟨s, y⟩ => ⟨fun h => ⟨trivial, h1 s 0 y h⟩, fun h => h1 0 s y h.2⟩

/-- **Local sections** along the lines of a generator. -/
theorem IsGuided.exists_isSectionAt [T2Space M] [CompactSpace M] {K κ ℓ η : ℝ} {G : ExactField o}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (hG : N.IsGuided K κ ℓ η (fun _ => x) (fun _ => G) ξ V) (hμ : 0 < μ) (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    (hB : H.radius 1 < B) (hε : ε ∈ Ioo 0 (1 / 2))
    (hF : ∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A)
    (hS : IsMovingCurve (fun _ => G) N.offAxes (N.surface (fun _ => x) ξ))
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
    (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1) {J : Type*} [Finite J]
    {T' : J → LinearTube N.frame} {y : M} (hy : (0, y) ∈ N.surface (fun _ => x) ξ)
    (hy0 : ∀ j, N.handle j 0 ≠ y) :
    ∃ τ, IsSectionAt N.isFrame u (fun y => (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y) T' 0
      (univ ×ˢ {y | (0, y) ∈ N.surface (fun _ => x) ξ}) τ (0, y) := by
  have h1 : IsCurveAt (fun _ => G) (N.surface (fun _ => x) ξ) (0, y) ∧ G.field y ≠ 0 := by
    by_cases h1 : (0, y) ∈ N.offAxes
    · exact ⟨hS.isCurveAt _ ⟨hy, h1⟩, fun h2 => by simpa [h2] using hS.dotProduct_self _ ⟨hy, h1⟩⟩
    · simp only [offAxes, mem_ofPred_eq, not_forall, not_not] at h1
      obtain ⟨j, r, hr, hr1, rfl⟩ := h1
      have hB0 : H.radius 0 < B := (H.strictMono_radius zero_lt_one).trans hB
      have h2 : r < H.tubeLength - 1 :=
        not_le.1 fun h2 => hr1.ne (H.isRayProfile.eq_of_le r h2).1
      have hr0 : r ∈ Ioc 0 (H.radius 0) := by
        refine ⟨lt_of_le_of_ne hr ?_, ?_⟩
        · rintro rfl
          exact hy0 j (congrArg _ (by ext k; fin_cases k <;> simp [spacePoint]))
        · linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
      refine ⟨hG.isCurveAt_axis hμ hℓ hd hB hε hF j 0 hr0, ?_⟩
      rw [(hG.eventually_field_eq_axis hμ hB0 j ⟨hr, hr0.2⟩).self_of_nhds 0]
      exact field_axis_ne_zero j hr0.1 (N.axis_mem_source j
        (abs_lt.2 ⟨by linarith [hr0.1, hr0.2], hr0.2.trans_lt hB0⟩))
  have h3 := G.contMDiff.continuous.continuousAt.eventually_ne h1.2
  obtain ⟨v, hv, hv1, hvG⟩ := exists_unit_field_of_contMDiffAt
    (h3.mono fun z hz => (G.contMDiffAt_unit hz).2)
  have h4 := (continuous_snd.tendsto ((0 : ℝ), y)).eventually (hvG.and h3)
  obtain ⟨τ, hτ⟩ := h1.1.exists_isMovingSectionAt (v := fun _ => v) (T := T') (k := 0) hn hn1
    (hv.comp contMDiff_snd) (fun _ => hv1) (fun _ => hG.frame_eq 0)
    (h4.mono fun q hq _ => ⟨_, (G.contMDiffAt_unit hq.2).1.ne', by
      rw [hq.1, smul_inv_smul₀ (G.contMDiffAt_unit hq.2).1.ne']⟩) fun _ _ h => absurd rfl h
  refine ⟨τ, hτ.congr_field ?_⟩
  exact h4.mono fun q hq => ⟨hq.1.symm, by rw [← surface_eq_prod hξ]⟩

end AlignedField

end SeibergWitten.HeegaardPlug
