/-
Stein fillings by Morse functions with contact levels.
-/
import Canon.Lemmas.Manifold3.SteinFillable.ContactLevel
import Canon.Lemmas.Manifold3.SteinFillable.MorseFunction

/-!
# Stein fillings by Morse functions with contact levels

A compact complex surface with boundary is a Stein surface if it has a Morse function with values in
`[0, 1]`, equal to `1` exactly on the boundary, such that away from the critical points the complex
tangencies are a positive contact structure on each level.  A contact structure is Stein fillable if
and only if it is that of the boundary of such a surface.

## Main definitions

* `Manifold3.SteinFillable.IsSteinSurface f`: the sublevel set `{f ≤ 1}` is a Stein surface by the
  Morse function `f`.
* `Manifold3.SteinFillable.IsBoundaryStructure o α f c ι`: the map `ι` identifies the contact
  structure of `α` with the complex tangencies of the level `{f = c}`.

## Main results

* `Manifold3.SteinFillable.IsSteinSurface.isContactForm_pullback`: the levels are contact manifolds.
* `Manifold3.SteinFillable.isSteinFillable_iff_exists_isSteinSurface`
-/

open scoped Manifold Topology ContDiff
open Set Module

noncomputable section

namespace Manifold3.SteinFillable

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The map `ι` embeds the oriented three-manifold `(M, o)` onto the level `{f = c}` with its
boundary orientation, and the kernel of `α` is the field of complex tangencies to the level, with
the coorientation `-df ∘ i`. -/
structure IsBoundaryStructure (o : Manifold.Orientation (𝓡 3) M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (f : V → ℝ) (c : ℝ) (ι : M → V) :
    Prop where
  isEmbedding : Topology.IsEmbedding ι
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ ι
  injective_mfderiv : ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y)
  range_eq : range ι = {x | f x = c}
  isBoundaryFrame : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
    (TangentSpace (𝓡 3) y)), b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (ι y))
      fun j => mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y (b (finCongr finrank_euclideanSpace_fin.symm j))
  isComplexTangency : ∀ y, IsSteinFillable.IsComplexTangency
    (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (ι y)) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y) fun v => α y fun _ => v

variable {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {f ρ : V → ℝ} {c d : ℝ} {ι : M → V}

/-- The structure on the boundary depends on the level set and on the differential of the function
up to a positive factor. -/
theorem IsBoundaryStructure.congr (h : IsBoundaryStructure o α ρ c ι)
    (hset : {x | ρ x = c} = {x | f x = d}) {k : ℝ} (hk : 0 < k)
    (hd : ∀ x, f x = d → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x =
      k • mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x) : IsBoundaryStructure o α f d ι := by
  have hι : ∀ y, f (ι y) = d := fun y => by
    have h1 : ι y ∈ {x | f x = d} := hset ▸ h.range_eq ▸ mem_range_self y
    exact h1
  refine ⟨h.isEmbedding, h.contMDiff, h.injective_mfderiv, h.range_eq.trans hset,
    fun y b hb n hn => h.isBoundaryFrame y b hb n ?_, fun y v => (h.isComplexTangency y v).trans ?_⟩
  · rw [hd _ (hι y)] at hn
    exact pos_of_mul_pos_right hn hk.le
  · rw [hd _ (hι y)]
    exact ⟨mul_neg_of_pos_of_neg hk, fun h => neg_of_mul_neg_right h hk.le⟩

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- The sublevel set `{f ≤ 1}` of the function `f` on a complex surface is a *Stein surface*: it is
compact, `f` is a Morse function on it with values in `[0, 1]` and no critical point on the boundary
`{f = 1}`, and away from the critical points the complex tangencies to each level are a positive
contact structure.  The contact form is `-df ∘ i`, and a frame of a level is positive if it is one
for the boundary orientation of the sublevel set. -/
structure IsSteinSurface (f : V → ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f
  isCompact : IsCompact {x | f x ≤ 1}
  nonneg : ∀ x, 0 ≤ f x
  ne_one : ∀ x, Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x → f x ≠ 1
  isNondegenerateCriticalPoint : ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x
  wedgeOne_pos : ∀ x, f x ≤ 1 → ¬Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
    ∀ e : Fin 3 → TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      (∀ j, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x (e j) = 0) →
        IsSteinFillable.IsBoundaryFrame (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x) e →
          0 < Manifold.wedgeOne 𝓘(ℝ, ℂ × ℂ) (ContinuousLinearMap.mul ℝ ℝ) (levelForm f)
            (Manifold.extDeriv 𝓘(ℝ, ℂ × ℂ) (levelForm f)) x e

/-- **The levels of a Stein surface are contact manifolds.**  Let an oriented three-manifold be
mapped to a level `{f = t}` of a Stein surface, away from the critical points and with its boundary
orientation.  Then the pull-back of `-df ∘ i`, whose kernel is the field of complex tangencies, is a
positive contact form. -/
theorem IsSteinSurface.isContactForm_pullback (hf : IsSteinSurface f) {t : ℝ} (ht : t ≤ 1)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ ι) (hιt : ∀ y, f (ι y) = t)
    (hreg : ∀ y, ¬Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f (ι y))
    (ho : ∀ y (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) y)),
      b.orientation = o.toFun y → IsSteinFillable.IsBoundaryFrame
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f (ι y)) fun j =>
          mfderiv (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι y (b (finCongr finrank_euclideanSpace_fin.symm j))) :
    IsContactForm o (Manifold.pullback (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ι (levelForm f)) := by
  refine ⟨(isSmoothForm_levelForm hf.contMDiff).pullback hι, fun y b hb => ?_⟩
  rw [Manifold.extDeriv_pullback (isSmoothForm_levelForm hf.contMDiff) hι,
    ← Manifold.pullback_wedgeOne]
  refine hf.wedgeOne_pos _ ((hιt y).trans_le ht) (hreg y) _ (fun j => ?_) (ho y b hb)
  have h := mfderiv_comp y (hf.contMDiff.mdifferentiableAt (by simp) (x := ι y))
    (hι.mdifferentiableAt (by simp))
  rw [show f ∘ ι = fun _ => t from funext hιt, mfderiv_const] at h
  exact (congr($h _)).symm

/-- A strictly plurisubharmonic function with non-degenerate critical points makes a Stein
surface. -/
theorem isSteinSurface_of_isSteinDomain (h : IsSteinFillable.IsSteinDomain f 1)
    (hpos : ∀ x, 0 ≤ f x) (hnd : ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x) : IsSteinSurface f where
  contMDiff := h.1
  isCompact := h.2.1
  nonneg := hpos
  ne_one x hx hx1 := h.2.2.2 x hx1 hx.2
  isNondegenerateCriticalPoint := hnd
  wedgeOne_pos x hx hx' := (wedgeOne_levelForm_pos_iff h.1 hx').2 fun v hv _ _ => h.2.2.1 x hx v hv

/-- **Stein fillings by Morse functions.**  A contact structure is Stein fillable if and only if it
is the field of complex tangencies on the boundary of a Stein surface: a compact complex surface
with a Morse function whose levels are, away from the critical points, positive contact manifolds
with the complex tangencies as contact planes. -/
theorem isSteinFillable_iff_exists_isSteinSurface : IsSteinFillable o α ↔ IsContactForm o α ∧
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : ChartedSpace (ℂ × ℂ) V)
      (_ : IsManifold 𝓘(ℂ, ℂ × ℂ) ω V) (f : V → ℝ) (ι : M → V),
        IsSteinSurface f ∧ IsBoundaryStructure o α f 1 ι := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨V, _, _, _, _, ρ, c, ι, hρ, h1, h2, h3, h4, h5, h6⟩
    have hι : IsBoundaryStructure o α ρ c ι := ⟨h1, h2, h3, h4, h5, h6⟩
    -- an affine function of `ρ` with values in `(0, 1]`
    obtain ⟨m, hm⟩ := hρ.2.1.bddBelow_image hρ.1.continuous.continuousOn
    obtain ⟨a, b, ha, hab, hpos⟩ : ∃ a b : ℝ, 0 < a ∧ b + a * c = 1 ∧
        ∀ x, ρ x ≤ c → 0 < b + a * ρ x := by
      have h7 : 0 < c - (min m c - 1) := by linarith [min_le_right m c]
      refine ⟨(c - (min m c - 1))⁻¹, -((c - (min m c - 1))⁻¹ * (min m c - 1)), inv_pos.2 h7, ?_,
        fun x hx => ?_⟩
      · field_simp
        ring
      · have h8 := mul_pos (inv_pos.2 h7) (show 0 < ρ x - (min m c - 1) by
          linarith [min_le_left m c, hm (mem_image_of_mem ρ hx)])
        linarith
    have hρ' := isSteinDomain_affine hρ ha b
    rw [hab] at hρ'
    obtain ⟨f, hf, hf0, hf1, hgerm, hnd⟩ := exists_morse_of_isSteinDomain hρ' fun x hx =>
      hpos x (le_of_mul_le_mul_left (by linarith) ha)
    refine ⟨V, _, ‹_›, _, ‹_›, f, ι, isSteinSurface_of_isSteinDomain hf (fun x => (hf0 x).le) hnd,
      hι.congr (ext fun x => ?_) ha fun x hx => ?_⟩
    · rw [mem_ofPred_eq, mem_ofPred_eq, hf1, ← hab, add_right_inj, mul_right_inj' ha.ne']
    · rw [(hgerm x hx).mfderiv_eq, mfderiv_const_add_const_mul hρ.1]
  · rintro ⟨V, _, _, _, _, f, ι, hf, hι⟩
    obtain ⟨ρ, c, k, hρ, hk, hset, hd⟩ := exists_isSteinDomain hf.contMDiff hf.isCompact
      (fun x hx hx' => (wedgeOne_levelForm_pos_iff hf.contMDiff hx').1 (hf.wedgeOne_pos x hx hx'))
      fun x hx hx' => ⟨hx.lt_of_ne (hf.ne_one x hx'), hf.isNondegenerateCriticalPoint x hx hx'⟩
    have h := hι.congr hset.symm hk fun x hx => hd x (hset.le hx)
    exact ⟨V, _, ‹_›, _, ‹_›, ρ, c, ι, hρ, h.isEmbedding, h.contMDiff, h.injective_mfderiv,
      h.range_eq, h.isBoundaryFrame, h.isComplexTangency⟩

end Manifold3.SteinFillable
