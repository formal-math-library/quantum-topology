/-
The frame sign of the empty link and of a stack of framed links.
-/
import Canon.Lemmas.Skein.FrameSign.IsotopyInvariance
import Canon.Skein.Algebra

/-!
# The frame sign of the empty link and of a stack

The frame sign of a framed link of a parallelized three-manifold is the product of the signs of
its bands.  So the empty link has sign `1`, and in a thickened surface the sign of a stack of two
framed links is the product of their signs: the bands of the stack are the bands of the first link
pushed up and those of the second pushed down, and pushing a link up or down is an isotopy of
bands, which does not change the sign.

## Main results

* `Skein.FramedLink.frameSign_empty`: the empty framed link has sign `1`.
* `Skein.FramedLink.frameSign_stack`: the sign of a stack is the product of the signs.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedLink

open FrameSign

section Empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] [T2Space M] {τ : TangentBundle J M → Fin 3 → ℝ}

/-- The empty framed link of a parallelized three-manifold has frame sign `1`. -/
theorem frameSign_empty (hτ : IsParallelization J τ) :
    (∅ : FramedLink J M).frameSign J τ = 1 := by
  have hb : IsBandFamily J (fun i => i.elim0 : Fin 0 → ℝ × ℝ → M) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hs : ((∅ : FramedLink J M) : Set M) = bandSet (fun i => i.elim0 : Fin 0 → ℝ × ℝ → M) := by
    ext x
    simp only [coe_empty, Set.mem_empty_iff_false, bandSet, Set.mem_ofPred_eq, false_iff]
    rintro ⟨i, -⟩
    exact i.elim0
  rw [frameSign_eq hτ hb hs, linkSignOf, Finset.univ_eq_empty, Finset.prod_empty]

end Empty

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F] {τ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) → Fin 3 → ℝ}

/-- The frame sign of a stack of two framed links of a thickened surface is the product of their
frame signs, for every parallelization of the thickened surface. -/
theorem frameSign_stack (hτ : IsParallelization (I.prod 𝓘(ℝ, ℝ)) τ)
    (L₁ L₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    (L₁.stack L₂).frameSign (I.prod 𝓘(ℝ, ℝ)) τ =
      L₁.frameSign (I.prod 𝓘(ℝ, ℝ)) τ * L₂.frameSign (I.prod 𝓘(ℝ, ℝ)) τ := by
  obtain ⟨n, b, hb, hL⟩ := L₁.exists_bands
  obtain ⟨n', b', hb', hL'⟩ := L₂.exists_bands
  -- the bands of the first link pushed up, of the second link pushed down
  have h1 : L₁.frameSign (I.prod 𝓘(ℝ, ℝ)) τ =
      linkSignOf (I.prod 𝓘(ℝ, ℝ)) τ fun i p => ((b i p).1, Height.up (b i p).2) := by
    rw [← (stack_empty_isotopic L₁).frameSign_eq hτ]
    refine frameSign_eq hτ (hb.prodMap_id Height.contDiff_up Height.deriv_up_pos) ?_
    rw [coe_stack, coe_empty, Set.image_empty, Set.union_empty]
    exact (congrArg _ hL).trans (bandSet_comp (Prod.map id Height.up) b).symm
  have h2 : L₂.frameSign (I.prod 𝓘(ℝ, ℝ)) τ =
      linkSignOf (I.prod 𝓘(ℝ, ℝ)) τ fun i p => ((b' i p).1, Height.down (b' i p).2) := by
    rw [← (empty_stack_isotopic L₂).frameSign_eq hτ]
    refine frameSign_eq hτ (hb'.prodMap_id Height.contDiff_down Height.deriv_down_pos) ?_
    rw [coe_stack, coe_empty, Set.image_empty, Set.empty_union]
    exact (congrArg _ hL').trans (bandSet_comp (Prod.map id Height.down) b').symm
  have h3 : (L₁.stack L₂).frameSign (I.prod 𝓘(ℝ, ℝ)) τ =
      linkSignOf (I.prod 𝓘(ℝ, ℝ)) τ (Fin.append (fun i p => ((b i p).1, Height.up (b i p).2))
        fun i p => ((b' i p).1, Height.down (b' i p).2)) := by
    refine frameSign_eq hτ (hb.stack hb') ?_
    rw [coe_stack, bandSet_stack]
    exact congrArg₂ _ (congrArg _ hL) (congrArg _ hL')
  rw [h3, h1, h2, linkSignOf, linkSignOf, linkSignOf, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

end Stack

end Skein.FramedLink
