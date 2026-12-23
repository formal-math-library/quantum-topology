import Canon.Other.Proofs.Knot.Tangle.Basic
import Canon.Other.Proofs.Lemmas.Manifold.TangentLift
import Canon.Other.Proofs.Lemmas.Manifold.TransverseHomotopy
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph

/-!
# Carried strands of graphs that lie in space

If the target of a map lies in space, an arc is carried as soon as its image and the pushed field
read there agree up to parameter and up to transverse homotopy with the arc and the field of the
target.

## Main results

* `Canon.EmbeddedRibbonGraph.exists_carriesStrand_of_isTransverselyHomotopic`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

omit [FiniteDimensional ℝ E] in
/-- An arc goes to an arc if in space their cores agree up to parameter and their fields up to
transverse homotopy. -/
theorem exists_carriesStrand_of_isTransverselyHomotopic {f : M → N} {val : N → E3}
    (hval : ContMDiff J (𝓡 3) ∞ val) (hbij : ∀ y, Bijective (differential J (𝓡 3) val y))
    {i : Fin T.numEdges} {i' : Fin T'.numEdges} {h : IntervalReparam} {c n n' : ℝ → E3}
    (hc : ContDiff ℝ ∞ c)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, f (T.curve (.inr i) t) = T'.curve (.inr i') (h.toFun t))
    (hval' : ∀ t ∈ Icc (0 : ℝ) 1, val (T'.curve (.inr i') (h.toFun t)) = c t)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a : ℝ, a ≠ 0 ∧ deriv c t =
      a • differential J (𝓡 3) val (T'.curve (.inr i') (h.toFun t))
        (T'.velocity (.inr i') (h.toFun t)))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, n t = differential J (𝓡 3) val (f (T.curve (.inr i) t))
      (differential I J f (T.curve (.inr i) t) (T.band (.inr i) t).2))
    (hn' : ∀ t ∈ Icc (0 : ℝ) 1, n' t = differential J (𝓡 3) val (T'.curve (.inr i') (h.toFun t))
      (T'.band (.inr i') (h.toFun t)).2)
    (hhom : IsTransverselyHomotopic c n n') :
    ∃ F, CarriesStrand f T T' (.inr i) (.inr i') h.toFun {0, 1} F := by
  obtain ⟨G, hG, hli, he, hend⟩ := hhom
  let D : ∀ y, E' ≃ E3 := fun y ↦ Equiv.ofBijective _ (hbij y)
  have hD : ∀ y (w : E3), differential J (𝓡 3) val y ((D y).symm w) = w := fun y w ↦
    (D y).apply_symm_apply w
  set c' : ℝ → N := fun t ↦ T'.curve (.inr i') (h.toFun t)
  let F : ℝ × ℝ → TangentBundle J N := fun p ↦ ⟨c' p.2, (D (c' p.2)).symm (G p)⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, h.toFun t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ h.mem_Icc ht
  refine ⟨F, hcurve, ?_, fun u hu t ht ↦ ⟨rfl, ?_⟩, fun t ht ↦ ⟨?_, ?_⟩, fun u hu t ht ↦ ?_⟩
  · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ h.toFun p.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
      (h.smooth.comp contDiff_snd).contMDiff.contMDiffOn
    have hc' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (fun p ↦ c' p.2) (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) :=
      (((Bundle.contMDiff_proj (IB := J) (TangentSpace J : N → Type _)).comp_contMDiffOn
        (T'.smooth_edge i')).comp h2 fun p hp ↦ hmem p.2 hp.2 :)
    refine contMDiffOn_tangent_of_tangentMap hval hbij hc' ?_
    have h2 := (hc.comp contDiff_snd).contDiffOn.contMDiffOn.prodMk hG.contMDiffOn
    rw [chartedSpaceSelf_prod] at h2
    refine (contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn h2).congr
      fun p hp ↦ ?_
    exact Bundle.TotalSpace.ext (hval' p.2 hp.2) (heq_of_eq (hD _ _))
  · obtain ⟨a, ha, e⟩ := hvel t ht
    have hl := hli u hu t ht
    rw [e] at hl
    refine LinearIndependent.pair_iff.2 fun x y hxy ↦ ?_
    have h0 := congrArg (differential J (𝓡 3) val (c' t)) hxy
    erw [map_add, map_smul, map_smul, map_zero, hD] at h0
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hl (x / a) y (by
      rw [smul_smul, div_mul_cancel₀ _ ha]; exact h0)
    exact ⟨(div_eq_zero_iff.1 h1).resolve_right ha, h2⟩
  · refine (D (c' t)).injective (((D (c' t)).apply_symm_apply _).trans ?_)
    rw [(he t ht).1, hn t ht, hcurve t ht]
    rfl
  · refine (D (c' t)).injective (((D (c' t)).apply_symm_apply _).trans ?_)
    rw [(he t ht).2, hn' t ht]
    rfl
  · obtain ⟨a, ha, e⟩ := hend u hu t ht
    refine ⟨a, ha, (hbij (c' t)).1 ?_⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    show differential J (𝓡 3) val (c' t) ((D (c' t)).symm (G (u, t))) =
      differential J (𝓡 3) val (c' t) (a • (D (c' t)).symm (G (0, t)))
    erw [map_smul, hD, hD, e, (he t ht').1]

end Canon.EmbeddedRibbonGraph

end
