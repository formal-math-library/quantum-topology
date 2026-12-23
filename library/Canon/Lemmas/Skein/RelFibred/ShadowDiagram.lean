/-
The shadow diagram of a relative band germ with regular shadows.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowMark
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve

/-!
# The shadow diagram of a relative band germ

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary, let the framed points `ξ i` be in standard position, and let a relative
band germ be regular and clean: over the collars of its ends there are only the collars.  This
file shows that the union of the shadows of its centre lines, with the pair of opposite corners
swept from the upper to the lower branch marked at every crossing, is a link diagram on the
surface marked by the boundary points which are not shadows of the framed points: a shadow
diagram of the centre lines (`Skein.RelFibred.IsShadowDiagramOn`).

## Main results

* `Skein.RelFibred.IsRegularGermOn.exists_isShadowDiagramOn`: regular clean relative band germs
  have a shadow diagram.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ} {n m : ℕ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- **Regular clean relative band germs have a shadow diagram.**  Let `p : W → F` be smoothly
fibred over the surface `F` with a section `s`, let the framed points `ξ i` be in standard
position with respect to the charts `χ i`, and let `b`, `a` be a relative band germ with collars
of size `δ` at these charts which is regular and is clean over the zone of size `δ`.  Then the
union of the shadows of the centre lines, with the pair of opposite corners swept from the upper
to the lower branch marked at every crossing, is a link diagram on the surface `F` marked by the
boundary points which are not shadows of the framed points. -/
theorem IsRegularGermOn.exists_isShadowDiagramOn (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a) (hclean : IsClean p s χ δ b a)
    (hreg : IsRegularGermOn o p (relGerm b a) (relPer n m)) :
    ∃ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D := by
  classical
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hreg' := hreg.1
  set C : Set F := {y | ∃ x x', ∃ σ ∈ window (relPer n m) x, ∃ σ' ∈ window (relPer n m) x',
    p (relGerm b a x (σ, 0)) = y ∧ p (relGerm b a x' (σ', 0)) = y ∧
      ¬ SameParam (relPer n m) x x' σ σ'} with hC
  choose mk hm1 hm2 using fun (y : F) (hy : y ∈ C) => hba.exists_mark hp hps hst hreg' hy
  set mark : (y : F) → Filter.Germ (𝓝 y) Prop := fun y =>
    if hy : y ∈ C then mk y hy
    else ((fun _ => False : F → Prop) : Filter.Germ (𝓝 y) Prop) with hmark
  have hPfin : {x : F | ∃ i, s x = ξ i 0}.Finite := by
    refine (Set.finite_range fun i => p (ξ i 0)).subset ?_
    rintro y ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change p (ξ i 0) = y
    rw [← hi, hps.proj_section]
  refine ⟨{ carrier := {y | ∃ x, ∃ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) = y}
            mark := mark
            isCompact_carrier := hba.isCompact_shadow hpc
            local_model := ?_
            mark_eq := ?_
            end_mem := ?_ }, rfl, ?_⟩
  · rintro y ⟨x, σ, hσ, rfl⟩
    by_cases hσn : window (relPer n m) x ∈ 𝓝 σ
    · by_cases hy : p (relGerm b a x (σ, 0)) ∈ C
      · right
        left
        simp only [hmark, dif_pos hy]
        exact hm1 _ hy
      · left
        refine hba.isArcAt_shadow hp hpc hreg' hσn fun x' σ' hσ' hxx => ?_
        by_contra hne
        exact hy ⟨x, x', σ, hσ, σ', hσ', rfl, hxx, hne⟩
    · right
      right
      exact hba.isEndAt_shadow hps.proj_section hst hclean hσ hσn
  · intro y hy
    by_cases hyc : y ∈ C
    · exfalso
      apply hy
      simp only [hmark, dif_pos hyc]
      exact hm1 y hyc
    · simp only [hmark, dif_neg hyc]
  · rintro y ⟨x, σ, hσ, rfl⟩ hb
    have hσn : window (relPer n m) x ∉ 𝓝 σ := fun hσn =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hps.isInteriorPoint_proj (hba.isInteriorPoint_relGerm hσn)) hb
    obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hσn
    refine ⟨fun hB => hB.2 ⟨i, ?_⟩, exists_mem_connectedComponentIn_boundary_diff hPfin hb⟩
    rw [hi, proj_collarBand hps.proj_section, hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩]
    rfl
  · intro e ψ h x y σ hσ σ' hσ' hxx hs hne hup
    have hy : p (relGerm b a x (σ, 0)) ∈ C := ⟨x, y, σ, hσ, σ', hσ', rfl, hxx.symm, hne⟩
    change ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, mark (p (relGerm b a x (σ, 0))) = _
    simp only [hmark, dif_pos hy]
    exact hm2 _ hy e ψ h x y σ hσ σ' hσ' rfl hxx.symm hs hne hup

end Skein.RelFibred
