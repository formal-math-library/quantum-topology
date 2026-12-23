/-
Relative band germs with the same germs over a part of the surface.
-/
import Canon.Lemmas.Skein.RelFibred.HalfTwist
import Canon.Lemmas.Skein.RelFibred.SameGerms

/-!
# Relative band germs with the same germs over a part of the surface

Let `p : W → F` be a fibred map with a section `s` from an oriented three-manifold to a surface
with boundary, and let the framed points `ξ i` be in standard position with respect to the
charts `χ i`.  No fibre chart sees an end of a rectangle of a relative band germ with collars at
these charts, and its vertical points do not depend on the fibre chart.  So the comparison of
two systems of curves with the same germs over a part of the surface
(`Skein.RelFibred.SameGermsOver`) applies to relative band germs without further hypotheses:
this file states it for them.

## Main results

* `Skein.RelFibred.IsRelBandGerm.twistDet_eq_zero_of_isVerticalAt`: at a vertical point of a
  relative band germ the twist function vanishes in every fibre chart.
* `Skein.RelFibred.IsRelBandGerm.isRegularGermOnOver_of_germsOver`: a relative band germ whose
  germs over `Ω` are germs of a system which is regular over `Ω` is regular over `Ω`.
* `Skein.RelFibred.IsRelBandGerm.isShadowDiagramOnOver_of_sameGermsOver`: a shadow diagram over
  `Ω` of a system is a shadow diagram over `Ω` of a relative band germ with the same germs
  over `Ω`.
* `Skein.RelFibred.IsRelBandGerm.isValueOn_iff_of_sameGermsOver`: two relative band germs with
  the same germs have the same values.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ δ' : ℝ}
  {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W}
  {a' : Fin m' → ℝ × ℝ → W} {Ω K : Set F} {N : ℕ} {g : Fin N → ℝ × ℝ → W} {per : Fin N → Bool}

namespace IsRelBandGerm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At a vertical point of a relative band germ with ends in standard position the twist
function vanishes in every fibre chart whose base chart contains the shadow of the point. -/
theorem twistDet_eq_zero_of_isVerticalAt (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (h : IsFibreChart o p e ψ) {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    (hsrc : p (relGerm b a x (σ, 0)) ∈ e.source) (hv : IsVerticalAt o p (relGerm b a) x σ) :
    twistDet p e (relGerm b a) x σ = 0 := by
  obtain ⟨e', ψ', h', hsrc', h0⟩ := hv
  exact hba.twistDet_eq_zero h' h (hba.window_mem_nhds_of_mem_source hps hst h hσ hsrc) hsrc'
    hsrc h0

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Regularity passes to a relative band germ with the same germs.**  A relative band germ
with ends in standard position whose germs over `Ω` are germs of a system of germs of closed
curves and arcs which is regular over `Ω` is regular over `Ω`. -/
theorem isRegularGermOnOver_of_germsOver (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : GermsOver p Ω (relGerm b a) (relPer n m) g per) (hg : IsGermSystem I g per)
    (hreg : IsRegularGermOnOver o p g per Ω) :
    IsRegularGermOnOver o p (relGerm b a) (relPer n m) Ω :=
  h.isRegularGermOnOver hba.isGermSystem hg
    (fun _ _ hψ _ _ => hba.window_mem_nhds_of_mem_source hps hst hψ) hreg

/-- A shadow diagram over `Ω` of a system of germs of closed curves and arcs is a shadow
diagram over `Ω` of a relative band germ with ends in standard position and with the same germs
over `Ω`. -/
theorem isShadowDiagramOnOver_of_sameGermsOver (hba : IsRelBandGerm I s χ δ b a)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (h : SameGermsOver p Ω (relGerm b a) (relPer n m) g per) (hg : IsGermSystem I g per)
    {B : Set F} {D : SurfaceDiagram B}
    (hD : IsShadowDiagramOnOver o p (fun x σ => g x (σ, 0)) per Ω D) :
    IsShadowDiagramOnOver o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) Ω D :=
  h.isShadowDiagramOnOver hba.isGermSystem hg
    (fun _ _ hψ _ _ => hba.window_mem_nhds_of_mem_source hps hst hψ) hD

/-- **Two relative band germs with the same germs have the same values.**  The values of a
relative band germ with ends in standard position depend only on the germs of its bands along
their centre lines, up to the parameters: two such germs which have the same germs have the same
shadow diagrams and the same half-twist numbers. -/
theorem isValueOn_iff_of_sameGermsOver (hba : IsRelBandGerm I s χ δ b a)
    (hba' : IsRelBandGerm I s χ δ' b' a') (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ)
    (h : SameGermsOver p univ (relGerm b a) (relPer n m) (relGerm b' a') (relPer n' m'))
    {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop} {B : Set F} {x : LoopSkein T R A B} :
    IsValueOn R A T o p (relGerm b a) (relPer n m) x ↔
      IsValueOn R A T o p (relGerm b' a') (relPer n' m') x :=
  h.isValueOn_iff hba.isGermSystem hba'.isGermSystem
    (fun _ _ hψ _ _ => hba.window_mem_nhds_of_mem_source hps hst hψ)
    (fun _ _ hψ _ _ => hba'.window_mem_nhds_of_mem_source hps hst hψ)
    (fun _ _ hψ _ _ => hba'.twistDet_eq_zero_of_isVerticalAt hps hst hψ)

end IsRelBandGerm

end Skein.RelFibred
