/-
Uniqueness of the shadow diagram and of the value of a relative band germ.
-/
import Canon.Lemmas.Skein.RelFibred.SameGerms
import Canon.Lemmas.Skein.RelFibred.ShadowMark
import Canon.Lemmas.SurfaceDiagram.LocalEq

/-!
# Uniqueness of the shadow diagram and of the value of a relative band germ

Let `p : W → F` be a smoothly fibred map with a section from an oriented three-manifold to a
surface with boundary, and let a relative band germ with ends in standard position have regular
shadows.  A shadow diagram of its centre lines is determined by them: its curves are the
shadows, at a double point of the shadows the marked pair of corners is read in a fibre chart,
and nothing is marked elsewhere, the shadow being an arc at the other points of the interior
and ending on the boundary of the surface.  The statement is proved over an open subset of the
surface, for a second system of curves which over this subset is the given one.  With the
uniqueness of the half-twist number it gives the uniqueness of the value.

## Main results

* `Skein.RelFibred.IsRelBandGerm.isBoundaryPoint_proj_of_window_notMem_nhds`: the shadow of an
  end of an arc is a boundary point of the surface.
* `Skein.RelFibred.IsShadowDiagramOn.agreeOn_of_forall_eq`: a shadow diagram of a relative band
  germ agrees over an open set with every diagram which over this set is a shadow diagram of
  curves which are the centre lines of the germ there.
* `Skein.RelFibred.IsShadowDiagramOn.unique`: a relative band germ with regular shadows has at
  most one shadow diagram.
* `Skein.RelFibred.IsValueOn.unique`: a relative band germ with regular shadows has at most one
  value.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-! ### The ends of the arcs -/

omit [IsManifold I ∞ W] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The shadow of an end of an arc of a relative band germ with ends in standard position is a
boundary point of the surface. -/
theorem IsRelBandGerm.isBoundaryPoint_proj_of_window_notMem_nhds
    (hba : IsRelBandGerm I s χ δ b a) (hps : ∀ y, p (s y) = y) (hst : IsStandardEnds s ξ χ)
    {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    (hσ' : window (relPer n m) x ∉ 𝓝 σ) :
    (𝓡∂ 2).IsBoundaryPoint (p (relGerm b a x (σ, 0))) := by
  obtain ⟨i, hi, -⟩ := hba.exists_collar_of_window_notMem_nhds hσ hσ'
  rw [hi, proj_collarBand hps]
  exact (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl

/-! ### Shadow diagrams which agree over an open set -/

/-- **A shadow diagram of a relative band germ agrees with a shadow diagram over an open set.**
Let a relative band germ with ends in standard position have regular shadows, and let `c'` be
a system of curves which over the open subset `U` of the surface is the system of its centre
lines.  Then a shadow diagram of the centre lines agrees over `U` with every diagram which over
`U` is a shadow diagram of `c'`: the two have the same curves and the same marks at the points
of `U`. -/
theorem IsShadowDiagramOn.agreeOn_of_forall_eq [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {c' : Fin (n + m) → ℝ → W} {U : Set F} (hU : IsOpen U)
    (hcc : ∀ x, ∀ σ ∈ window (relPer n m) x, p (relGerm b a x (σ, 0)) ∈ U →
      c' x σ = relGerm b a x (σ, 0))
    (hcc' : ∀ x, ∀ σ ∈ window (relPer n m) x, p (c' x σ) ∈ U → c' x σ = relGerm b a x (σ, 0))
    {Bd : Set F} {D D' : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D)
    (hD' : IsShadowDiagramOnOver o p c' (relPer n m) U D') : D.AgreeOn U D' := by
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  -- over `U` the two diagrams have the same curves
  have hcar : D.carrier ∩ U = D'.carrier ∩ U := by
    rw [hD.1, hD'.1]
    ext y
    constructor
    · rintro ⟨⟨x, σ, hσ, rfl⟩, hy⟩
      exact ⟨⟨x, σ, hσ, by rw [hcc x σ hσ hy]⟩, hy⟩
    · rintro ⟨⟨x, σ, hσ, rfl⟩, hy⟩
      exact ⟨⟨x, σ, hσ, by rw [hcc' x σ hσ hy]⟩, hy⟩
  -- near an interior parameter with shadow in `U` the two systems have the same shadows
  have hev : ∀ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (z : Fin (n + m))
      (υ : ℝ), window (relPer n m) z ∈ 𝓝 υ → p (relGerm b a z (υ, 0)) ∈ U →
      (fun t => e (p (c' z t))) =ᶠ[𝓝 υ] fun t => e (p (relGerm b a z (t, 0))) := by
    intro e z υ hυ hz
    filter_upwards [hυ, (hba.continuousAt_shadow hpc hυ).preimage_mem_nhds (hU.mem_nhds hz)]
      with t ht htU
    rw [hcc z t ht htU]
  intro q hq
  refine ⟨mem_iff_of_inter_eq hcar hq, ?_⟩
  by_cases hy : ∃ x x', ∃ σ ∈ window (relPer n m) x, ∃ σ' ∈ window (relPer n m) x',
      p (relGerm b a x (σ, 0)) = q ∧ p (relGerm b a x' (σ', 0)) = q ∧
        ¬ SameParam (relPer n m) x x' σ σ'
  · -- a double point of the shadows: the marks are read in one fibre chart
    obtain ⟨x, x', σ, hσ, σ', hσ', rfl, hq', hne⟩ := hy
    have hne' : ¬ SameParam (relPer n m) x' x σ' σ := fun h => hne h.symm
    have hxx : p (relGerm b a x (σ, 0)) = p (relGerm b a x' (σ', 0)) := hq'.symm
    have hσn := hba.window_mem_nhds_of_not_sameParam hps hst hσ hσ' hxx hne
    have hσ'n := hba.window_mem_nhds_of_not_sameParam hps hst hσ' hσ hxx.symm hne'
    have hi := hba.isInteriorPoint_relGerm hσn
    have hi' := hba.isInteriorPoint_relGerm hσ'n
    obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 _ hi
    have hsrc' : p (relGerm b a x' (σ', 0)) ∈ e.source := hxx ▸ hsrc
    have hxne : relGerm b a x (σ, 0) ≠ relGerm b a x' (σ', 0) := fun h =>
      hne (hba.sameParam hσ hσ' h)
    -- the marks at the double point, the upper branch first
    have key : ∀ (y y' : Fin (n + m)) (τ τ' : ℝ), window (relPer n m) y ∈ 𝓝 τ →
        window (relPer n m) y' ∈ 𝓝 τ' → p (relGerm b a y (τ, 0)) ∈ U →
        p (relGerm b a y (τ, 0)) = p (relGerm b a y' (τ', 0)) →
        p (relGerm b a y (τ, 0)) ∈ e.source → ¬ SameParam (relPer n m) y y' τ τ' →
        chartHeight ψ (relGerm b a y' (τ', 0)) < chartHeight ψ (relGerm b a y (τ, 0)) →
        D.mark (p (relGerm b a y (τ, 0))) = D'.mark (p (relGerm b a y (τ, 0))) := by
      intro y y' τ τ' hτn hτ'n hyU heq hs hnes hlt
      have hτ := mem_of_mem_nhds hτn
      have hτ' := mem_of_mem_nhds hτ'n
      have hyU' : p (relGerm b a y' (τ', 0)) ∈ U := heq ▸ hyU
      have e1 := hcc y τ hτ hyU
      have e2 := hcc y' τ' hτ' hyU'
      have heq₁ : p (c' y τ) = p (c' y' τ') := by
        rw [e1, e2]
        exact heq
      have hs₁ : p (c' y τ) ∈ e.source := by
        rw [e1]
        exact hs
      have hU₁ : p (c' y τ) ∈ U := by
        rw [e1]
        exact hyU
      have hlt₁ : chartHeight ψ (c' y' τ') < chartHeight ψ (c' y τ) := by
        rw [e1, e2]
        exact hlt
      obtain ⟨η₁, hη₁, hm⟩ := hD.2 e ψ hψ y y' τ hτ τ' hτ' heq hs hnes hlt
      obtain ⟨η₂, hη₂, hm'⟩ := hD'.2 e ψ hψ y y' τ hτ τ' hτ' heq₁ hs₁ hU₁ hnes hlt₁
      beta_reduce at hm
      obtain ⟨η₃, hη₃, hcs⟩ := exists_forall_cornerSet_eq_of_eventuallyEq e
        (hev e y τ hτn hyU) (hev e y' τ' hτ'n hyU')
      have hpos : 0 < min (min η₁ η₂) η₃ / 2 := half_pos (lt_min (lt_min hη₁ hη₂) hη₃)
      have hlt' : min (min η₁ η₂) η₃ / 2 < min (min η₁ η₂) η₃ :=
        half_lt_self (lt_min (lt_min hη₁ hη₂) hη₃)
      have h2 := hm' _ ⟨hpos, hlt'.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
      rw [e1] at h2
      rw [hm _ ⟨hpos, hlt'.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩, h2,
        hcs _ (hlt'.le.trans (min_le_right _ _))]
    rcases lt_or_gt_of_ne (hψ.chartHeight_ne (hψ.mem_range _ hi hsrc)
      (hψ.mem_range _ hi' hsrc') hxx hxne) with hlt | hgt
    · have h3 := key x' x σ' σ hσ'n hσn (hxx ▸ hq) hxx.symm hsrc' hne' hlt
      rwa [← hxx] at h3
    · exact key x x' σ σ' hσn hσ'n hq hxx hsrc hne hgt
  · -- not a double point: the shadow is an arc or ends there, and nothing is marked
    have hnc : ∀ mk : Filter.Germ (𝓝 q) Prop, ¬ IsCrossingAt D.carrier q mk := by
      intro mk hcr
      have hmem : q ∈ D.carrier := hcr.mem
      rw [hD.1] at hmem hcr
      obtain ⟨x, σ, hσ, rfl⟩ := hmem
      by_cases hσn : window (relPer n m) x ∈ 𝓝 σ
      · refine not_isCrossingAt_of_isArcAt
          (hba.isArcAt_shadow hp hpc hreg hσn fun x' σ' hσ' hxx => ?_) _ hcr
        by_contra hne
        exact hy ⟨x, x', σ, hσ, σ', hσ', rfl, hxx, hne⟩
      · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (isInteriorPoint_of_isCrossingAt hcr)
          (hba.isBoundaryPoint_proj_of_window_notMem_nhds hps.proj_section hst hσ hσn)
    rw [D.mark_eq q (hnc _), D'.mark_eq q fun hcr =>
      hnc _ ((isCrossingAt_congr hU hq hcar _).2 hcr)]

/-- **Uniqueness of the shadow diagram.**  A relative band germ with ends in standard position
and regular shadows has at most one shadow diagram on a given marked surface: the marked pair
of corners at a double point of the shadows is determined by the heights of the two branches,
and nothing is marked elsewhere. -/
theorem IsShadowDiagramOn.unique [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {Bd : Set F} {D D' : SurfaceDiagram Bd}
    (hD : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D)
    (hD' : IsShadowDiagramOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) D') :
    D = D' :=
  AgreeOn.eq_of_univ (IsShadowDiagramOn.agreeOn_of_forall_eq hp hps hst hba hreg isOpen_univ
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) hD (isShadowDiagramOnOver_univ.2 hD'))

/-! ### The value -/

/-- **Uniqueness of the value.**  A relative band germ with ends in standard position and
regular shadows has at most one value in the module of link diagrams of a given marked
surface: its shadow diagram and its half-twist number are determined by it. -/
theorem IsValueOn.unique [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hba : IsRelBandGerm I s χ δ b a)
    (hreg : IsRegularOverOn o p (fun x σ => relGerm b a x (σ, 0)) (relPer n m) univ)
    {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop} {Bd : Set F}
    {x y : LoopSkein T R A Bd} (hx : IsValueOn R A T o p (relGerm b a) (relPer n m) x)
    (hy : IsValueOn R A T o p (relGerm b a) (relPer n m) y) : x = y := by
  obtain ⟨D, h, hD, hh, rfl⟩ := hx
  obtain ⟨D', h', hD', hh', rfl⟩ := hy
  rw [IsShadowDiagramOn.unique hp hps hst hba hreg hD hD',
    (isHalfTwistNumberOnOver_univ.2 hh).unique (isHalfTwistNumberOnOver_univ.2 hh')]

end Skein.RelFibred
