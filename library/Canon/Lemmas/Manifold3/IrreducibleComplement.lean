/-
Alexander's theorem on both sides: complements of connected subsets of the 3-sphere are
irreducible.
-/
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Complements of connected subsets of the 3-sphere are irreducible

A bicollared 2-sphere `S` in the 3-sphere bounds a ball on either side.  One ball `B₁` comes from
the irreducibility of the 3-sphere.  Shrinking the collar off the centre `p` of `B₁` and projecting
stereographically from `p`, the irreducibility of `ℝ³` gives a second ball `B₂` with boundary `S`
that misses `p`.  The two open balls are connected, and open and closed in the complement of `S`;
as they differ, they are disjoint.  A connected set that misses `S` therefore misses `B₁` or `B₂`.

## Main results

* `Manifold3.exists_isOpenEmbedding_collar_notMem`: a collar can be shrunk off a point that is not
  on its core.
* `Manifold3.subset_image_or_disjoint_range`: a preconnected set that misses the boundary sphere of
  a ball lies in the open ball or misses the ball.
* `Manifold3.disjoint_range_or_disjoint_range`: of two different balls with the same boundary
  sphere, a preconnected set that misses the sphere misses one.
* `Manifold3.exists_ball_disjoint_of_isPreconnected`: in the 3-sphere, a bicollared sphere bounds a
  ball that misses a given preconnected set disjoint from the sphere.
* `Manifold3.exists_ball_of_bicollar_compl_of_isPreconnected`: the complement of a preconnected
  subset of the 3-sphere is irreducible.  This covers knot complements and knot exteriors.
* `Manifold3.exists_ball_of_bicollar_compl_of_isBoundaryPoint`: in an irreducible 3-manifold with
  boundary, the complement of a preconnected set that contains a boundary point is irreducible; a
  ball bounded by a sphere of the complement lies in the interior of the manifold.
-/

open Set Metric Topology

namespace Manifold3

section Collar

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- Shrinking a collar off a point: if `c : X × ℝ → M` is an open embedding and the point `p`
does not lie on the core `c (X × {0})`, then there is an open embedding `c' : X × ℝ → M` with the
same core whose range misses `p`. -/
theorem exists_isOpenEmbedding_collar_notMem {c : X × ℝ → M} (hc : IsOpenEmbedding c) {p : M}
    (hp : p ∉ range fun x => c (x, 0)) :
    ∃ c' : X × ℝ → M, IsOpenEmbedding c' ∧ (∀ x, c' (x, 0) = c (x, 0)) ∧ p ∉ range c' := by
  obtain ⟨ε, hε, hεp⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x t, |t| < ε → c (x, t) ≠ p := by
    by_cases hpr : p ∈ range c
    · obtain ⟨⟨x₀, t₀⟩, rfl⟩ := hpr
      have ht₀ : t₀ ≠ 0 := by
        rintro rfl
        exact hp ⟨x₀, rfl⟩
      refine ⟨|t₀|, abs_pos.mpr ht₀, fun x t ht h => ?_⟩
      have := hc.injective h
      simp only [Prod.mk.injEq] at this
      rw [this.2] at ht
      exact lt_irrefl _ ht
    · exact ⟨1, one_pos, fun x t _ h => hpr ⟨(x, t), h⟩⟩
  let φ : ℝ → ℝ := fun t => ε * (Homeomorph.unitBall t : ℝ)
  have hφ : IsOpenEmbedding φ :=
    (Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
      (isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding)
  have hφ0 : φ 0 = 0 := by
    simp [φ]
  have hφlt : ∀ t, |φ t| < ε := by
    intro t
    have h1 : ‖(Homeomorph.unitBall t : ℝ)‖ < 1 := mem_ball_zero_iff.1 (Homeomorph.unitBall t).2
    rw [Real.norm_eq_abs] at h1
    change |ε * (Homeomorph.unitBall t : ℝ)| < ε
    rw [abs_mul, abs_of_pos hε]
    nlinarith [abs_nonneg (Homeomorph.unitBall t : ℝ)]
  refine ⟨c ∘ Prod.map id φ, hc.comp (IsOpenEmbedding.id.prodMap hφ), fun x => ?_, ?_⟩
  · simp [hφ0]
  · rintro ⟨⟨x, t⟩, h⟩
    exact hεp x (φ t) (hφlt t) h

end Collar

section TwoBalls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M]

omit [NormedSpace ℝ E] in
/-- Let `f` be a ball in a Hausdorff space `M`: an embedding of the closed unit ball which maps
the open ball onto an open set.  A preconnected set that misses the boundary sphere lies in the
open ball or misses the ball. -/
theorem subset_image_or_disjoint_range {f : closedBall (0 : E) 1 → M} (hf : IsEmbedding f)
    (ho : IsOpen (f '' {x | ‖(x : E)‖ < 1})) {D : Set M} (hD : IsPreconnected D)
    (hDS : Disjoint D (f '' {x | ‖(x : E)‖ = 1})) :
    D ⊆ f '' {x | ‖(x : E)‖ < 1} ∨ Disjoint D (range f) := by
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hsub : D ⊆ f '' {x | ‖(x : E)‖ < 1} ∪ (range f)ᶜ := by
    intro y hy
    by_cases hr : y ∈ range f
    · obtain ⟨x, rfl⟩ := hr
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2) with hx | hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact absurd ⟨x, hx, rfl⟩ (disjoint_left.1 hDS hy)
    · exact Or.inr hr
  have hdisj : Disjoint (f '' {x | ‖(x : E)‖ < 1}) (range f)ᶜ :=
    disjoint_compl_right.mono_left (image_subset_range f _)
  rcases hD.subset_or_subset ho hcl.isOpen_compl hdisj hsub with h | h
  · exact Or.inl h
  · exact Or.inr (disjoint_left.2 fun y hy hyr => h hy hyr)

/-- Two balls in a Hausdorff space with the same boundary sphere, the first of which has an
interior point that the second misses: a preconnected set that misses the sphere misses one of the
two balls. -/
theorem disjoint_range_or_disjoint_range {f₁ f₂ : closedBall (0 : E) 1 → M}
    (hf₁ : IsEmbedding f₁) (hf₂ : IsEmbedding f₂)
    (ho₁ : IsOpen (f₁ '' {x | ‖(x : E)‖ < 1})) (ho₂ : IsOpen (f₂ '' {x | ‖(x : E)‖ < 1}))
    (hS : f₁ '' {x | ‖(x : E)‖ = 1} = f₂ '' {x | ‖(x : E)‖ = 1})
    {p : M} (hp₁ : p ∈ f₁ '' {x | ‖(x : E)‖ < 1}) (hp₂ : p ∉ range f₂)
    {C : Set M} (hC : IsPreconnected C) (hCS : Disjoint C (f₁ '' {x | ‖(x : E)‖ = 1})) :
    Disjoint C (range f₁) ∨ Disjoint C (range f₂) := by
  -- the open balls are preconnected and miss the common boundary sphere
  have hpre : ∀ f : closedBall (0 : E) 1 → M, IsEmbedding f →
      IsPreconnected (f '' {x | ‖(x : E)‖ < 1}) := fun f hf =>
    (RoundSphere.isPreconnected_setOf_norm_lt_one E).image f hf.continuous.continuousOn
  have hmiss : ∀ f : closedBall (0 : E) 1 → M, IsEmbedding f →
      Disjoint (f '' {x | ‖(x : E)‖ < 1}) (f '' {x | ‖(x : E)‖ = 1}) := by
    intro f hf
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hf.injective hxy] at hy
    exact absurd hy (ne_of_lt hx)
  rcases subset_image_or_disjoint_range hf₁ ho₁ hC hCS with h | h
  · right
    -- the two open balls are disjoint
    have hdisj : Disjoint (f₁ '' {x | ‖(x : E)‖ < 1}) (f₂ '' {x | ‖(x : E)‖ < 1}) := by
      rcases subset_image_or_disjoint_range hf₁ ho₁ (hpre f₂ hf₂) (hS ▸ hmiss f₂ hf₂) with h' | h'
      · rcases subset_image_or_disjoint_range hf₂ ho₂ (hpre f₁ hf₁) (hS ▸ hmiss f₁ hf₁)
          with h'' | h''
        · exact absurd (image_subset_range f₂ _ (h'' hp₁)) hp₂
        · exact h''.mono_right (image_subset_range f₂ _)
      · exact (h'.mono_right (image_subset_range f₁ _)).symm
    rw [disjoint_left]
    rintro y hy ⟨x, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 x.2) with hx | hx
    · exact disjoint_left.1 hdisj (h hy) ⟨x, hx, rfl⟩
    · exact disjoint_left.1 hCS hy (hS ▸ ⟨x, hx, rfl⟩)
  · exact Or.inl h

end TwoBalls

section Sphere

/-- **Alexander's theorem, two-sided.**  In the 3-sphere a bicollared 2-sphere bounds a ball on
either side; so a preconnected set that misses the sphere misses a ball bounded by it. -/
theorem exists_ball_disjoint_of_isPreconnected
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsOpenEmbedding c) {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : IsPreconnected C) (hCS : Disjoint C (range fun x => c (x, 0))) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = (range fun x => c (x, 0)) ∧
          Disjoint C (range f) := by
  -- a first ball, and its centre `p`
  obtain ⟨f₁, hf₁, ho₁, hS₁⟩ := exists_ball_of_bicollar_sphere hc
  let z : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have hz : ‖(z : EuclideanSpace ℝ (Fin 3))‖ < 1 := by simp [z]
  have hpS : f₁ z ∉ range fun x => c (x, 0) := by
    rw [← hS₁]
    rintro ⟨x, hx, hxz⟩
    rw [hf₁.injective hxz] at hx
    exact absurd hx (ne_of_lt hz)
  -- a collar of the same sphere that misses `p`, pushed to `ℝ³` by stereographic projection
  obtain ⟨c', hc', hc'0, hpc'⟩ := exists_isOpenEmbedding_collar_notMem hc hpS
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let e := stereographic' 3 (f₁ z)
  have hsrc : e.symm.source = univ := by simp [e]
  have hj : IsOpenEmbedding e.symm := e.symm.isOpenEmbedding hsrc
  have hmem : ∀ q, c' q ∈ e.source := by
    intro q
    have : e.source = {f₁ z}ᶜ := by simp [e]
    rw [this, mem_compl_singleton_iff]
    rintro h
    exact hpc' ⟨q, h⟩
  have hcomp : e.symm ∘ (e ∘ c') = c' := funext fun q => e.left_inv (hmem q)
  have hc'' : IsOpenEmbedding (e ∘ c') := by
    refine IsOpenEmbedding.of_comp _ hj ?_
    rw [hcomp]
    exact hc'
  -- the second ball, which misses `p`
  obtain ⟨g, hg, hgo, hgS⟩ := exists_ball_of_bicollar_euclidean hc''
  have hS₂ : (e.symm ∘ g) '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} =
      range fun x => c (x, 0) := by
    rw [image_comp, hgS, ← range_comp]
    congr 1
    funext x
    change e.symm (e (c' (x, 0))) = c (x, 0)
    rw [e.left_inv (hmem _), hc'0]
  have hp₂ : f₁ z ∉ range (e.symm ∘ g) := by
    rintro ⟨x, hx⟩
    have h1 : e.symm (g x) ∈ e.source := e.map_target (by simp [e])
    have h2 : e.source = {f₁ z}ᶜ := by simp [e]
    rw [h2, mem_compl_singleton_iff] at h1
    exact h1 hx
  have ho₂ : IsOpen ((e.symm ∘ g) '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) := by
    rw [image_comp]
    exact hj.isOpenMap _ hgo
  rcases disjoint_range_or_disjoint_range hf₁ (hj.isEmbedding.comp hg) ho₁ ho₂
    (hS₁.trans hS₂.symm) ⟨z, hz, rfl⟩ hp₂ hC (hS₁ ▸ hCS) with h | h
  · exact ⟨f₁, hf₁, ho₁, hS₁, h⟩
  · exact ⟨_, hj.isEmbedding.comp hg, ho₂, hS₂, h⟩

/-- The complement of a preconnected subset of the 3-sphere is irreducible, for instance the
complement of a knot, and the complement of an open tubular neighbourhood of a knot: every
bicollared 2-sphere in the complement bounds a 3-ball in the complement. -/
theorem exists_ball_of_bicollar_compl_of_isPreconnected
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsPreconnected C)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ↥Cᶜ} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ↥Cᶜ, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hemb : IsOpenEmbedding fun q => (c q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isOpenEmbedding_of_continuous_of_injective (F := EuclideanSpace ℝ (Fin 3)) rfl
      (fun q => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q, mem_chart_source _ q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
  have hCS : Disjoint C (range fun x => (c (x, 0) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [disjoint_left]
    rintro _ hy ⟨x, rfl⟩
    exact (c (x, 0)).2 hy
  obtain ⟨f, hf, ho, hS, hfC⟩ := exists_ball_disjoint_of_isPreconnected hemb hC hCS
  refine exists_ball_subtype_of_range_subset hf ho ?_ fun y hy hyC => disjoint_left.1 hfC hyC hy
  rw [hS, ← range_comp]
  rfl

end Sphere

section Boundary

variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A point of the open part of an embedded closed 3-ball in a 3-manifold with boundary is an
interior point of the manifold. -/
theorem isInteriorPoint_of_mem_image_ball (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M} (hf : IsEmbedding f)
    (ho : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1})) {x : M}
    (hx : x ∈ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) : I.IsInteriorPoint x := by
  rw [Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph]
  have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨⟨0, mem_ball_self one_pos⟩⟩
  let g : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → M := fun y =>
    f ⟨y, ball_subset_closedBall y.2⟩
  have hrange : range g = f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} := by
    ext m
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y, ball_subset_closedBall y.2⟩, mem_ball_zero_iff.1 y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, mem_ball_zero_iff.2 hy⟩, rfl⟩
  have hg : IsOpenEmbedding g :=
    ⟨hf.comp (IsEmbedding.inclusion ball_subset_closedBall), hrange ▸ ho⟩
  refine ⟨(hg.toOpenPartialHomeomorph g).symm.trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val), ?_⟩
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]
  rw [hrange]
  exact hx

/-- Removing a connected set that reaches the boundary keeps a 3-manifold irreducible.  Let `M`
be a Hausdorff 3-manifold with boundary in which every bicollared 2-sphere bounds a 3-ball, and
let the preconnected set `C` contain a boundary point, for instance a 2-handle attached to the
rest of `M`.  Then every bicollared 2-sphere in the complement of `C` bounds a 3-ball in the
complement: a ball of `M` bounded by the sphere lies in the interior of `M`, so `C` is not inside
it. -/
theorem exists_ball_of_bicollar_compl_of_isBoundaryPoint
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) [T2Space M]
    (hM : ∀ c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → M, IsOpenEmbedding c →
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → M, IsEmbedding f ∧
        IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
          f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0))
    {C : Set M} (hC : IsPreconnected C) {x : M} (hxC : x ∈ C) (hx : I.IsBoundaryPoint x)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → ↥Cᶜ} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → ↥Cᶜ, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun x => c (x, 0) := by
  obtain ⟨h, -⟩ := RoundSphere.exists_homeomorph_radial (EuclideanSpace ℝ (Fin 3))
  have hemb : IsOpenEmbedding fun q => (c q : M) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective) ?_
    refine Brouwer.isOpenMap_of_continuous_of_injective rfl I.continuous I.injective
      (fun p => ?_) (fun q => ⟨chartAt H q, mem_chart_source H q⟩)
      (continuous_subtype_val.comp hc.continuous) (Subtype.val_injective.comp hc.injective)
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨p⟩
    exact ⟨((isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp
      h.isOpenEmbedding).toOpenPartialHomeomorph _, mem_univ _⟩
  obtain ⟨f, hf, ho, hS⟩ := hM _ hemb
  have hCS : Disjoint C (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}) := by
    rw [hS, disjoint_left]
    rintro _ hy ⟨s, rfl⟩
    exact (c (s, 0)).2 hy
  have hsub : range f ⊆ Cᶜ := by
    rcases subset_image_or_disjoint_range hf ho hC hCS with h' | h'
    · exact absurd (isInteriorPoint_of_mem_image_ball I hf ho (h' hxC))
        ((I.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx)
    · exact fun y hy hyC => disjoint_left.1 h' hyC hy
  refine exists_ball_subtype_of_range_subset hf ho ?_ hsub
  rw [hS, ← range_comp]
  rfl

end Boundary

end Manifold3
