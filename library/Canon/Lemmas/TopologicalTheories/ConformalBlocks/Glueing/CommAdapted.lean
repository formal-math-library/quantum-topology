/-
Curves on a once glued surface which are adapted to the second glueing.
-/
import Canon.TopologicalTheories.ConformalBlocks.Plumbing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommTransport
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.DilationPath

/-!
# Adapted curves of two commuting glueings

A curve on `S₁`, glued from `S` at `(p, q)`, whose coordinates at the points over `a` and `b` are
those of a curve on `S` adapted at `(a, b)`, is adapted to the second glueing.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsAdapted.of_collapse`: the adaptedness.
-/

noncomputable section

open BordismB
open scoped Manifold ContDiff Topology

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}
  {m m₁ : ℕ}

/-- The coordinate differential of a coordinate read through the collapse. -/
theorem coordinateDifferential_collapse {G : S.Glueing p q c S₁} {k : PointedCurve S m}
    {k₁ : PointedCurve S₁ m₁} {y : S₁.points} {x : S.points} (hx : G.collapse y = x)
    (he : k₁.coord (Sum.inl y) =ᶠ[𝓝 (y : S₁.surface.carrier)]
      k.coord (Sum.inl x) ∘ G.collapse)
    {D : TangentSpace (𝓡 2) (y : S₁.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (x : S.surface.carrier)}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) G.collapse y v)
    (v : TangentSpace (𝓡 2) (y : S₁.surface.carrier)) :
    coordinateDifferential (k₁.coord (Sum.inl y)) y v =
      coordinateDifferential (k.coord (Sum.inl x)) x (D v) := by
  obtain ⟨x, hxm⟩ := x
  dsimp only at hx
  subst hx
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) G.collapse (y : S₁.surface.carrier) :=
    (G.contMDiffAt_collapse ((G.mem_points_iff _).1 y.2).1).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (k.coord (Sum.inl ⟨_, hxm⟩))
      (k.point (Sum.inl ⟨_, hxm⟩)) :=
    ((k.contMDiffOn_coord _).contMDiffAt ((k.insertion.coord _).open_source.mem_nhds
      (k.insertion.2 _).2.1)).mdifferentiableAt (by simp)
  rw [show k.point (Sum.inl ⟨_, hxm⟩) = G.collapse y from k.point_inl _] at hk
  rw [hD]
  simp only [coordinateDifferential, he.mfderiv_eq, mfderiv_comp _ hk hc]
  rfl

/-- **Adaptedness after the other glueing**: with the coordinates of an adapted curve at the
points over `a` and `b`, a curve on the once glued surface is adapted to the second glueing. -/
theorem IsAdapted.of_collapse {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂}
    {G₂ : S.Glueing a b d S₂} {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}
    (h : MarkedSurface.Glueing.IsCommuting G₁ G₁₂ G₂ G₂₁) {k : PointedCurve S m}
    (hk : k.IsAdapted d) {k₁ : PointedCurve S₁ m₁}
    (ha : k₁.coord (Sum.inl a₁) =ᶠ[𝓝 (a₁ : S₁.surface.carrier)]
      k.coord (Sum.inl a) ∘ G₁.collapse)
    (hb : k₁.coord (Sum.inl b₁) =ᶠ[𝓝 (b₁ : S₁.surface.carrier)]
      k.coord (Sum.inl b) ∘ G₁.collapse) : k₁.IsAdapted d₁ := by
  obtain ⟨D, D', hD, hD', hd⟩ := h.exists_glueingMap_eq
  intro v hv v' hv' he
  have hr := (hd (rayOfNeZero ℝ v hv)).1
  rw [he, Module.Ray.map_apply, Module.Ray.map_apply] at hr
  obtain ⟨r, hr0, hr'⟩ := hk (D v) (D.map_ne_zero_iff.2 hv) (D' v') (D'.map_ne_zero_iff.2 hv') hr
  exact ⟨r, hr0, by
    rw [coordinateDifferential_collapse h.collapse_a ha hD,
      coordinateDifferential_collapse h.collapse_b hb hD', hr']⟩

end FarTopology.ConformalBlocks.PointedCurve

end
