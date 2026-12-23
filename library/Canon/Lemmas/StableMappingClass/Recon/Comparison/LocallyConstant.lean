import Canon.Lemmas.SingularCohomology.Zero
import Canon.Lemmas.Duality.Support
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Chart

/-!
# Functions of degree zero over an open set of the base

On an open set of an orbifold a cochain of degree zero with coboundary zero there is locally
constant.  For a closed map with path connected fibres it is then constant on the preimage of a
neighbourhood of every point of the base.

## Main results

* `StableMappingClass.Moduli.apply_vertexAt_eq_of_joinedIn`: the values at joined points.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.exists_nhds_forall_eq`: constancy near a fibre.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology

universe u v

noncomputable section

namespace StableMappingClass.Moduli

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A cochain of degree zero whose coboundary vanishes on `W` has equal values at points joined
inside `W`. -/
theorem apply_vertexAt_eq_of_joinedIn {A : Type v} [AddCommGroup A] {W : Set X}
    {Ψ : singularCochain X A 0} (hΨ : IsVanishingOn (singularCoboundary ℤ X A 0 Ψ) W) {x y : X}
    (h : JoinedIn W x y) :
    Ψ (SingularSimplex.vertexAt x) = Ψ (SingularSimplex.vertexAt y) := by
  obtain ⟨γ, hγ⟩ := h
  have h0 := hΨ (SingularSimplex.ofPath γ) fun t => by
    rw [SingularSimplex.toMap_ofPath]
    exact hγ _
  rw [singularCoboundary_zero_ofPath, sub_eq_zero] at h0
  exact h0.symm

variable {d : ℕ} {weight : X → ℕ} {chart : X → OrbifoldChart d X}

/-- In an open set of an orbifold every point is joined to all the points near it. -/
theorem IsOrbifoldAtlas.eventually_joinedIn (h : IsOrbifoldAtlas weight chart) {W : Set X}
    (hW : IsOpen W) {x : X} (hx : x ∈ W) : ∀ᶠ y in 𝓝 x, JoinedIn W x y := by
  let c := chart x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((c.continuousOn.isOpen_inter_preimage
    c.isOpen_source hW).mem_nhds
      (show (0 : Fin d → ℂ) ∈ c.source ∩ c.toFun ⁻¹' W from
        ⟨c.zero_mem, by rw [mem_preimage, h.apply_zero]; exact hx⟩))
  refine Filter.mem_of_superset ((c.isOpen_image _ (hball.trans inter_subset_left)
    Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hr, h.apply_zero x⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hj := (((convex_ball (0 : Fin d → ℂ) r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩).image'
    (c.continuousOn.mono (hball.trans inter_subset_left))).joinedIn x
      ⟨0, Metric.mem_ball_self hr, h.apply_zero x⟩ (c.toFun v) (mem_image_of_mem _ hv)
  exact hj.mono (image_subset_iff.2 (hball.trans inter_subset_right))

/-- **A cocycle of degree zero over an open set of the base is constant near every fibre**, for a
map of a compact orbifold with path connected fibres there. -/
theorem IsOrbifoldAtlas.exists_nhds_forall_eq (h : IsOrbifoldAtlas weight chart) [CompactSpace X]
    [T2Space Y] (p : C(X, Y)) {U : Set Y} (hU : IsOpen U)
    (hfibre : ∀ y ∈ U, IsPathConnected (p ⁻¹' {y})) {A : Type v} [AddCommGroup A]
    {Ψ : singularCochain X A 0} (hΨ : IsVanishingOn (singularCoboundary ℤ X A 0 Ψ) (p ⁻¹' U))
    {y : Y} (hy : y ∈ U) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ U ∧ ∃ c : A,
      ∀ x, p x ∈ V → Ψ (SingularSimplex.vertexAt x) = c := by
  obtain ⟨x₀, hx₀, -⟩ := hfibre y hy
  let O : Set X := {x | p x ∈ U ∧
    Ψ (SingularSimplex.vertexAt x) = Ψ (SingularSimplex.vertexAt x₀)}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [h.eventually_joinedIn (hU.preimage p.continuous) (x := x) hx.1] with z hz
    exact ⟨hz.target_mem, (apply_vertexAt_eq_of_joinedIn hΨ hz).symm.trans hx.2⟩
  refine ⟨U ∩ (p '' Oᶜ)ᶜ,
    hU.inter (hO.isClosed_compl.isCompact.image p.continuous).isClosed.isOpen_compl,
    ⟨hy, ?_⟩, inter_subset_left, Ψ (SingularSimplex.vertexAt x₀), fun x hx => ?_⟩
  · rintro ⟨x, hxO, hxy⟩
    have hj := (hfibre y hy).joinedIn x₀ hx₀ x hxy
    refine hxO ⟨by rwa [hxy], (apply_vertexAt_eq_of_joinedIn hΨ (hj.mono fun z hz => ?_)).symm⟩
    rw [mem_preimage, show p z = y from hz]
    exact hy
  · by_contra hne
    exact hx.2 ⟨x, fun hxO => hne hxO.2, rfl⟩

end StableMappingClass.Moduli
