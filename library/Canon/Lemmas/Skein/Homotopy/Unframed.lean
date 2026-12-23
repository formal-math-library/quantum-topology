/-
Homotopy invariance for core relations and unframed linear maps, from the arc move.
-/
import Canon.Lemmas.Skein.Homotopy.Arc
import Canon.Lemmas.Skein.Homotopy.Chain
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Lemmas.Skein.Homotopy.LocalConstancy

/-!
# Homotopy invariance from the arc move

The chain argument of `Canon.Lemmas.Skein.Homotopy.Chain` derives homotopy invariance for a core
relation (`Skein.Homotopy.CoreRelation`) from local constancy in one core curve and density of
knots.  Knots are dense by `Canon.Lemmas.Skein.Homotopy.Dense`,
`Canon.Lemmas.Skein.Homotopy.LocalConstancy` derives local constancy from the arc move and density
of knots, and the arc move holds by `Canon.Lemmas.Skein.Homotopy.Arc`.  This file puts the four
together.

* `Skein.Homotopy.knotsDense`: knots are dense among the loops in the interior of a
  three-manifold.
* `Skein.Homotopy.arcMove`: every core relation allows the arc move.
* `Skein.Homotopy.loopsLocallyConstant`: local constancy.
* `Skein.Homotopy.CoreRelation.rel_of_homotopic`: core systems with freely homotopic curves are
  related by every core relation.
* `Skein.Homotopy.IsUnframed.eq_of_homotopic`: framed links with freely homotopic core curves have
  the same value under an unframed linear map on the skein module at `A = -1`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Knots are dense** among the loops in the interior of a three-manifold: every neighbourhood
of such a loop contains a loop which traces a knot and misses finitely many given smooth closed
curves. -/
theorem knotsDense (hE : Module.finrank ℝ E = 3) : KnotsDense I M := by
  intro γ hγ N hN hγN l f hf _
  obtain ⟨k, κ, hk, hκk, hκN, hne⟩ := exists_knot_mem_forall_ne hE γ hγ hN hγN f hf
  have hkκ : loopCurve κ = k := funext hκk
  refine ⟨κ, hκN, hkκ ▸ hk, fun j s z => ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
  rw [hκk]
  exact hne j s t

/-- **The arc move holds** for every core relation: two core systems which agree except on a
window of one curve, with both arcs over the closed window in the image of one smooth injective
orientation-preserving map of `ℝ³`, are related. -/
theorem arcMove [T2Space M] {o : Manifold.Orientation I M} (r : CoreRelation o) : ArcMove r :=
  fun hc hc' _ hψ hψi hψo i₀ _ _ hρ hρ2 h₁ h₂ h₃ =>
    rel_of_arc r hc hc' hψ hψi hψo i₀ hρ hρ2 h₁ h₂ h₃

/-- Local constancy in one core curve, for every core relation. -/
theorem loopsLocallyConstant [T2Space M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) (r : CoreRelation o) : LoopsLocallyConstant r :=
  fun γ hγ => exists_isOpen_forall_rel_update hE (arcMove r) (knotsDense hE) γ hγ

/-- **Homotopy invariance for a core relation**: two core systems in an oriented three-manifold
whose curves are freely homotopic, one by one, are related by every core relation. -/
theorem CoreRelation.rel_of_homotopic [T2Space M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) (r : CoreRelation o) {n : ℕ} {c c' : Fin n → C(Circle, M)}
    (hc : Skein.Fibred.IsCoreSystem I fun i => loopCurve (c i))
    (hc' : Skein.Fibred.IsCoreSystem I fun i => loopCurve (c' i))
    (h : ∀ i, (c i).Homotopic (c' i)) :
    r.Rel (fun i => loopCurve (c i)) (fun i => loopCurve (c' i)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  exact r.rel_of_forall_homotopic (loopsLocallyConstant hE r) (knotsDense hE) hc hc' h

/-- **Homotopy invariance for an unframed linear map** on the skein module at `A = -1`: two framed
links in an oriented three-manifold whose core curves are freely homotopic, one by one, have the
same value. -/
theorem IsUnframed.eq_of_homotopic [T2Space M] {o : Manifold.Orientation I M} {R N : Type*}
    [CommRing R] [AddCommGroup N] [Module R N] {T : SkeinModule o R (-1) →ₗ[R] N}
    (hT : IsUnframed T) (hE : Module.finrank ℝ E = 3) {k : ℕ} {L L' : FramedLink I M}
    {c c' : Fin k → C(Circle, M)} (hL : L.HasCores c) (hL' : L'.HasCores c')
    (h : ∀ i, (c i).Homotopic (c' i)) : T (.mk o R (-1) L) = T (.mk o R (-1) L') :=
  hT.eq_of_forall_homotopic hE (loopsLocallyConstant hE _) (knotsDense hE) hL hL' h

end Skein.Homotopy
