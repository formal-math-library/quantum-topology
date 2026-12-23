import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.MarkBase

/-!
# The diagram drawn by a moving link

At a time when its projection is in general position a moving link draws a marked diagram on the
surface, with the corners marked that its heights prescribe.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {hM : Module.finrank ℝ E' = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : FibreAtlas I J hM o p}

namespace SurfaceFamily

variable {G : SurfaceFamily A} {τ : ℝ}

omit [IsManifold I ∞ F] [T2Space F] in
/-- A component keeps its point when the parameter changes by an integer. -/
lemma curve_add_int (i : Fin G.numComponents) (τ t : ℝ) (k : ℤ) :
    G.curve i (τ, t + k) = G.curve i (τ, t) := by
  have h : Function.Periodic (fun u => G.curve i (τ, u)) 1 := fun u => G.periodic i τ u
  simpa using h.int_mul k t

omit [T2Space F] in
/-- Marks are symmetric in the two branches. -/
lemma IsMarkedAt.symm {a c : Fin G.numComponents × ℝ} (h : G.IsMarkedAt τ a c) :
    G.IsMarkedAt τ c a := by
  refine (G.isMarkedAt_iff h.1.symm (b := G.shadow a.1 (τ, a.2))
    (h.1.1 ▸ A.mem_base _)).2 ?_
  refine lt_of_lt_of_eq h.2 ?_
  simp only [Link.planeCross]
  ring

omit [T2Space F] in
/-- Marks depend on the parameters modulo the period alone. -/
lemma IsMarkedAt.congr {a a' c c' : Fin G.numComponents × ℝ} (h : G.IsMarkedAt τ a c)
    (ha : SameParam a a') (hc : SameParam c c') : G.IsMarkedAt τ a' c' := by
  have hs : G.shadow a'.1 (τ, a'.2) = G.shadow a.1 (τ, a.2) := shadow_eq_of_sameParam ha τ
  have hs' : G.shadow c'.1 (τ, c'.2) = G.shadow c.1 (τ, c.2) := shadow_eq_of_sameParam hc τ
  have hb := A.mem_base (G.shadow a.1 (τ, a.2))
  refine (G.isMarkedAt_iff (h.1.congr ha hc) (b := G.shadow a.1 (τ, a.2)) (by rwa [hs])).2 ?_
  have hcurve : ∀ {x y : Fin G.numComponents × ℝ}, SameParam x y →
      G.curve y.1 (τ, y.2) = G.curve x.1 (τ, x.2) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨hij, k, hk⟩
    simp only at hij hk ⊢
    subst hij hk
    exact curve_add_int i τ u k
  refine lt_of_lt_of_eq h.2 ?_
  rw [G.partialParam_plane hb,
    G.partialParam_plane (show G.shadow c.1 (τ, c.2) ∈ _ from h.1.1 ▸ hb),
    G.partialParam_plane (show G.shadow a'.1 (τ, a'.2) ∈ _ from hs ▸ hb),
    G.partialParam_plane (show G.shadow c'.1 (τ, c'.2) ∈ _ from hs' ▸ h.1.1 ▸ hb),
    velocity_eq_of_sameParam ha, velocity_eq_of_sameParam hc, hs, hs', height, height, height,
    height, hcurve ha, hcurve hc]

variable (G) in
/-- The marked diagram that the moving link draws at a time of general position. -/
def diagram (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ) : MarkedDiagram I F where
  numComponents := G.numComponents
  curve i t := G.shadow i (τ, t)
  IsMarked := G.IsMarkedAt τ
  finrank_eq := A.finrank_eq_two
  smooth i := (G.contMDiff_shadow i).comp (f := fun t => (τ, t))
    (contDiff_const.prodMk contDiff_id).contMDiff
  periodic i t := congrArg p (G.periodic i τ t)
  velocity_ne_zero i t := h.immersed (i, t)
  isInteriorPoint i t := G.isInteriorPoint τ hτ i t
  no_triple a b c hab hac := by
    by_cases h1 : SameParam a b
    · exact .inl h1
    by_cases h2 : SameParam a c
    · exact .inr (.inl h2)
    exact .inr (.inr (h.noTriple a b c ⟨hab, h1⟩ ⟨hac, h2⟩))
  transverse a b hab hne := h.transverse a b ⟨hab, hne⟩
  marked_symm _ _ hm := hm.symm
  marked_congr _ _ _ _ ha hc hm := hm.congr ha hc
  marked_double _ _ hm := hm.1

end SurfaceFamily

end Canon
