/-
Identifications with sections multiplied by a scalar on each surface, and sewing.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.VacuaFunctor

/-!
# Sewing and scalars of surfaces

An identification of the spaces of a modular functor with sections may be multiplied by a scalar
on each surface.  At a glueing it is sewn, after that, exactly with the sewing elements multiplied
by the ratio of the scalars of the glued surface and of the one which is glued.

## Main results

* `QuantisationTheory.SewnScalars.isSewnNear_scaled`: sewing with the elements in that ratio.
* `QuantisationTheory.SewnScalars.mul_scalar_eq`: conversely, near a section other than zero the
  ratio is forced.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT FarTopology.ConformalBlocks

namespace QuantisationTheory.SewnScalars

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- An identification multiplied on each surface by a scalar of the surface. -/
def scaled (s : MarkedSurface → ℂˣ) {V : BordismB.ModularFunctor (LevelLabel hN K)}
    (e : SectionIdentification V) : SectionIdentification V :=
  fun X => (e X).trans (LinearEquiv.smulOfUnit (s X.toMarkedSurface))

variable {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))} {m : ℕ}
  {V : BordismB.ModularFunctor (LevelLabel hN K)} {e : SectionIdentification V}
  {γ γ' : SewingFamily hN K} {r : ℂ} {G : S.Glueing p q g S'} {c : PointedCurve S m}

/-- Elements multiplied by a scalar give tensors multiplied by it. -/
theorem sewingTensor_smul (hr : ∀ a d, γ' a d = r • γ a d) (l : S'.points → LevelLabel hN K)
    (μ : LevelLabel hN K) (d : ℤ)
    (u : ∀ i, slModule hN
      (pointWeight (m := m) hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ))) i)) :
    sewingTensor G γ' l μ d u = r • sewingTensor G γ l μ d u :=
  ((congrArg _ ((congrArg _ (hr μ d)).trans (map_smul _ _ _))).trans (map_smul _ _ _))

/-- **A scaled identification is sewn with the elements multiplied by the ratio of the
scalars.** -/
theorem isSewnNear_scaled (s : MarkedSurface → ℂˣ) (hr : ∀ a d, γ' a d = r • γ a d)
    (hs : r * (s S : ℂ) = (s S' : ℂ))
    (H : IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1) :
    IsSewnNear G γ' c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (scaled s e _ i.2).1) fun i μ => (scaled s e _ (V.glueIso G i.1 i.2 μ)).1 := by
  obtain ⟨h, hh, he⟩ := H
  refine ⟨h, hh, he.mono fun t ht i c' hc' u' u hu hk => ?_⟩
  refine ((ht i c' hc' u' u hu hk).mul_left (s S' : ℂ)).congr_fun fun j => ?_
  simp only [sewnTerm, sewingCoefficient, sewingTensor_smul hr, map_smul, smul_eq_mul]
  change h t * _ * (r * ((s S : ℂ) * _)) = (s S' : ℂ) * (h t * _ * _)
  rw [← hs]
  ring_nf
  rfl

/-- At a glueing near which a section other than zero is sewn before and after scaling, the
ratio of the sewing elements is the ratio of the scalars. -/
theorem mul_scalar_eq (s : MarkedSurface → ℂˣ) (hr : ∀ a d, γ' a d = r • γ a d)
    (hc : c.IsAdapted g)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    {l : S'.points → LevelLabel hN K} {x : V.obj (MarkedSurface.Labeled.mk S' l)} (hx : x ≠ 0)
    (H : IsSewnNear G γ c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (e _ i.2).1) fun i μ => (e _ (V.glueIso G i.1 i.2 μ)).1)
    (H' : IsSewnNear G γ' c (fun i : Σ l, V.obj (MarkedSurface.Labeled.mk S' l) => i.1)
      (fun i => (scaled s e _ i.2).1)
        fun i μ => (scaled s e _ (V.glueIso G i.1 i.2 μ)).1) :
    r * s S = s S' := by
  obtain ⟨h, ⟨hh, h1⟩, he⟩ := H
  obtain ⟨h', ⟨hh', h1'⟩, he'⟩ := H'
  set b : ℂ := (s S : ℂ)
  set b' : ℂ := (s S' : ℂ)
  have lim : ∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 1 → Filter.Tendsto (fun t : ℝ => f t)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := fun f hf hf1 => by
    have h0 : ContinuousAt f ((0 : ℝ) : ℂ) := by simpa using hf.continuousAt
    simpa [hf1, Function.comp_def] using (h0.tendsto.comp
      (Complex.continuous_ofReal.tendsto (0 : ℝ))).mono_left nhdsWithin_le_nhds
  -- both sewn series have the value of one section at a plumbed curve
  have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, h' t * (r * b) = h t * b' := by
    filter_upwards [he, he', PointedCurve.eventually_exists_isPlumbed G c hc hp] with t ht ht' hc'
    obtain ⟨c', hc'⟩ := hc'
    obtain ⟨u', hu'⟩ : ∃ u', (e _ x).1 m c' (PiTensorProduct.tprod ℂ u') ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hx ((e _).injective ((section_eq_of_apply_eq (c := c') (Φ' := 0)
        (PiTensorProduct.ext (MultilinearMap.ext h0))).trans (map_zero (e _)).symm))
    obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
    have E := (ht ⟨l, x⟩ c' hc' u' u hu hk).mul_left (h' t * (r * b))
    have E' := (ht' ⟨l, x⟩ c' hc' u' u hu hk).mul_left (h t)
    have key := (E.congr_fun fun i => ?_).unique E'
    · change h' t * (r * b) * _ = h t * (b' * _) at key
      exact mul_right_cancel₀ hu' (key.trans (mul_assoc _ _ _).symm)
    · simp only [sewnTerm, sewingCoefficient, sewingTensor_smul hr, map_smul, smul_eq_mul]
      change h t * (h' t * _ * (r * (b * _))) = h' t * (r * b) * (h t * _ * _)
      ring_nf
      rfl
  simpa using tendsto_nhds_unique (((lim h' hh' h1').mul_const (r * b)).congr' heq)
    ((lim h hh h1).mul_const b')

end QuantisationTheory.SewnScalars

end
