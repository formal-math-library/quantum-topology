/-
Sections sewn from the same sections agree.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Compatible

/-!
# Uniqueness of sewn sections

Let two families of sections be sewn from one family near a curve, perhaps with different factors
`h` and `h'`.  At small parameters they are proportional by `h t / h' t` at a plumbed curve, hence
as sections, when evaluation at a curve is injective.  The ratio is then constant, and it tends to
one.

## Main results

* `FarTopology.ConformalBlocks.IsSewnNear.eq_of_injective`.
-/

noncomputable section

open scoped TensorProduct Manifold Topology
open BordismB CFT Filter

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- Two forms sewn at one parameter from the same forms, with factors `h` and `h'`, are
proportional at each plumbed curve. -/
theorem IsSewnAt.mul_apply_eq {G : S.Glueing p q g S'} {γ : SewingFamily hN K} {h h' : ℂ → ℂ}
    {t : ℝ} {l : S'.points → LevelLabel hN K} {c : PointedCurve S m}
    {Φ Φ' : FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S' l))}
    {Ψ : ∀ μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label l μ)))}
    (H : IsSewnAt G γ h t l c Φ Ψ) (H' : IsSewnAt G γ h' t l c Φ' Ψ)
    {c' : PointedCurve S' m} (hpl : PointedCurve.IsPlumbed G c t c')
    (x : StateSpace hN (labelWeight (MarkedSurface.Labeled.mk S' l)) m) :
    h' t * Φ m c' x = h t * Φ' m c' x := by
  suffices e : h' t • Φ m c' = h t • Φ' m c' from LinearMap.congr_fun e x
  refine PiTensorProduct.ext (MultilinearMap.ext fun u' => ?_)
  obtain ⟨u, hu, hk⟩ := exists_compatible_tensor G l u'
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, smul_eq_mul]
  exact ((H c' hpl u' u hu hk).mul_left (h' t)).unique
    (((H' c' hpl u' u hu hk).mul_left (h t)).congr_fun fun i => by
      simp only [sewnTerm, sewingCoefficient]
      ring)

/-- **Sections sewn from the same sections agree**, when plumbed curves exist for small parameters
and evaluation of sections at a curve is injective. -/
theorem IsSewnNear.eq_of_injective {G : S.Glueing p q g S'} {γ : SewingFamily hN K}
    {c : PointedCurve S m} (hpl : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ c', PointedCurve.IsPlumbed G c t c')
    {ι : Type*} {l : ι → S'.points → LevelLabel hN K}
    (hev : ∀ i (c' : PointedCurve S' m)
      (Φ : sectionSpace (MarkedSurface.Labeled.mk S' (l i))), Φ.1 m c' = 0 → Φ = 0)
    {Φ Φ' : ∀ i, sectionSpace (MarkedSurface.Labeled.mk S' (l i))}
    {Ψ : ∀ i μ, FormFamily hN (labelWeight (MarkedSurface.Labeled.mk S (G.label (l i) μ)))}
    (h : IsSewnNear G γ c l (fun i => (Φ i).1) Ψ)
    (h' : IsSewnNear G γ c l (fun i => (Φ' i).1) Ψ) : Φ = Φ' := by
  obtain ⟨f, ⟨hfa, hf1⟩, hf⟩ := h
  obtain ⟨f', ⟨hfa', hf1'⟩, hf'⟩ := h'
  funext i
  have hev' : ∀ᶠ t : ℝ in 𝓝[>] 0, f' t • Φ i = f t • Φ' i := by
    filter_upwards [hpl, hf, hf'] with t ⟨c', hc'⟩ ht ht'
    refine sub_eq_zero.1 (hev i c' _ (LinearMap.ext fun x => ?_))
    exact sub_eq_zero.2 ((ht i).mul_apply_eq (ht' i) hc' x)
  have hlim : ∀ {u : ℂ → ℂ}, AnalyticAt ℂ u 0 → u 0 = 1 →
      Tendsto (fun t : ℝ => u t) (𝓝[>] 0) (𝓝 1) := fun {u} hu hu1 => by
    rw [← hu1]
    exact (hu.continuousAt.tendsto.comp (by
      simpa using Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
  suffices ∀ x, (Φ i).1 x = (Φ' i).1 x from Subtype.ext (funext this)
  refine fun x => funext fun c' => LinearMap.ext fun u => ?_
  have h1 := (hlim hfa' hf1').mul_const ((Φ i).1 x c' u)
  have h2 := (hlim hfa hf1).mul_const ((Φ' i).1 x c' u)
  rw [one_mul] at h1 h2
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hev'] with t ht
  exact congrArg (fun s : sectionSpace (MarkedSurface.Labeled.mk S' (l i)) => s.1 x c' u) ht

end FarTopology.ConformalBlocks
