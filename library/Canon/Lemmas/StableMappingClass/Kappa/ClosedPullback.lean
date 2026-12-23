/-
The kappa classes of a capped surface are pulled back from the closed surface.
-/
import Canon.Lemmas.StableMappingClass.FibreIntegral.FundamentalClass
import Canon.Lemmas.StableMappingClass.Forget.Surjective
import Canon.Lemmas.StableMappingClass.Kappa.BundleNaturality
import Canon.Lemmas.StableMappingClass.Kappa.CappingTransport

/-!
# The kappa classes of a capped surface are pulled back from the closed surface

Forgetting the marked point of a closed surface `S'` of genus at least two is a homomorphism onto
`Mod(S')` with the surface group as kernel.  The powers of the class of the central extension of
`Mod(S', x)` by the boundary twist, integrated along the fibres of this homomorphism, are the
classes of the closed surface.  Capping followed by forgetting the point pulls them back to the
classes of the surface with one boundary circle.

## Main results

* `StableMappingClass.nonempty_mulEquiv_ker_forgetMarked`: the kernel.
* `StableMappingClass.IsKappaClassOfBundle.exists_eq_map_forgetMarked`: the pull-back.
-/

open CategoryTheory groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- A class takes on a pushed chain the value of its pull-back on the chain. -/
theorem IsFibreValue.pushChain {k G E G' E' : Type} [CommRing k] [Group G] [Group E] [Group G']
    [Group E'] {p : E →* G} {p' : E' →* G'} {φ : G' →* G} {ψ : E' →* E}
    (hψ : p.comp ψ = φ.comp p') {a : groupCohomology (Rep.trivial k E k) 2}
    {z : FibreChain k G' E' 2} {r : k}
    (h : IsFibreValue p' (groupCohomology.map ψ (𝟙 (Rep.trivial k E' k)) 2 a) z r) :
    IsFibreValue p a (pushChain φ ψ 2 z) r := by
  induction a using groupCohomology_induction_on with
  | h f =>
  obtain ⟨f', hf', hx⟩ := map_π ψ f
  refine ⟨by rw [fibreBoundary_pushChain hψ, h.1, map_zero], f, rfl, ?_⟩
  rw [chainEval_pushChain]
  exact (congrArg (fun F => chainEval F z) (funext fun y => (hx y).symm)).trans
    (IsFibreValue.unique ⟨h.1, f', hf'.symm, rfl⟩ h)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g i : ℕ}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {Sg : Surface.ClosedOriented S' g} {x : S'}
  {cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')}
  {t : Surface.Mod o (∅ : Set S)}
  {c : groupCohomology (Rep.trivial ℚ (Surface.Mod Sg.orientation ({x} : Set S')) ℚ) 2}

/-- The kernel of forgetting the marked point of a capped surface is the surface group. -/
theorem nonempty_mulEquiv_ker_forgetMarked (hS : Surface.IsOfType S g 1 0) (hg : 2 ≤ g)
    {e : S → S'} (he : IsGluingOn o Sg.orientation e 0 1) (hx : x ∉ Set.range e)
    (hcap : IsPointedExtensionHom o Sg.orientation x cap e) (ht : IsLeftBoundaryTwist o t)
    (hc : IsExtensionClass cap t c) :
    Nonempty (Surface.surfaceGroup g ≃* (forgetMarked Sg.orientation {x}).ker) := by
  have := hS.t2Space
  have := hS.compactSpace
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.compactSpace
  obtain ⟨-, -, -, -, ρ, -, -, -, -, -, -, -, -, -, -, hr, hi⟩ :=
    CappedPushes.exists_pushes hS Sg.isOfType (by omega) he hx hcap ht hc.1 hc.2.2.2.1
  exact ⟨(MonoidHom.ofInjective (hi hg)).trans (MulEquiv.subgroupCongr hr)⟩

/-- **The kappa classes are pulled back from the closed surface.**  For the class `c` of the central
extension of `Mod(S', x)` by the boundary twist, `c ^ (i + 1)` has exactly one integral `K` along
the fibres of `Mod(S', x) → Mod(S')` for the fundamental class of the fibre on which `c` is
`2 - 2g`, and the class of the capping is the pull-back of `K` along capping followed by forgetting
the point. -/
theorem IsKappaClassOfBundle.exists_eq_map_forgetMarked (hS : Surface.IsOfType S g 1 0)
    {κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)}
    (h : IsKappaClassOfBundle o Sg x cap i κ) (ht : IsLeftBoundaryTwist o t)
    (hc : IsExtensionClass cap t c) :
    ∃ K, (∀ K', (∃ T, IsFibreValue (forgetMarked Sg.orientation {x}) c (T 0 ![])
        (2 - 2 * (g : ℚ)) ∧ IsFibreIntegral (forgetMarked Sg.orientation {x}) T (cupPow c i) K') ↔
          K' = K) ∧
      κ = groupCohomology.map ((forgetMarked Sg.orientation {x}).comp cap) (𝟙 _) (2 * i) K := by
  obtain ⟨e, he, hx, hcap, ev, hev, r, ⟨hg, rfl⟩, T', hv', -, -, hT'⟩ := h
  obtain rfl := hev.unique hS (by omega) ⟨⟨e, he, hx, hcap⟩, t, c, ht, hc, rfl⟩
  have := Sg.isOfType.t2Space
  have := Sg.isOfType.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S'
  have : PathConnectedSpace S' := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hp := forgetMarked_singleton_surjective Sg.orientation x
  obtain ⟨f⟩ := nonempty_mulEquiv_ker_forgetMarked hS hg he hx hcap ht hc
  obtain ⟨e₂⟩ := nonempty_secondHomology_surfaceGroup ℚ (by omega : 1 ≤ g) f
  have hψ : (forgetMarked Sg.orientation {x}).comp (bundlePoint o Sg.orientation x cap) =
      ((forgetMarked Sg.orientation {x}).comp cap).comp (bundleProj o Sg.orientation x cap) :=
    MonoidHom.ext fun u => u.2.symm
  have hne : (2 - 2 * (g : ℚ)) ≠ 0 := by
    have : (2 : ℚ) ≤ g := by exact_mod_cast hg
    linarith
  obtain ⟨K, ⟨T, hv, hT⟩, hu⟩ := existsUnique_isKappaIntegral hp (by omega) f
    ⟨_, _, hne, hv'.pushChain hψ⟩ i
  refine ⟨K, fun K' => ⟨fun ⟨T₁, hv₁, _, _, hT₁⟩ => hu K' ⟨T₁, hv₁, hT₁⟩, ?_⟩,
    IsKappaIntegral.eq_map ⟨T, hv, hT⟩ hp hg f hψ ⟨T', hv', hT'⟩⟩
  rintro rfl
  exact ⟨T, hv, fun _ h => exists_fibreBoundary_eq_sub_smul hp e₂ hne hv h,
    fun _ _ h => eq_zero_of_fibreBoundary_eq_smul hne hv h, hT⟩

end StableMappingClass
