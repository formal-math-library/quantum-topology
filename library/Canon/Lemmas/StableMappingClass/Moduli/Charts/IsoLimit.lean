/-
Limits of isomorphisms between curves nearly within stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.IsoClasses
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Transport
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Isomorphism

/-!
# Limits of isomorphisms

Let curves be eventually nearly within a stable curve `C` outside discs of every radius and up to
every bound, and curves isomorphic to them so within `C'`.  By the rigidity of limits the
isomorphisms tend, along a subsequence, to an isomorphism of `C` with `C'`.  So isomorphisms in a
family through `C` tend to automorphisms.

## Main results

* `StableMappingClass.Moduli.exists_subseq_tendsto_nodalIso`
* `StableMappingClass.Moduli.eventually_injOn`, `exists_subseq_tendsToIso`: the inputs of the
  classes of isomorphisms.
-/

open Set Filter Topology Function
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C C' : StableNodalCurve g n}
  {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
  {z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ}

/-- Along a subsequence two sequences nearly within for all radii and bounds are approximations. -/
theorem exists_strictMono_isApproximation (hz : IsCoordinateSystem (specialPoint C) z)
    (hz' : IsCoordinateSystem (specialPoint C') z') {D D' : ℕ → StableNodalCurve g n}
    {h : ∀ m, C.carrier → (D m).carrier} {h' : ∀ m, C'.carrier → (D' m).carrier}
    (hD : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ m in atTop, IsNearlyWithinBy z r ε (D m) (h m))
    (hD' : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ m in atTop, IsNearlyWithinBy z' r ε (D' m) (h' m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsApproximation C z atTop (D ∘ φ) (fun m => h (φ m)) ∧
      IsApproximation C' z' atTop (D' ∘ φ) (fun m => h' (φ m)) := by
  have hb : ∀ m : ℕ, (1 / ((m : ℝ) + 1)) ∈ Ioc (0 : ℝ) 1 := fun m =>
    ⟨Nat.one_div_pos_of_nat, div_le_one_of_le₀ (by linarith [m.cast_nonneg (α := ℝ)])
      (by positivity)⟩
  obtain ⟨φ, hφ, hφD⟩ := extraction_forall_of_eventually fun m =>
    (hD _ (hb m) _ (hb m).1).and (hD' _ (hb m) _ (hb m).1)
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hr : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall fun m => (hb m).1⟩
  exact ⟨φ, hφ, ⟨hz, _, _, hr, h0, Eventually.of_forall fun m => (hφD m).1⟩,
    ⟨hz', _, _, hr, h0, Eventually.of_forall fun m => (hφD m).2⟩⟩

/-- **Isomorphisms between curves tending to `C` and to `C'` tend to an isomorphism** of `C`
with `C'` along a subsequence. -/
theorem exists_subseq_tendsto_nodalIso (hz : IsCoordinateSystem (specialPoint C) z)
    (hz' : IsCoordinateSystem (specialPoint C') z') {D D' : ℕ → StableNodalCurve g n}
    {h : ∀ m, C.carrier → (D m).carrier} {h' : ∀ m, C'.carrier → (D' m).carrier}
    (hD : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ m in atTop, IsNearlyWithinBy z r ε (D m) (h m))
    (hD' : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ m in atTop, IsNearlyWithinBy z' r ε (D' m) (h' m))
    (e : ∀ m, RiemannSurface.Biholomorph (D m).carrier (D' m).carrier)
    (he : ∀ m, IsNodalIso (D m) (D' m) (e m)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : RiemannSurface.Biholomorph C.carrier C'.carrier,
      IsNodalIso C C' γ ∧ ∀ x ∉ C.branchSet ∪ range C.mark, ∀ V ∈ 𝓝 (γ.toEquiv x), ∃ N ∈ 𝓝 x,
        ∀ᶠ m in atTop, MapsTo (fun y => (e (φ m)).toEquiv (h (φ m) y)) N (h' (φ m) '' V) := by
  obtain ⟨φ, hφ, H, H'⟩ := exists_strictMono_isApproximation hz hz'
    (h := fun m => (e m).toEquiv ∘ h m)
    (fun r hr ε hε => (hD r hr ε hε).mono fun m hm => hm.comp_iso (he m)) hD'
  obtain ⟨ψ, hψ, γ, hγ, hlim⟩ := H.exists_subseq_tendsto_iso H'
  refine ⟨φ ∘ ψ, hφ.comp hψ, γ, hγ, fun x hx V hV => ?_⟩
  obtain ⟨δ, -, N, hN, hev⟩ := hlim x (range_specialPoint C ▸ hx) V hV
  exact ⟨N, hN, hev.mono fun m hm => hm.mono_right (image_mono inter_subset_left)⟩

variable {P : Type*} [TopologicalSpace P] {p₀ : P} {D : P → StableNodalCurve g n}
  {h : ∀ p, C.carrier → (D p).carrier}

/-- The maps of a family nearly within `C` are eventually injective on compact sets of smooth
points. -/
theorem eventually_injOn (hz : IsCoordinateSystem (specialPoint C) z)
    (hD : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ q in 𝓝 p₀, IsNearlyWithinBy z r ε (D q) (h q))
    {K : Set C.carrier} (hK : IsCompact K) (hKd : Disjoint K (C.branchSet ∪ range C.mark)) :
    ∀ᶠ q in 𝓝 p₀, InjOn (h q) K := by
  obtain ⟨ρ, hρ, hKρ⟩ := hz.exists_subset_openCore hK (range_specialPoint C ▸ hKd)
  filter_upwards [hD ρ ⟨hρ.1, hρ.2.le⟩ 1 one_pos] with q hq
  obtain ⟨U, -, -, -, hKU, -, hinj, -⟩ := hq
  exact hinj.mono ((hKρ.trans (openCore_subset_core z ρ)).trans hKU)

/-- **Isomorphisms in a family through `C` tend to automorphisms** along subsequences. -/
theorem exists_subseq_tendsToIso (hz : IsCoordinateSystem (specialPoint C) z)
    (hD : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ q in 𝓝 p₀, IsNearlyWithinBy z r ε (D q) (h q))
    (p p' : ℕ → P)
    (e : ∀ k, RiemannSurface.Biholomorph (D (p k)).carrier (D (p' k)).carrier)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀))
    (he : ∀ k, IsNodalIso (D (p k)) (D (p' k)) (e k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ ∈ automorphisms C,
      TendsToIso atTop h (p := p ∘ φ) (p' := p' ∘ φ) (fun k => ⇑(e (φ k)).toEquiv) ⇑γ := by
  obtain ⟨φ, hφ, γ, hγ, hlim⟩ := exists_subseq_tendsto_nodalIso hz hz
    (h := fun k => h (p k)) (h' := fun k => h (p' k))
    (fun r hr ε hε => hp.eventually (hD r hr ε hε))
    (fun r hr ε hε => hp'.eventually (hD r hr ε hε)) e he
  exact ⟨φ, hφ, γ.toEquiv, mem_automorphisms.2 ⟨γ, hγ, rfl⟩, hlim⟩

end StableMappingClass.Moduli
