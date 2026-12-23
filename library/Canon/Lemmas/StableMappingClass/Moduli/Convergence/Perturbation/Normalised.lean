/-
Functions with simple poles normalised by their values at test points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.Perturbation.Functions

/-!
# Normalised perturbation

Let the values at points `y i` be coordinates on the functions with simple poles at given points
of the limit.  Then on the converging surfaces, with poles tending to these points, there is
eventually exactly one such function with prescribed values at the images of the `y i`, and when
the values converge, so do the functions, with their numerators.

## Main results

* `StableMappingClass.Moduli.PoleCoordinates.eventually_existsUnique`.
* `StableMappingClass.Moduli.PoleCoordinates.tendsto_of_values`.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.PoleCoordinates

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
  {α : Type*} {Y : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]
  [∀ a, CompactSpace (Y a)] [∀ a, T2Space (Y a)] [∀ a, IsManifold 𝓘(ℂ) ω (Y a)]
  {κ : Type*} {κ' : α → Type*} {ι : Type*} [Finite ι] [Nonempty ι]
  {l : Filter α} {h : ∀ a, X → Y a} {node : κ → X × X} {nodeY : ∀ a, κ' a → Y a × Y a}
  {p : ι → X} {B : Set X} (P : PoleCoordinates l h p B) {q : ∀ a, ι → Y a}
  {τ : Type*} [Fintype τ] {y : τ → X}

include P in
/-- **Normalised functions exist and are unique.**  Eventually there is exactly one function with
simple poles at the tending points having any prescribed values at the images of the test
points. -/
theorem eventually_existsUnique (H : IsCurveLimit l node nodeY h B) (hq : IsPoleFamily l h p q)
    (hy : ∀ i, y i ∉ B ∪ range p)
    (hev : Function.Bijective fun (f : polarFunctions node p) i => (f : X → ℂ) (y i))
    (hdim : ∀ᶠ a in l, Module.finrank ℂ (polarFunctions node p) ≤
      Module.finrank ℂ (polarFunctions (nodeY a) (q a))) :
    ∀ᶠ a in l, ∀ c : τ → ℂ,
      ∃! F : polarFunctions (nodeY a) (q a), ∀ i, (F : Y a → ℂ) (h a (y i)) = c i := by
  obtain ⟨e, he, -⟩ := P.eventually_exists_linearEquiv H hq hy hev hdim
  refine he.mono fun a ha c => ?_
  obtain ⟨g, hg⟩ := hev.2 c
  refine ⟨e a g, fun i => (ha.2 g i).trans (congrFun hg i), fun F hF => ?_⟩
  obtain ⟨g', rfl⟩ := ha.1.2 F
  rw [hev.1 (a₁ := g') (a₂ := g) (funext fun i =>
    ((ha.2 g' i).symm.trans (hF i)).trans (congrFun hg i).symm)]

/-- **Normalised functions converge.**  Functions with simple poles at the tending points whose
values at the images of the test points converge to those of a function `f` of the limit converge
to `f`, uniformly on compact sets off the special points and the poles, and so do their
numerators. -/
theorem tendsto_of_values (H : IsCurveLimit l node nodeY h B) (hq : IsPoleFamily l h p q)
    (hy : ∀ i, y i ∉ B ∪ range p)
    (hev : Function.Bijective fun (f : polarFunctions node p) i => (f : X → ℂ) (y i))
    (hdim : ∀ᶠ a in l, Module.finrank ℂ (polarFunctions node p) ≤
      Module.finrank ℂ (polarFunctions (nodeY a) (q a)))
    {F : ∀ a, Y a → ℂ} (hF : ∀ᶠ a in l, F a ∈ polarFunctions (nodeY a) (q a))
    {f : X → ℂ} (hf : f ∈ polarFunctions node p)
    (hlim : ∀ i, Tendsto (fun a => F a (h a (y i))) l (𝓝 (f (y i)))) :
    (∀ K, IsCompact K → Disjoint K (B ∪ range p) →
      TendstoUniformlyOn (fun a x => F a (h a x)) f l K) ∧
    ∀ j, ∀ ρ < P.radius j / 4,
      TendstoUniformlyOn (fun a => numerator (P.coord j a) (P.pole q j a) (F a))
        (numerator (P.chart j) (P.centre j) f) l (closedBall (P.centre j) ρ) := by
  obtain ⟨e, he, hconv⟩ := P.eventually_exists_linearEquiv H hq hy hev hdim
  let V := polarFunctions node p
  let ev : V ≃ₗ[ℂ] (τ → ℂ) :=
    LinearEquiv.ofBijective ((LinearMap.funLeft ℂ ℂ y).comp V.subtype) hev
  let c : α → V := fun a => ev.symm fun i => F a (h a (y i))
  have hc : ∀ x, Tendsto (fun a => (c a : X → ℂ) x) l (𝓝 (f x)) := fun x => by
    have h1 := ((((LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ).comp (V.subtype.comp ev.symm.toLinearMap)
      ).continuous_of_finiteDimensional).tendsto (ev ⟨f, hf⟩)).comp (tendsto_pi_nhds.2 hlim :
        Tendsto (fun a i => F a (h a (y i))) l (𝓝 (ev ⟨f, hf⟩)))
    simpa [c, Function.comp_def, ev.symm_apply_apply] using h1
  obtain ⟨hK, hnum⟩ := hconv c ⟨f, hf⟩ hc
  have heq : ∀ᶠ a in l, (e a (c a) : Y a → ℂ) = F a := by
    filter_upwards [he, hF] with a ha hFa
    obtain ⟨g, hg⟩ := ha.1.2 ⟨F a, hFa⟩
    have hgc : c a = g := ev.symm_apply_eq.2 <| funext fun i => by
      show F a (h a (y i)) = (g : X → ℂ) (y i)
      rw [← ha.2 g i, hg]
    rw [hgc, hg]
  exact ⟨fun K hK' hKd => (hK K hK' hKd).congr (heq.mono fun a ha x _ => congrFun ha _),
    fun j ρ hρ => (hnum j ρ hρ).congr (heq.mono fun a ha x _ => by
      show numerator (P.coord j a) (P.pole q j a) (e a (c a) : Y a → ℂ) x = _
      rw [ha])⟩

end StableMappingClass.Moduli.PoleCoordinates
