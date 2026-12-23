/-
Families of functions on the product of the line with a compact space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TrajectoryTerms

/-!
# Continuous families of functions with limits

Functions on the product of the line with a compact space which converge uniformly at both ends give
bounded paths of functions on the compact space.  If they are composed with a continuous family of
functions then the paths depend continuously on the parameter.

## Main result

* `SeibergWitten.VortexSurface.exists_boundedPaths`: **families of paths.**
-/

open Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Z Y F G : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [UniformSpace F] [NormedAddCommGroup G]

/-- **Continuous families of functions** of a function that converges at both ends are families of
bounded paths which converge at both ends. -/
theorem exists_boundedPaths {f : ℝ → Y → F} (hf : Continuous fun p : ℝ × Y => f p.1 p.2)
    {x y : Y → F} (hx : TendstoUniformly f x atBot) (hy : TendstoUniformly f y atTop)
    {Φ : Z → Y → F → G} (hΦ : Continuous fun p : Z × Y × F => Φ p.1 p.2.1 p.2.2) :
    ∃ E : Z → ℝ →ᵇ C(Y, G), Continuous E ∧ (∀ z t y, E z t y = Φ z y (f t y)) ∧
      ∀ z, (∃ a : C(Y, G), (∀ p, a p = Φ z p (x p)) ∧ Tendsto (E z) atBot (𝓝 a)) ∧
        ∃ a : C(Y, G), (∀ p, a p = Φ z p (y p)) ∧ Tendsto (E z) atTop (𝓝 a) := by
  let f' : C(ℝ, C(Y, F)) := ContinuousMap.curry ⟨_, hf⟩
  have hlim {l : Filter ℝ} [l.NeBot] {x : Y → F} (h : TendstoUniformly f x l) :
      ∃ x' : C(Y, F), (∀ p, x' p = x p) ∧ Tendsto f' l (𝓝 x') :=
    ⟨⟨x, h.continuous (.of_forall fun t => (f' t).continuous)⟩, fun _ => rfl,
      ContinuousMap.tendsto_iff_tendstoUniformly.2 h⟩
  obtain ⟨x', hx, hx'⟩ := hlim hx
  obtain ⟨y', hy, hy'⟩ := hlim hy
  let g : C(EReal, C(Y, F)) := ⟨EReal.rec (motive := fun _ => C(Y, F)) x' f' y',
    FurtherProofs.InstantonKnot.continuous_of_tendsto f'.continuous hx' hy'⟩
  have hk : Continuous fun p : (Z × EReal) × Y => Φ p.1.1 p.2 (g p.1.2 p.2) :=
    hΦ.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk
      ((ContinuousMap.uncurry g).continuous.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  let k : C(Z, C(EReal, C(Y, G))) := ContinuousMap.curry (ContinuousMap.curry ⟨_, hk⟩)
  let c : C(ℝ, EReal) := ⟨Real.toEReal, continuous_coe_real_ereal⟩
  exact ⟨fun z => (BoundedContinuousFunction.mkOfCompact (k z)).compContinuous c,
    (BoundedContinuousFunction.continuous_compContinuous c).comp
      ((ContinuousMap.isometryEquivBoundedOfCompact EReal C(Y, G)).continuous.comp k.continuous),
    fun z t y => rfl, fun z => ⟨⟨k z ⊥, fun p => congrArg (Φ z p) (hx p),
      ((k z).continuous.tendsto ⊥).comp EReal.tendsto_coe_atBot⟩,
      ⟨k z ⊤, fun p => congrArg (Φ z p) (hy p),
        ((k z).continuous.tendsto ⊤).comp EReal.tendsto_coe_atTop⟩⟩⟩

end SeibergWitten.VortexSurface
