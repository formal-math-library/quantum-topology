/-
The walk of the cocore of the dent past a relative framed link: general position, assembled.
-/
import Canon.Lemmas.Skein.Relative.CocoreSlide.GeneralPosition
import Canon.Lemmas.Skein.Relative.CocoreSlide.Walk
import Canon.Lemmas.Skein.Relative.CocoreSlide.WallGeneric

/-!
# A link between two cocores can be put in general position

Let `D` be a smooth embedding of the plane in a surface `F`.  A relative framed link of the
dented thickened surface which misses the cocores over two points `w₁`, `w₂` of the open unit
disc is isotopic, in the complement of these two cocores, to a link past which the cocore walks
from `w₁` to `w₂` in finitely many steps (`Skein.Dent.IsCocoreStep`): the reduction
`Skein.Dent.exists_reflTransGen_isCocoreStep_of` is fed with the general position of a
parametrised link over a segment (`Skein.Dent.exists_isWallGeneric`) and with the walk past a
link in general position (`Skein.Dent.exists_isTaper_reflTransGen_isCocoreStep`).

## Main results

* `Skein.Dent.exists_reflTransGen_isCocoreStep`: the statement above.
-/

open Set Function
open scoped Manifold ContDiff Topology

namespace Skein

namespace Dent

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **General position.**  A relative framed link of the dented thickened surface which misses
the cocores over `D w₁` and `D w₂` is isotopic, in the complement of these two cocores, to a
link past which, with the centre lines of some parametrisation, the cocore walks from `w₁` to
`w₂` in finitely many steps. -/
theorem exists_reflTransGen_isCocoreStep [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (hw₁ : w₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hw₂ : w₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8)
    {K : Set (F × unitInterval)}
    (hK : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ (cocore D w₁ ∪ cocore D w₂)) ξ K) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → F × unitInterval)
      (a : Fin m → ℝ × ℝ → F × unitInterval),
      IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a ∧
      Relation.EqvGen (Directed.RelBandIsotopic (J.prod (𝓡∂ 1))
        (dented D \ (cocore D w₁ ∪ cocore D w₂)) ξ) K (bandSet b ∪ arcSet a) ∧
      Relation.ReflTransGen (IsCocoreStep D (bandSet b ∪ arcSet a) (relCoreSet b a)) w₁ w₂ :=
  exists_reflTransGen_isCocoreStep_of hJ hD hw₁ hw₂ hc hK
    (fun _ hC₀ _ _ _ _ h _ _ hw hw' hne hbw haw hfb hfa htb hta =>
      exists_isWallGeneric hJ hD hC₀ hc h hw hw' hne hbw haw hfb hfa htb hta)
    (fun _ _ _ _ h _ _ hw hw' hbw haw hgen =>
      exists_isTaper_reflTransGen_isCocoreStep hJ hD hc h hw hw' hbw haw hgen)

end Dent

end Skein
