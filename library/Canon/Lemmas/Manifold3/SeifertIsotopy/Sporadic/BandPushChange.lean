/-
Pushes of a band for the opposite height and for narrower heights.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush

/-!
# Changes of height and of the band of heights

A flow that keeps a knot, run backwards, keeps it for the opposite height, and projects to the
same levels. So the push of a band is the push for the opposite height, and a band of heights may be
narrowed. Statements about the top of a slab follow from those about its
bottom, with the classes of paths carried along.

## Main definitions

* `Manifold3.SeifertIsotopy.levelOffNeg`: the level off the knot as a level of the opposite height.

## Main results

* `Manifold3.SeifertIsotopy.IsBandPushed.neg`
* `Manifold3.SeifertIsotopy.IsBandPushed.push_neg`
* `Manifold3.SeifertIsotopy.IsBandPushed.mono`
-/

open Set Function Filter Topology Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M]

/-- The level off the knot as a level of the opposite height. -/
def levelOffNeg (h : M → ℝ) (γ : ℝ → M) (t : ℝ) :
    LevelOff (fun x => -h x) γ (-t) ≃ₜ LevelOff h γ t where
  toFun y := ⟨⟨y.1.1, neg_injective y.1.2⟩, y.2⟩
  invFun y := ⟨⟨y.1.1, congrArg Neg.neg y.1.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The heights between two values are those between their opposites for the opposite height. -/
theorem bandDomain_neg (g : ℝ × ℝ → ℝ) (c d : ℝ) :
    bandDomain (fun z => -g z) (-d) (-c) = bandDomain g c d := by
  ext z
  simp [bandDomain, and_comm]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {h : M → ℝ} {γ : ℝ → M} {Θ : ℝ → M → M}
  {a : ℝ × ℝ → M} {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {c c' c'' d d' d'' t : ℝ} {η : I}

/-- The flow run backwards keeps the knot for the opposite height. -/
theorem Thin.IsKnotFlow.neg (hΘ : IsKnotFlow h γ Θ c d) :
    IsKnotFlow (fun x => -h x) γ (fun s => Θ (-s)) (-d) (-c) where
  lt := neg_lt_neg hΘ.lt
  smooth := hΘ.smooth.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  map_zero x := by rw [neg_zero, hΘ.map_zero]
  map_add s r x := by rw [neg_add, hΘ.map_add]
  height s x hx hs := by
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨h3, h4⟩ := hs
    rw [hΘ.height (-s) x ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    ring
  knot s r hr hs := by
    obtain ⟨h1, h2⟩ := hr
    obtain ⟨h3, h4⟩ := hs
    exact hΘ.knot (-s) r ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The backwards flow projects to the same level. -/
theorem Thin.levelProj_neg (h : M → ℝ) (Θ : ℝ → M → M) (t : ℝ) (x : M) :
    levelProj (fun x => -h x) (fun s => Θ (-s)) (-t) x = levelProj h Θ t x := by
  simp only [levelProj]
  congr 1
  ring

namespace IsBandPushed

variable (hp : IsBandPushed h γ Θ a c d t Φ ψ c' d' η)
include hp

/-- The push for the opposite height. -/
theorem neg : IsBandPushed (fun x => -h x) γ (fun s => Θ (-s)) a (-d) (-c) (-t) Φ ψ (-d') (-c') η
    where
  continuous := hp.continuous.neg
  flow := hp.flow.neg
  level := ⟨neg_le_neg hp.level.2, neg_le_neg hp.level.1⟩
  pos := hp.pos
  off := hp.off
  lift := hp.lift
  height z hz η' hη' := by
    obtain ⟨h1, h2⟩ := hp.height z ((bandDomain_neg (h ∘ a) c' d').subset hz) η' hη'
    exact ⟨neg_le_neg h2, neg_le_neg h1⟩

/-- The push for the opposite height is the push. -/
theorem push_neg (z : ↥(bandDomain (h ∘ a) c' d')) :
    levelOffNeg h γ t (hp.neg.push ⟨z, (bandDomain_neg (h ∘ a) c' d').symm.subset z.2⟩) =
      hp.push z :=
  Subtype.ext (Subtype.ext (levelProj_neg h Θ t (pushPoint Φ η (ψ z))))

/-- The push of a narrower band of heights. -/
theorem mono (hc : c' ≤ c'') (hd : d'' ≤ d') :
    IsBandPushed h γ Θ a c d t Φ ψ c'' d'' η :=
  { hp with height := fun z hz => hp.height z (bandDomain_mono hc hd hz) }

end IsBandPushed

end Manifold3.SeifertIsotopy

end
