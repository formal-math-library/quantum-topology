/-
Isotopic relative framed links which miss cocores: the chain of isotopies missing one cocore.
-/
import Canon.Lemmas.Skein.Relative.IsoJunction
import Canon.Lemmas.Skein.Relative.IsoStep

/-!
# Junctions exist

Every region of every manifold has junctions (`Skein.HasJunctions`): narrowings of two
parametrisations of one relative framed link are joined through a third subset, by an isotopy of
bands of the region on one side and by an isotopy of bands which misses any given closed set
missed by the narrowing on the other side.  This is the junction of two parametrisations
(`Skein.IsRelLinkParam.exists_relBandIsotopic_junction`) followed by a narrowing inside the
bands of the first narrowing.

With it the chain of isotopies between two isotopic relative framed links which miss cocores
(`Skein.Directed.RelIsotopic.eqvGen_relCocoreStep_of_isRelLink`) needs only that the cocores be
closed, miss the framed points and be in general position.

## Main results

* `Skein.hasJunctions`: junctions exist.
-/

open scoped Manifold ContDiff

open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] (N : Set W) {k : ℕ} (ξ : Fin k → ℝ → W)

/-- **Junctions exist.**  For two parametrisations `(b, a)`, `(b', a')` of one relative framed
link of `N`, two tapers, and a closed set `K` which misses the narrowing of `(b, a)`, there is a
subset which is joined to the narrowing of `(b, a)` by an isotopy of bands of `N \ K`, and to
the narrowing of `(b', a')` by an isotopy of bands of `N`. -/
theorem hasJunctions : HasJunctions I N ξ := by
  intro n m n' m' b a b' a' c c' w w' K h h' hL ht ht' hK hd
  obtain ⟨n₁, m₁, b₁, a₁, c₁, w₁, hp₁, hset, ht₁, hiso⟩ :=
    h.exists_relBandIsotopic_junction h' hL ht ht'
  refine ⟨narrowSet c₁ w₁ b₁ a₁, ?_, hiso⟩
  have h1 := hp₁.relBandIsotopic_narrowSet isTaper_one ht₁ hK
    (by rw [narrowSet_one, hset]; exact hd)
    (hd.mono_left ((narrowSet_subset ht₁).trans hset.le))
  rwa [narrowSet_one, hset] at h1

end Skein
