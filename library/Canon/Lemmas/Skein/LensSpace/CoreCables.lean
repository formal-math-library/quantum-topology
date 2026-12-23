/-
The cables of the framings of the first core of a lens space.
-/
import Canon.Lemmas.Skein.LensSpace.CableTriangular
import Canon.Lemmas.Skein.LensSpace.TorusChart

/-!
# Cables of the framings of the core of a lens space

Let `π` present the oriented three-manifold `M` as the lens space `L(p, q)`
(`Skein.Lens.IsCover`).  Its first core `Skein.Lens.coreA π` is the image of the core circle of
the open solid torus under the tube chart, and the torus chart is the tube chart composed with
the shell.  So the results of `Canon.Lemmas.Skein.LensSpace.CableTriangular` apply: the core has
a framing, and the classes of the cables of any framing of the core, which are triangular over
the images of the powers of the longitude `(1, 0)_T` under the torus chart, form a basis of the
skein module as soon as these images do.

## Main results

* `Skein.Lens.IsCover.exists_isFramingOf_coreA`: the first core has a framing.
* `Skein.Lens.IsCover.exists_basis_mk_cable_of_isFramingOf_coreA`: the cables of any framing of
  the first core form a basis when the images of the powers of the longitude do.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The first core of a lens space is the image under the tube chart of the core circle of the
open solid torus, the circle on which both coordinates of the plane vanish. -/
theorem image_tubeChart_core_and (h : IsCover p q o π) (hp : p ≠ 0) :
    tubeChart p q π '' {x : (Circle × ℝ) × ℝ | x.1.2 = 0 ∧ x.2 = 0} = coreA π := by
  rw [← h.image_tubeChart_core hp]
  congr 1
  ext x
  simp only [mem_ofPred_eq, Prod.mk.injEq]

/-- **The first core of a lens space has a framing.** -/
theorem exists_isFramingOf_coreA [T2Space M] (h : IsCover p q o π) (hp : p ≠ 0) :
    ∃ K : FramedLink I M, K.IsFramingOf (coreA π) := by
  rw [← h.image_tubeChart_core_and hp]
  exact exists_isFramingOf_core (h.contMDiff_tubeChart hp) (h.injective_tubeChart hp)
    (h.preserves_tubeChart hp)

variable [T2Space M] {R : Type*} [CommRing R] (A : Rˣ)

/-- **The cables of any framing of the first core of a lens space form a basis**, as soon as
the images under the torus chart of the powers `(1, 0)_T ^ k`, `k ≤ n`, of the longitude form a
basis of the skein module: for every framing `K` of the first core and all framed links `L k`
made of `k` parallel copies of `K`, the classes of the links `L k`, `k ≤ n`, form a basis. -/
theorem exists_basis_mk_cable_of_isFramingOf_coreA (h : IsCover p q o π) (hp : p ≠ 0) {n : ℕ}
    (b₀ : Module.Basis (Fin (n + 1)) R (SkeinModule o R A))
    (hb₀ : ∀ k : Fin (n + 1), b₀ k =
      SkeinModule.map (thickenedOrientation Surface.torusOrientation) o R A (torusChart p q π)
        (torusThreaded R A (1, 0) ^ (k : ℕ)))
    {K : FramedLink I M} (hK : K.IsFramingOf (coreA π))
    {L : Fin (n + 1) → FramedLink I M} (hL : ∀ k, (L k).IsCableOf (k : ℕ) K) :
    ∃ b : Module.Basis (Fin (n + 1)) R (SkeinModule o R A),
      ∀ k, b k = SkeinModule.mk o R A (L k) := by
  rw [← h.image_tubeChart_core_and hp] at hK
  exact exists_basis_mk_cable_of_isFramingOf o A (h.contMDiff_tubeChart hp)
    (h.injective_tubeChart hp) (h.preserves_tubeChart hp) b₀ hb₀ hK hL

end IsCover

end Skein.Lens
