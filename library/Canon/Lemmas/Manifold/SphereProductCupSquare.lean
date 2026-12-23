/-
A relative cocycle with cup square `±2` from a map to the product of two spheres.
-/
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.AlgebraicTopology.BoxChain
import Canon.Lemmas.Manifold.SphereProduct
import Canon.Lemmas.Manifold.SpherePointCocycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Duality.CupPairingInvariance

/-!
# The cup square of the difference of two point cocycles of `S² × S²`

Let `ρ₁` and `ρ₂` be real `2`-cocycles of the sphere `S²` which vanish on the simplices that miss
a point `x₁`, resp. its antipode `x₂`, and take the value `1` on a fundamental cycle.  Off the
antidiagonal of `S² × S²` the two projections are homotopic, so the difference
`pr₂^* ρ₂ - pr₁^* ρ₁` is there the coboundary of a cochain, and after the correction by the
coboundary of an extension `η` of that cochain it vanishes on the simplices that miss the
antidiagonal.  The cup square of the corrected cocycle on a `4`-chain whose boundary misses the
antidiagonal is computed at the one point `(x₁, x₂)`: the squares of the two pull-backs die, and
the two cross terms are read off from a product cube around the point.

* `Manifold.linearCombination_singularCochainMap_snd_sub_fst_eq_zero`: the difference takes the
  value zero on the cycles off the antidiagonal.
* `Manifold.exists_relativeCocycle_cochainCup_eq_of_sphere_prod`: for a map `f : W → S² × S²`
  sending a subset `S` off the antidiagonal and a `4`-chain `z` of `W` with boundary carried by
  `S` whose image is, near `(x₁, x₂)`, plus or minus a product cube, the pull-back of the
  corrected cocycle is a relative cocycle of `(W, S)` with cup square `2 ε` on `z`, where `ε` is
  the sign of the cube and the two factors of the cube preserve, resp. reverse, orientation; on
  a sphere over `x ↦ (x, -x)` it takes the value `0` or `-2`.

This is the cohomological heart of the computation of the signature of the disc bundle of the
cotangent bundle of the sphere (the two rulings of the complex quadric give the map `f`).
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

/-- A point `(x, y)` of the plane with `0 < y < x < 1` lies in the open interior of the triangle
with the vertices `(0, 0)`, `(1, 0)`, `(1, 1)`. -/
theorem exists_pos_affine_triangle_eq {u : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < u 1)
    (h1 : u 1 < u 0) (h2 : u 0 < 1) :
    ∃ t : stdSimplex ℝ (Fin 3), (∀ k, 0 < t k) ∧ SingularSimplex.affine
      (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) t = u := by
  have hk : ∀ k, (0 : ℝ) < (![1 - u 0, u 0 - u 1, u 1] : Fin 3 → ℝ) k := fun k => by
    fin_cases k
    · exact sub_pos.2 h2
    · exact sub_pos.2 h1
    · exact h0
  obtain ⟨t, ht⟩ : ∃ t : stdSimplex ℝ (Fin 3),
      ∀ k, t k = (![1 - u 0, u 0 - u 1, u 1] : Fin 3 → ℝ) k :=
    ⟨⟨![1 - u 0, u 0 - u 1, u 1], fun k => (hk k).le, by rw [Fin.sum_univ_three]; simp⟩,
      fun _ => rfl⟩
  refine ⟨t, fun k => (ht k).symm ▸ hk k, ?_⟩
  rw [SingularSimplex.affine_apply, Fin.sum_univ_three, ht, ht, ht]
  ext j
  fin_cases j <;> simp

end AlgebraicTopology

namespace Manifold

/-- Two point cocycles of the sphere `S²`, pulled back to `S² × S²` along the two projections,
take the same value on the cycles carried by the complement of the antidiagonal: there the two
projections are homotopic, and both cocycles take the value `1` on a fundamental cycle, of which
every cycle of the sphere is rationally a multiple. -/
theorem linearCombination_singularCochainMap_snd_sub_fst_eq_zero
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ)
    {ρ₁ ρ₂ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2}
    (hρ₁ : singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ₁ = 0)
    (hρ₂ : singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ₂ = 0)
    (hμ₁ : Finsupp.linearCombination ℤ ρ₁ μ = 1) (hμ₂ : Finsupp.linearCombination ℤ ρ₂ μ = 1)
    {c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hc : c ∈ singularChainsIn _ antidiagonalCompl 2)
    (hc0 : singularChainBoundary _ 2 c = 0) :
    Finsupp.linearCombination ℤ
      (singularCochainMap ℝ ℝ 2 (ContinuousMap.snd :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₂ -
        singularCochainMap ℝ ℝ 2 (ContinuousMap.fst :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₁)
      c = 0 := by
  obtain ⟨w, hw⟩ := exists_boundary_eq_push_snd_sub_push_fst hc hc0
  have he : singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2
      (singularChainPush 2 (ContinuousMap.fst :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) c) = 0 := by
    rw [singularChainBoundary_singularChainPush, hc0, map_zero]
  obtain ⟨n, k, w', hn, hw'⟩ := exists_boundary_eq_zsmul_sub_zsmul_sphere hμ he
  -- a cocycle vanishes on boundaries
  have hbd : ∀ (ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2),
      singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0 →
      ∀ v : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
        Finsupp.linearCombination ℤ ρ
          (singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 v) = 0 := by
    intro ρ hρ v
    rw [← linearCombination_singularCoboundary_eq (R := ℝ), hρ, Finsupp.linearCombination_zero,
      LinearMap.zero_apply]
  -- the value of a point cocycle on the first projection of the cycle
  have hval : ∀ (ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2),
      singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0 →
      Finsupp.linearCombination ℤ ρ μ = 1 →
      (n : ℝ) * Finsupp.linearCombination ℤ ρ (singularChainPush 2 (ContinuousMap.fst :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) c) = k := by
    intro ρ hρ hρμ
    have h1 := hbd ρ hρ w'
    rw [hw', map_sub, map_zsmul, map_zsmul, hρμ, zsmul_eq_mul, zsmul_eq_mul, mul_one,
      sub_eq_zero] at h1
    exact h1
  have h2 := hbd ρ₂ hρ₂ w
  rw [hw, map_sub, sub_eq_zero] at h2
  rw [linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
    linearCombination_singularCochainMap_eq, h2, sub_eq_zero]
  exact mul_left_cancel₀ (Int.cast_ne_zero.2 hn : (n : ℝ) ≠ 0)
    ((hval ρ₂ hρ₂ hμ₂).trans (hval ρ₁ hρ₁ hμ₁).symm)

/-- **A relative cocycle with cup square `2 ε` from a map to `S² × S²`.**  Let `f` be a continuous
map from a space `W` to `S² × S²` which sends the subset `S` off the antidiagonal, and let `z`
be a `4`-chain of `W` with boundary carried by `S`.  Let `(x₁, x₂)` be a point of the
antidiagonal, and let `g` be a continuous map from `ℝ⁴` to `S² × S²` of the product form
`g q = (g₁ (q₀, q₁), g₂ (q₂, q₃))`, where `g₁` sends only `(4/5, 3/5)` to `x₁`, `g₂` sends only
`(2/5, 1/5)` to `x₂`, and both, read in the preferred charts at these points, are differentiable
there with invertible derivatives, `g₁` preserving the standard orientation of the sphere and
`g₂` reversing it.  If the image of `z` under `f` is homologous, relative to the complement of
`(x₁, x₂)`, to `ε = ±1` times the simplex of the identity permutation of the unit cube read
through `g`, then some real relative `2`-cocycle of `(W, S)` has cup square `2 ε` on `z`.
On a sphere that `f` sends to the antidiagonal by `x ↦ (x, -x)` it takes, on the image of the
fundamental cycle `μ`, the value `0` or `-2`.

The cocycle is the pull-back of `pr₂^* ρ₂ - pr₁^* ρ₁ - δη`, for point cocycles `ρ₁` at `x₁` and
`ρ₂` at `x₂` and a cochain `η` which makes the difference vanish off the antidiagonal. -/
theorem exists_relativeCocycle_cochainCup_eq_of_sphere_prod
    {W : Type} [TopologicalSpace W] {S : Set W}
    (f : C(W, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hfS : ∀ w ∈ S, f w ∈ antidiagonalCompl)
    {z : singularChain W 4} (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
    {x₁ x₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : (x₂ : EuclideanSpace ℝ (Fin 3)) = -(x₁ : EuclideanSpace ℝ (Fin 3)))
    (g : C(EuclideanSpace ℝ (Fin 4), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (g₁ g₂ : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h₁ : ∀ q, (g q).1 = g₁ !₂[q 0, q 1]) (h₂ : ∀ q, (g q).2 = g₂ !₂[q 2, q 3])
    (hg₁ : g₁ !₂[4 / 5, 3 / 5] = x₁) (hg₁' : ∀ u, g₁ u = x₁ → u = !₂[4 / 5, 3 / 5])
    (hg₂ : g₂ !₂[2 / 5, 1 / 5] = x₂) (hg₂' : ∀ u, g₂ u = x₂ → u = !₂[2 / 5, 1 / 5])
    (L₁ L₂ : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL₁ : HasFDerivAt (fun u => extChartAt (𝓡 2) x₁ (g₁ u))
      (L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[4 / 5, 3 / 5])
    (hL₂ : HasFDerivAt (fun u => extChartAt (𝓡 2) x₂ (g₂ u))
      (L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) !₂[2 / 5, 1 / 5])
    (hor₁ : (Orientation.euclidean 2).PreservesAt (sphereOrientation 2) g₁ !₂[4 / 5, 3 / 5])
    (hor₂ : (Orientation.euclidean 2).PreservesAt (-sphereOrientation 2) g₂ !₂[2 / 5, 1 / 5])
    {ε : ℤ}
    (hloc : HomologousRel {(x₁, x₂)}ᶜ (singularChainPush 4 f z)
      (ε • affineChain g (Manifold.FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 4)))))
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle (sphereOrientation 2) μ) :
    ∃ κ : relativeCocycles ℝ W ℝ S 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 κ.1 κ.1) z = 2 * ε ∧
      ∀ s : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, W),
        (∀ x, (f (s x)).1 = x) → (∀ x, ((f (s x)).2 : EuclideanSpace ℝ (Fin 3)) = -x.1) →
          Finsupp.linearCombination ℤ κ.1 (singularChainPush 2 s μ) = 0 ∨
            Finsupp.linearCombination ℤ κ.1 (singularChainPush 2 s μ) = -2 := by
  -- the point cocycles at `x₁` and `x₂`
  obtain ⟨ρ₁, hρ₁, hρ₁x, hρ₁μ⟩ := exists_cocycle_isVanishingOn_compl_singleton_sphere hμ x₁
  obtain ⟨ρ₂, hρ₂, hρ₂x, hρ₂μ⟩ := exists_cocycle_isVanishingOn_compl_singleton_sphere hμ x₂
  -- their pull-backs along the two projections
  have ha : singularCoboundary ℝ _ ℝ 2 (singularCochainMap ℝ ℝ 2 (ContinuousMap.fst :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₁) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hρ₁, map_zero]
  have hb : singularCoboundary ℝ _ ℝ 2 (singularCochainMap ℝ ℝ 2 (ContinuousMap.snd :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₂) = 0 := by
    rw [← singularCochainMap_singularCoboundary, hρ₂, map_zero]
  have haA := hρ₁x.singularCochainMap ℝ (ContinuousMap.fst :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _))
  have hbB := hρ₂x.singularCochainMap ℝ (ContinuousMap.snd :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _))
  have hA : IsOpen ((ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₁}ᶜ) :=
    isOpen_compl_singleton.preimage (ContinuousMap.continuous _)
  have hB : IsOpen ((ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₂}ᶜ) :=
    isOpen_compl_singleton.preimage (ContinuousMap.continuous _)
  have hAB : ({(x₁, x₂)}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ⊆
      (ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₁}ᶜ ∪
      (ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₂}ᶜ := by
    intro y hy
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hy (Prod.ext (not_not.1 h.1) (not_not.1 h.2))
  have hC : antidiagonalCompl ⊆ ({(x₁, x₂)}ᶜ : Set (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1 × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
    intro y hy h
    rw [Set.mem_singleton_iff] at h
    exact hy (by rw [h]; exact hx)
  -- the difference is a coboundary off the antidiagonal
  obtain ⟨η, hη⟩ := exists_isVanishingOn_sub_coboundary (U := antidiagonalCompl)
    fun c hc hc0 => linearCombination_singularCochainMap_snd_sub_fst_eq_zero hμ hρ₁ hρ₂ hρ₁μ
      hρ₂μ hc hc0
  -- the image of the chain, capped off the antidiagonal
  have hζC : singularChainBoundary _ 4 (singularChainPush 4 f z) ∈
      singularChainsIn _ antidiagonalCompl 3 := by
    rw [singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 f hfS hz
  obtain ⟨ξ, hξ, hξζ⟩ := exists_mem_singularChainsIn_antidiagonalCompl_boundary_eq hζC
    (singularChainBoundary_singularChainBoundary 2 _)
  have hcyc : singularChainBoundary _ 4 (singularChainPush 4 f z - ξ) = 0 := by
    rw [map_sub, hξζ, sub_self]
  have hS4 : ∀ c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4,
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4 c = 0 →
      ∃ b : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 5,
        singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 5 b = c :=
    fun c hc => exists_boundary_eq_of_subsingleton_homology 3
      (subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 4)
        (d := 2) (by norm_num) (by norm_num)) hc
  have haa := linearCombination_cochainCup_singularCochainMap_eq_zero (ContinuousMap.fst :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) hS4 hρ₁ hρ₁ hcyc
  have hbb := linearCombination_cochainCup_singularCochainMap_eq_zero (ContinuousMap.snd :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) hS4 hρ₂ hρ₂ hcyc
  -- the cube around the point
  have hq₁ : ∀ q : EuclideanSpace ℝ (Fin 4), (g q).1 = x₁ → q 0 = 4 / 5 ∧ q 1 = 3 / 5 := by
    intro q hq
    have h := hg₁' _ ((h₁ q).symm.trans hq)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    exact ⟨by simpa using h0, by simpa using h1⟩
  have hq₂ : ∀ q : EuclideanSpace ℝ (Fin 4), (g q).2 = x₂ → q 2 = 2 / 5 ∧ q 3 = 1 / 5 := by
    intro q hq
    have h := hg₂' _ ((h₂ q).symm.trans hq)
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    exact ⟨by simpa using h0, by simpa using h1⟩
  have hgc : ∀ q, g q = (x₁, x₂) → q = Manifold.FlatTorus.cubeCentre 4 := by
    intro q hq
    obtain ⟨e0, e1⟩ := hq₁ q (congrArg Prod.fst hq)
    obtain ⟨e2, e3⟩ := hq₂ q (congrArg Prod.snd hq)
    ext j
    fin_cases j
    · simp [Manifold.FlatTorus.cubeCentre_apply, e0]; norm_num
    · simp [Manifold.FlatTorus.cubeCentre_apply, e1]; norm_num
    · simp [Manifold.FlatTorus.cubeCentre_apply, e2]; norm_num
    · simp [Manifold.FlatTorus.cubeCentre_apply, e3]; norm_num
  have hZ' := singularChainBoundary_boxChain_mem g
    (A := (ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₁}ᶜ)
    (B := (ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ⁻¹' {x₂}ᶜ)
    (fun q hq h => by
      obtain ⟨e0, e1⟩ := hq₁ q h
      rw [e0, e1] at hq
      norm_num at hq)
    (fun q hq h => by
      obtain ⟨e2, e3⟩ := hq₂ q h
      rw [e2, e3] at hq
      norm_num at hq)
  obtain ⟨hab, hba⟩ := linearCombination_cochainCup_boxChain g
    (ContinuousMap.fst : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _))
    (ContinuousMap.snd : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) g₁ g₂ h₁ h₂ hg₁' hg₂' hρ₁x hρ₂x
  -- the values of the point cocycles on the two triangles
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det
      ![(![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 1 -
          (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 0,
        (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 2 -
          (![!₂[0, 0], !₂[1, 0], !₂[1, 1]] : Fin 3 → EuclideanSpace ℝ (Fin 2)) 0] := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_pos_affine_triangle_eq
    (u := (!₂[4 / 5, 3 / 5] : EuclideanSpace ℝ (Fin 2))) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨t₂, ht₂, ht₂'⟩ := exists_pos_affine_triangle_eq
    (u := (!₂[2 / 5, 1 / 5] : EuclideanSpace ℝ (Fin 2))) (by norm_num) (by norm_num)
    (by norm_num)
  have hT₁ := apply_affineSimplex_eq_one hμ hρ₁ hρ₁x hρ₁μ g₁ hg₁ hg₁' L₁ hL₁ hor₁
    ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] hdet t₁ ht₁ ht₁'
  have hT₂ := apply_affineSimplex_eq_neg_one hμ hρ₂ hρ₂x hρ₂μ g₂ hg₂ hg₂' L₂ hL₂ hor₂
    ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] hdet t₂ ht₂ ht₂'
  -- the cup square on the image of the chain
  have key := linearCombination_cochainCup_eq_neg_two_mul hA hB hAB hC ha hb haA hbB η hη hξ
    hξζ.symm haa hbb (Z' := ε • boxChain g)
    (by
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ hZ')
    (hloc.trans ((homologousRel_boxChain g hgc).symm.zsmul ε))
    (v := ε * (ρ₁ (SingularSimplex.affineSimplex g₁ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
      ρ₂ (SingularSimplex.affineSimplex g₂ ![!₂[0, 0], !₂[1, 0], !₂[1, 1]])))
    (by rw [map_zsmul, hab, zsmul_eq_mul]) (by rw [map_zsmul, hba, zsmul_eq_mul])
  -- the pull-back is a relative cocycle, and its cup square on the chain is `-2 v`, `v = ±1`
  have hδ : singularCoboundary ℝ _ ℝ 2
      (singularCochainMap ℝ ℝ 2 (ContinuousMap.snd :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₂ -
        singularCochainMap ℝ ℝ 2 (ContinuousMap.fst :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₁ -
        singularCoboundary ℝ _ ℝ 1 η) = 0 := by
    rw [map_sub, map_sub, ha, hb, singularCoboundary_singularCoboundary, sub_zero, sub_zero]
  refine ⟨⟨singularCochainMap ℝ ℝ 2 f
      (singularCochainMap ℝ ℝ 2 (ContinuousMap.snd :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₂ -
        singularCochainMap ℝ ℝ 2 (ContinuousMap.fst :
          C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
            Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₁ -
        singularCoboundary ℝ _ ℝ 1 η),
      mem_relativeCochains_iff_isVanishingOn.2 ((hη.singularCochainMap ℝ f).mono hfS), ?_⟩, ?_,
    fun s hs₁ hs₂ => ?_⟩
  · change singularCoboundary ℝ W ℝ 2 _ = 0
    rw [← singularCochainMap_singularCoboundary, hδ, map_zero]
  · change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCochainMap ℝ ℝ 2 f _) (singularCochainMap ℝ ℝ 2 f _)) z = 2 * ε
    rw [← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, key, hT₁, hT₂]
    ring
  · -- on the antidiagonal sphere only the degree of the antipodal map is left
    let α : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨fun x => -x, continuous_neg⟩
    have hα : α.comp α = ContinuousMap.id _ := ContinuousMap.ext fun x => neg_neg x
    have e₁ : (ContinuousMap.fst.comp (f.comp s)) = ContinuousMap.id _ := ContinuousMap.ext hs₁
    have e₂ : (ContinuousMap.snd.comp (f.comp s)) = α :=
      ContinuousMap.ext fun x => Subtype.ext (hs₂ x)
    have hμ0 := hμ.boundary_eq_zero
    have hid : singularChainPush 2 (ContinuousMap.id _) μ = μ := by
      have h : singularSimplexMap 2 (ContinuousMap.id
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = id :=
        funext fun _ => SingularSimplex.ext_toMap fun _ => rfl
      rw [singularChainPush, Finsupp.lmapDomain_apply, h, Finsupp.mapDomain_id]
    have hαμ : singularChainBoundary _ 2 (singularChainPush 2 α μ) = 0 := by
      rw [singularChainBoundary_singularChainPush, hμ0, map_zero]
    obtain ⟨n, k, w, hn, hw⟩ := exists_boundary_eq_zsmul_sub_zsmul_sphere hμ hαμ
    have hw' : singularChainBoundary _ 3 (singularChainPush 3 α w) =
        n • μ - k • singularChainPush 2 α μ := by
      rw [singularChainBoundary_singularChainPush, hw, map_sub, map_zsmul, map_zsmul,
        ← singularChainPush_comp, hα, hid]
    have hbd : ∀ v : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
        Finsupp.linearCombination ℤ ρ₂ (singularChainBoundary _ 3 v) = 0 := fun v => by
      rw [← linearCombination_singularCoboundary_eq (R := ℝ), hρ₂, Finsupp.linearCombination_zero,
        LinearMap.zero_apply]
    have h₃ := hbd w
    have h₄ := hbd (singularChainPush 3 α w)
    rw [hw, map_sub, map_zsmul, map_zsmul, hρ₂μ, zsmul_eq_mul, zsmul_eq_mul, mul_one,
      sub_eq_zero] at h₃
    rw [hw', map_sub, map_zsmul, map_zsmul, hρ₂μ, zsmul_eq_mul, zsmul_eq_mul, mul_one,
      sub_eq_zero] at h₄
    -- so the degree squares to one
    have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hd : Finsupp.linearCombination ℤ ρ₂ (singularChainPush 2 α μ) = 1 ∨
        Finsupp.linearCombination ℤ ρ₂ (singularChainPush 2 α μ) = -1 := by
      refine sq_eq_one_iff.1 (mul_left_cancel₀ hn' ?_)
      rw [sq, ← mul_assoc, h₃, ← h₄, mul_one]
    have hval : Finsupp.linearCombination ℤ (singularCochainMap ℝ ℝ 2 f
        (singularCochainMap ℝ ℝ 2 (ContinuousMap.snd :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₂ -
          singularCochainMap ℝ ℝ 2 (ContinuousMap.fst :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
              Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, _)) ρ₁ -
          singularCoboundary ℝ _ ℝ 1 η)) (singularChainPush 2 s μ) =
        Finsupp.linearCombination ℤ ρ₂ (singularChainPush 2 α μ) - 1 := by
      rw [linearCombination_singularCochainMap_eq, linearCombination_sub_cochain,
        linearCombination_sub_cochain, linearCombination_singularCochainMap_eq,
        linearCombination_singularCochainMap_eq, linearCombination_singularCoboundary_eq,
        singularChainBoundary_singularChainPush, singularChainBoundary_singularChainPush, hμ0]
      simp only [← singularChainPush_comp, map_zero, sub_zero, e₁, e₂,
        hid, hρ₁μ]
    rw [hval]
    rcases hd with h | h <;> rw [h] <;> norm_num

end Manifold
