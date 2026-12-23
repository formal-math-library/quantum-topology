/-
The first homology of a surgery on a knot.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The first homology of a surgery on a knot

## Main results

* `Manifold3.SurgeryData.exists_abelianization_mulEquiv_zmod`: the abelianised fundamental group
  of the surgered manifold, from a winding homomorphism on the complement.
* `Manifold3.IsOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod`: for a knot of the
  3-sphere and a tube with framing `k`, the abelianised fundamental group of the surgery with
  coefficient `p / q` is cyclic of order `|p + q k|`.
* `Manifold3.IsDehnSurgery.exists_isOrientedDehnSurgery`,
  `Manifold3.IsDehnSurgery.exists_isOrientedDehnSurgery_knot`: a Dehn surgery of spaces along a
  tube that preserves orientation, or along any tube of a knot, is homeomorphic to an oriented
  Dehn surgery.
* `Manifold3.IsDehnSurgery.nonempty_homologyOne_addEquiv_zmod`: the first homology of a space
  obtained by Dehn surgery on a knot of the 3-sphere.
-/

open scoped Manifold ContDiff Topology
open Set unitInterval

namespace Manifold3.SurgeryData

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L} {p q : Fin 1 → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin 1 → ℝ × ℂ → M} {r s : Fin 1 → ℤ}

/-- On the boundary torus of a tube of a knot, a loop `c` that runs along the slope `p / q`,
`c t = T 0 (2π q t, e^{2π i p t})`, is the `p`-th power of the meridian times the `q`-th power of
the parallel in the group of the knot. -/
theorem fromPath_slope {y : L.complement} (c μ l : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)))
    (hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))
    (hl : ∀ t : I, (l t : Y) = T 0 (2 * Real.pi * t, 1)) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ) ^ p 0 *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l) ^ q 0 := by
  have hy : T.torusMap 0 (0, 0) = y := by
    apply Subtype.ext
    have h1 := hμ 0
    rw [μ.source] at h1
    rw [h1]
    show T 0 (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
    simp
  let c' : ℤ → ℤ → Path y y := fun a b =>
    FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) hy b a
  have hc' : ∀ (a b : ℤ) (t : I), (c' a b t : Y) =
      T 0 (b * (2 * Real.pi * t), Complex.exp (a * (2 * Real.pi * t) * Complex.I)) := by
    intro a b t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) hy b a t : L.complement) : Y) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * b),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * a : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  have hcμ : c' 1 0 = μ := by
    ext t
    rw [hc', hμ]
    congr 2
    · simp
    · push_cast
      ring_nf
  have hcl : c' 0 1 = l := by
    ext t
    rw [hc', hl]
    congr 2
    · simp
    · simp
  have hcc : c' (p 0) (q 0) = c := by
    ext t
    rw [hc', hc]
  have h1 := T.torus_eq_zpow_mul_zpow 0 c' hc' (p 0) (q 0)
  rw [hcμ, hcl, hcc] at h1
  exact h1

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The order of the meridian in the first homology of a surgered manifold.**  For gluing data
of a surgery with coefficient `p / q` along a knot whose parallel `l` is homologous to `k` times
the meridian `μ` in the knot complement, the image of the meridian in the abelianised
fundamental group of the new manifold has trivial `(p + q k)`-th power. -/
theorem abelianization_map_meridian_zpow_add (he : Continuous e) (hh : Continuous (h 0))
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {y : L.complement} (c μ l : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)))
    (hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))
    (hl : ∀ t : I, (l t : Y) = T 0 (2 * Real.pi * t, 1)) {k : ℤ}
    (hlk : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) ^ k) :
    Abelianization.of (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) ^ (p 0 + q 0 * k) = 1 := by
  have h2 := map_slope_eq_one he hh hglue c hc
  rw [fromPath_slope c μ l hc hμ hl, map_mul, map_zpow, map_zpow] at h2
  have h3 := congrArg Abelianization.of h2
  rw [map_mul, map_zpow, map_zpow, map_one] at h3
  have h4 : Abelianization.of (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
      Abelianization.of (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) ^ k := by
    rw [← Abelianization.map_of, hlk, map_zpow, Abelianization.map_of]
  rw [h4, ← zpow_mul, ← zpow_add, mul_comm k] at h3
  exact h3

/-- **A homomorphism of the surgered manifold onto the integers modulo `p + q k`.**  For gluing
data of a surgery with coefficient `p / q` along a knot with path-connected complement, let `W`
be a homomorphism from the group of the knot to the integers that takes the value `1` on the
meridian `μ` and the value `k` on the parallel `l` of the tube.  Then the fundamental group of
the new manifold has a homomorphism to the integers modulo `|p + q k|` that takes the value `1`
on the image of the meridian. -/
theorem exists_monoidHom_zmod [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace L.complement]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {y : L.complement} (c μ l : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)))
    (hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))
    (hl : ∀ t : I, (l t : Y) = T 0 (2 * Real.pi * t, 1))
    (W : FundamentalGroup L.complement y →* Multiplicative ℤ) {k : ℤ}
    (hWμ : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = Multiplicative.ofAdd 1)
    (hWl : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = Multiplicative.ofAdd k) :
    ∃ ψ : FundamentalGroup M (e y) →* Multiplicative (ZMod (p 0 + q 0 * k).natAbs),
      ψ (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) = Multiplicative.ofAdd 1 := by
  let red : Multiplicative ℤ →* Multiplicative (ZMod (p 0 + q 0 * k).natAbs) :=
    (Int.castAddHom (ZMod (p 0 + q 0 * k).natAbs)).toMultiplicative
  have hρ : (red.comp W) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = 1 := by
    rw [MonoidHom.comp_apply, fromPath_slope c μ l hc hμ hl, map_mul, map_zpow, map_zpow, hWμ,
      hWl, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add, smul_eq_mul, smul_eq_mul, mul_one]
    show Multiplicative.ofAdd (((p 0 + q 0 * k : ℤ) : ZMod (p 0 + q 0 * k).natAbs)) = 1
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl)]
    rfl
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_eq he hhs hbh hcov hdet hglue c hc (red.comp W) hρ
  refine ⟨ψ, ?_⟩
  have h1 := DFunLike.congr_fun hψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))
  rw [MonoidHom.comp_apply] at h1
  rw [h1, MonoidHom.comp_apply, hWμ]
  show Multiplicative.ofAdd (((1 : ℤ) : ZMod (p 0 + q 0 * k).natAbs)) = _
  rw [Int.cast_one]

/-- **The first homology of a surgery on a knot.**  For gluing data of a surgery with coefficient
`p / q` along a knot in a simply connected Hausdorff 3-manifold, let `W` be a homomorphism from
the group of the knot to the integers that takes the value `1` on the meridian `μ` and the value
`k` on the parallel `l` of the tube.  Then the abelianised fundamental group of the new manifold
is cyclic of order `|p + q k|`, infinite cyclic when `p + q k = 0`: there is an isomorphism to
the integers modulo `|p + q k|` that sends the image of the meridian to `1`. -/
theorem exists_abelianization_mulEquiv_zmod [IsManifold (𝓡 3) ∞ M] [SimplyConnectedSpace Y]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {y : L.complement} (c μ l : Path y y)
    (hc : ∀ t : I, (c t : Y) = T 0 (q 0 * (2 * Real.pi * t),
      Complex.exp (p 0 * (2 * Real.pi * t) * Complex.I)))
    (hμ : ∀ t : I, (μ t : Y) = T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))
    (hl : ∀ t : I, (l t : Y) = T 0 (2 * Real.pi * t, 1))
    (W : FundamentalGroup L.complement y →* Multiplicative ℤ) {k : ℤ}
    (hWμ : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = Multiplicative.ofAdd 1)
    (hWl : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = Multiplicative.ofAdd k) :
    ∃ E : Abelianization (FundamentalGroup M (e y)) ≃*
        Multiplicative (ZMod (p 0 + q 0 * k).natAbs),
      E (Abelianization.of (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)))) = Multiplicative.ofAdd 1 := by
  have hLpc : IsPathConnected (L.complement : Set Y) := by
    rw [Knot.Tube.coe_complement_eq_compl_range L]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 hLpc
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_zmod he hhs hbh hcov hdet hglue c μ l hc hμ hl W hWμ hWl
  set m := Abelianization.of (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) with hm
  have htop : Subgroup.zpowers m = ⊤ :=
    zpowers_abelianization_map_meridian he hhs hbh hcov hdet hglue μ hμ
  -- the parallel is `k` times the meridian in the homology of the knot complement
  have hlk : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) ^ k := by
    have h1 : Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) ∈
        Subgroup.zpowers
          (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) := by
      rw [T.zpowers_abelianization_meridian_complement μ hμ]
      exact Subgroup.mem_top _
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h1
    have h2 := congrArg (Abelianization.lift W) hj
    rw [map_zpow, Abelianization.lift_apply_of, Abelianization.lift_apply_of, hWμ, hWl,
      ← ofAdd_zsmul, smul_eq_mul, mul_one] at h2
    rw [← hj, Multiplicative.ofAdd.injective h2]
  have hpow : m ^ (p 0 + q 0 * k) = 1 :=
    abelianization_map_meridian_zpow_add he.continuous (hhs 0).continuous hglue c μ l hc hμ hl
      hlk
  have hΨm : Abelianization.lift ψ m = Multiplicative.ofAdd 1 := by
    rw [hm, Abelianization.lift_apply_of, hψ]
  have hΨ : ∀ j : ℤ, Abelianization.lift ψ (m ^ j) =
      Multiplicative.ofAdd ((j : ℤ) : ZMod (p 0 + q 0 * k).natAbs) := by
    intro j
    rw [map_zpow, hΨm, ← ofAdd_zsmul, zsmul_one]
  have hinj : Function.Injective (Abelianization.lift ψ) := by
    refine (injective_iff_map_eq_one _).2 fun a ha => ?_
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, m ^ j = a := by
      have h1 : a ∈ Subgroup.zpowers m := by
        rw [htop]
        exact Subgroup.mem_top a
      exact Subgroup.mem_zpowers_iff.1 h1
    rw [hΨ] at ha
    have h2 : ((j : ℤ) : ZMod (p 0 + q 0 * k).natAbs) = 0 := Multiplicative.ofAdd.injective ha
    obtain ⟨d, rfl⟩ := Int.natAbs_dvd.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2)
    rw [zpow_mul, hpow, one_zpow]
  have hsurj : Function.Surjective (Abelianization.lift ψ) := by
    intro b
    obtain ⟨j, hj⟩ := ZMod.intCast_surjective (Multiplicative.toAdd b)
    exact ⟨m ^ j, by rw [hΨ, hj]; rfl⟩
  exact ⟨MulEquiv.ofBijective (Abelianization.lift ψ) ⟨hinj, hsurj⟩, hΨm⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The result of a surgery along a knot with connected complement is connected: the new solid
torus meets the image of the knot complement. -/
theorem connectedSpace [ConnectedSpace L.complement] (he : Continuous e)
    (hh : Continuous (h 0)) (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin 1) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) : ConnectedSpace M := by
  have hey : e (T.torusMap 0 (0, 0)) = h 0 (0, 1) := by
    have h1 := hglue 0 (T.torusMap 0 (0, 0)) 0 0 0 (by
      show T 0 (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
      congr 2
      · simp
      · simp)
    rw [h1]
    congr 2
    simp
  have hU : (⋃ i, range (h i)) = range (h 0) := by
    ext m
    simp only [mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun hm => ⟨0, hm⟩⟩
  rw [connectedSpace_iff_univ, ← hcov, hU]
  exact IsConnected.union ⟨e (T.torusMap 0 (0, 0)), mem_range_self _, (0, 1), hey.symm⟩
    (isConnected_range he) (isConnected_range hh)

end Manifold3.SurgeryData

namespace Manifold3

open Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {oY : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- The result of an oriented Dehn surgery on a knot of the 3-sphere is path-connected. -/
theorem IsOrientedDehnSurgery.pathConnectedSpace_of_sphere
    (hs : IsOrientedDehnSurgery oY T p q oM) : PathConnectedSpace M := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hKpc : IsPathConnected (K.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
    rw [Knot.Tube.coe_complement_eq_compl_range K]
    exact T.isPathConnected_compl_range 0
  have : PathConnectedSpace K.complement := isPathConnected_iff_pathConnectedSpace.1 hKpc
  have : ConnectedSpace M :=
    SurgeryData.connectedSpace he.continuous (hhs 0).continuous hcov hglue
  exact ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M

/-- **The first homology of a surgery on a knot of the 3-sphere, through the fundamental
group.**  Let `T` be a tube of a knot in the 3-sphere with framing `k`: its parallel is
homologous to `k` times its meridian in the knot complement.  If `M` is obtained from the
3-sphere by oriented Dehn surgery along `T` with coefficient `p / q`, then the abelianised
fundamental group of `M`, at any base point, is cyclic of order `|p + q k|`, and infinite cyclic
when `p + q k = 0`. -/
theorem IsOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod
    (hs : IsOrientedDehnSurgery oY T p q oM) {k : ℤ} (hk : T.HasFraming 0 k) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃*
      Multiplicative (ZMod (p 0 + q 0 * k).natAbs)) := by
  have hpcM := hs.pathConnectedSpace_of_sphere
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  -- the base point and the loops of the boundary torus
  let y : K.complement := ⟨T 0 (0, 1), T.mem_complement 0 0 one_ne_zero⟩
  have hy : T.torusMap 0 (0, 0) = y := by
    apply Subtype.ext
    show T 0 (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) =
      T 0 (0, 1)
    simp
  let c' : ℤ → ℤ → Path y y := fun a b =>
    FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) hy b a
  have hc' : ∀ (a b : ℤ) (t : I), ((c' a b t : K.complement) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (b * (2 * Real.pi * t), Complex.exp (a * (2 * Real.pi * t) * Complex.I)) := by
    intro a b t
    show ((FundamentalGroup.gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0)
      (T.torusMap_add_one_right 0) hy b a t : K.complement) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
    rw [FundamentalGroup.gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * b),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * a : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  have hμ : ∀ t : I, ((c' 1 0 t : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)) := by
    intro t
    rw [hc']
    congr 2
    · simp
    · push_cast
      ring_nf
  have hl : ∀ t : I, ((c' 0 1 t : K.complement) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * t, 1) := by
    intro t
    rw [hc']
    congr 2
    · simp
    · simp
  -- the winding homomorphism of the knot group
  let Φ : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Knot.Tube.coe_complement_eq_compl_range K)
  obtain ⟨E₀, hE₀μ, hE₀⟩ := T.exists_mulEquiv_hasFraming_iff_sphere 0
  let Φs : FundamentalGroup K.complement y →*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) :=
    FundamentalGroup.map (Φ : C(K.complement, ↥(Set.range (K 0))ᶜ)) y
  let W : FundamentalGroup K.complement y →* Multiplicative ℤ :=
    (E₀.toMonoidHom.comp Abelianization.of).comp Φs
  have hΦμ : Φs (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' 1 0))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.meridianLoop 0)) := by
    have hp : (c' 1 0).map Φ.continuous = T.meridianLoop 0 :=
      Path.ext (funext fun t => Subtype.ext (hμ t))
    rw [← hp]
    rfl
  have hΦl : Φs (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' 0 1))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop 0)) := by
    have hp : (c' 0 1).map Φ.continuous = T.parallelLoop 0 :=
      Path.ext (funext fun t => Subtype.ext (hl t))
    rw [← hp]
    rfl
  have hWμ : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' 1 0))) =
      Multiplicative.ofAdd 1 := by
    show E₀ (Abelianization.of (Φs _)) = _
    rw [hΦμ]
    exact hE₀μ
  have hWl : W (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c' 0 1))) =
      Multiplicative.ofAdd k := by
    show E₀ (Abelianization.of (Φs _)) = _
    rw [hΦl]
    exact (hE₀ k).1 hk
  obtain ⟨E, -⟩ := SurgeryData.exists_abelianization_mulEquiv_zmod he.isEmbedding hhs hbh hcov
    hdet hglue (c' (p 0) (q 0)) (c' 1 0) (c' 0 1) (hc' _ _) hμ hl W hWμ hWl
  obtain ⟨γ⟩ := hpcM.joined x (e y)
  exact ⟨(MulEquiv.abelianizationCongr (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)).trans
    E⟩

end Manifold3

namespace Manifold3

open Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {oY : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {p q : Fin 1 → ℤ} {oM : Manifold.Orientation (𝓡 3) M}

/-- **A Dehn surgery of spaces is an oriented Dehn surgery.**  Let `T` be a tube of a link in an
oriented Hausdorff 3-manifold `Y` that preserves the orientation.  Every space obtained from `Y`
by Dehn surgery along `T` with coefficients `p i / q i` is homeomorphic to an oriented smooth
3-manifold obtained from `Y` by oriented Dehn surgery with the same coefficients. -/
theorem IsDehnSurgery.exists_isOrientedDehnSurgery {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    (hT : T.PreservesOrientation oY) {p q : Fin n → ℤ} {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery T p q W) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery oY T p q oN ∧ Nonempty (W ≃ₜ N) := by
  obtain ⟨r, s, hdet⟩ := exists_det_eq_one_of_isCoprime hW.isCoprime
  obtain ⟨oN, hs⟩ := Manifold3.exists_isOrientedDehnSurgery oY T hT hdet
  refine ⟨_, inferInstance, inferInstance, inferInstance, oN, hs, ?_⟩
  obtain ⟨hN, -, e, hh, r', s', he, hes, heo, hhs, hho, hcov, hdet', hglue⟩ := hs
  exact hW.nonempty_homeomorph (SurgeryData.isDehnSurgery_of_isTopologicalManifold
    hW.isTopologicalManifold_exterior he.isEmbedding hhs
    (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet' hglue)

end Manifold3

namespace Manifold3

open Metric

universe u

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : Fin 1 → ℤ}

/-- **A Dehn surgery of spaces on a knot is an oriented Dehn surgery.**  Let `T` be a tube of a
knot in an oriented Hausdorff 3-manifold `Y`.  The tube preserves the orientation of `Y` or the
opposite one, so every space obtained from `Y` by Dehn surgery along `T` with coefficient
`p / q` is homeomorphic to an oriented smooth 3-manifold obtained by oriented Dehn surgery with
the same coefficient from `Y` with one of its two orientations. -/
theorem IsDehnSurgery.exists_isOrientedDehnSurgery_knot {Y : Type u} [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (oY : Manifold.Orientation (𝓡 3) Y) {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K}
    {W : Type*} [TopologicalSpace W] (hW : IsDehnSurgery T p q W) :
    ∃ (o : Manifold.Orientation (𝓡 3) Y) (N : Type u) (_ : TopologicalSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N),
      IsOrientedDehnSurgery o T p q oN ∧ Nonempty (W ≃ₜ N) := by
  rcases T.preserves_or_preserves_neg 0 oY stdOrientationRealComplex with h | h
  · exact ⟨oY, hW.exists_isOrientedDehnSurgery oY fun i => by
      rw [Subsingleton.elim i 0]; exact h⟩
  · exact ⟨-oY, hW.exists_isOrientedDehnSurgery (-oY) fun i => by
      rw [Subsingleton.elim i 0]; exact h⟩

/-- **The abelianised fundamental group of a Dehn surgery on a knot of the 3-sphere.**  Let `T`
be a tube of a knot in the 3-sphere with framing `k`.  For every space `W` obtained from the
3-sphere by Dehn surgery along `T` with coefficient `p / q`, the abelianisation of the
fundamental group of `W`, at every base point, is cyclic of order `|p + q k|`, and infinite
cyclic when `p + q k = 0`. -/
theorem IsDehnSurgery.nonempty_abelianization_mulEquiv_zmod {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery T p q W) {k : ℤ} (hk : T.HasFraming 0 k) (x : W) :
    Nonempty (Abelianization (FundamentalGroup W x) ≃*
      Multiplicative (ZMod (p 0 + q 0 * k).natAbs)) := by
  obtain ⟨o, N, _, _, _, oN, hs, ⟨g⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  obtain ⟨E⟩ := hs.nonempty_abelianization_mulEquiv_zmod hk (g x)
  exact ⟨(MulEquiv.abelianizationCongr (MulEquiv.ofBijective
    (FundamentalGroup.map (g : C(W, N)) x) (FundamentalGroup.map_homeomorph_bijective g x))).trans
      E⟩

/-- A space obtained from the 3-sphere by Dehn surgery on a knot is path connected. -/
theorem IsDehnSurgery.pathConnectedSpace_of_sphere {W : Type*} [TopologicalSpace W]
    (hW : IsDehnSurgery T p q W) : PathConnectedSpace W := by
  obtain ⟨o, N, _, _, _, oN, hs, ⟨g⟩⟩ :=
    hW.exists_isOrientedDehnSurgery_knot (Manifold.sphereOrientation 3)
  have := hs.pathConnectedSpace_of_sphere
  exact g.symm.surjective.pathConnectedSpace g.symm.continuous

/-- **The first homology of a Dehn surgery on a knot of the 3-sphere.**  Let `T` be a tube of a
knot in the 3-sphere with framing `k`.  For every space `W` obtained from the 3-sphere by Dehn
surgery along `T` with coefficient `p / q`, the first singular homology group of `W` with
integer coefficients is cyclic of order `|p + q k|`, and infinite cyclic when `p + q k = 0`. -/
theorem IsDehnSurgery.nonempty_homologyOne_addEquiv_zmod {W : Type u} [TopologicalSpace W]
    (hW : IsDehnSurgery T p q W) {k : ℤ} (hk : T.HasFraming 0 k) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of W)) ≃+ ZMod (p 0 + q 0 * k).natAbs) := by
  have := hW.pathConnectedSpace_of_sphere
  obtain ⟨x⟩ : Nonempty W := PathConnectedSpace.nonempty
  obtain ⟨E⟩ := hW.nonempty_abelianization_mulEquiv_zmod hk x
  exact ⟨(Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).symm.trans
    ((MulEquiv.toAdditive E).trans (AddEquiv.additiveMultiplicative _))⟩

end Manifold3
