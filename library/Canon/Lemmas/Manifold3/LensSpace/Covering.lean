/-
Cyclic quotients of the unit sphere of ℂ² as covering spaces, and their manifold structure.
-/
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph
import Canon.Lemmas.Manifold3.LensSpace.Projective
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Abelianization
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Canon.Lemmas.Manifold.QuotientManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cyclic quotients of the unit sphere of `ℂ²` as covering spaces

Let `ζ` be a primitive `n`-th root of unity on the unit circle, `n` positive, and `m` an integer
coprime to `n`. A quotient map `f` of the unit sphere of `ℂ²` has *cyclic fibres* when
`f x = f y` exactly for `y = (ζ ^ k x₀, ζ ^ (m k) x₁)`, `k` an integer; the projection of the
sphere onto the lens space `L(n, m)` is such a map. This file proves that `f` is then a covering
map, that its target has fundamental group cyclic of order `n` at every base point, and that
`n` is therefore a homeomorphism invariant of the target. It also records the point-set
properties of the target (compact, connected, Hausdorff, second countable), which do not need
`m` to be coprime to `n`.

The last section gives the target its manifold structure: the rotations of the sphere are
analytic, so the charts of the sphere, composed with local sections of the covering map `f`, form
an analytic atlas of the target, modelled on three-dimensional Euclidean space, for which `f` is
a local diffeomorphism.

## Main definitions

* `Manifold3.ComplexSphere.cyclicMulAction ζ m`: the action of the group of powers of `ζ` on the
  sphere by `ξ • (z, w) = (ξ z, ξ ^ m w)`.

## Main results

* `Manifold3.ComplexSphere.isCoveringMap_of_cyclic`: a quotient map with cyclic fibres is a
  covering map.
* `Manifold3.ComplexSphere.nonempty_fundamentalGroup_mulEquiv_of_cyclic`: the fundamental group
  of its target is isomorphic to `Multiplicative (ZMod n)`.
* `Manifold3.ComplexSphere.isEmpty_homeomorph_of_cyclic_of_ne`: the targets of two such maps with
  different orders `n` are not homeomorphic.
* `Manifold3.ComplexSphere.t2Space_of_cyclic`, `Manifold3.ComplexSphere.isOpenMap_of_cyclic`:
  the target is Hausdorff and the map is open.
* `Manifold3.ComplexSphere.contMDiff_rot`: the rotations `(z, w) ↦ (a z, b w)` of the sphere are
  analytic.
* `Manifold3.ComplexSphere.exists_chartedSpace_isManifold_of_cyclic`: the target of `f` carries
  an atlas making it an analytic three-manifold and `f` a local diffeomorphism.
-/

open Metric Set Topology

namespace Manifold3.ComplexSphere

/-- The unit sphere of `ℂ²` is simply connected. -/
theorem simplyConnectedSpace :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  refine Metric.simplyConnectedSpace_sphere ?_
  rw [← Module.finrank_eq_rank, finrank_real]
  norm_num

/-- The unit sphere of `ℂ²` is connected. -/
theorem connectedSpace : ConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
  have h : IsConnected (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_real]
    norm_num
  exact isConnected_iff_connectedSpace.1 h

/-- The action of the group of powers of a point `ζ` of the circle on the unit sphere of `ℂ²`
in which `ξ` acts by `(z, w) ↦ (ξ z, ξ ^ m w)`. It depends on the exponent `m`, so it is not an
instance. -/
@[reducible]
noncomputable def cyclicMulAction (ζ : Circle) (m : ℤ) :
    MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  smul ξ x := rot (ξ : Circle) ((ξ : Circle) ^ m) x
  one_smul x := by
    change rot ((1 : Subgroup.zpowers ζ) : Circle) (((1 : Subgroup.zpowers ζ) : Circle) ^ m) x = x
    rw [Subgroup.coe_one, one_zpow, rot_one_one]
  mul_smul ξ ξ' x := by
    change rot ((ξ * ξ' : Subgroup.zpowers ζ) : Circle)
      (((ξ * ξ' : Subgroup.zpowers ζ) : Circle) ^ m) x =
        rot (ξ : Circle) ((ξ : Circle) ^ m) (rot (ξ' : Circle) ((ξ' : Circle) ^ m) x)
    rw [Subgroup.coe_mul, mul_zpow, rot_mul]

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {n : ℕ} {m : ℤ}

/-- The target of a quotient map of the unit sphere of `ℂ²` is compact. -/
theorem compactSpace_of_isQuotientMap (hf : IsQuotientMap f) : CompactSpace X :=
  hf.surjective.compactSpace hf.continuous

/-- The target of a quotient map of the unit sphere of `ℂ²` is connected. -/
theorem connectedSpace_of_isQuotientMap (hf : IsQuotientMap f) : ConnectedSpace X :=
  haveI := connectedSpace
  hf.surjective.connectedSpace hf.continuous

/-- A quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` is an open map. -/
theorem isOpenMap_of_cyclic (hf : IsQuotientMap f)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    IsOpenMap f := by
  intro U hU
  rw [← hf.isOpen_preimage]
  have h : f ⁻¹' (f '' U) = ⋃ k : ℤ, rot (ζ ^ k) (ζ ^ (m * k)) '' U := by
    ext y
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hxU, hxy⟩
      obtain ⟨k, h0, h1⟩ := (hfib x y).1 hxy
      exact ⟨k, x, hxU, rot_eq_iff.2 ⟨h0, h1⟩⟩
    · rintro ⟨k, x, hxU, rfl⟩
      exact ⟨x, hxU, (hfib x _).2 ⟨k, rfl, rfl⟩⟩
  rw [h]
  exact isOpen_iUnion fun k => (rot _ _).isOpenMap U hU

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)` is second countable. -/
theorem secondCountableTopology_of_cyclic (hf : IsQuotientMap f)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    SecondCountableTopology X :=
  hf.secondCountableTopology (isOpenMap_of_cyclic hf hfib)

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for a root of unity `ζ`, is Hausdorff. -/
theorem t2Space_of_cyclic (hf : IsQuotientMap f) (hζ : ζ ^ n = 1) (hn : 0 < n)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    T2Space X := by
  have hoq : IsOpenQuotientMap f :=
    ⟨hf.surjective, hf.continuous, isOpenMap_of_cyclic hf hfib⟩
  rw [t2Space_iff_of_isOpenQuotientMap hoq]
  have h : {q : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 |
      f q.1 = f q.2} = ⋃ j ∈ Finset.range n,
        {q | q.2 = rot (ζ ^ (j : ℤ)) (ζ ^ (m * (j : ℤ))) q.1} := by
    ext q
    simp only [Set.mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    rw [hfib]
    constructor
    · rintro ⟨k, h0, h1⟩
      have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hn.ne'
      have hk0 : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hn'
      have hk1 : k % (n : ℤ) < n := Int.emod_lt_of_pos k (Int.natCast_pos.2 hn)
      have hmod : k ≡ ((k % (n : ℤ)).toNat : ℤ) [ZMOD n] := by
        rw [Int.toNat_of_nonneg hk0]
        exact (Int.mod_modEq k n).symm
      refine ⟨(k % (n : ℤ)).toNat, ?_, ?_⟩
      · have := (Int.toNat_lt hk0).2 hk1
        exact this
      · rw [← zpow_eq_zpow_of_modEq hζ hmod, ← zpow_eq_zpow_of_modEq hζ (hmod.mul_left m)]
        exact (rot_eq_iff.2 ⟨h0, h1⟩).symm
    · rintro ⟨j, -, hj⟩
      exact ⟨j, rot_eq_iff.1 hj.symm⟩
  rw [h]
  refine isClosed_biUnion_finset fun j _ => ?_
  exact isClosed_eq continuous_snd ((rot _ _).continuous.comp continuous_fst)

/-- A quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, is a quotient covering map for the action `cyclicMulAction ζ m` of the group of
powers of `ζ`. -/
theorem isQuotientCoveringMap_of_cyclic (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    @IsQuotientCoveringMap _ _ _ _ f (Subgroup.zpowers ζ) _ (cyclicMulAction ζ m) := by
  let _ : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    cyclicMulAction ζ m
  have : Finite (Subgroup.zpowers ζ) := (hζ.isOfFinOrder hn.ne').finite_zpowers.to_subtype
  have : ContinuousConstSMul (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ⟨fun ξ => (rot (ξ : Circle) ((ξ : Circle) ^ m)).continuous⟩
  have : IsCancelSMul (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    rintro ⟨ξ, k, rfl⟩ x hx
    have hx' : rot (ζ ^ k) (ζ ^ (m * k)) x = x := by
      rw [mul_comm, zpow_mul]
      exact hx
    exact Subtype.ext ((hζ.zpow_eq_one_iff_dvd k).2 (dvd_of_rot_zpow_eq hζ hm hx'))
  refine hf.isQuotientCoveringMap_of_properlyDiscontinuousSMul ?_
  intro x y
  refine (eq_comm.trans (hfib y x)).trans ?_
  constructor
  · rintro ⟨k, h0, h1⟩
    refine ⟨⟨ζ ^ k, k, rfl⟩, ?_⟩
    change rot (ζ ^ k) ((ζ ^ k) ^ m) y = x
    rw [← zpow_mul, mul_comm k m]
    exact rot_eq_iff.2 ⟨h0, h1⟩
  · rintro ⟨⟨ξ, k, rfl⟩, hx⟩
    have hx' : rot (ζ ^ k) (ζ ^ (m * k)) y = x := by
      rw [mul_comm, zpow_mul]
      exact hx
    exact ⟨k, rot_eq_iff.1 hx'⟩

/-- A quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, is a covering map. -/
theorem isCoveringMap_of_cyclic (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n)
    (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    IsCoveringMap f :=
  letI : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    cyclicMulAction ζ m
  (isQuotientCoveringMap_of_cyclic hf hζ hn hm hfib).isCoveringMap

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, has fundamental group cyclic of order `n` at every base point. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (P : X) : Nonempty (FundamentalGroup X P ≃* Multiplicative (ZMod n)) := by
  let _ : MulAction (Subgroup.zpowers ζ) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    cyclicMulAction ζ m
  have := simplyConnectedSpace
  obtain ⟨x, rfl⟩ := hf.surjective P
  have e1 : FundamentalGroup X (f x) ≃* (Subgroup.zpowers ζ)ᵐᵒᵖ :=
    (isQuotientCoveringMap_of_cyclic hf hζ hn hm hfib).fundamentalGroupEquiv ⟨x, rfl⟩
  have e2 : (Subgroup.zpowers ζ)ᵐᵒᵖ ≃* Subgroup.zpowers ζ := (MulEquiv.inv' _).symm
  have e3 : Subgroup.zpowers ζ ≃* Multiplicative (ZMod (Nat.card (Subgroup.zpowers ζ))) :=
    (zmodCyclicMulEquiv inferInstance).symm
  have hc : Nat.card (Subgroup.zpowers ζ) = n := by
    rw [Nat.card_zpowers, ← hζ.eq_orderOf]
  rw [hc] at e3
  exact ⟨e1.trans (e2.trans e3)⟩

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, has a fundamental group with `n` elements. -/
theorem card_fundamentalGroup_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (P : X) : Nat.card (FundamentalGroup X P) = n := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_of_cyclic hf hζ hn hm hfib P
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n ≥ 2` and `m` coprime
to `n`, has a non-trivial abelianised fundamental group: its first homology does not vanish. -/
theorem not_subsingleton_abelianization_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (P : X) : ¬ Subsingleton (Abelianization (FundamentalGroup X P)) := by
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_of_cyclic hf hζ (by omega) hm hfib P
  have : Fact (1 < n) := ⟨hn⟩
  exact Abelianization.not_subsingleton_of_surjective e.toMonoidHom e.surjective

/-- The order `n` is a homeomorphism invariant of a cyclic quotient of the unit sphere of `ℂ²`:
the targets of two quotient maps whose fibres are the orbits of `(z, w) ↦ (ζ z, ζ ^ m w)` and
of `(z, w) ↦ (ζ' z, ζ' ^ m' w)`, for primitive roots of unity of different positive orders `n`
and `n'` and exponents coprime to the orders, are not homeomorphic. -/
theorem isEmpty_homeomorph_of_cyclic_of_ne {X' : Type*} [TopologicalSpace X']
    {f' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X'} {ζ' : Circle} {n' : ℕ} {m' : ℤ}
    (hf : IsQuotientMap f) (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (hf' : IsQuotientMap f') (hζ' : IsPrimitiveRoot ζ' n') (hn' : 0 < n')
    (hm' : IsCoprime (n' : ℤ) m')
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ' ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ' ^ (m' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : n ≠ n') : IsEmpty (X ≃ₜ X') := by
  refine ⟨fun e => h ?_⟩
  have h1 := card_fundamentalGroup_of_cyclic hf hζ hn hm hfib (f samplePoint)
  have h2 := card_fundamentalGroup_of_cyclic hf' hζ' hn' hm' hfib' (e (f samplePoint))
  have h3 : Nat.card (FundamentalGroup X (f samplePoint)) =
      Nat.card (FundamentalGroup X' (e (f samplePoint))) :=
    Nat.card_congr (Equiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e (f samplePoint)))
  rw [← h1, ← h2, h3]

/-- The unit sphere of `ℂ²` is homeomorphic to the unit sphere of Euclidean four-space: the two
ambient spaces are real inner product spaces of dimension four. -/
theorem nonempty_homeomorph_real_sphere :
    Nonempty (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℂ (Fin 2)) :=
    (stdOrthonormalBasis ℝ (EuclideanSpace ℂ (Fin 2))).reindex (finCongr finrank_real)
  refine ⟨b.repr.toHomeomorph.sets ?_⟩
  ext x
  rw [mem_preimage, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm]
  exact (congrArg (· = (1 : ℝ)) (b.repr.norm_map x)).to_iff.symm

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, is simply connected only for `n = 1`. -/
theorem eq_one_of_simplyConnectedSpace_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    [SimplyConnectedSpace X] : n = 1 := by
  have h1 := card_fundamentalGroup_of_cyclic hf hζ hn hm hfib (f samplePoint)
  rw [← h1]
  exact Nat.card_unique

/-- The target of a quotient map of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n ≥ 2` and `m` coprime
to `n`, is not homeomorphic to the three-sphere. -/
theorem isEmpty_homeomorph_sphere_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    IsEmpty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  refine ⟨fun e => hn.ne' ?_⟩
  have h3 : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
  have hX : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  exact eq_one_of_simplyConnectedSpace_of_cyclic hf hζ (by omega) hm hfib

/-! ### The manifold structure of a cyclic quotient -/

section Smooth

open scoped Manifold ContDiff

/-- As a real vector space, `ℂ²` has dimension `3 + 1`, in the form used by the charts of the
unit sphere. This is a theorem and not an instance; files that need the charts of the sphere of
`ℂ²` make it a local instance. -/
theorem fact_finrank_real : Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin 2)) = 3 + 1) :=
  ⟨finrank_real⟩

attribute [local instance] fact_finrank_real

/-- The rotation `(z, w) ↦ (a z, b w)` is an analytic self-map of the unit sphere of `ℂ²`. -/
theorem contMDiff_rot (a b : Circle) : ContMDiff (𝓡 3) (𝓡 3) ω (rot a b) := by
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ω
      (fun x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 =>
        rotLinear a b (x : EuclideanSpace ℂ (Fin 2))) := by
    have h2 : ContMDiff 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℂ (Fin 2)) ω
        (fun y : EuclideanSpace ℂ (Fin 2) => rotLinear a b y) :=
      (rotLinear a b).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff
    exact h2.comp contMDiff_coe_sphere
  exact h1.codRestrict_sphere fun x => (rot a b x).2

variable {X : Type*} [TopologicalSpace X] {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {ζ : Circle} {n : ℕ} {m : ℤ}

/-- The target of a quotient map `f` of the unit sphere of `ℂ²` whose fibres are the orbits of
`(z, w) ↦ (ζ z, ζ ^ m w)`, for `ζ` a primitive `n`-th root of unity with `n` positive and `m`
coprime to `n`, carries an atlas modelled on three-dimensional Euclidean space for which it is
an analytic manifold and `f` is a local diffeomorphism. -/
theorem exists_chartedSpace_isManifold_of_cyclic (hf : IsQuotientMap f)
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (hm : IsCoprime (n : ℤ) m)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (m * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
      (letI := cs; IsManifold (𝓡 3) ω X) ∧
        (letI := cs; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ω f) := by
  have hloc : IsLocalHomeomorph f := (isCoveringMap_of_cyclic hf hζ hn hm hfib).isLocalHomeomorph
  obtain ⟨g, hg⟩ := hf.surjective.hasRightInverse
  have hdeck : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, f x = f y →
      ∃ φ : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        ContMDiffAt (𝓡 3) (𝓡 3) ω φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z := by
    intro x y hxy
    obtain ⟨k, h0, h1⟩ := (hfib x y).1 hxy
    exact ⟨rot (ζ ^ k) (ζ ^ (m * k)), (contMDiff_rot _ _) x, rot_eq_iff.2 ⟨h0, h1⟩,
      Filter.Eventually.of_forall fun z => ((hfib z _).2 ⟨k, rfl, rfl⟩).symm⟩
  refine ⟨hloc.chartedSpaceOfRightInverse hg,
    hloc.isManifold_chartedSpaceOfRightInverse hg hdeck, ?_⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X := hloc.chartedSpaceOfRightInverse hg
  exact hloc.isLocalDiffeomorph_of_chartedSpaceOfRightInverse hg rfl hdeck

end Smooth

end Manifold3.ComplexSphere
