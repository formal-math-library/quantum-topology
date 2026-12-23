/-
Homeomorphisms of cyclic quotients of the three-sphere lift to equivariant homeomorphisms.
-/
import Canon.Lemmas.Manifold3.LensSpace.Covering
import Canon.Lemmas.Covering.TwoSheets

/-!
# Lifting homeomorphisms of cyclic quotients of the three-sphere

A cyclic quotient of the unit sphere of `ℂ²` by the rotation `(z, w) ↦ (ζ z, ζ ^ q w)` is covered
by the sphere, which is simply connected.  A homeomorphism between two such quotients is
therefore covered by a homeomorphism of the sphere, by the uniqueness of simply connected
coverings, and the lift carries the orbits of the first rotation to the orbits of the second: it
conjugates the first rotation to a power of the second, because two lifts of one map that agree
at a point are equal.

## Main result

* `Manifold3.ComplexSphere.exists_homeomorph_lift_of_cyclic`: the lift and its equivariance.
-/

open Metric Topology

namespace Manifold3.ComplexSphere

/-- **Homeomorphisms of cyclic quotients lift to the sphere.**  Let `f`, `f'` be quotient maps of
the unit sphere of `ℂ²` whose fibres are the orbits of the rotations `(z, w) ↦ (ζ z, ζ ^ q w)`
and `(z, w) ↦ (ζ z, ζ ^ q' w)`, with `ζ` a primitive `p`-th root of unity and `q`, `q'` coprime
to `p`.  Every homeomorphism `h` between their targets is covered by a homeomorphism `H` of the
sphere, and `H` conjugates the first rotation to a power of the second. -/
theorem exists_homeomorph_lift_of_cyclic {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
    {f' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X'} {ζ : Circle} {p : ℕ} {q q' : ℤ}
    (hf : IsQuotientMap f) (hf' : IsQuotientMap f') (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (hq : IsCoprime (p : ℤ) q) (hq' : IsCoprime (p : ℤ) q')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : X ≃ₜ X') :
    ∃ (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
      (k : ℕ), (∀ x, f' (H x) = h (f x)) ∧
        ∀ x, H (rot ζ (ζ ^ q) x) = (rot ζ (ζ ^ q') ^ k) (H x) := by
  have hsc := simplyConnectedSpace
  have hc : IsCoveringMap f := isCoveringMap_of_cyclic hf hζ hp hq hfib
  have hc' : IsCoveringMap f' := isCoveringMap_of_cyclic hf' hζ hp hq' hfib'
  have hhc : IsCoveringMap (h ∘ f) := hc.homeomorph_comp h
  -- the fibres of `f` and `f'` are invariant under the rotations
  have hT : ∀ x, f (rot ζ (ζ ^ q) x) = f x := fun x =>
    ((hfib x (rot ζ (ζ ^ q) x)).2 ⟨1, by simp, by simp⟩).symm
  have hT' : ∀ (j : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
      f' (rot (ζ ^ j) (ζ ^ (q' * j)) x) = f' x := fun j x =>
    ((hfib' x (rot (ζ ^ j) (ζ ^ (q' * j)) x)).2 ⟨j, rfl, rfl⟩).symm
  have hfact := fact_finrank_real
  have hloc : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  -- a point of the second sphere over the image of the sample point
  obtain ⟨y₀, hy₀⟩ := hf'.surjective (h (f samplePoint))
  obtain ⟨H, hH, -⟩ := hhc.exists_homeomorph_of_simplyConnected hc' samplePoint y₀ hy₀.symm
  have hH' : ∀ x, f' (H x) = h (f x) := fun x => congrFun hH x
  -- the image of the rotated sample point lies in the fibre of the image of the sample point
  obtain ⟨j, hj⟩ := (hfib' (H samplePoint) (H (rot ζ (ζ ^ q) samplePoint))).1 (by
    rw [hH', hH', hT])
  have hp' : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hp.ne'
  have hj0 : 0 ≤ j % (p : ℤ) := Int.emod_nonneg j hp'
  have hmod : j ≡ ((j % (p : ℤ)).toNat : ℤ) [ZMOD p] := by
    rw [Int.toNat_of_nonneg hj0]
    exact (Int.mod_modEq j p).symm
  have hpow : ∀ x, (rot ζ (ζ ^ q') ^ (j % (p : ℤ)).toNat) x = rot (ζ ^ j) (ζ ^ (q' * j)) x := by
    intro x
    rw [← zpow_natCast, rot_zpow, ← zpow_mul, ← zpow_eq_zpow_of_modEq hζ.pow_eq_one hmod,
      ← zpow_eq_zpow_of_modEq hζ.pow_eq_one (hmod.mul_left q')]
  refine ⟨H, (j % (p : ℤ)).toNat, hH', fun x => ?_⟩
  have hcon := connectedSpace
  have key : (fun x => H (rot ζ (ζ ^ q) x)) =
      fun x => (rot ζ (ζ ^ q') ^ (j % (p : ℤ)).toNat) (H x) := by
    refine hc'.eq_of_comp_eq (H.continuous.comp (rot ζ (ζ ^ q)).continuous)
      ((rot ζ (ζ ^ q') ^ (j % (p : ℤ)).toNat).continuous.comp H.continuous) ?_ samplePoint ?_
    · funext x
      show f' (H (rot ζ (ζ ^ q) x)) = f' ((rot ζ (ζ ^ q') ^ (j % (p : ℤ)).toNat) (H x))
      rw [hpow, hT', hH', hH', hT]
    · show H (rot ζ (ζ ^ q) samplePoint) = (rot ζ (ζ ^ q') ^ (j % (p : ℤ)).toNat) (H samplePoint)
      rw [hpow]
      exact (rot_eq_iff.2 hj).symm
  exact congrFun key x

end Manifold3.ComplexSphere
