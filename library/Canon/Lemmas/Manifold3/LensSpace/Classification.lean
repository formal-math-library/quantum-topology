/-
Homeomorphic cyclic quotients of the three-sphere of prime order.
-/
import Canon.Lemmas.Manifold3.ComplexSphere.Homology
import Canon.Lemmas.Manifold3.ComplexSphere.PowerMap
import Canon.Lemmas.Manifold3.DiagonalQuotientHomology
import Canon.Lemmas.Manifold3.LensSpace.HomeomorphLift
import Canon.Lemmas.SingularHomology.FreeCyclicCovering

/-!
# Homeomorphic cyclic quotients of the three-sphere of prime order

Let `ζ` be a primitive `p`-th root of unity, `p` a prime, and let `q`, `q'` be integers coprime
to `p`.  If the quotients of the unit sphere of `ℂ²` by the rotations `(z, w) ↦ (ζ z, ζ ^ q w)`
and `(z, w) ↦ (ζ z, ζ ^ q' w)` are homeomorphic, then `q ≡ ± k² q'` modulo `p` for an
integer `k`.  In particular the quotients for `p = 5`, `q = 1` and `q' = 2` are not
homeomorphic, although they have the same fundamental group.

The proof uses the tower classes of `AlgebraicTopology.IsTowerClass`: a homeomorphism `T` of the
sphere with `T ^ p = 1` has a class in the third homology of the sphere, well defined modulo `p`,
natural for equivariant maps, and multiplied by `k ²` when `T` is replaced by `T ^ k`.

* The power map `(z, w) ↦ (z, ‖w‖ (w / ‖w‖) ^ q)` has degree `q` and intertwines the diagonal
  rotation `(ζ, ζ)` with the rotation `(ζ, ζ ^ q)`: the class of the latter is `q` times the class
  `a₁` of the former.
* A homeomorphism of the quotients lifts to a homeomorphism `H` of the sphere that conjugates the
  rotation `(ζ, ζ ^ q)` to the `k`-th power of the rotation `(ζ, ζ ^ q')`, and `H` acts on the third
  homology by a sign: `± q a₁ ≡ k² q' a₁` modulo `p`.
* The class `a₁` is not divisible by `p`, because the third homology of the quotient by the
  diagonal rotation is torsion-free.

## Main results

* `Manifold3.ComplexSphere.not_exists_eq_nsmul_of_isTowerClass_rot`: the tower classes of the
  diagonal rotation of order `p` are not divisible by `p`.
* `Manifold3.ComplexSphere.exists_int_modEq_of_homeomorph_of_cyclic`: the congruence
  `q ≡ ± k² q'` for homeomorphic quotients.
* `Manifold3.ComplexSphere.isEmpty_homeomorph_of_cyclic_five`: the quotients for `p = 5`, `q = 1`
  and `q' = 2` are not homeomorphic.
-/

open Metric Topology AlgebraicTopology

namespace Manifold3.ComplexSphere

/-- The natural powers of a rotation are the rotations by the powers of its parameters. -/
theorem rot_pow (a b : Circle) (i : ℕ) : rot a b ^ i = rot (a ^ i) (b ^ i) :=
  (map_pow rotHom (a, b) i).symm

/-- A rotation with parameters of order dividing `p` has order dividing `p`. -/
theorem rot_pow_eq_one {a b : Circle} {p : ℕ} (ha : a ^ p = 1) (hb : b ^ p = 1) :
    rot a b ^ p = 1 := by
  rw [rot_pow, ha, hb]
  exact Homeomorph.ext rot_one_one

/-- A power of a root of unity of order dividing `p` has order dividing `p`. -/
theorem zpow_pow_eq_one {ζ : Circle} {p : ℕ} (hζ : ζ ^ p = 1) (q : ℤ) : (ζ ^ q) ^ p = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]

/-- The powers of a rotation act trivially on the third integral homology of the sphere. -/
theorem homologyMap_rot_pow (a b : Circle) (i : ℕ)
    (c : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ
      ((rot a b ^ i : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
          C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)))
      3).hom c = c := by
  rw [rot_pow]
  exact homologyMap_rot _ _ 3 c

/-- **The tower classes of the diagonal rotation are not divisible by `p`.**  For a primitive
`p`-th root of unity `ζ`, `p ≥ 2`, no tower class of the rotation `(z, w) ↦ (ζ z, ζ w)` of the
unit sphere of `ℂ²` is `p` times a class. -/
theorem not_exists_eq_nsmul_of_isTowerClass_rot {ζ : Circle} {p : ℕ} (hζ : IsPrimitiveRoot ζ p)
    (hp : 2 ≤ p)
    {a : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3}
    (ha : IsTowerClass (rot ζ ζ) p a) :
    ¬ ∃ b : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3,
      a = p • b := by
  have hp0 : p ≠ 0 := by omega
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  -- the orbit space of the diagonal rotation
  have hr : Equivalence fun x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 => ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨k, h₀, h₁⟩
      refine ⟨-k, ?_⟩
      simp only [h₀, h₁, ← mul_assoc, ← Circle.coe_mul, zpow_neg, inv_mul_cancel,
        Circle.coe_one, one_mul, and_self]
    · rintro x y z ⟨k, h₀, h₁⟩ ⟨l, h₂, h₃⟩
      refine ⟨l + k, ?_⟩
      simp only [h₀, h₁, h₂, h₃, ← mul_assoc, ← Circle.coe_mul, zpow_add, and_self]
  have hf : IsQuotientMap (Quotient.mk ⟨_, hr⟩) := isQuotientMap_quotient_mk'
  have hfib : ∀ x y : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      Quotient.mk ⟨_, hr⟩ x = Quotient.mk ⟨_, hr⟩ y ↔ ∃ k : ℤ,
        (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
          (y : EuclideanSpace ℂ (Fin 2)) 1 =
            (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1 := fun x y => Quotient.eq
  have hcov : IsCoveringMap (Quotient.mk ⟨_, hr⟩) :=
    isCoveringMap_of_cyclic (m := 1) hf hζ (by omega) isCoprime_one_right
      (by simpa only [one_mul] using hfib)
  refine IsTowerClass.not_exists_eq_nsmul (π := ⟨Quotient.mk ⟨_, hr⟩, hf.continuous⟩) (rot ζ ζ)
    hcov Quotient.mk_surjective (fun x => ?_) (fun x y hxy => ?_) hp0 (by omega)
    (rot_pow_eq_one hζp hζp) (fun x i hi hip h => ?_) (fun i c => homologyMap_rot_pow ζ ζ i c)
    (fun c hc => eq_zero_of_nsmul_eq_zero_of_diagonal hf hζ hp0 hfib p hp0 c hc) ha
  · exact ((hfib x _).2 ⟨1, by rw [rot_zero, zpow_one], by rw [rot_one, zpow_one]⟩).symm
  · obtain ⟨k, h0, h1⟩ := (hfib x y).1 hxy
    have hk : ζ ^ k = ζ ^ (k % p).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_ne_zero.2 hp0))]
      conv_lhs => rw [← Int.emod_add_mul_ediv k p]
      rw [zpow_add, zpow_mul, zpow_natCast, hζp, one_zpow, mul_one]
    refine ⟨(k % p).toNat, ?_⟩
    rw [rot_pow, ← hk]
    exact (rot_eq_iff.2 ⟨h0, h1⟩).symm
  · rw [rot_pow] at h
    have h' : rot (ζ ^ (i : ℤ)) (ζ ^ (1 * (i : ℤ))) x = x := by rwa [one_mul, zpow_natCast]
    have hd := dvd_of_rot_zpow_eq hζ isCoprime_one_right h'
    exact absurd (Nat.le_of_dvd hi (Int.natCast_dvd_natCast.1 hd)) (not_le.2 hip)

/-- **A homeomorphism of the sphere conjugating two rotations of prime order.**  Let `ζ` be a
primitive `p`-th root of unity, `p` a prime.  If a homeomorphism `H` of the unit sphere of `ℂ²`
conjugates the rotation `(z, w) ↦ (ζ z, ζ ^ q w)` to the `k`-th power of the rotation
`(z, w) ↦ (ζ z, ζ ^ q' w)`, then `q ≡ k² q'` or `-q ≡ k² q'` modulo `p`. -/
theorem modEq_or_modEq_of_homeomorph_intertwining {ζ : Circle} {p : ℕ}
    (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime) (q q' : ℤ)
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (k : ℕ) (hH : ∀ x, H (rot ζ (ζ ^ q) x) = (rot ζ (ζ ^ q') ^ k) (H x)) :
    q ≡ (k : ℤ) ^ 2 * q' [ZMOD p] ∨ -q ≡ (k : ℤ) ^ 2 * q' [ZMOD p] := by
  have := pathConnectedSpace
  have h1 := subsingleton_homology_one
  have h2 := subsingleton_homology_two
  obtain ⟨φ⟩ := nonempty_homology_three_linearEquiv
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hT : ∀ m : ℤ, rot ζ (ζ ^ m) ^ p = 1 := fun m => rot_pow_eq_one hζp (zpow_pow_eq_one hζp m)
  -- a tower class of the diagonal rotation, and the classes of the two rotations
  obtain ⟨a₁, ha₁⟩ := exists_isTowerClass (rot_pow_eq_one hζp hζp) h1 h2
  have hcl : ∀ m : ℤ, IsTowerClass (rot ζ (ζ ^ m)) p (m • a₁) := by
    intro m
    have h3 := ha₁.map (powerMap m) (fun x => powerMap_rot m ζ ζ x) (rot_pow_eq_one hζp hζp)
    rwa [homologyMap_powerMap] at h3
  -- compare the two tower classes of the `k`-th power of the second rotation
  have hHq := (hcl q).map (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)) hH (hT q)
  have hkq' := (hcl q').pow (hT q') k
  have hTk : (rot ζ (ζ ^ q') ^ k) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hT, one_pow]
  obtain ⟨b, hb⟩ := hkq'.exists_eq_add_nsmul hTk h1 h2
    (fun i c => by rw [← pow_mul]; exact homologyMap_rot_pow _ _ _ c) hHq
  -- the class `a₁` is not divisible by `p`
  have hn : ¬ (p : ℤ) ∣ φ a₁ := by
    rintro ⟨m, hm⟩
    refine not_exists_eq_nsmul_of_isTowerClass_rot hζ hp.two_le ha₁ ⟨φ.symm m, φ.injective ?_⟩
    rw [map_nsmul, φ.apply_symm_apply, hm, nsmul_eq_mul]
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  rcases homologyMap_homeomorph_eq_or_eq_neg H with hs | hs
  · rw [hs] at hb
    have h3 := congrArg φ hb
    simp only [map_add, map_zsmul, map_nsmul, smul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ ((k : ℤ) ^ 2 * q' - q) * φ a₁ := ⟨-φ b, by push_cast at h3 ⊢; linarith⟩
    exact Or.inl (Int.modEq_iff_dvd.2 ((hpp.dvd_or_dvd h4).resolve_right hn))
  · rw [hs] at hb
    have h3 := congrArg φ hb
    simp only [map_add, map_neg, map_zsmul, map_nsmul, smul_eq_mul, nsmul_eq_mul] at h3
    have h4 : (p : ℤ) ∣ ((k : ℤ) ^ 2 * q' - -q) * φ a₁ := ⟨-φ b, by push_cast at h3 ⊢; linarith⟩
    exact Or.inr (Int.modEq_iff_dvd.2 ((hpp.dvd_or_dvd h4).resolve_right hn))

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X}
  {f' : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → X'} {ζ : Circle} {p : ℕ} {q q' : ℤ}

/-- **Homeomorphic cyclic quotients of the three-sphere of prime order.**  Let `f`, `f'` be
quotient maps of the unit sphere of `ℂ²` whose fibres are the orbits of the rotations
`(z, w) ↦ (ζ z, ζ ^ q w)` and `(z, w) ↦ (ζ z, ζ ^ q' w)`, with `ζ` a primitive `p`-th root of
unity, `p` a prime, and `q`, `q'` coprime to `p`.  If their targets are homeomorphic, then
`q ≡ k² q'` or `-q ≡ k² q'` modulo `p` for an integer `k`. -/
theorem exists_int_modEq_of_homeomorph_of_cyclic (hf : IsQuotientMap f) (hf' : IsQuotientMap f')
    (hζ : IsPrimitiveRoot ζ p) (hp : p.Prime) (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q')
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (q' * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (h : X ≃ₜ X') : ∃ k : ℤ, q ≡ k ^ 2 * q' [ZMOD p] ∨ -q ≡ k ^ 2 * q' [ZMOD p] := by
  obtain ⟨H, k, -, hH⟩ := exists_homeomorph_lift_of_cyclic hf hf' hζ hp.pos hq hq' hfib hfib' h
  exact ⟨k, modEq_or_modEq_of_homeomorph_intertwining hζ hp q q' H k hH⟩

/-- **The quotients of the three-sphere by the rotations `(ζ, ζ)` and `(ζ, ζ²)` of order five are
not homeomorphic**: neither `2` nor `-2` is a square modulo `5`. -/
theorem isEmpty_homeomorph_of_cyclic_five (hf : IsQuotientMap f) (hf' : IsQuotientMap f')
    (hζ : IsPrimitiveRoot ζ 5)
    (hfib : ∀ x y, f x = f y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (1 * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1)
    (hfib' : ∀ x y, f' x = f' y ↔ ∃ k : ℤ,
      (y : EuclideanSpace ℂ (Fin 2)) 0 = (ζ ^ k : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 0 ∧
        (y : EuclideanSpace ℂ (Fin 2)) 1 =
          (ζ ^ (2 * k) : Circle) * (x : EuclideanSpace ℂ (Fin 2)) 1) :
    IsEmpty (X ≃ₜ X') := by
  refine ⟨fun h => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_modEq_of_homeomorph_of_cyclic hf hf' hζ Nat.prime_five
    isCoprime_one_right (⟨1, -2, by norm_num⟩ : IsCoprime ((5 : ℕ) : ℤ) 2) hfib hfib' h
  have key : ∀ x : ZMod 5, (1 : ZMod 5) ≠ x ^ 2 * 2 ∧ (-1 : ZMod 5) ≠ x ^ 2 * 2 := by decide
  rcases hk with hk | hk
  · refine (key (k : ZMod 5)).1 ?_
    have := (ZMod.intCast_eq_intCast_iff _ _ 5).2 hk
    push_cast at this
    exact this
  · refine (key (k : ZMod 5)).2 ?_
    have := (ZMod.intCast_eq_intCast_iff _ _ 5).2 hk
    push_cast at this
    exact this

end Manifold3.ComplexSphere
