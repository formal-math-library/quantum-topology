/-
The tower class of the diagonal rotation is a unit, and the degree of equivariant maps.
-/
import Canon.Lemmas.Manifold3.LensSpace.Classification

/-!
# The degree of an equivariant map of the three-sphere modulo the order

Let `ζ` be a primitive `p`-th root of unity.  A tower of chains for a homeomorphism of order
`j r` gives one for its `j`-th power, of order `r`, with the same cycle.  So the tower class of
the diagonal rotation of the sphere of `ℂ²`, which is not divisible by the order of any of these
powers, is prime to `p`.  Hence a map of the sphere that carries the rotation `(ζ, ζ ^ q)` to the
`k`-th power of `(ζ, ζ ^ q')` and multiplies the third homology by `D` has `D q ≡ k ^ 2 q'`
modulo `p`, for every positive `p`.

## Main results

* `AlgebraicTopology.IsTowerClass.pow_dvd`
* `Manifold3.ComplexSphere.modEq_of_intertwining`
-/

open Metric Topology AlgebraicTopology Finset

noncomputable section

namespace CyclicTower

variable {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] {d : ∀ n, M (n + 1) →+ M n}
  {t : ∀ n, AddMonoid.End (M n)}

/-- The norm of a power of `t` of order `r`, after `1 + t + ⋯ + t ^ (j - 1)`, is the norm of
`t`. -/
theorem norm_pow_sum_range (r j n : ℕ) (x : M n) :
    norm (fun n => t n ^ j) r n ((∑ i ∈ range j, t n ^ i) x) = norm t (r * j) n x := by
  have h : norm (fun n => t n ^ j) r n * (∑ i ∈ range j, t n ^ i) = norm t (r * j) n := by
    rw [norm, sum_range_pow_mul_sum_range, norm]
  exact congrArg (fun f : AddMonoid.End (M n) => f x) h

/-- **Towers for a power that divides the order.**  A tower `e` for `t` and the exponent `r j`
gives the tower `e₀`, `u e₁`, `e₂`, `u e₃` for `t ^ j` and `r`, where
`u = 1 + t + ⋯ + t ^ (j - 1)`. -/
theorem IsTower.pow_dvd (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) {r j : ℕ}
    {e₀ : M 0} {e₁ : M 1} {e₂ : M 2} {e₃ : M 3} (h : IsTower d t (r * j) e₀ e₁ e₂ e₃) :
    IsTower d (fun n => t n ^ j) r e₀ ((∑ i ∈ range j, t 1 ^ i) e₁) e₂
      ((∑ i ∈ range j, t 3 ^ i) e₃) := by
  have hu : ∀ (n : ℕ) (x : M n),
      (∑ i ∈ range j, t n ^ i) (t n x - x) = (t n ^ j) x - x := by
    intro n x
    have h1 : (∑ i ∈ range j, t n ^ i) * (t n - 1) = t n ^ j - 1 := geom_sum_mul _ _
    exact congrArg (fun f : AddMonoid.End (M n) => f x) h1
  exact ⟨by rw [d_sum_pow hdt, h.d_one, hu], by rw [h.d_two, norm_pow_sum_range],
    by rw [d_sum_pow hdt, h.d_three, hu]⟩

end CyclicTower

namespace AlgebraicTopology

/-- **Tower classes of a power that divides the order**: a tower class of `T` for the exponent
`r j` is one of `T ^ j` for the exponent `r`. -/
theorem IsTowerClass.pow_dvd {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} {r j : ℕ}
    {a : (singularChainComplexB ℤ X).homology 3} (ha : IsTowerClass T (r * j) a) :
    IsTowerClass (T ^ j) r a := by
  obtain ⟨x, e₁, e₂, e₃, h, rfl⟩ := ha
  have hfun : (fun n => chainAct X n (T ^ j)) = fun n => chainAct X n T ^ j :=
    funext fun n => map_pow (chainAct X n) T j
  refine ⟨x, (∑ i ∈ range j, chainAct X 1 T ^ i) e₁, e₂,
    (∑ i ∈ range j, chainAct X 3 T ^ i) e₃, ?_, ?_⟩
  · rw [hfun]
    exact h.pow_dvd fun n x => chainD_chainAct T n x
  · rw [hfun, CyclicTower.norm_pow_sum_range]

end AlgebraicTopology

namespace Manifold3.ComplexSphere

/-- The tower class of the diagonal rotation is prime to the order. -/
theorem isCoprime_of_isTowerClass_rot {ζ : Circle} {p : ℕ} (hζ : IsPrimitiveRoot ζ p)
    (hp : 0 < p)
    {a : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3}
    (ha : IsTowerClass (rot ζ ζ) p a)
    (φ : (singularChainComplexB ℤ (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)).homology 3 ≃ₗ[ℤ] ℤ) :
    IsCoprime (p : ℤ) (φ a) := by
  by_contra hcop
  obtain ⟨r, hr, hrp⟩ := Nat.exists_prime_and_dvd (n := Int.gcd (p : ℤ) (φ a)) fun h =>
    hcop (Int.isCoprime_iff_gcd_eq_one.2 h)
  have hp' : r ∣ p := Int.natCast_dvd_natCast.1
    ((Int.natCast_dvd_natCast.2 hrp).trans (Int.gcd_dvd_left _ _))
  have ha' : (r : ℤ) ∣ φ a := (Int.natCast_dvd_natCast.2 hrp).trans (Int.gcd_dvd_right _ _)
  obtain ⟨j, rfl⟩ := hp'
  have hξ : IsPrimitiveRoot (ζ ^ j) r := hζ.pow hp (mul_comm r j)
  have h := ha.pow_dvd
  rw [rot_pow] at h
  obtain ⟨m, hm⟩ := ha'
  refine not_exists_eq_nsmul_of_isTowerClass_rot hξ hr.two_le h ⟨φ.symm m, φ.injective ?_⟩
  rw [map_nsmul, φ.apply_symm_apply, hm, nsmul_eq_mul]

/-- **The degree of an equivariant map modulo the order.**  If a map `f` of the sphere carries
the rotation `(ζ, ζ ^ q)` to the `k`-th power of `(ζ, ζ ^ q')` and multiplies the third homology
by `D`, then `D q ≡ k ^ 2 q'` modulo `p`. -/
theorem modEq_of_intertwining {ζ : Circle} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (hp : 0 < p)
    {q q' D : ℤ}
    (f : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1, sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))
    (k : ℕ) (hf : ∀ x, f (rot ζ (ζ ^ q) x) = (rot ζ (ζ ^ q') ^ k) (f x))
    (hD : ∀ c, (HomologicalComplex.homologyMap (singularChainMap ℤ f) 3).hom c = D • c) :
    D * q ≡ (k : ℤ) ^ 2 * q' [ZMOD p] := by
  have := pathConnectedSpace
  have h1 := subsingleton_homology_one
  have h2 := subsingleton_homology_two
  obtain ⟨φ⟩ := nonempty_homology_three_linearEquiv
  have hζp : ζ ^ p = 1 := hζ.pow_eq_one
  have hT : ∀ m : ℤ, rot ζ (ζ ^ m) ^ p = 1 := fun m => rot_pow_eq_one hζp (zpow_pow_eq_one hζp m)
  obtain ⟨a₁, ha₁⟩ := exists_isTowerClass (rot_pow_eq_one hζp hζp) h1 h2
  have hcl : ∀ m : ℤ, IsTowerClass (rot ζ (ζ ^ m)) p (m • a₁) := by
    intro m
    have h3 := ha₁.map (powerMap m) (fun x => powerMap_rot m ζ ζ x) (rot_pow_eq_one hζp hζp)
    rwa [homologyMap_powerMap] at h3
  have hfq := (hcl q).map f hf (hT q)
  rw [hD] at hfq
  have hTk : (rot ζ (ζ ^ q') ^ k) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hT, one_pow]
  obtain ⟨b, hb⟩ := ((hcl q').pow (hT q') k).exists_eq_add_nsmul hTk h1 h2
    (fun i c => by rw [← pow_mul]; exact homologyMap_rot_pow _ _ _ c) hfq
  have h3 := congrArg φ hb
  simp only [map_add, map_zsmul, map_nsmul, smul_eq_mul, nsmul_eq_mul] at h3
  have h4 : (p : ℤ) ∣ ((k : ℤ) ^ 2 * q' - D * q) * φ a₁ := ⟨-φ b, by push_cast at h3 ⊢; linarith⟩
  exact Int.modEq_iff_dvd.2
    ((isCoprime_of_isTowerClass_rot hζ hp ha₁ φ).dvd_of_dvd_mul_right h4)

end Manifold3.ComplexSphere

end
