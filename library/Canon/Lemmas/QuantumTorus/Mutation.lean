import Canon.Lemmas.QuantumTorus.DilogRatio
import Canon.Lemmas.QuantumTorus.Ore

/-!
# Quantum mutation of an algebra with a twisted basis

Let `T` be an algebra over a commutative ring `K` with a basis `b` indexed by a lattice `L` such that
`b u * b v = c u v • b (u + v)` and `b 0 = 1` (a quantum torus), and let `ι : T →ₐ[K] D` be an
injective algebra map into a division ring. Fix `v : L`, a unit `q` and an additive map
`s : L →+ ℤ` with `b k * b v = q ^ (2 * s k) • (b v * b k)`. The *mutation* in the direction `v`
is the algebra map `T → D` that sends `b k` to `F_(s k) (x) * ι (b k)`, where `x = ι (b v)` and
`F_s` is the finite dilogarithm ratio `Skein.dilogRatio`. Formally it is conjugation by the
quantum dilogarithm of `x`. It is injective as soon as some additive functional on `L` is positive
on `v`.

Composed with a monomial isomorphism this is the coordinate change of Chekhov and Fock attached to
a diagonal exchange, and, on the lattice of balanced exponents, its square root version of Hiatt.
-/

namespace TwistedBasis

variable {K T L : Type*} [CommRing K] [Ring T] [Algebra K T] [AddCommGroup L]

/-- The linear map determined on a twisted basis by a family `f` that multiplies like the basis
is multiplicative. -/
theorem constr_mul (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) {A : Type*} [Ring A] [Algebra K A]
    (f : L → A) (hf : ∀ u v, f u * f v = c u v • f (u + v)) (x y : T) :
    b.constr K f (x * y) = b.constr K f x * b.constr K f y := by
  have h : (LinearMap.mul K T).compr₂ (b.constr K f) =
      (LinearMap.mul K A).compl₁₂ (b.constr K f) (b.constr K f) := by
    refine b.ext fun u => b.ext fun v => ?_
    simp [hc, hf, Module.Basis.constr_basis]
  have h2 := DFunLike.congr_fun (DFunLike.congr_fun h x) y
  simpa using h2

/-- The algebra map out of an algebra with a twisted basis determined by a family `f` that
multiplies like the basis. -/
noncomputable def lift (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (h1 : b 0 = 1) {A : Type*} [Ring A] [Algebra K A]
    (f : L → A) (hf : ∀ u v, f u * f v = c u v • f (u + v)) (hf1 : f 0 = 1) : T →ₐ[K] A :=
  AlgHom.ofLinearMap (b.constr K f) (by rw [← h1, Module.Basis.constr_basis, hf1])
    (constr_mul b c hc f hf)

/-- `lift` sends the basis vector `b u` to `f u`. -/
theorem lift_basis (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (h1 : b 0 = 1) {A : Type*} [Ring A] [Algebra K A]
    (f : L → A) (hf : ∀ u v, f u * f v = c u v • f (u + v)) (hf1 : f 0 = 1) (u : L) :
    lift b c hc h1 f hf hf1 (b u) = f u := by
  rw [lift, AlgHom.ofLinearMap_apply, Module.Basis.constr_basis]

section Mutation

variable {D : Type*} [DivisionRing D] [Algebra K D]

/-- The factors `1 + q ^ (2 a + 1) x` at the image `x` of a basis vector `b v`, `v ≠ 0`, under
an injective algebra map do not vanish. -/
theorem dilogFactor_ne_zero (b : Module.Basis L K T) (h1 : b 0 = 1) {ι : T →ₐ[K] D}
    (hι : Function.Injective ι) (q : Kˣ) {v : L} (hv : v ≠ 0) (a : ℤ) :
    Skein.dilogFactor q (ι (b v)) a ≠ 0 := by
  rw [← Skein.map_dilogFactor, Ne, map_eq_zero_iff ι hι]
  intro h
  have h2 := congrArg (fun z => b.repr z 0) h
  simp [Skein.dilogFactor, ← h1, hv] at h2
  have h3 := congrArg (algebraMap K D) h2
  rw [map_one, map_zero] at h3
  exact one_ne_zero h3

/-- The mutation in the direction `v`: the algebra map `T → D` sending the basis vector `b k` to
`F_(s k) (ι (b v)) * ι (b k)`. -/
noncomputable def mutationHom (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (h1 : b 0 = 1) (ι : T →ₐ[K] D) (q : Kˣ) (v : L)
    (s : L →+ ℤ) (hs : ∀ k, b k * b v = ((q ^ (2 * s k) : Kˣ) : K) • (b v * b k))
    (hx : ∀ a : ℤ, Skein.dilogFactor q (ι (b v)) a ≠ 0) : T →ₐ[K] D :=
  lift b c hc h1 (fun k => Skein.dilogRatio q (ι (b v)) (s k) * ι (b k))
    (fun u w => by
      have h : ι (b u) * ι (b v) = (((q ^ (2 * s u) : Kˣ) : K) • ι (b v)) * ι (b u) := by
        rw [← map_mul, hs, map_smul, map_mul, smul_mul_assoc]
      rw [mul_assoc, ← mul_assoc (ι (b u)), ← mul_assoc,
        Skein.dilogRatio_mul_mul_dilogRatio hx h, mul_assoc, ← map_mul, hc, map_smul,
        mul_smul_comm, ← map_add s])
    (by rw [map_zero, Skein.dilogRatio_zero, one_mul, h1, map_one])

/-- The mutation sends `b k` to `F_(s k) (ι (b v)) * ι (b k)`. -/
theorem mutationHom_basis (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (h1 : b 0 = 1) (ι : T →ₐ[K] D) (q : Kˣ) (v : L)
    (s : L →+ ℤ) (hs : ∀ k, b k * b v = ((q ^ (2 * s k) : Kˣ) : K) • (b v * b k))
    (hx : ∀ a : ℤ, Skein.dilogFactor q (ι (b v)) a ≠ 0) (k : L) :
    mutationHom b c hc h1 ι q v s hs hx (b k) =
      Skein.dilogRatio q (ι (b v)) (s k) * ι (b k) :=
  lift_basis b c hc h1 _ _ _ k

/-- Multiplying on the left by `b v`, with `ℓ v > 0`, raises the degree for an additive
functional `ℓ`: if `z` has no coordinates of degree below `m`, then `b v * z` has none of degree
at most `m`. -/
theorem repr_basis_mul_eq_zero (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (ℓ : L →+ ℤ) {v : L} (hℓ : 0 < ℓ v) {m : ℤ}
    {z : T} (hz : ∀ w, ℓ w < m → b.repr z w = 0) {w : L} (hw : ℓ w ≤ m) :
    b.repr (b v * z) w = 0 := by
  classical
  rw [repr_mul_apply b c hc]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun w' hw' => ?_
  rw [if_neg]
  intro h
  have hu' : u = v := by
    by_contra hne
    rw [Finsupp.mem_support_iff, Module.Basis.repr_self, Finsupp.single_apply,
      if_neg (fun h' => hne h'.symm)] at hu
    exact hu rfl
  have hw'' : m ≤ ℓ w' := by
    by_contra hlt
    exact (Finsupp.mem_support_iff.mp hw') (hz w' (not_le.mp hlt))
  have : ℓ w = ℓ v + ℓ w' := by rw [← h, hu', map_add]
  linarith

/-- Multiplying on the left by a product of factors `1 + r' • b v`, with `ℓ v > 0`, does not
change the coordinates of lowest degree: if `z` has no coordinates of degree below `m`, then
`dilogPoly q (r • b v) n * z` and `z` have the same coordinates of degree at most `m`. -/
theorem repr_dilogPoly_mul (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (ℓ : L →+ ℤ) {v : L} (hℓ : 0 < ℓ v) (q : Kˣ)
    (r : K) (n : ℕ) : ∀ (m : ℤ) (z : T), (∀ w, ℓ w < m → b.repr z w = 0) →
      ∀ w, ℓ w ≤ m → b.repr (Skein.dilogPoly q (r • b v) n * z) w = b.repr z w := by
  induction n with
  | zero =>
    intro m z _ w _
    rw [Skein.dilogPoly_zero, one_mul]
  | succ n ih =>
    intro m z hz w hw
    have h1 : Skein.dilogFactor q (r • b v) n * z =
        z + (((q ^ (2 * (n : ℤ) + 1) : Kˣ) : K) * r) • (b v * z) := by
      rw [Skein.dilogFactor, add_mul, one_mul, smul_smul, smul_mul_assoc]
    have h2 : ∀ w', ℓ w' < m + 1 →
        b.repr ((((q ^ (2 * (n : ℤ) + 1) : Kˣ) : K) * r) • (b v * z)) w' = 0 := by
      intro w' hw'
      rw [map_smul, Finsupp.smul_apply,
        repr_basis_mul_eq_zero b c hc ℓ hℓ hz (Int.lt_add_one_iff.mp hw'), smul_zero]
    rw [Skein.dilogPoly_succ, mul_assoc, h1, mul_add, map_add, Finsupp.add_apply,
      ih m z hz w hw, ih (m + 1) _ h2 w (by linarith), h2 w (by linarith), add_zero]

/-- The mutation is injective, provided `ι` is injective and some additive functional `ℓ` on the
lattice is positive on `v`. -/
theorem mutationHom_injective (b : Module.Basis L K T) (c : L → L → K)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (h1 : b 0 = 1) (ι : T →ₐ[K] D) (q : Kˣ) (v : L)
    (s : L →+ ℤ) (hs : ∀ k, b k * b v = ((q ^ (2 * s k) : Kˣ) : K) • (b v * b k))
    (hx : ∀ a : ℤ, Skein.dilogFactor q (ι (b v)) a ≠ 0) (hι : Function.Injective ι)
    (ℓ : L →+ ℤ) (hℓ : 0 < ℓ v) :
    Function.Injective (mutationHom b c hc h1 ι q v s hs hx) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  have hS : (b.repr P).support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h
    exact hP0 (b.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨k₀, hk₀, hmin⟩ := (b.repr P).support.exists_min_image (fun k => ℓ k) hS
  set N : ℕ := (b.repr P).support.sup fun k => (s k).natAbs with hN
  have hNs : ∀ k ∈ (b.repr P).support, 0 ≤ s k + N := by
    intro k hk
    have h : (s k).natAbs ≤ N := Finset.le_sup (f := fun k => (s k).natAbs) hk
    have h' : -((s k).natAbs : ℤ) ≤ s k := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le (s k)
    have h'' : ((s k).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h
    linarith
  set r : K := ((q ^ (2 * (-(N : ℤ))) : Kˣ) : K) with hr
  set Q : T := ∑ k ∈ (b.repr P).support,
    b.repr P k • (Skein.dilogPoly q (r • b v) (s k + N).toNat * b k) with hQ
  have key : ∀ k ∈ (b.repr P).support, Skein.dilogRatio q (ι (b v)) (s k) =
      Skein.dilogRatio q (ι (b v)) (-(N : ℤ)) *
        ι (Skein.dilogPoly q (r • b v) (s k + N).toNat) := by
    intro k hk
    rw [Skein.map_dilogPoly, map_smul, ← Skein.dilogRatio_natCast,
      Int.toNat_of_nonneg (hNs k hk), hr, ← Skein.dilogRatio_add hx]
    congr 1
    ring
  have hPsum : P = ∑ k ∈ (b.repr P).support, b.repr P k • b k := by
    conv_lhs => rw [← b.linearCombination_repr P]
    rfl
  have hνP : mutationHom b c hc h1 ι q v s hs hx P =
      Skein.dilogRatio q (ι (b v)) (-(N : ℤ)) * ι Q := by
    conv_lhs => rw [hPsum]
    rw [map_sum, hQ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [map_smul, mutationHom_basis, key k hk, map_smul, map_mul, mul_smul_comm, mul_assoc]
  rw [hνP] at hP
  have hQ0 : Q = 0 := by
    rcases mul_eq_zero.mp hP with h | h
    · exact absurd h (Skein.dilogRatio_ne_zero hx _)
    · exact hι (h.trans (map_zero ι).symm)
  have hcoord : b.repr Q k₀ = b.repr P k₀ := by
    rw [hQ, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single k₀]
    · rw [map_smul, Finsupp.smul_apply,
        repr_dilogPoly_mul b c hc ℓ hℓ q r _ (ℓ k₀) (b k₀) (fun w hw => by
          rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
          rintro rfl
          exact lt_irrefl _ hw) k₀ le_rfl,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro k hk hne
      rw [map_smul, Finsupp.smul_apply,
        repr_dilogPoly_mul b c hc ℓ hℓ q r _ (ℓ k) (b k) (fun w hw => by
          rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg]
          rintro rfl
          exact lt_irrefl _ hw) k₀ (hmin k hk),
        Module.Basis.repr_self, Finsupp.single_apply, if_neg hne, smul_zero]
    · intro h
      exact absurd hk₀ h
  rw [hQ0, map_zero, Finsupp.zero_apply] at hcoord
  exact (Finsupp.mem_support_iff.mp hk₀) hcoord.symm

end Mutation

end TwistedBasis
