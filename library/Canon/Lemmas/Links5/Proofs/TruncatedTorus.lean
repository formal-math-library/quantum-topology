import Canon.Lemmas.Cluster.Scattering.TruncSeries
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published5.ClusterScattering.TruncatedTorus

/-!
# The truncated quantum torus

The quotient `Published5.Scattering.TruncatedTorus` of the positive part of the quantum torus is
the ring `Cluster.Trunc` of series in the degrees at most `N`.

## Main statements

* `Published5.Scattering.exists_truncatedTorus_ringEquiv`: the isomorphism, which keeps the
  coefficients.
-/

open Matrix Finset

namespace Published5.Scattering

open Skein Cluster

variable {ι : Type*} {ex : Finset ι}

/-- The form of the exchange matrix on two degrees is their pairing. -/
theorem exchangeForm_natCast [Fintype ι] (B : Matrix ι ex ℤ) (a b : ex →₀ ℕ) :
    exchangeForm B (fun j => a j) (fun j => b j) = degreePairing B a b := by
  rw [degreePairing, wallHeight, dotProduct_wallNormal_eq]
  rfl

/-- The product of two monomials. -/
theorem torusMonomial_mul_eq [Fintype ι] {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ)
    (a b : ex →₀ ℕ) : torusMonomial B q a * torusMonomial B q b =
      ((q ^ degreePairing B a b : kˣ) : k) • torusMonomial B q (a + b) := by
  rw [torusMonomial, torusMonomial, QuantumTorus.e_mul_e, exchangeForm_natCast]
  congr 2

/-- The unit is the monomial of degree zero. -/
theorem torusMonomial_zero_eq {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ) :
    torusMonomial B q 0 = 1 :=
  QuantumTorus.e_zero

/-- The coefficient of an element of the quantum torus at a degree. -/
noncomputable def degreeCoeff {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ)
    (n : ex →₀ ℕ) : QuantumTorus k q (exchangeForm B) →ₗ[k] k :=
  Finsupp.lapply (fun j => (n j : ℤ)) ∘ₗ QuantumTorus.coeff q (exchangeForm B)

/-- The coefficients of a monomial. -/
theorem degreeCoeff_torusMonomial {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ)
    [DecidableEq (ex →₀ ℕ)] (n a : ex →₀ ℕ) :
    degreeCoeff B q n (torusMonomial B q a) = if n = a then 1 else 0 := by
  classical
  rw [degreeCoeff, LinearMap.comp_apply, torusMonomial, QuantumTorus.coeff_e, Finsupp.lapply_apply,
    Finsupp.single_apply]
  refine if_congr ⟨fun h => Finsupp.ext fun j => ?_, fun h => by rw [h]⟩ rfl rfl
  exact_mod_cast (congrFun h j).symm

variable [Fintype ι]

/-- The positive part of the quantum torus is spanned by the monomials. -/
theorem toSubmodule_adjoin_torusMonomial {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ) :
    Subalgebra.toSubmodule (Algebra.adjoin k (Set.range (torusMonomial B q))) =
      Submodule.span k (Set.range (torusMonomial B q)) := by
  refine le_antisymm ?_ (Algebra.span_le_adjoin k _)
  let A := (Submodule.span k (Set.range (torusMonomial B q))).toSubalgebra
    (Submodule.subset_span ⟨0, torusMonomial_zero_eq B q⟩) fun x y hx hy => by
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_le.2 ?_ h
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      change torusMonomial B q a * torusMonomial B q b ∈ _
      rw [torusMonomial_mul_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact (Algebra.adjoin_le Submodule.subset_span :
    Algebra.adjoin k (Set.range (torusMonomial B q)) ≤ A)

variable [DecidableEq ι]

/-- The coefficients of a product in the positive part. -/
theorem degreeCoeff_mul {k : Type*} [CommRing k] (B : Matrix ι ex ℤ) (q : kˣ)
    {x y : QuantumTorus k q (exchangeForm B)}
    (hx : x ∈ Algebra.adjoin k (Set.range (torusMonomial B q)))
    (hy : y ∈ Algebra.adjoin k (Set.range (torusMonomial B q))) (n : ex →₀ ℕ) :
    degreeCoeff B q n (x * y) = ∑ p ∈ antidiagonal n,
      ((q ^ degreePairing B p.1 p.2 : kˣ) : k) * degreeCoeff B q p.1 x * degreeCoeff B q p.2 y := by
  classical
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_torusMonomial] at hx hy
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x x' _ _ ih ih' =>
    rw [add_mul, map_add, ih, ih', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [map_add]; ring
  | smul c x _ ih =>
    rw [smul_mul_assoc, map_smul, ih, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]; ring
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ ih ih' =>
      rw [mul_add, map_add, ih, ih', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [map_add]; ring
    | smul c y _ ih =>
      rw [mul_smul_comm, map_smul, ih, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]; ring
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [torusMonomial_mul_eq, map_smul, degreeCoeff_torusMonomial, smul_eq_mul]
      simp only [degreeCoeff_torusMonomial]
      by_cases h : n = a + b
      · rw [if_pos h, Finset.sum_eq_single (a, b)]
        · simp
        · rintro p - hne
          by_cases h1 : p.1 = a
          · rw [if_neg fun h2 => hne (Prod.ext h1 h2), mul_zero]
          · rw [if_neg h1, mul_zero, zero_mul]
        · exact fun h' => absurd (mem_antidiagonal.2 h.symm) h'
      · rw [if_neg h, mul_zero, Finset.sum_eq_zero]
        intro p hp
        by_cases h1 : p.1 = a
        · rw [if_neg fun h2 : p.2 = b => h (by rw [← mem_antidiagonal.1 hp, h1, h2]), mul_zero]
        · rw [if_neg h1, mul_zero, zero_mul]

variable {K : Type*} [Field K] (B : Matrix ι ex ℤ) (q : Kˣ) (N : ℕ)

/-- The series of the coefficients in the degrees at most `N` of an element of the positive
part. -/
noncomputable def truncation :
    Algebra.adjoin K (Set.range (torusMonomial B q)) →+* Trunc B q N where
  toFun x := Trunc.mk' fun n => degreeCoeff B q n x
  map_zero' := Trunc.ext_of_le fun n hn => by
    rw [Trunc.coeff_mk' _ hn]
    exact map_zero _
  map_add' x y := Trunc.ext_of_le fun n hn => by
    rw [Trunc.coeff_add, Trunc.coeff_mk' _ hn, Trunc.coeff_mk' _ hn, Trunc.coeff_mk' _ hn]
    exact map_add _ _ _
  map_one' := Trunc.ext_of_le fun n hn => by
    classical
    rw [Trunc.coeff_mk' _ hn, Trunc.coeff_one]
    exact (congrArg _ (torusMonomial_zero_eq B q).symm).trans (degreeCoeff_torusMonomial B q n 0)
  map_mul' x y := Trunc.ext_of_le fun n hn => by
    rw [Trunc.coeff_mk' _ hn, Trunc.coeff_mul _ _ hn]
    refine (degreeCoeff_mul B q x.2 y.2 n).trans (Finset.sum_congr rfl fun p hp => ?_)
    obtain ⟨h1, h2⟩ := Trunc.degree_le_of_mem_antidiagonal hp
    rw [Trunc.coeff_mk' _ (h1.trans hn), Trunc.coeff_mk' _ (h2.trans hn)]

variable {B q N}

/-- The coefficients of a truncation. -/
theorem coeff_truncation (x : Algebra.adjoin K (Set.range (torusMonomial B q))) {n : ex →₀ ℕ}
    (hn : n.degree ≤ N) : (truncation B q N x).coeff n = degreeCoeff B q n x :=
  Trunc.coeff_mk' _ hn

variable (B q) in
/-- A monomial as an element of the positive part. -/
noncomputable def positiveMonomial (n : ex →₀ ℕ) :
    Algebra.adjoin K (Set.range (torusMonomial B q)) :=
  ⟨torusMonomial B q n, Algebra.subset_adjoin ⟨n, rfl⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The coefficients of a combination of monomials. -/
theorem degreeCoeff_sum_positiveMonomial (c : (ex →₀ ℕ) →₀ K) (n : ex →₀ ℕ) :
    degreeCoeff B q n (c.sum fun n a => a • positiveMonomial B q n :
      Algebra.adjoin K (Set.range (torusMonomial B q))) = c n := by
  classical
  have h : ((c.sum fun n a => a • positiveMonomial B q n :
      Algebra.adjoin K (Set.range (torusMonomial B q))) : QuantumTorus K q (exchangeForm B)) =
      c.sum fun n a => a • torusMonomial B q n :=
    map_finsuppSum (Algebra.adjoin K (Set.range (torusMonomial B q))).val c
      fun n a => a • positiveMonomial B q n
  rw [h, map_finsuppSum]
  simp only [map_smul, degreeCoeff_torusMonomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum, Finset.sum_ite_eq c.support n fun i => c i]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

omit [DecidableEq ι] in
/-- An element of the positive part is a combination of monomials. -/
theorem exists_eq_sum_positiveMonomial (x : Algebra.adjoin K (Set.range (torusMonomial B q))) :
    ∃ c : (ex →₀ ℕ) →₀ K, x = c.sum fun n a => a • positiveMonomial B q n := by
  have hx := x.2
  rw [← Subalgebra.mem_toSubmodule, toSubmodule_adjoin_torusMonomial,
    Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, hc⟩ := hx
  refine ⟨c, Subtype.ext (hc.symm.trans ?_)⟩
  exact (map_finsuppSum (Algebra.adjoin K (Set.range (torusMonomial B q))).val c
    fun n a => a • positiveMonomial B q n).symm

/-- **The truncated quantum torus is the ring of series in the degrees at most `N`**: the class of
an element of the positive part of the quantum torus is the series of its coefficients. -/
theorem exists_truncatedTorus_ringEquiv : ∃ e : TruncatedTorus B q N ≃+* Trunc B q N,
    ∀ (x : Algebra.adjoin K (Set.range (torusMonomial B q))) (n : ex →₀ ℕ), n.degree ≤ N →
      (e (RingQuot.mkRingHom _ x)).coeff n = degreeCoeff B q n x := by
  classical
  let f : TruncatedTorus B q N →+* Trunc B q N := RingQuot.lift ⟨truncation B q N, by
    rintro x y ⟨⟨a, ha, hx⟩, rfl⟩
    rw [map_zero]
    refine Trunc.ext_of_le fun n hn => ?_
    rw [coeff_truncation x hn, hx, degreeCoeff_torusMonomial, if_neg, Trunc.coeff_zero]
    rintro rfl
    omega⟩
  have hf : ∀ x, f (RingQuot.mkRingHom _ x) = truncation B q N x := fun x =>
    RingQuot.lift_mkRingHom_apply _ _ _
  refine ⟨RingEquiv.ofBijective f ⟨?_, fun g => ?_⟩, fun x n hn => ?_⟩
  · refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkRingHom_surjective _ z
    obtain ⟨c, rfl⟩ := exists_eq_sum_positiveMonomial x
    rw [map_finsuppSum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rcases le_or_gt n.degree N with hn | hn
    · have h := coeff_truncation (N := N) (c.sum fun n a => a • positiveMonomial B q n) hn
      rw [← hf, hz, Trunc.coeff_zero, degreeCoeff_sum_positiveMonomial] at h
      simp only [← h, zero_smul, map_zero]
    · simp only [Algebra.smul_def, map_mul]
      rw [RingQuot.mkRingHom_rel (x := positiveMonomial B q n) ⟨⟨n, hn, rfl⟩, rfl⟩, map_zero,
        mul_zero]
  · have hfin : (Function.support g.coeff).Finite :=
      (Finsupp.finite_of_degree_le N).subset fun n hn => by
        by_contra h
        exact hn (g.eq_zero_of_lt n (not_le.1 h))
    refine ⟨RingQuot.mkRingHom _ ((Finsupp.ofSupportFinite g.coeff hfin).sum
      fun n a => a • positiveMonomial B q n), (hf _).trans (Trunc.ext_of_le fun n hn => ?_)⟩
    rw [coeff_truncation _ hn, degreeCoeff_sum_positiveMonomial]
    rfl
  · exact (congrArg (fun g : Trunc B q N => g.coeff n) (hf x)).trans (coeff_truncation x hn)

end Published5.Scattering
