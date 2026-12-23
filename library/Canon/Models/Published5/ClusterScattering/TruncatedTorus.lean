import Canon.Lemmas.Skein.QuantumTorus
import Canon.Published5.ClusterScattering.TruncatedTorus

/-!
# The truncated quantum torus: basis and universal property

The monomials `X ^ n` of degree at most `N` form a basis of the truncated quantum torus of an
exchange matrix; they multiply by `X ^ a * X ^ b = q ^ {a, b} • X ^ (a + b)`, and the monomials of
greater degree vanish.  Algebra maps out of it are families that satisfy these rules.
-/

open Skein

namespace Published5.Scattering

variable {ι : Type*} {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] {q : kˣ}

/-- The exponent `{a, b}` of `q` in the product of the monomials `X ^ a` and `X ^ b`. -/
def monomialForm (B : Matrix ι ex ℤ) (a b : ex →₀ ℕ) : ℤ :=
  exchangeForm B (fun j => a j) fun j => b j

/-- The exponent is additive in the first vector. -/
theorem monomialForm_add_left (a a' b : ex →₀ ℕ) :
    monomialForm B (a + a') b = monomialForm B a b + monomialForm B a' b := by
  have h : (fun j => ((a + a') j : ℤ)) = (fun j => (a j : ℤ)) + fun j => (a' j : ℤ) := by
    funext j
    simp
  rw [monomialForm, h, map_add, AddMonoidHom.add_apply]
  rfl

/-- The exponent is additive in the second vector. -/
theorem monomialForm_add_right (a b b' : ex →₀ ℕ) :
    monomialForm B a (b + b') = monomialForm B a b + monomialForm B a b' := by
  have h : (fun j => ((b + b') j : ℤ)) = (fun j => (b j : ℤ)) + fun j => (b' j : ℤ) := by
    funext j
    simp
  rw [monomialForm, h, map_add]
  rfl

/-- The product of two monomials. -/
theorem torusMonomial_mul (a b : ex →₀ ℕ) : torusMonomial B q a * torusMonomial B q b =
    ((q ^ monomialForm B a b : kˣ) : k) • torusMonomial B q (a + b) := by
  have h : (fun j => ((a + b) j : ℤ)) = (fun j => (a j : ℤ)) + fun j => (b j : ℤ) := by
    funext j
    simp
  rw [torusMonomial, torusMonomial, torusMonomial, QuantumTorus.e_mul_e, h]
  rfl

/-- The monomial of exponent `0` is `1`. -/
theorem torusMonomial_zero : torusMonomial B q 0 = 1 := by
  have h : (fun j => ((0 : ex →₀ ℕ) j : ℤ)) = 0 := by
    funext j
    simp
  rw [torusMonomial, h, QuantumTorus.e_zero]

/-- The monomial `X ^ n` in the subalgebra of the elements without negative exponents. -/
noncomputable def polyMonomial (B : Matrix ι ex ℤ) (q : kˣ) (n : ex →₀ ℕ) :
    Algebra.adjoin k (Set.range (torusMonomial B q)) :=
  ⟨torusMonomial B q n, Algebra.subset_adjoin ⟨n, rfl⟩⟩

/-- The product of two monomials without negative exponents. -/
theorem polyMonomial_mul (a b : ex →₀ ℕ) : polyMonomial B q a * polyMonomial B q b =
    ((q ^ monomialForm B a b : kˣ) : k) • polyMonomial B q (a + b) :=
  Subtype.ext (torusMonomial_mul a b)

/-- The monomial of exponent `0` is `1`. -/
theorem polyMonomial_zero : polyMonomial B q 0 = 1 :=
  Subtype.ext torusMonomial_zero

/-- The monomials without negative exponents span the subalgebra that they generate. -/
theorem span_polyMonomial : Submodule.span k (Set.range (polyMonomial B q)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    exact Submodule.subset_span ⟨n, rfl⟩
  | algebraMap r =>
    have h : (⟨algebraMap k _ r, algebraMap_mem _ r⟩ :
        Algebra.adjoin k (Set.range (torusMonomial B q))) = r • polyMonomial B q 0 := by
      rw [polyMonomial_zero, ← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    have key : ∀ u ∈ Submodule.span k (Set.range (polyMonomial B q)),
        ∀ v ∈ Submodule.span k (Set.range (polyMonomial B q)),
          u * v ∈ Submodule.span k (Set.range (polyMonomial B q)) := by
      intro u hu v hv
      induction hu, hv using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [polyMonomial_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, rfl⟩)
      | zero_left y hy => rw [zero_mul]; exact Submodule.zero_mem _
      | zero_right x hx => rw [mul_zero]; exact Submodule.zero_mem _
      | add_left x y z hx hy hz h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
      | add_right x y z hx hy hz h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      | smul_left r x y hx hy h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
      | smul_right r x y hx hy h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
    exact key _ ihx _ ihy

/-- The monomials without negative exponents are linearly independent. -/
theorem linearIndependent_polyMonomial : LinearIndependent k (polyMonomial B q) := by
  refine LinearIndependent.of_comp (Subalgebra.val _).toLinearMap ?_
  refine (QuantumTorus.linearIndependent_e (q := q) (ω := exchangeForm B)).comp
    (fun n : ex →₀ ℕ => fun j => (n j : ℤ)) fun a b h => Finsupp.ext fun j => ?_
  exact Nat.cast_injective (R := ℤ) (congrFun h j)

/-- The basis of the monomials without negative exponents. -/
noncomputable def polyBasis (B : Matrix ι ex ℤ) (q : kˣ) :
    Module.Basis (ex →₀ ℕ) k (Algebra.adjoin k (Set.range (torusMonomial B q))) :=
  Module.Basis.mk linearIndependent_polyMonomial span_polyMonomial.ge

/-- The vectors of `polyBasis` are the monomials. -/
theorem polyBasis_apply (n : ex →₀ ℕ) : polyBasis B q n = polyMonomial B q n := by
  simp [polyBasis]

section Lift

variable {C : Type*} [Ring C] [Algebra k C]

/-- A family of elements of an algebra that multiply like the monomials gives an algebra map from
the subalgebra of the elements without negative exponents. -/
noncomputable def polyLift (f : (ex →₀ ℕ) → C)
    (hmul : ∀ a b, f a * f b = ((q ^ monomialForm B a b : kˣ) : k) • f (a + b)) (hone : f 0 = 1) :
    Algebra.adjoin k (Set.range (torusMonomial B q)) →ₐ[k] C :=
  AlgHom.ofLinearMap ((polyBasis B q).constr k f)
    (by rw [← polyMonomial_zero, ← polyBasis_apply, Module.Basis.constr_basis, hone])
    fun x y => by
      have h : (LinearMap.mul k _).compr₂ ((polyBasis B q).constr k f) =
          (LinearMap.mul k C).compl₁₂ ((polyBasis B q).constr k f)
            ((polyBasis B q).constr k f) := by
        refine (polyBasis B q).ext fun a => (polyBasis B q).ext fun b => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply,
          Module.Basis.constr_basis, hmul]
        rw [polyBasis_apply, polyBasis_apply, polyMonomial_mul, map_smul, ← polyBasis_apply,
          Module.Basis.constr_basis]
      exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

/-- The map `polyLift f` on the monomials. -/
theorem polyLift_apply (f : (ex →₀ ℕ) → C)
    (hmul : ∀ a b, f a * f b = ((q ^ monomialForm B a b : kˣ) : k) • f (a + b)) (hone : f 0 = 1)
    (n : ex →₀ ℕ) : polyLift f hmul hone (polyMonomial B q n) = f n := by
  rw [← polyBasis_apply]
  exact (polyBasis B q).constr_basis k f n

end Lift

namespace TruncatedTorus

variable {N : ℕ}

/-- The monomial `X ^ n` of the truncated quantum torus. -/
noncomputable def monomial (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) (n : ex →₀ ℕ) :
    TruncatedTorus B q N :=
  RingQuot.mkAlgHom k _ (polyMonomial B q n)

/-- The product of two monomials. -/
theorem monomial_mul (a b : ex →₀ ℕ) : monomial B q N a * monomial B q N b =
    ((q ^ monomialForm B a b : kˣ) : k) • monomial B q N (a + b) := by
  rw [monomial, monomial, monomial, ← map_mul, polyMonomial_mul, map_smul]

/-- The monomial of exponent `0` is `1`. -/
theorem monomial_zero : monomial B q N 0 = 1 := by
  rw [monomial, polyMonomial_zero, map_one]

/-- A monomial of degree greater than `N` is zero. -/
theorem monomial_eq_zero {n : ex →₀ ℕ} (hn : N < n.degree) : monomial B q N n = 0 := by
  rw [monomial, ← map_zero (RingQuot.mkAlgHom k _)]
  exact RingQuot.mkAlgHom_rel k ⟨⟨n, hn, rfl⟩, rfl⟩

section Lift

variable {C : Type*} [Ring C] [Algebra k C]

/-- The universal property of the truncated quantum torus. -/
noncomputable def lift (f : (ex →₀ ℕ) → C)
    (hmul : ∀ a b, f a * f b = ((q ^ monomialForm B a b : kˣ) : k) • f (a + b)) (hone : f 0 = 1)
    (hzero : ∀ n, N < n.degree → f n = 0) : TruncatedTorus B q N →ₐ[k] C :=
  RingQuot.liftAlgHom k ⟨polyLift f hmul hone, by
    rintro x _ ⟨⟨n, hn, hx⟩, rfl⟩
    have hx' : x = polyMonomial B q n := Subtype.ext hx
    rw [hx', polyLift_apply, hzero n hn, map_zero]⟩

/-- The map `lift f` on the monomials. -/
theorem lift_monomial (f : (ex →₀ ℕ) → C)
    (hmul : ∀ a b, f a * f b = ((q ^ monomialForm B a b : kˣ) : k) • f (a + b)) (hone : f 0 = 1)
    (hzero : ∀ n, N < n.degree → f n = 0) (n : ex →₀ ℕ) :
    lift f hmul hone hzero (monomial B q N n) = f n := by
  rw [lift, monomial, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact polyLift_apply f hmul hone n

end Lift

/-- The monomials of degree at most `N` span the truncated quantum torus. -/
theorem span_monomial : Submodule.span k
    (Set.range fun n : {n : ex →₀ ℕ // n.degree ≤ N} => monomial B q N n) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  have hy : y ∈ Submodule.span k (Set.range (polyMonomial B q)) := by
    rw [span_polyMonomial]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    by_cases hn : n.degree ≤ N
    · exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    · change monomial B q N n ∈ _
      rw [monomial_eq_zero (not_le.1 hn)]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- The operator by which the monomial `X ^ a` acts on the sums of monomials of degree at most
`N`. -/
noncomputable def regOp (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) (a : ex →₀ ℕ) :
    Module.End k ({n : ex →₀ ℕ // n.degree ≤ N} →₀ k) :=
  Finsupp.linearCombination k fun b => if h : (a + b).degree ≤ N then
    Finsupp.single ⟨a + b, h⟩ ((q ^ monomialForm B a b : kˣ) : k) else 0

/-- The value of `regOp` on a basis vector. -/
theorem regOp_single (a : ex →₀ ℕ) (b : {n : ex →₀ ℕ // n.degree ≤ N}) :
    regOp B q N a (Finsupp.single b 1) = if h : (a + b).degree ≤ N then
      Finsupp.single ⟨a + b, h⟩ ((q ^ monomialForm B a b : kˣ) : k) else 0 := by
  rw [regOp, Finsupp.linearCombination_single, one_smul]

/-- The operators `regOp a` multiply like the monomials. -/
theorem regOp_mul (a b : ex →₀ ℕ) : regOp B q N a * regOp B q N b =
    ((q ^ monomialForm B a b : kˣ) : k) • regOp B q N (a + b) := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.mul_apply,
    LinearMap.smul_apply,
    regOp_single]
  by_cases h : (b + c).degree ≤ N
  · rw [dif_pos h, ← mul_one ((q ^ monomialForm B b c : kˣ) : k), ← smul_eq_mul,
      ← Finsupp.smul_single, map_smul, regOp_single]
    by_cases h' : (a + b + c).degree ≤ N
    · rw [dif_pos h', dif_pos (by rwa [← add_assoc]), Finsupp.smul_single, Finsupp.smul_single,
        smul_eq_mul, smul_eq_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
        monomialForm_add_left, monomialForm_add_right]
      congr 1
      · exact Subtype.ext (add_assoc a b c).symm
      · congr 2
        ring
    · rw [dif_neg h', dif_neg (by rwa [← add_assoc]), smul_zero, smul_zero]
  · have h' : ¬ (a + b + c).degree ≤ N := fun h' => h (le_trans (by
      rw [add_assoc, map_add Finsupp.degree a]
      exact Nat.le_add_left _ _) h')
    rw [dif_neg h, dif_neg h', map_zero, smul_zero]

/-- The operator of the monomial `1` is the identity. -/
theorem regOp_zero : regOp B q N 0 = 1 := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  have h0 : monomialForm B 0 c = 0 := by
    have h := monomialForm_add_left (B := B) 0 0 (c : ex →₀ ℕ)
    rw [add_zero] at h
    omega
  have hc : (0 + c : ex →₀ ℕ).degree ≤ N := by
    rw [zero_add]
    exact c.2
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Module.End.one_apply, regOp_single,
    dif_pos hc, h0, zpow_zero, Units.val_one]
  congr 1
  exact Subtype.ext (zero_add _)

/-- The operators of the monomials of degree greater than `N` vanish. -/
theorem regOp_eq_zero {n : ex →₀ ℕ} (hn : N < n.degree) : regOp B q N n = 0 := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  have h : ¬ (n + c).degree ≤ N := by
    rw [map_add]
    omega
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, regOp_single, dif_neg h,
    LinearMap.zero_apply]

/-- The regular representation of the truncated quantum torus. -/
noncomputable def regRep (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) :
    TruncatedTorus B q N →ₐ[k] Module.End k ({n : ex →₀ ℕ // n.degree ≤ N} →₀ k) :=
  lift (regOp B q N) regOp_mul regOp_zero fun _ => regOp_eq_zero

/-- The monomials of degree at most `N` are linearly independent. -/
theorem linearIndependent_monomial : LinearIndependent k
    fun n : {n : ex →₀ ℕ // n.degree ≤ N} => monomial B q N n := by
  have h0 : (0 : ex →₀ ℕ).degree ≤ N := by simp
  refine LinearIndependent.of_comp ((LinearMap.applyₗ (Finsupp.single ⟨0, h0⟩ (1 : k))).comp
    (regRep B q N).toLinearMap) ?_
  have h : ((LinearMap.applyₗ
      (Finsupp.single (⟨0, h0⟩ : {n : ex →₀ ℕ // n.degree ≤ N}) (1 : k))).comp
      (regRep B q N).toLinearMap : _ → _) ∘ (fun n : {n : ex →₀ ℕ // n.degree ≤ N} =>
        monomial B q N n) = fun n => Finsupp.single n (1 : k) := by
    funext n
    have hn : (n + 0 : ex →₀ ℕ).degree ≤ N := by
      rw [add_zero]
      exact n.2
    have hz : monomialForm B n 0 = 0 := by
      have h := monomialForm_add_right (B := B) (n : ex →₀ ℕ) 0 0
      rw [add_zero] at h
      omega
    simp only [Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.applyₗ_apply_apply, regRep, lift_monomial, regOp_single, dif_pos hn, hz, zpow_zero,
      Units.val_one]
    congr 1
    exact Subtype.ext (add_zero _)
  rw [h]
  exact Finsupp.linearIndependent_single_one k _

/-- **The basis of the truncated quantum torus**: the monomials of degree at most `N`. -/
noncomputable def basis (B : Matrix ι ex ℤ) (q : kˣ) (N : ℕ) :
    Module.Basis {n : ex →₀ ℕ // n.degree ≤ N} k (TruncatedTorus B q N) :=
  Module.Basis.mk linearIndependent_monomial span_monomial.ge

/-- The vectors of `basis` are the monomials of degree at most `N`. -/
theorem basis_apply (n : {n : ex →₀ ℕ // n.degree ≤ N}) :
    basis B q N n = monomial B q N n := by
  simp [basis]

end TruncatedTorus

end Published5.Scattering
