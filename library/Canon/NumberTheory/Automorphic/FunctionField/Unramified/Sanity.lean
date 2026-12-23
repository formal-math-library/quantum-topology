import Canon.NumberTheory.Automorphic.FunctionField.Unramified

open Matrix Matrix.GeneralLinearGroup Filter FunctionField

noncomputable section

universe u

namespace UnramifiedSanity

/-- The permutation matrix `[[0, 1], [1, 0]]` (determinant `-1`). -/
def swapGL (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- `diag(2, 1) ∈ GL_2(ℝ)`. -/
def diagTwoGL : GL (Fin 2) ℝ :=
  ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The reflection `(w, 1)`, `w = [[0, 1], [1, 0]] ∈ O(2) \ SO(2)`, lies in `K`. -/
theorem swap_mem_maximalCompactSubgroup :
    (swapGL ℝ, 1) ∈ Rat.AdelicGL2.maximalCompactSubgroup :=
  ⟨by
    rw [mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply],
    (Rat.AdelicGL2.maximalCompactSubgroup.one_mem).2⟩

/-- `(diag(2, 1), 1)` is not in `K`: `diag(2, 1)` is not orthogonal. -/
theorem diagTwo_not_mem_maximalCompactSubgroup :
    (diagTwoGL, 1) ∉ Rat.AdelicGL2.maximalCompactSubgroup := by
  intro h
  have := congrFun (congrFun (mem_unitaryGroup_iff.1 h.1) 0) 0
  norm_num [diagTwoGL, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at this

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

/-- The lower unipotent `[[1, 0], [1, 1]]` over a commutative ring. -/
def lowerUnipotentGL (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The prime `(2)` of `ℤ`. -/
def primeTwo : IsDedekindDomain.HeightOneSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩

/-- `N = 1`: `K_0(1) = ∏_p GL_2(ℤ_p)`, the finite part of `K`. -/
theorem levelSubgroup_one :
    Rat.AdelicGL2.levelSubgroup 1 =
      Rat.AdelicGL2.maximalCompactSubgroup.map (MonoidHom.snd _ _) := by
  have h1 : Units.mk0 (((1 : ℕ+) : ℕ) : ℚ) (by exact_mod_cast (1 : ℕ+).ne_zero) = 1 :=
    Units.ext (by simp)
  rw [Rat.AdelicGL2.levelSubgroup, h1, map_one, map_one, map_one]
  exact inf_of_le_left fun g hg => hg

/-- `[[1, 0], [1, 1]] ∈ ∏_p GL_2(ℤ_p)` is not in `K_0(2)`: its lower-left entry is not even. -/
theorem lowerUnipotent_not_mem_levelSubgroup_two :
    lowerUnipotentGL 𝔸f ∉ Rat.AdelicGL2.levelSubgroup 2 := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha, hg⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 h)
  have hd : ∀ t : 𝔸fˣ, ((fundamentalCocharacter 𝔸f 2 1 t : GL (Fin 2) 𝔸f) :
      Matrix (Fin 2) (Fin 2) 𝔸f) = diagonal ![(t : 𝔸f), 1] := fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fundamentalCocharacter]
  have e := congrArg (fun x : GL (Fin 2) 𝔸f => (x : Matrix (Fin 2) (Fin 2) 𝔸f) 1 0 primeTwo) hg
  simp only [MonoidHom.coe_snd, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul,
    ← map_inv, hd] at e
  simp [Matrix.mul_apply, diagonal, lowerUnipotentGL] at e
  have hint := (ha.2 1 0 primeTwo).1
  rw [e] at hint
  have h2 : primeTwo.intValuation 2 < 1 :=
    (primeTwo.intValuation_lt_one_iff_mem 2).2 (Ideal.mem_span_singleton_self 2)
  have h20 : primeTwo.intValuation 2 ≠ 0 := primeTwo.intValuation_ne_zero 2 two_ne_zero
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers] at hint
  have key := (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := ℚ)
    (v := primeTwo) (2⁻¹ : ℚ)).symm.trans_le hint
  rw [map_inv₀,
    show primeTwo.valuation ℚ 2 = primeTwo.intValuation 2 by
      simpa using primeTwo.valuation_of_algebraMap (K := ℚ) (2 : ℤ),
    inv_le_one₀ (zero_lt_iff.2 h20)] at key
  exact absurd h2 (not_lt.2 key)

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- `n_p = 0` gives `K'_p = GL_2(ℤ_p)` (unramified primes). -/
theorem padicGammaZero_zero :
    padicGammaZero p 0 = (PadicInt.subring p).generalLinearGroup (Fin 2) := by
  ext g; simp [padicGammaZero]

/-- `[[1, 0], [1, 1]] ∈ GL_2(ℤ_p)` is not in `Γ₀(p)`: its lower-left entry is not `≡ 0 mod p`. -/
theorem lowerUnipotent_not_mem_padicGammaZero_one :
    (⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩ :
      GL (Fin 2) ℚ_[p]) ∉ padicGammaZero p 1 := by
  rintro ⟨-, h⟩
  obtain ⟨g', hg'⟩ := (Subgroup.mem_comap).1 h
  have hd : ∀ t : ℚ_[p]ˣ, ((fundamentalCocharacter ℚ_[p] 2 1 t : GL (Fin 2) ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℚ_[p]) = diagonal ![(t : ℚ_[p]), 1] := fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fundamentalCocharacter]
  have e := congrArg (fun x : GL (Fin 2) ℚ_[p] => (x : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 0) hg'
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Units.val_mul, ← map_inv, hd] at e
  rw [GeneralLinearGroup.map_apply] at e
  simp [Matrix.mul_apply, diagonal] at e
  have this : ‖((g' 1 0 : PadicInt.subring p) : ℚ_[p])‖ ≤ 1 := (g' 1 0).2
  rw [e, norm_inv, Padic.norm_p] at this
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [inv_inv] at this
  linarith

/-- The trivial representation of `GL_2(ℚ_p)` has `n_p = 0`. -/
theorem conductorExponentGL2_trivial :
    (Representation.trivial ℚ (GL (Fin 2) ℚ_[p]) ℚ).conductorExponentGL2 p = 0 := by
  refine Nat.sInf_eq_zero.2 (Or.inl ?_)
  refine (Submodule.ne_bot_iff _).2 ⟨1, ?_, one_ne_zero⟩
  exact (Representation.mem_invariants _ _).2 fun _ => rfl

/-- A nonzero `Γ₀(p^m)`-fixed vector gives `n_p ≤ m`. -/
theorem conductorExponentGL2_le {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ (GL (Fin 2) ℚ_[p]) V) (m : ℕ) (v : V) (hv : v ≠ 0)
    (hfix : ∀ g ∈ padicGammaZero p m, ρ g v = v) : ρ.conductorExponentGL2 p ≤ m :=
  Nat.sInf_le ((Submodule.ne_bot_iff _).2
    ⟨v, (Representation.mem_invariants _ _).2 fun g => hfix g g.2, hv⟩)

/-- If some `Γ₀(p^m)` fixes a nonzero vector, then `Γ₀(p^{n_p})` does (`n_p` is attained). -/
theorem sphericalVectors_conductorExponentGL2_ne_bot {V : Type*} [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ (GL (Fin 2) ℚ_[p]) V)
    (h : ∃ m, ρ.sphericalVectors (padicGammaZero p m) ≠ ⊥) :
    ρ.sphericalVectors (padicGammaZero p (ρ.conductorExponentGL2 p)) ≠ ⊥ :=
  Nat.sInf_mem h

end Padic

section FunctionField

variable {k F : Type u} [Field k] [Field F] [Algebra k F] (E : Type u) [Field E] (n : ℕ)

/-- Every `g` is good at the empty set of points. -/
theorem goodAt_empty : goodAt k F n ∅ = Set.univ := by
  ext g; simp [goodAt]

/-- The identity is good at every `Y`. -/
theorem one_mem_goodAt (Y : Finset (Place k F)) : 1 ∈ goodAt k F n Y := fun y _ =>
  ⟨1, 1, ⟨by rw [Units.val_one]; exact blockTriangular_one, fun i => by simp⟩, one_mem _,
    by rw [map_one, one_mul]⟩

/-- If `det g_y` is not a unit of `O_y` at some `y ∈ Y`, then `g` is not good at `Y`
(`det(u κ) = det κ ∈ O_y^×` for `u ∈ N(K_y)`). -/
theorem not_mem_goodAt_of_det {Y : Finset (Place k F)} {y : Place k F} (hy : y ∈ Y)
    (g : GL (Fin n) (AdeleRing k F))
    (hg : Valued.v ((y.localGL n g : Matrix (Fin n) (Fin n) y.Completion).det) ≠ 1) :
    g ∉ goodAt k F n Y := by
  intro h
  obtain ⟨u, κ, ⟨hu, hu1⟩, ⟨κ', rfl⟩, e⟩ := h y hy
  apply hg
  rw [e, Units.val_mul, det_mul, det_of_isUpperTriangular hu, Finset.prod_eq_one fun i _ => hu1 i,
    one_mul]
  have hdet : ((map y.integers.subtype κ' : GL (Fin n) y.Completion) :
      Matrix (Fin n) (Fin n) y.Completion).det = ((κ' : Matrix (Fin n) (Fin n) y.integers).det :
        y.Completion) := by
    rw [show ((map y.integers.subtype κ' : GL (Fin n) y.Completion) :
      Matrix (Fin n) (Fin n) y.Completion) = y.integers.subtype.mapMatrix κ' from rfl,
      ← RingHom.map_det]; rfl
  rw [hdet]
  have hu' : IsUnit (κ' : Matrix (Fin n) (Fin n) y.integers).det := by
    rw [← GeneralLinearGroup.val_det_apply]; exact (GeneralLinearGroup.det κ').isUnit
  exact (Valuation.integer.integers _).one_of_isUnit hu'

/-- The identity is unitriangular. -/
theorem isUnitriangular_one {R : Type*} [CommRing R] {m : ℕ} :
    IsUnitriangular (1 : GL (Fin m) R) :=
  ⟨by rw [Units.val_one]; exact blockTriangular_one, fun i => by simp⟩

/-- Unitriangular matrices are closed under products. -/
theorem isUnitriangular_mul {R : Type*} [CommRing R] {m : ℕ} {u v : GL (Fin m) R}
    (hu : IsUnitriangular u) (hv : IsUnitriangular v) : IsUnitriangular (u * v) := by
  refine ⟨by rw [Units.val_mul]; exact hu.1.mul hv.1, fun i => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, hu.2 i, hv.2 i, one_mul]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hv.1 h, mul_zero]
  · simp

/-- Ring homomorphisms (e.g. `g ↦ g_y`) preserve unitriangularity. -/
theorem isUnitriangular_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} (f : R →+* S)
    {u : GL (Fin m) R} (hu : IsUnitriangular u) : IsUnitriangular (map f u) :=
  ⟨fun i j h => by rw [GeneralLinearGroup.map_apply, hu.1 h, map_zero],
    fun i => by rw [GeneralLinearGroup.map_apply, hu.2 i, map_one]⟩

/-- A unitriangular matrix has determinant `1`. -/
theorem det_of_isUnitriangular {R : Type*} [CommRing R] {m : ℕ} {u : GL (Fin m) R}
    (hu : IsUnitriangular u) : (u : Matrix (Fin m) (Fin m) R).det = 1 := by
  rw [det_of_isUpperTriangular hu.1, Finset.prod_eq_one fun i _ => hu.2 i]

/-- The upper unipotent `[[1, a], [0, 1]]` over a commutative ring. -/
def upperUnipotentGL {R : Type*} [CommRing R] (a : R) : GL (Fin 2) R :=
  ⟨!![1, a; 0, 1], !![1, -a; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The upper unipotent `[[1, a], [0, 1]]` is unitriangular (for `a ≠ 0` not the identity). -/
theorem isUnitriangular_upperUnipotentGL {R : Type*} [CommRing R] (a : R) :
    IsUnitriangular (upperUnipotentGL a) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all [upperUnipotentGL]
  · fin_cases i <;> simp [upperUnipotentGL]

/-- A `g` whose components `g_y`, `y ∈ Y`, are unitriangular is good at `Y` (`κ = 1`). -/
theorem mem_goodAt_of_isUnitriangular {Y : Finset (Place k F)} (g : GL (Fin n) (AdeleRing k F))
    (hg : ∀ y ∈ Y, IsUnitriangular (y.localGL n g)) : g ∈ goodAt k F n Y :=
  fun y hy => ⟨y.localGL n g, 1, hg y hy, one_mem _, (mul_one _).symm⟩

/-- `det κ` is a unit of `O_y` for `κ ∈ GL_n(O_y)`. -/
theorem valuation_det_of_mem {y : Place k F} {κ : GL (Fin n) y.Completion}
    (hκ : κ ∈ y.integers.generalLinearGroup (Fin n)) :
    Valued.v ((κ : Matrix (Fin n) (Fin n) y.Completion).det) = 1 := by
  obtain ⟨κ', rfl⟩ := hκ
  have hdet : ((map y.integers.subtype κ' : GL (Fin n) y.Completion) :
      Matrix (Fin n) (Fin n) y.Completion).det = ((κ' : Matrix (Fin n) (Fin n) y.integers).det :
        y.Completion) := by
    rw [show ((map y.integers.subtype κ' : GL (Fin n) y.Completion) :
      Matrix (Fin n) (Fin n) y.Completion) = y.integers.subtype.mapMatrix κ' from rfl,
      ← RingHom.map_det]; rfl
  rw [hdet]
  have hu' : IsUnit (κ' : Matrix (Fin n) (Fin n) y.integers).det := by
    rw [← GeneralLinearGroup.val_det_apply]; exact (GeneralLinearGroup.det κ').isUnit
  exact (Valuation.integer.integers _).one_of_isUnit hu'

/-- The local components of `κ ∈ GL_n(O)` lie in `GL_n(O_y)`. -/
theorem localGL_mem_of_mem_integralAdelicGL {κ : GL (Fin n) (AdeleRing k F)}
    (hκ : κ ∈ integralAdelicGL k F n) (y : Place k F) :
    y.localGL n κ ∈ y.integers.generalLinearGroup (Fin n) := by
  obtain ⟨κ', rfl⟩ := hκ
  exact ⟨map (((RestrictedProduct.evalRingHom _ y).comp (integralAdeles k F).subtype).codRestrict
    y.integers fun a =>
    (show ∀ x : Place k F, (a : AdeleRing k F) x ∈ x.integers from a.2) y) κ', by ext i j; rfl⟩

/-- `GL_n(O)` is cut out by the local components: `g ∈ GL_n(O)` iff `g_x ∈ GL_n(O_x)` for all
`x`. -/
theorem mem_integralAdelicGL_iff (g : GL (Fin n) (AdeleRing k F)) :
    g ∈ integralAdelicGL k F n ↔
      ∀ x : Place k F, x.localGL n g ∈ x.integers.generalLinearGroup (Fin n) := by
  refine ⟨fun h x => localGL_mem_of_mem_integralAdelicGL n h x, fun h => ?_⟩
  have hent : ∀ h' : GL (Fin n) (AdeleRing k F),
      (∀ x : Place k F, x.localGL n h' ∈ x.integers.generalLinearGroup (Fin n)) →
        ∀ i j, (h' : Matrix (Fin n) (Fin n) (AdeleRing k F)) i j ∈ integralAdeles k F :=
    fun h' hh i j x => by
      obtain ⟨κ, hκ⟩ := hh x
      have e := congrArg (fun m : GL (Fin n) x.Completion => (m : Matrix _ _ x.Completion) i j) hκ
      rw [← show (x.localGL n h' : Matrix _ _ x.Completion) i j = h' i j x from rfl, ← e]
      exact (κ i j).2
  have hinv : ∀ x : Place k F, x.localGL n g⁻¹ ∈ x.integers.generalLinearGroup (Fin n) :=
    fun x => by rw [map_inv]; exact inv_mem (h x)
  let A : Matrix (Fin n) (Fin n) (integralAdeles k F) := Matrix.of fun i j => ⟨_, hent g h i j⟩
  let B : Matrix (Fin n) (Fin n) (integralAdeles k F) :=
    Matrix.of fun i j => ⟨_, hent g⁻¹ hinv i j⟩
  have hinj : Function.Injective ((integralAdeles k F).subtype.mapMatrix :
      Matrix (Fin n) (Fin n) (integralAdeles k F) → Matrix (Fin n) (Fin n) (AdeleRing k F)) :=
    Matrix.map_injective Subtype.val_injective
  have hA : (integralAdeles k F).subtype.mapMatrix A = g := by ext i j; rfl
  have hB : (integralAdeles k F).subtype.mapMatrix B = (g⁻¹ : GL (Fin n) (AdeleRing k F)) := by
    ext i j; rfl
  refine ⟨⟨A, B, hinj ?_, hinj ?_⟩, ?_⟩
  · rw [map_mul, map_one, hA, hB, Units.mul_inv]
  · rw [map_mul, map_one, hA, hB, Units.inv_mul]
  · ext i j; rfl

/-- `1 ∈ N(K)`. -/
theorem one_mem_rationalUnipotent : (1 : GL (Fin n) (AdeleRing k F)) ∈ rationalUnipotent k F n :=
  ⟨⟨1, fun i j x => by
    rw [Units.val_one, Matrix.one_apply, Matrix.one_apply]; split_ifs
    exacts [(UniformSpace.Completion.coe_one _).symm, UniformSpace.Completion.coe_zero.symm]⟩,
    isUnitriangular_one⟩

/-- The rational Weyl element `[[0, 1], [1, 0]] ∈ GL_2(K)` is not in `N(K)`. -/
theorem swap_not_mem_rationalUnipotent [Nontrivial (AdeleRing k F)] :
    swapGL (AdeleRing k F) ∉ rationalUnipotent k F 2 := by
  rintro ⟨-, hb, -⟩
  have h := hb (show id (0 : Fin 2) < id 1 by decide)
  simp [swapGL] at h

/-- Every class of `N(K)\G(A)/G(O)` is good at the empty set. -/
theorem doubleQuotientGoodAt_empty : doubleQuotientGoodAt k F n ∅ = Set.univ := by
  refine Set.eq_univ_of_forall fun q => Quotient.inductionOn q fun g => ⟨g, ?_, rfl⟩
  rw [goodAt_empty]; trivial

/-- If `det g_y` is not a unit of `O_y` at some `y ∈ Y`, the class of `g` in `N(K)\G(A)/G(O)` is not
good at `Y` (`det(γ g κ)_y = det g_y · det κ_y` for `γ ∈ N(K)`, `κ ∈ G(O)`). -/
theorem mk_not_mem_doubleQuotientGoodAt_of_det {Y : Finset (Place k F)} {y : Place k F}
    (hy : y ∈ Y) (g : GL (Fin n) (AdeleRing k F))
    (hg : Valued.v ((y.localGL n g : Matrix (Fin n) (Fin n) y.Completion).det) ≠ 1) :
    Quotient.mk (DoubleCoset.setoid _ _) g ∉ doubleQuotientGoodAt k F n Y := by
  rintro ⟨g', hg', he⟩
  have hself : g ∈ DoubleCoset.doubleCoset g (rationalUnipotent k F n)
      (integralAdelicGL k F n : Set (GL (Fin n) (AdeleRing k F))) :=
    DoubleCoset.mem_doubleCoset.2 ⟨1, one_mem_rationalUnipotent n, 1, one_mem _, by simp⟩
  have hEq : DoubleCoset.doubleCoset g' (rationalUnipotent k F n)
      (integralAdelicGL k F n : Set (GL (Fin n) (AdeleRing k F))) =
      DoubleCoset.doubleCoset g (rationalUnipotent k F n) (integralAdelicGL k F n : Set _) :=
    Quotient.exact he
  rw [← hEq] at hself
  obtain ⟨γ, hγ, κ, hκ, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hself
  apply hg
  have h' : Valued.v ((y.localGL n g' : Matrix (Fin n) (Fin n) y.Completion).det) = 1 := by
    by_contra h; exact not_mem_goodAt_of_det n hy g' h hg'
  have h1 : ((y.localGL n γ : GL (Fin n) y.Completion) :
      Matrix (Fin n) (Fin n) y.Completion).det = 1 :=
    det_of_isUnitriangular (isUnitriangular_map _ hγ.2)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, det_mul, det_mul, h1, one_mul, map_mul, h',
    valuation_det_of_mem n (localGL_mem_of_mem_integralAdelicGL n hκ y), one_mul]

/-- The class of `1` lies in the cover at every `Y`. -/
theorem mk_one_mem_doubleQuotientGoodAtCover (Y : Finset (Place k F)) :
    Quotient.mk (DoubleCoset.setoid _ _) 1 ∈ doubleQuotientGoodAtCover k F n Y :=
  ⟨1, fun y _ => by rw [map_one]; exact isUnitriangular_one, rfl⟩

/-- If `g_y` is not unitriangular at some `y ∈ Y`, the class of `g` is not in the cover
(`(γ g κ)_y = γ_y g_y` when `κ_y = 1`). -/
theorem mk_not_mem_doubleQuotientGoodAtCover {Y : Finset (Place k F)} {y : Place k F}
    (hy : y ∈ Y) (g : GL (Fin n) (AdeleRing k F)) (hg : ¬ IsUnitriangular (y.localGL n g)) :
    Quotient.mk (DoubleCoset.setoid _ _) g ∉ doubleQuotientGoodAtCover k F n Y := by
  rintro ⟨g', hg', he⟩
  have hself : g ∈ DoubleCoset.doubleCoset g (rationalUnipotent k F n)
      {κ | κ ∈ integralAdelicGL k F n ∧ ∀ y ∈ Y, y.localGL n κ = 1} :=
    DoubleCoset.mem_doubleCoset.2
      ⟨1, one_mem_rationalUnipotent n, 1, ⟨one_mem _, fun y _ => map_one _⟩, by simp⟩
  have hEq : DoubleCoset.doubleCoset g' (rationalUnipotent k F n)
      {κ | κ ∈ integralAdelicGL k F n ∧ ∀ y ∈ Y, y.localGL n κ = 1} =
      DoubleCoset.doubleCoset g (rationalUnipotent k F n)
        {κ | κ ∈ integralAdelicGL k F n ∧ ∀ y ∈ Y, y.localGL n κ = 1} :=
    Quotient.exact he
  rw [← hEq] at hself
  obtain ⟨γ, hγ, κ, hκ, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hself
  apply hg
  rw [map_mul, map_mul, hκ.2 y hy, mul_one]
  exact isUnitriangular_mul (isUnitriangular_map _ hγ.2) (hg' y hy)

/-- The upper unipotent `[[1, 1], [0, 1]] ∈ GL_2(O_y)` lies in the Iwahori subgroup. -/
theorem upperUnipotent_mem_iwahori (y : Place k F) :
    map y.integers.subtype (⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩ :
      GL (Fin 2) y.integers) ∈ y.iwahori 2 := by
  refine ⟨_, fun i j hij => ?_, rfl⟩
  fin_cases i <;> fin_cases j <;> simp_all [GeneralLinearGroup.map_apply]

/-- The Weyl element `[[0, 1], [1, 0]] ∈ GL_2(O_y)` is not in the Iwahori subgroup
(`I_y ≠ GL_2(O_y)`: `Bun_{G,y}` is not `Bun_G`). -/
theorem swap_not_mem_iwahori (y : Place k F) :
    map y.integers.subtype (swapGL y.integers) ∉ y.iwahori 2 := by
  rintro ⟨h, hb, he⟩
  have e := congrArg
    (fun x : GL (Fin 2) y.Completion => (x : Matrix (Fin 2) (Fin 2) y.Completion) 1 0) he
  simp only [GeneralLinearGroup.map_apply, Subring.coe_subtype] at e
  have h10 : h 1 0 = 1 := Subtype.ext (by simpa [swapGL] using e)
  have hz : (map (IsLocalRing.residue y.integers) h :
      Matrix (Fin 2) (Fin 2) y.ResidueField) 1 0 = 0 :=
    hb (show id (0 : Fin 2) < id 1 by decide)
  rw [GeneralLinearGroup.map_apply, h10, map_one] at hz
  exact one_ne_zero hz

/-- A constant `c ∈ kˣ` as the scalar matrix `c • 1 ∈ GL_n(F)`. -/
def constScalarGL (c : kˣ) : GL (Fin n) F :=
  Units.map (scalar (Fin n) : F →+* Matrix (Fin n) (Fin n) F).toMonoidHom
    (Units.map (algebraMap k F).toMonoidHom c)

/-- `t ∈ Fˣ` as an element of `GL_1(F)`. -/
def unitGL1 (t : Fˣ) : GL (Fin 1) F :=
  Units.map (scalar (Fin 1) : F →+* Matrix (Fin 1) (Fin 1) F).toMonoidHom t

/-- The embedding `GL_n(F) → GL_n(K_y)` induced by `F → K_y`. -/
def toCompletionGL (y : Place k F) : GL (Fin n) F →* GL (Fin n) y.Completion :=
  map (UniformSpace.Completion.coeRingHom.comp (WithVal.equiv y.valuation).symm.toRingHom)

/-- Constant scalars `c • 1`, `c ∈ kˣ`, lie in `G_out = GL_n(O(X \ y))`. -/
theorem constScalarGL_mem_outsideGL (y : Place k F) (c : kˣ) :
    toCompletionGL n y (constScalarGL n c) ∈ y.outsideGL n := by
  refine Subgroup.mem_map.2 ⟨_, Subgroup.mem_iInf.2 fun x => Subgroup.mem_iInf.2 fun _ => ?_, rfl⟩
  let u : (x.1.toSubring)ˣ :=
    ⟨⟨algebraMap k F c, x.2.2 c⟩, ⟨algebraMap k F ↑c⁻¹, x.2.2 _⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩
  refine ⟨Units.map (scalar (Fin n) : _ →+* Matrix (Fin n) (Fin n) x.1.toSubring).toMonoidHom u, ?_⟩
  ext i j
  simp [constScalarGL, u, GeneralLinearGroup.map_apply, scalar_apply, diagonal_apply]
  split_ifs <;> rfl

/-- At `n = 1`, `t ∈ Fˣ` with a pole at some place `x ≠ y` (`t ∉ O_x`) is not in `G_out`. -/
theorem unitGL1_not_mem_outsideGL {y x : Place k F} (hxy : x ≠ y) (t : Fˣ) (ht : (t : F) ∉ x.1) :
    toCompletionGL 1 y (unitGL1 t) ∉ y.outsideGL 1 := by
  rintro ⟨γ, hγ, he⟩
  obtain ⟨γ', rfl⟩ := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hγ x) hxy
  have e := congrArg
    (fun g : GL (Fin 1) y.Completion => (g : Matrix (Fin 1) (Fin 1) y.Completion) 0 0) he
  simp only [toCompletionGL, GeneralLinearGroup.map_apply] at e
  have e' := RingHom.injective _ e
  apply ht
  rw [show (t : F) = (unitGL1 t : Matrix (Fin 1) (Fin 1) F) 0 0 by simp [unitGL1], ← e']
  exact (γ' 0 0).2

/-- Constant functions are automorphic. -/
theorem const_mem_automorphicFunctions (c : E) :
    (fun _ => c) ∈ automorphicFunctions (k := k) (F := F) E n := fun _ _ _ _ _ => rfl

/-- Automorphic functions are right `G(K)`-invariant (`Autom = Fun(G(O)\G(A)/G(K))`). -/
theorem automorphicFunctions_mul_rational {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : f ∈ automorphicFunctions E n) {γ : GL (Fin n) (AdeleRing k F)}
    (hγ : γ ∈ rationalAdelicGL k F n) (g : GL (Fin n) (AdeleRing k F)) : f (g * γ) = f g := by
  simpa using hf 1 (one_mem _) γ hγ g

/-- `Autom` excludes the indicator of `G(O)` once some rational `γ` is not integral. -/
theorem indicator_not_mem_automorphicFunctions {γ : GL (Fin n) (AdeleRing k F)}
    (hγ : γ ∈ rationalAdelicGL k F n) (hγ' : γ ∉ integralAdelicGL k F n) :
    (integralAdelicGL k F n : Set (GL (Fin n) (AdeleRing k F))).indicator 1 ∉
      automorphicFunctions E n := by
  intro h
  have := h 1 (one_mem _) γ hγ 1
  simp [Set.indicator_of_notMem hγ'] at this

/-- `Autom` excludes the indicator of `G(K)` once some `κ ∈ G(O)` is not rational (left
`G(O)`-invariance). -/
theorem indicator_rational_not_mem_automorphicFunctions {κ : GL (Fin n) (AdeleRing k F)}
    (hκ : κ ∈ integralAdelicGL k F n) (hκ' : κ ∉ rationalAdelicGL k F n) :
    (rationalAdelicGL k F n).indicator 1 ∉ automorphicFunctions E n := by
  intro h
  have h1 : (1 : GL (Fin n) (AdeleRing k F)) ∈ rationalAdelicGL k F n :=
    (one_mem_rationalUnipotent n).1
  have := h κ hκ 1 h1 1
  simp [Set.indicator_of_notMem hκ', Set.indicator_of_mem h1] at this

variable {E n} {π : Submodule E (GL (Fin n) (AdeleRing k F) → E)}
  {V : Place k F → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module E (V x)]
  {ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x)} {e : ∀ x, V x}

/-- The pure tensors span the restricted tensor product. -/
theorem span_range_tprod :
    Submodule.span E (Set.range (RestrictedTensorProduct.tprod E e)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective (RestrictedTensorProduct.relations E e) z
  induction f using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero]; exact zero_mem _
  | add f g hf hg => rw [Submodule.Quotient.mk_add]; exact add_mem hf hg
  | single w c =>
    rw [← Finsupp.smul_single_one, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)

/-- The pure tensors `⊗_x w_x` span `π` (finite linear combinations, as in (1.9)). -/
theorem span_range_equiv_tprod (D : RestrictedTensorDecomposition E n π ρ e) :
    Submodule.span E (Set.range fun w => D.equiv (RestrictedTensorProduct.tprod E e w)) = ⊤ := by
  rw [show (Set.range fun w => D.equiv (RestrictedTensorProduct.tprod E e w)) =
      (D.equiv : RestrictedTensorProduct E V e →ₗ[E] π) ''
        Set.range (RestrictedTensorProduct.tprod E e) by rw [← Set.range_comp]; rfl,
    Submodule.span_image, span_range_tprod, Submodule.map_top, LinearEquiv.range]

/-- A decomposition of a nonzero `π` has a nonzero pure tensor. -/
theorem exists_equiv_tprod_ne_zero (D : RestrictedTensorDecomposition E n π ρ e) (hπ : π ≠ ⊥) :
    ∃ w, D.equiv (RestrictedTensorProduct.tprod E e w) ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hπ
  have hle : Submodule.span E (Set.range fun w => D.equiv (RestrictedTensorProduct.tprod E e w))
      ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; simp [hall w])
  have hmem : (⟨x, hx⟩ : π) ∈ (⊥ : Submodule E π) :=
    hle (by rw [span_range_equiv_tprod D]; trivial)
  exact hx0 (congrArg Subtype.val ((Submodule.mem_bot E).1 hmem))

/-- `f_π` is a vector of `π` (true of every decomposition; not a test). -/
theorem unramifiedFunction_mem (D : RestrictedTensorDecomposition E n π ρ e) :
    D.unramifiedFunction ∈ π :=
  (D.equiv _).2

/-- `f_π` is right invariant under every `g` whose local components fix every `e_x` (e.g.
`g ∈ GL_n(O)` when every `e_x` is spherical). -/
theorem unramifiedFunction_mul (D : RestrictedTensorDecomposition E n π ρ e)
    (g : GL (Fin n) (AdeleRing k F)) (hg : ∀ x, ρ x (x.localGL n g) (e x) = e x)
    (h : GL (Fin n) (AdeleRing k F)) : D.unramifiedFunction (h * g) = D.unramifiedFunction h :=
  (D.equivariant g _ _ (fun x => (hg x).symm) h).symm

/-- `w ↦ ∏_x w_x` on restricted tuples of lines `E` with `e_x = 1`. -/
def lineProd (E : Type*) [Field E] (ι : Type*) :
    RestrictedMultilinearMap E (fun _ : ι => (1 : E)) E where
  toFun w := ∏ᶠ x, w.1 x
  map_relation' w w₁ w₂ μ a b hagree hμ := by
    have hsplit : ∀ w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E)),
        ∏ᶠ x, w.1 x = w.1 μ * ∏ᶠ (x) (_ : x ≠ μ), w.1 x := fun w =>
      (mul_finprod_cond_ne μ (eventually_cofinite.1 w.2)).symm
    have h1 : ∏ᶠ (x) (_ : x ≠ μ), w.1 x = ∏ᶠ (x) (_ : x ≠ μ), w₁.1 x :=
      finprod_congr fun x => finprod_congr fun hx => (hagree x hx).1
    have h2 : ∏ᶠ (x) (_ : x ≠ μ), w₂.1 x = ∏ᶠ (x) (_ : x ≠ μ), w₁.1 x :=
      finprod_congr fun x => finprod_congr fun hx => (hagree x hx).2.symm.trans (hagree x hx).1
    rw [hsplit w, hsplit w₁, hsplit w₂, hμ, h1, h2]
    simp only [smul_eq_mul]
    ring

/-- `⊗_x 1 ≠ 0` in `⊗'_x E`. -/
theorem tprod_one_ne_zero (E : Type*) [Field E] (ι : Type*) :
    RestrictedTensorProduct.tprod E (fun _ : ι => (1 : E))
      ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩ ≠ 0 := by
  intro h
  have := congrArg (RestrictedTensorProduct.lift (lineProd E ι)) h
  rw [RestrictedTensorProduct.lift_tprod, map_zero] at this
  exact one_ne_zero (finprod_one.symm.trans this)

/-- Over a field, `⊗_x e_x ≠ 0` when every `e_x` is nonzero (functionals `φ_x` with
`φ_x(e_x) = 1` map it to `⊗_x 1`). -/
theorem tprod_ne_zero_of_forall_ne_zero (E : Type*) [Field E] {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module E (V i)] {e : ∀ i, V i} (he : ∀ i, e i ≠ 0) :
    RestrictedTensorProduct.tprod E e ⟨e, Eventually.of_forall fun _ => rfl⟩ ≠ 0 := by
  choose φ hφ using fun i => Module.Projective.exists_dual_eq_one E (he i)
  intro h
  have key : RestrictedTensorProduct.tprod E (fun _ : ι => (1 : E))
      ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩ = 0 := by
    have := congrArg (RestrictedTensorProduct.map (e' := fun _ : ι => (1 : E)) φ
      (Eventually.of_forall hφ)) h
    rw [map_zero, RestrictedTensorProduct.map, RestrictedTensorProduct.lift_tprod] at this
    refine (congrArg (RestrictedTensorProduct.tprod E (fun _ : ι => (1 : E)))
      (Subtype.ext (funext fun i => ?_))).trans this
    exact (hφ i).symm
  exact tprod_one_ne_zero E ι key

/-- If every `V_x` is nontrivial, `π ≠ ⊥`: `e_x ≠ 0` for almost all `x`, so `e_x` replaced by some
`v_x ≠ 0` at the finitely many other `x` gives a nonzero pure tensor. -/
theorem ne_bot_of_restrictedTensorDecomposition [∀ x, Nontrivial (V x)]
    (D : RestrictedTensorDecomposition E n π ρ e) : π ≠ ⊥ := by
  classical
  let w : ∀ x, V x := fun x => if e x = 0 then (exists_ne (0 : V x)).choose else e x
  have hw0 : ∀ x, w x ≠ 0 := fun x => by
    by_cases hx : e x = 0
    · simp only [w, if_pos hx]; exact (exists_ne (0 : V x)).choose_spec
    · simp only [w, if_neg hx]; exact hx
  have hwe : ∀ᶠ x in cofinite, w x = e x := D.spherical.mono fun x hx => if_neg hx.1
  choose φ hφ using fun x => Module.Projective.exists_dual_eq_one E (hw0 x)
  have hφe : ∀ᶠ x in cofinite, φ x (e x) = (fun _ : Place k F => (1 : E)) x :=
    hwe.mono fun x hx => hx ▸ hφ x
  intro hbot
  have h0 : RestrictedTensorProduct.tprod E e ⟨w, hwe⟩ = 0 :=
    D.equiv.injective (Subtype.ext (((Submodule.mem_bot E).1 (hbot ▸ (D.equiv _).2)).trans
      (congrArg Subtype.val (map_zero D.equiv).symm)))
  have h1 := congrArg (RestrictedTensorProduct.map φ hφe) h0
  rw [map_zero, RestrictedTensorProduct.map, RestrictedTensorProduct.lift_tprod] at h1
  refine tprod_one_ne_zero E (Place k F) ((congrArg (RestrictedTensorProduct.tprod E _)
    (Subtype.ext (funext fun x => ?_))).trans h1)
  exact (hφ x).symm

/-- The case `n = 1`: for `π` the line spanned by `χ = ∏_x χ_x` (unramified local characters),
`ρ_x g v = χ_x(g) v` and `e_x = 1`, `f_π` is a nonzero multiple of `χ`. -/
theorem unramifiedFunction_gl1 (χloc : ∀ x : Place k F, GL (Fin 1) x.Completion →* E)
    (hsph : ∀ x : Place k F, ∀ κ ∈ x.integers.generalLinearGroup (Fin 1), χloc x κ = 1)
    (χ : GL (Fin 1) (AdeleRing k F) → E) (hχ : ∀ g, χ g = ∏ᶠ x, χloc x (x.localGL 1 g))
    (ρ : ∀ x : Place k F, Representation E (GL (Fin 1) x.Completion) E)
    (hρ : ∀ x g v, ρ x g v = χloc x g * v)
    (D : RestrictedTensorDecomposition E 1 (Submodule.span E {χ}) ρ (fun _ => 1)) :
    ∃ c : E, c ≠ 0 ∧ D.unramifiedFunction = c • χ := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (unramifiedFunction_mem D)
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  rw [zero_smul] at hc
  exact tprod_one_ne_zero E (Place k F) (D.equiv.injective (Subtype.ext (by
    rw [map_zero]; exact hc.symm)))

/-- The tuple `(1)_x`, i.e. `⊗_x e_x`. -/
def oneTuple (E : Type*) [Field E] (ι : Type*) :
    RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E)) :=
  ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩

/-- In `⊗'_x E`, `⊗_x w_x = (∏_x w_x) • ⊗_x 1`. -/
theorem tprod_eq_smul (E : Type*) [Field E] (ι : Type*) :
    ∀ (S : Finset ι) (w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E))),
      (∀ x ∉ S, w.1 x = 1) → RestrictedTensorProduct.tprod E _ w =
        (∏ᶠ x, w.1 x) • RestrictedTensorProduct.tprod E _ (oneTuple E ι) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    have : w = oneTuple E ι := Subtype.ext (funext fun x => hw x (Finset.notMem_empty x))
    subst this
    rw [show ∏ᶠ x, (oneTuple E ι).1 x = 1 from finprod_one, one_smul]
  | insert μ S _ ih =>
    intro w hw
    have hsplit : ∀ w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E)),
        ∏ᶠ x, w.1 x = w.1 μ * ∏ᶠ (x) (_ : x ≠ μ), w.1 x := fun w =>
      (mul_finprod_cond_ne μ (eventually_cofinite.1 w.2)).symm
    let w₁ : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E)) :=
      ⟨Function.update w.1 μ 1, by
        filter_upwards [w.2, eventually_cofinite_ne μ] with x hx hxμ
        rw [Function.update_of_ne hxμ, hx]⟩
    have hw₁def : ∀ x, w₁.1 x = Function.update w.1 μ 1 x := fun _ => rfl
    have hw₁ : ∀ x ∉ S, w₁.1 x = 1 := fun x hx => by
      by_cases h : x = μ
      · subst h; rw [hw₁def]; exact Function.update_self _ _ _
      · rw [hw₁def, Function.update_of_ne h]
        exact hw x (by simp [h, hx])
    have hagree : ∀ x, x ≠ μ → w.1 x = w₁.1 x ∧ w.1 x = w₁.1 x := fun x hx =>
      ⟨by rw [hw₁def, Function.update_of_ne hx], by rw [hw₁def, Function.update_of_ne hx]⟩
    have hμ : w.1 μ = w.1 μ • w₁.1 μ + (0 : E) • w₁.1 μ := by
      rw [hw₁def, Function.update_self, zero_smul, add_zero, smul_eq_mul, mul_one]
    rw [(RestrictedTensorProduct.tprod E _).map_relation w w₁ w₁ μ (w.1 μ) 0 hagree hμ,
      zero_smul, add_zero, ih w₁ hw₁, smul_smul, hsplit w, hsplit w₁]
    congr 2
    rw [hw₁def, Function.update_self, one_mul]
    exact finprod_congr fun x => finprod_congr fun hx => (hagree x hx).1.symm

theorem tprod_eq_smul' (E : Type*) [Field E] (ι : Type*)
    (w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E))) :
    RestrictedTensorProduct.tprod E _ w =
      (∏ᶠ x, w.1 x) • RestrictedTensorProduct.tprod E _ (oneTuple E ι) := by
  classical
  have hfin : {x | ¬ w.1 x = 1}.Finite := eventually_cofinite.1 w.2
  exact tprod_eq_smul E ι hfin.toFinset w fun x hx => by
    by_contra h; exact hx (hfin.mem_toFinset.2 h)

/-- `⊗'_x E ≃ E`: `⊗_x w_x ↦ ∏_x w_x`, inverse `c ↦ c • ⊗_x 1`. -/
def lineEquiv (E : Type*) [Field E] (ι : Type*) :
    RestrictedTensorProduct E (fun _ : ι => E) (fun _ => 1) ≃ₗ[E] E :=
  LinearEquiv.ofLinear (RestrictedTensorProduct.lift (lineProd E ι))
    (LinearMap.toSpanSingleton E _ (RestrictedTensorProduct.tprod E _ (oneTuple E ι)))
    (LinearMap.ext_ring (by
      change RestrictedTensorProduct.lift (lineProd E ι)
        ((1 : E) • RestrictedTensorProduct.tprod E _ (oneTuple E ι)) = 1
      rw [one_smul, RestrictedTensorProduct.lift_tprod]
      exact finprod_one))
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun w => LinearMap.ext_ring (by
      change RestrictedTensorProduct.lift (lineProd E ι) (RestrictedTensorProduct.tprod E _ w) •
        RestrictedTensorProduct.tprod E _ (oneTuple E ι) = RestrictedTensorProduct.tprod E _ w
      rw [RestrictedTensorProduct.lift_tprod]
      exact (tprod_eq_smul' E ι w).symm)))

theorem lineEquiv_tprod (E : Type*) [Field E] (ι : Type*)
    (w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : E))) :
    lineEquiv E ι (RestrictedTensorProduct.tprod E _ w) = ∏ᶠ x, w.1 x :=
  RestrictedTensorProduct.lift_tprod _ w

/-- `ρ g v = χ(g) v`: a character acting on the line `E`. -/
def charRep {G : Type*} [Monoid G] (χ : G →* E) : Representation E G E :=
  ((Algebra.lmul E E).toRingHom : E →* Module.End E E).comp χ

theorem charRep_apply {G : Type*} [Monoid G] (χ : G →* E) (g : G) (v : E) :
    charRep χ g v = χ g * v :=
  rfl

/-- An idele `g ∈ GL_1(A)` has `g_x ∈ GL_1(O_x)` for almost all `x`. -/
theorem eventually_localGL_mem (g : GL (Fin 1) (AdeleRing k F)) :
    ∀ᶠ x in cofinite, (x : Place k F).localGL 1 g ∈ x.integers.generalLinearGroup (Fin 1) := by
  set a := (g : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0
  set b := ((g⁻¹ : GL (Fin 1) (AdeleRing k F)) : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0
  have hab : a * b = 1 := by
    have := congrArg (fun m : Matrix (Fin 1) (Fin 1) (AdeleRing k F) => m 0 0) g.mul_inv
    simpa only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] using this
  have hba : b * a = 1 := by rw [mul_comm, hab]
  filter_upwards [a.2, b.2] with x ha hb
  have hx : a x * b x = 1 := congrArg (fun c : AdeleRing k F => c x) hab
  have hx' : b x * a x = 1 := congrArg (fun c : AdeleRing k F => c x) hba
  refine ⟨⟨!![⟨_, ha⟩], !![⟨_, hb⟩], ?_, ?_⟩, ?_⟩
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    exact hx
  · ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.one_apply_eq]
    exact hx'
  · ext i j; fin_cases i; fin_cases j; rfl

/-- For unramified `χ_x`, `x ↦ χ_x(g_x)` is `1` for almost all `x`. -/
theorem finite_mulSupport_char (χloc : ∀ x : Place k F, GL (Fin 1) x.Completion →* E)
    (hχ : ∀ x : Place k F, ∀ κ ∈ x.integers.generalLinearGroup (Fin 1), χloc x κ = 1)
    (g : GL (Fin 1) (AdeleRing k F)) :
    (Function.mulSupport fun x : Place k F => χloc x (x.localGL 1 g)).Finite :=
  (eventually_cofinite.1 (eventually_localGL_mem g)).subset fun x hx h => hx (hχ x _ h)

/-- `χ = ∏_x χ_x` on `GL_1(A)` is nonzero (`χ(1) = 1`). -/
theorem globalWhittaker_char_ne_zero (χloc : ∀ x : Place k F, GL (Fin 1) x.Completion →* E) :
    globalWhittaker E 1 (fun x g => χloc x g) ≠ 0 := fun h => by
  have := congrFun h 1
  simp [globalWhittaker] at this

/-- The line spanned by an unramified character `χ = ∏_x χ_x` of `GL_1(A)` is `⊗'_x E` for the
local characters `ρ_x g v = χ_x(g) v` (not the identity when `χ_x ≠ 1`), `e_x = 1`, through
`⊗_x w_x ↦ (∏_x w_x) χ`. No automorphy is needed, so no product formula. -/
def characterDecomposition (χloc : ∀ x : Place k F, GL (Fin 1) x.Completion →* E)
    (hχ : ∀ x : Place k F, ∀ κ ∈ x.integers.generalLinearGroup (Fin 1), χloc x κ = 1) :
    RestrictedTensorDecomposition E 1 (Submodule.span E {globalWhittaker E 1 fun x g => χloc x g})
      (fun x => charRep (χloc x)) (fun _ => 1) where
  equiv := (lineEquiv E (Place k F)).trans
    (LinearEquiv.toSpanNonzeroSingleton E _ _ (globalWhittaker_char_ne_zero χloc))
  spherical := Eventually.of_forall fun x =>
    ⟨one_ne_zero, (Representation.mem_invariants _ _).2 fun κ => by
      change charRep (χloc x) (κ : GL (Fin 1) x.Completion) 1 = 1
      rw [charRep_apply, hχ x κ κ.2, mul_one]⟩
  equivariant g w w' hw h := by
    have hw' : ∏ᶠ x, w'.1 x = (∏ᶠ x, χloc x (x.localGL 1 g)) * ∏ᶠ x, w.1 x := by
      rw [← finprod_mul_distrib (finite_mulSupport_char χloc hχ g) (eventually_cofinite.1 w.2)]
      exact finprod_congr fun x => (hw x).trans (charRep_apply _ _ _)
    have hhg : globalWhittaker E 1 (fun x g => χloc x g) (h * g) =
        globalWhittaker E 1 (fun x g => χloc x g) h * ∏ᶠ x, χloc x (x.localGL 1 g) := by
      simp only [globalWhittaker, map_mul]
      exact finprod_mul_distrib (finite_mulSupport_char χloc hχ h)
        (finite_mulSupport_char χloc hχ g)
    simp only [LinearEquiv.trans_apply, lineEquiv_tprod, LinearEquiv.toSpanNonzeroSingleton_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hw', hhg]
    ring

/-- On the model, `f_π = χ` for the line of an unramified character. -/
theorem characterDecomposition_unramifiedFunction
    (χloc : ∀ x : Place k F, GL (Fin 1) x.Completion →* E)
    (hχ : ∀ x : Place k F, ∀ κ ∈ x.integers.generalLinearGroup (Fin 1), χloc x κ = 1) :
    (characterDecomposition χloc hχ).unramifiedFunction =
      globalWhittaker E 1 fun x g => χloc x g := by
  simp [RestrictedTensorDecomposition.unramifiedFunction, characterDecomposition, lineEquiv_tprod]

/-- `f_σ` is a function on `GL_n(F)\GL_n(A)`. -/
theorem IsAutomorphicFunctionOfParameter.mul_left {N : PlaceNormalization E k F}
    {σ : Place k F → Multiset Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : IsAutomorphicFunctionOfParameter E n N σ f) {γ : GL (Fin n) (AdeleRing k F)}
    (hγ : γ ∈ rationalAdelicGL k F n) (g : GL (Fin n) (AdeleRing k F)) : f (γ * g) = f g := by
  obtain ⟨π, V, _, _, ρ, e, D, hπ, -, -, -, rfl⟩ := hf
  exact hπ _ (unramifiedFunction_mem D) γ hγ g

/-- `f_σ` is right invariant under every `g` with integral local components (`g ∈ GL_n(O)`), as
every `e_x` is spherical. -/
theorem IsAutomorphicFunctionOfParameter.mul_right {N : PlaceNormalization E k F}
    {σ : Place k F → Multiset Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : IsAutomorphicFunctionOfParameter E n N σ f) {g : GL (Fin n) (AdeleRing k F)}
    (hg : ∀ x : Place k F, x.localGL n g ∈ x.integers.generalLinearGroup (Fin n))
    (h : GL (Fin n) (AdeleRing k F)) : f (h * g) = f h := by
  obtain ⟨π, V, _, _, ρ, e, D, -, -, -, hsph, rfl⟩ := hf
  exact unramifiedFunction_mul D g (fun x => (Representation.mem_invariants
    ((ρ x).comp (x.integers.generalLinearGroup (Fin n)).subtype) (e x)).1 (hsph x) ⟨_, hg x⟩) h

/-- `f_σ` is determined only up to a nonzero scalar: the predicate is stable under `c ≠ 0`. -/
theorem IsAutomorphicFunctionOfParameter.smul {N : PlaceNormalization E k F}
    {σ : Place k F → Multiset Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : IsAutomorphicFunctionOfParameter E n N σ f) {c : E} (hc : c ≠ 0) :
    IsAutomorphicFunctionOfParameter E n N σ (c • f) := by
  obtain ⟨π, V, _, _, ρ, e, D, hπ, hS, hne, hsph, rfl⟩ := hf
  refine ⟨π, V, _, _, ρ, e, ⟨D.equiv.trans (LinearEquiv.smulOfNeZero E π c hc), D.spherical,
    fun g w w' hw h => ?_⟩, hπ, hS, hne, hsph, ?_⟩
  · simp [D.equivariant g w w' hw h]
  · ext g; simp [RestrictedTensorDecomposition.unramifiedFunction]

/-- `f_σ ≠ 0`: the `e_x` are nonzero, so `⊗_x e_x ≠ 0` (exclusion of the zero function). -/
theorem IsAutomorphicFunctionOfParameter.ne_zero {N : PlaceNormalization E k F}
    {σ : Place k F → Multiset Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : IsAutomorphicFunctionOfParameter E n N σ f) : f ≠ 0 := by
  obtain ⟨π, V, _, _, ρ, e, D, -, -, hne, -, rfl⟩ := hf
  intro h
  refine tprod_ne_zero_of_forall_ne_zero E hne (D.equiv.injective (Subtype.ext ?_))
  rw [map_zero]
  exact h

/-- The parameter is read off `f_σ`: every Frobenius multiset `σ x` has `n` elements (the local
components carry the Satake parameters `σ x`). -/
theorem IsAutomorphicFunctionOfParameter.card_eq {N : PlaceNormalization E k F}
    {σ : Place k F → Multiset Eˣ} {f : GL (Fin n) (AdeleRing k F) → E}
    (hf : IsAutomorphicFunctionOfParameter E n N σ f) (x : Place k F) :
    Multiset.card (σ x) = n := by
  obtain ⟨π, V, _, _, ρ, e, D, -, hS, -, -, -⟩ := hf
  obtain ⟨a, ha, -⟩ := hS x
  rw [← ha, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]

/-- `W_σ(1) = 1` when every local `W_x(1) = 1`. -/
theorem globalWhittaker_one (W : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (hW : ∀ x, W x 1 = 1) : globalWhittaker E n W 1 = 1 := by
  simp [globalWhittaker, hW]

/-- `W ↦ W_σ` is multiplicative in the local family (finitely many nontrivial factors). -/
theorem globalWhittaker_mul (W W' : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (g : GL (Fin n) (AdeleRing k F))
    (hW : (Function.mulSupport fun x : Place k F => W x (x.localGL n g)).Finite)
    (hW' : (Function.mulSupport fun x : Place k F => W' x (x.localGL n g)).Finite) :
    globalWhittaker E n (fun x h => W x h * W' x h) g =
      globalWhittaker E n W g * globalWhittaker E n W' g :=
  finprod_mul_distrib hW hW'

/-- If every `W_y(1) = 1` and `g_y = 1` for `y ≠ x`, then `W_σ(g) = W_x(g_x)`. -/
theorem globalWhittaker_of_support (W : ∀ x : Place k F, GL (Fin n) x.Completion → E)
    (hW : ∀ x, W x 1 = 1) (x : Place k F) (g : GL (Fin n) (AdeleRing k F))
    (hg : ∀ y, y ≠ x → y.localGL n g = 1) :
    globalWhittaker E n W g = W x (x.localGL n g) :=
  finprod_eq_single _ x fun y hy => by rw [hg y hy, hW]

end FunctionField

end UnramifiedSanity
