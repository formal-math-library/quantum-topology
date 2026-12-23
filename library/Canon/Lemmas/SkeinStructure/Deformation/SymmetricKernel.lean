/-
Elements that kill the symmetric Laurent polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Extremal
import Canon.Lemmas.DAHA.TypeA.Stable.Faithful
import Canon.Lemmas.DAHA.TypeA.Stable.Symmetrizer
import Canon.Lemmas.SkeinStructure.Deformation.RayElement

/-!
# The kernel of the action on symmetric Laurent polynomials

The symmetriser `S`, a combination of words in the `T`, maps onto the symmetric polynomials and
is fixed by the words in `τ₊`, `τ₋`.  Where the polynomial representation is faithful an element
kills the symmetric polynomials exactly when its product with `S` is zero, so the kernel is
carried along by the words and by extensions of the field.

## Main definitions

* `SkeinStructure.Deformation.symmetrizer n q e v`: the element `S`.
* `SkeinStructure.Deformation.baseChange f`: the map of the algebras of a map of fields.

## Main results

* `SkeinStructure.Deformation.polynomialRep_symmetrizer_mem`,
  `SkeinStructure.Deformation.polynomialRep_symmetrizer_apply`: the symmetrisation.
* `SkeinStructure.Deformation.baseChange_rayElement`: the ray elements are carried along.
* `SkeinStructure.Deformation.killsSymmetric_scalarTauWord_baseChange`: the transfer.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- The element `a` kills the symmetric Laurent polynomials. -/
def KillsSymmetric (a : ScaledAlgebra n q e v) : Prop :=
  ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) → scaledRep n q e v a f = 0

/-- The partial symmetriser `(1 - t) ∑_(k ≤ n - p) v^k T_(p+k-1) ⋯ T_p` in the algebra. -/
def symmetrizerStep (n : ℕ) (q e v : Kˣ) (p : ℕ) : ScaledAlgebra n q e v :=
  (1 - (v : K) ^ 2) • ∑ k ∈ Finset.range (n - p + 1), ((v ^ k : Kˣ) : K) •
    ((Words.down (fun j => tUnit (p + j)) k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)

/-- The product of the partial symmetrisers from `0` to `m - 1`. -/
def symmetrizerUpTo (n : ℕ) (q e v : Kˣ) : ℕ → ScaledAlgebra n q e v
  | 0 => 1
  | m + 1 => symmetrizerUpTo n q e v m * symmetrizerStep n q e v m

/-- The symmetriser. -/
def symmetrizer (n : ℕ) (q e v : Kˣ) : ScaledAlgebra n q e v := symmetrizerUpTo n q e v n

/-- The partial symmetriser acts as `symmetrizeFrom`. -/
theorem polynomialRep_symmetrizerStep (p : ℕ) :
    scaledRep n q e v (symmetrizerStep n q e v p) = symmetrizeFrom v p n := by
  obtain ⟨-, -, ht⟩ := polynomialRep_units n q e v
  rw [symmetrizerStep, symmetrizeFrom, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  congr 1
  refine Eq.trans ?_ (congrArg (fun g => (Words.down g k : (Module.End K (Laurent K n))ˣ).val)
    (funext fun j => ht (p + j)))
  exact congrArg Units.val (Words.map_down (Units.map (scaledRep n q e v :
    ScaledAlgebra n q e v →* Module.End K (Laurent K n))) _ k)

/-- Products of the symmetrisers act invariantly below what is invariant. -/
theorem heckeUnit_symmetrizerUpTo {m : ℕ} (hm : m ≤ n) {g : Laurent K n}
    (hg : ∀ j, m ≤ j → j < n → (heckeUnit (n := n) v j).val g = (v : K) • g) {j : ℕ} (hj : j < n) :
    (heckeUnit (n := n) v j).val (scaledRep n q e v (symmetrizerUpTo n q e v m) g) =
      (v : K) • scaledRep n q e v (symmetrizerUpTo n q e v m) g := by
  induction m generalizing g with
  | zero => simpa [symmetrizerUpTo] using hg j (Nat.zero_le j) hj
  | succ m ih =>
    rw [symmetrizerUpTo, map_mul, Module.End.mul_apply, polynomialRep_symmetrizerStep]
    exact ih (by omega) fun i hi hin =>
      heckeUnit_symmetrizeFrom (fun l hl hln => hg l hl hln) hi hin

/-- The image of the symmetriser is symmetric. -/
theorem polynomialRep_symmetrizer_mem (g : Laurent K n) (i : Fin n) :
    simpleSwap i (scaledRep n q e v (symmetrizer n q e v) g) =
      scaledRep n q e v (symmetrizer n q e v) g :=
  simpleSwap_eq_of_heckeUnit
    (heckeUnit_symmetrizerUpTo le_rfl (fun j hj hjn => absurd hjn (by omega)) i.2)

/-- The partial symmetriser multiplies a symmetric polynomial by `1 - t^(n-p+1)`. -/
theorem symmetrizeFrom_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {p : ℕ}
    (hp : p ≤ n) :
    symmetrizeFrom v p n f = (1 - ((v : K) ^ 2) ^ (n - p + 1)) • f := by
  have hd : ∀ k, p + k ≤ n →
      (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val f = ((v : K) ^ k) • f := by
    intro k hk
    induction k with
    | zero => simp [Words.down]
    | succ k ih =>
      rw [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega), map_smul,
        heckeUnit_of_symmetric hf (by omega), smul_smul, pow_succ]
  rw [symmetrizeFrom_apply, ← mul_neg_geom_sum ((v : K) ^ 2) (n - p + 1), mul_smul,
    Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [hd k (by omega), smul_smul, Units.val_pow_eq_pow_val, ← pow_add, ← two_mul, pow_mul]

/-- The symmetriser multiplies a symmetric polynomial by a non-zero scalar. -/
theorem polynomialRep_symmetrizer_apply (hv : ∀ m : ℕ, 0 < m → ((v : K) ^ 2) ^ m ≠ 1) :
    ∃ c : K, c ≠ 0 ∧ ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) →
      scaledRep n q e v (symmetrizer n q e v) f = c • f := by
  suffices h : ∀ m ≤ n, ∃ c : K, c ≠ 0 ∧ ∀ f : Laurent K n, (∀ i, simpleSwap i f = f) →
      scaledRep n q e v (symmetrizerUpTo n q e v m) f = c • f from h n le_rfl
  intro m hm
  induction m with
  | zero => exact ⟨1, one_ne_zero, fun f _ => by simp [symmetrizerUpTo]⟩
  | succ m ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    refine ⟨(1 - ((v : K) ^ 2) ^ (n - m + 1)) * c,
      mul_ne_zero (sub_ne_zero.2 (hv _ (by omega)).symm) hc, fun f hf => ?_⟩
    rw [symmetrizerUpTo, map_mul, Module.End.mul_apply, polynomialRep_symmetrizerStep,
      symmetrizeFrom_of_symmetric hf (by omega), map_smul, h f hf, smul_smul]

/-- The symmetriser is fixed by the words in `τ₊`, `τ₋`. -/
theorem scalarTauWord_symmetrizer (c : Kˣ) (g : FreeGroup (Fin 2)) :
    scalarTauWord n q e v c g (symmetrizer n q e v) = symmetrizer n q e v := by
  set F := scalarTauWord n q e v c g
  have hd : ∀ p k,
      F ((Words.down (fun j => tUnit (p + j)) k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v)
      = ((Words.down (fun j => tUnit (p + j)) k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
    intro p k
    induction k with
    | zero => simp [Words.down]
    | succ k ih => simp only [Words.down, Units.val_mul, map_mul, ih, F, scalarTauWord_tUnit]
  suffices h : ∀ m, F (symmetrizerUpTo n q e v m) = symmetrizerUpTo n q e v m from h n
  intro m
  induction m with
  | zero => exact map_one F
  | succ m ih => simp [symmetrizerUpTo, symmetrizerStep, map_mul, ih, map_sum, hd]

/-- An element whose product with the symmetriser is zero kills the symmetric polynomials. -/
theorem killsSymmetric_of_mul_symmetrizer (hv : ∀ m : ℕ, 0 < m → ((v : K) ^ 2) ^ m ≠ 1)
    {a : ScaledAlgebra n q e v} (h : a * symmetrizer n q e v = 0) : KillsSymmetric a := by
  intro f hf
  obtain ⟨c, hc, hS⟩ := polynomialRep_symmetrizer_apply (n := n) (q := q) (e := e) hv
  have h' := congrArg (fun b => scaledRep n q e v b f) h
  simp only [map_mul, Module.End.mul_apply, hS f hf, map_smul, map_zero,
    LinearMap.zero_apply] at h'
  exact (smul_eq_zero.1 h').resolve_left hc

/-- A power of a variable goes to that power of `X_(j+1)`. -/
theorem ofLaurent_mon_zsmul_eps (j : Fin (n + 1)) (k : ℤ) :
    (scaledOfLaurent (mon (k • eps j) : Laurent K n) : ScaledAlgebra n q e v) =
      ((x j.val ^ k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  rw [scaledOfLaurent, mon, AddMonoidAlgebra.lift_single, one_smul]
  refine congrArg Units.val ?_
  rw [show Multiplicative.ofAdd (k • eps j) = Multiplicative.ofAdd (eps j) ^ k from rfl, map_zpow]
  congr 1
  exact Units.ext (((AddMonoidAlgebra.lift_single _ _ _).trans (one_smul K _)).symm.trans
    (ofLaurent_mon_eps (q := q) (e := e) (v := v) j))

/-! ### Extensions of the field -/

section BaseChange

variable {F : Type*} [Field F] (f : F →+* K) (n) {r u : Fˣ}

/-- The map of the algebras induced by a map of fields. -/
def baseChange (r u : Fˣ) : ScaledAlgebra n (r ^ 2) 1 u →+*
    ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) :=
  letI : _root_.Algebra F
      (ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) :=
    _root_.Algebra.compHom _ f
  AlgHom.toRingHom (liftHom (n := n) (q := r ^ 2) (e := 1) (v := u)
    (B := ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u))
    tUnit xUnit piUnit (fun i h => by simp [tUnit, Nat.not_lt.2 h])
    (fun i h => by
      have := mk_rel (n := n) (q := (Units.map (f : F →* K) r) ^ 2) (e := 1)
        (v := Units.map (f : F →* K) u) (.quadratic i h)
      simp only [map_mul, map_sub, map_add, AlgHom.commutes, map_zero, ← val_tUnit] at this
      rw [← map_inv] at this
      exact this)
    (by
      have hs : ∀ c : Fˣ,
          scalar (ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) c =
            scalar _ (Units.map (f : F →* K) c) := fun c => Units.ext rfl
      rw [hs, hs, map_one, map_mul, map_inv, map_pow, map_one]
      exact rels))

variable {n}

/-- The values of the base change on the generators and on the scalars. -/
theorem baseChange_units (r u : Fˣ) :
    let b : ScaledAlgebra n (r ^ 2) 1 u →*
        ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) :=
      baseChange n f r u
    Units.map b xUnit = xUnit ∧ Units.map b piUnit = piUnit ∧
      (∀ i, Units.map b (tUnit i) = tUnit i) ∧
      (∀ c : Fˣ, Units.map b (scalar _ c) = scalar _ (Units.map (f : F →* K) c)) ∧
      ∀ c : F, baseChange n f r u (algebraMap F _ c) = algebraMap K _ (f c) := by
  let instF : _root_.Algebra F
      (ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) :=
    _root_.Algebra.compHom _ f
  obtain ⟨h1, h2, h3⟩ := @liftHom_unit _ _ n (r ^ 2) 1 u _ _ instF tUnit xUnit piUnit
    _ _ _
  have hc : ∀ c : F, baseChange n f r u (algebraMap F _ c) = algebraMap K _ (f c) :=
    fun c => AlgHom.commutes (R := F) _ c
  exact ⟨h1, h2, h3, fun c => Units.ext (hc c), hc⟩

/-- The base change of a smul. -/
theorem baseChange_smul (c : F) (a : ScaledAlgebra n (r ^ 2) 1 u) :
    baseChange n f r u (c • a) = f c • baseChange n f r u a := by
  rw [Algebra.smul_def, map_mul, (baseChange_units f r u).2.2.2.2, ← Algebra.smul_def]

/-- Two ring maps out of the algebra that agree on the scalars and the generators are equal. -/
theorem ringHom_ext {B : Type*} [Ring B] {g h : ScaledAlgebra n (r ^ 2) 1 u →+* B}
    (hs : ∀ c : F, g (algebraMap F _ c) = h (algebraMap F _ c))
    (hx : Units.map (g : ScaledAlgebra n (r ^ 2) 1 u →* B) xUnit =
      Units.map (h : ScaledAlgebra n (r ^ 2) 1 u →* B) xUnit)
    (hp : Units.map (g : ScaledAlgebra n (r ^ 2) 1 u →* B) piUnit =
      Units.map (h : ScaledAlgebra n (r ^ 2) 1 u →* B) piUnit)
    (ht : ∀ i, Units.map (g : ScaledAlgebra n (r ^ 2) 1 u →* B) (tUnit i) =
      Units.map (h : ScaledAlgebra n (r ^ 2) 1 u →* B) (tUnit i)) : g = h := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, rfl⟩ : ∃ a, mk n (r ^ 2) 1 u a = x :=
    RingQuot.mkAlgHom_surjective F (ScaledRelation n (r ^ 2) 1 u) x
  induction a using FreeAlgebra.induction F (DAHA.TypeA.Gen n) with
  | grade0 c =>
    rw [AlgHom.commutes, hs]
  | grade1 a =>
    cases a with
    | hecke i =>
      have h1 := congrArg Units.val (ht i)
      simp only [Units.coe_map, MonoidHom.coe_coe, val_tUnit, freeT, i.2, dif_pos] at h1
      exact h1
    | x => exact congrArg Units.val hx
    | xInv => exact congrArg (fun w => (w⁻¹ : Bˣ).val) hx
    | pi => exact congrArg Units.val hp
    | piInv => exact congrArg (fun w => (w⁻¹ : Bˣ).val) hp
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

/-- The base change commutes with the words in `τ₊`, `τ₋`. -/
theorem baseChange_scalarTauWord (g : FreeGroup (Fin 2)) (a : ScaledAlgebra n (r ^ 2) 1 u) :
    baseChange n f r u (scalarTauWord n (r ^ 2) 1 u r g a) =
      scalarTauWord n _ 1 _ (Units.map (f : F →* K) r) g (baseChange n f r u a) := by
  obtain ⟨bx, bp, bt, bs, bc⟩ := baseChange_units (n := n) f r u
  induction g using FreeGroup.induction_on generalizing a with
  | C1 => rfl
  | of j =>
    refine RingHom.congr_fun (f := (baseChange n f r u).comp
      (scalarTauWord n (r ^ 2) 1 u r (FreeGroup.of j) : ScaledAlgebra n (r ^ 2) 1 u →+* _))
      (g := (scalarTauWord n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)
        (Units.map (f : F →* K) r) (FreeGroup.of j) :
        ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) →+* _).comp
          (baseChange n f r u)) ?_ a
    let R : Kˣ := Units.map (f : F →* K) r
    let U : Kˣ := Units.map (f : F →* K) u
    let b : ScaledAlgebra n (r ^ 2) 1 u →* ScaledAlgebra n (R ^ 2) 1 U := baseChange n f r u
    have by0 : Units.map b (y 0) = y 0 := by
      simp only [y, map_mul, Words.map_down, b, bp]
      exact congrArg (fun g => piUnit * Words.down g n) (funext bt)
    let P₀ : ScaledAlgebra n (r ^ 2) 1 u →* ScaledAlgebra n (r ^ 2) 1 u :=
      (piHom r⁻¹ : ScaledAlgebra n (r ^ 2) 1 u →ₐ[F] _)
    let P₁ : ScaledAlgebra n (R ^ 2) 1 U →* ScaledAlgebra n (R ^ 2) 1 U :=
      (piHom R⁻¹ : ScaledAlgebra n (R ^ 2) 1 U →ₐ[K] _)
    let M₀ : ScaledAlgebra n (r ^ 2) 1 u →* ScaledAlgebra n (r ^ 2) 1 u :=
      (xHom r : ScaledAlgebra n (r ^ 2) 1 u →ₐ[F] _)
    let M₁ : ScaledAlgebra n (R ^ 2) 1 U →* ScaledAlgebra n (R ^ 2) 1 U :=
      (xHom R : ScaledAlgebra n (R ^ 2) 1 U →ₐ[K] _)
    have bs' : ∀ c, Units.map b (scalar _ c) = scalar _ (Units.map (f : F →* K) c) := bs
    have bp' : Units.map b piUnit = piUnit := bp
    have bx' : Units.map b xUnit = xUnit := bx
    obtain ⟨p0x, p0p, p0t⟩ := piHom_apply (n := n) (q := r ^ 2) (e := 1) (v := u) r⁻¹
    obtain ⟨p1x, p1p, p1t⟩ := piHom_apply (n := n) (q := R ^ 2) (e := 1) (v := U) R⁻¹
    obtain ⟨m0x, m0p, m0t⟩ := xHom_apply (n := n) (q := r ^ 2) (e := 1) (v := u) r
    obtain ⟨m1x, m1p, m1t⟩ := xHom_apply (n := n) (q := R ^ 2) (e := 1) (v := U) R
    refine ringHom_ext (fun c => ?_) ?_ ?_ fun i => ?_
    · simp [bc]
    · fin_cases j
      · show Units.map b (Units.map P₀ xUnit) = Units.map P₁ (Units.map b xUnit)
        simp only [P₀, P₁, p0x, bx', p1x]
      · show Units.map b (Units.map M₀ xUnit) = Units.map M₁ (Units.map b xUnit)
        simp only [M₀, M₁, m0x, bx', m1x, map_mul, bs', by0]
        rfl
    · fin_cases j
      · show Units.map b (Units.map P₀ piUnit) = Units.map P₁ (Units.map b piUnit)
        simp only [P₀, P₁, p0p, bp', p1p, map_mul, bs', bx', map_inv]
        rfl
      · show Units.map b (Units.map M₀ piUnit) = Units.map M₁ (Units.map b piUnit)
        simp only [M₀, M₁, m0p, bp', m1p]
    · refine Units.ext ?_
      show baseChange n f r u (scalarTauWord n (r ^ 2) 1 u r (FreeGroup.of j)
          (tUnit i : (ScaledAlgebra n (r ^ 2) 1 u)ˣ)) =
        scalarTauWord n (R ^ 2) 1 U R (FreeGroup.of j)
          (baseChange n f r u (tUnit i : (ScaledAlgebra n (r ^ 2) 1 u)ˣ))
      have h : baseChange n f r u (tUnit i : (ScaledAlgebra n (r ^ 2) 1 u)ˣ) =
          ((tUnit i : (ScaledAlgebra n (R ^ 2) 1 U)ˣ) : ScaledAlgebra n (R ^ 2) 1 U) :=
        congrArg Units.val (bt i)
      rw [scalarTauWord_tUnit, h, scalarTauWord_tUnit]
  | inv_of j ih =>
    rw [map_inv, map_inv]
    refine ((AlgEquiv.symm_apply_eq _).2 ?_).symm
    rw [← ih]
    exact congrArg _ (AlgEquiv.apply_symm_apply _ _).symm
  | mul b d hb hd => rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hb, hd]

/-- The base change of `f(X)` for a power sum. -/
theorem baseChange_ofLaurent_powerSumVars (k : ℤ) :
    baseChange n f r u (scaledOfLaurent (powerSumVars F n k)) =
      scaledOfLaurent (powerSumVars K n k) := by
  obtain ⟨bx, -, bt, -, -⟩ := baseChange_units (n := n) f r u
  have hx : ∀ j, Units.map (baseChange n f r u : ScaledAlgebra n (r ^ 2) 1 u →*
      ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) (x j) =
        x j := by
    intro j
    rw [x, Words.map_lift, bx]
    exact congrArg (fun g => Words.lift g xUnit j) (funext bt)
  simp only [powerSumVars, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_zsmul_eps, ofLaurent_mon_zsmul_eps, ← hx, ← map_zpow]
  rfl

/-- The ray elements are carried along. -/
theorem baseChange_rayElement (x : ℤ × ℤ) :
    baseChange n f r u (rayElement n r u x) =
      rayElement n (Units.map (f : F →* K) r) (Units.map (f : F →* K) u) x := by
  rw [rayElement, rayElement, baseChange_scalarTauWord, baseChange_ofLaurent_powerSumVars]

/-- The symmetriser is carried along. -/
theorem baseChange_symmetrizer :
    baseChange n f r u (symmetrizer n (r ^ 2) 1 u) =
      symmetrizer n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) := by
  obtain ⟨-, -, bt, -, -⟩ := baseChange_units (n := n) f r u
  have hd : ∀ p k, Units.map (baseChange n f r u : ScaledAlgebra n (r ^ 2) 1 u →*
      ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u))
      (Words.down (fun j => tUnit (p + j)) k) = Words.down (fun j => tUnit (p + j)) k := by
    intro p k
    rw [Words.map_down]
    exact congrArg (fun g => Words.down g k) (funext fun j => bt (p + j))
  suffices h : ∀ m, baseChange n f r u (symmetrizerUpTo n (r ^ 2) 1 u m) =
      symmetrizerUpTo n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) m from h n
  intro m
  induction m with
  | zero => exact map_one _
  | succ m ih =>
    rw [symmetrizerUpTo, symmetrizerUpTo, map_mul, ih, symmetrizerStep, symmetrizerStep,
      baseChange_smul, map_sum]
    simp only [baseChange_smul, map_sub, map_one, map_pow, Units.val_pow_eq_pow_val,
      Units.coe_map, MonoidHom.coe_coe]
    refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    exact congrArg _ (congrArg Units.val (hd m k))

end BaseChange

/-- **The transfer**: what kills the symmetric polynomials in the generic field of two variables
does so after any extension of the field and any word in `τ₊`, `τ₋`. -/
theorem killsSymmetric_scalarTauWord_baseChange
    {r u : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
    (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0))
    (hu : (u : FractionRing (MvPolynomial (Fin 2) ℚ)) =
      algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1))
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K) {a : ScaledAlgebra n (r ^ 2) 1 u}
    (ha : KillsSymmetric a) (g : FreeGroup (Fin 2)) :
    KillsSymmetric (scalarTauWord n _ 1 _ (Units.map (f : _ →* K) r) g
      (baseChange n f r u a)) := by
  have h0 : a * symmetrizer n (r ^ 2) 1 u = 0 := by
    refine polynomialRep_injective hr hu n (LinearMap.ext fun g => ?_)
    rw [map_mul, Module.End.mul_apply, map_zero, LinearMap.zero_apply]
    exact ha _ (polynomialRep_symmetrizer_mem g)
  refine killsSymmetric_of_mul_symmetrizer (fun m hm h => ?_) ?_
  · rw [Units.coe_map, MonoidHom.coe_coe, ← map_pow, ← map_pow, ← map_one f] at h
    have h' := (independentParameters_variables hr hu).eq_zero (a := 0) (b := (2 * m : ℕ))
      (Units.ext (by
        rw [zpow_zero, one_mul, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul]
        exact f.injective h))
    omega
  · rw [← scalarTauWord_symmetrizer (Units.map (f : _ →* K) r) g, ← map_mul,
      ← baseChange_symmetrizer, ← map_mul, h0, map_zero, map_zero]

end SkeinStructure.Deformation

end
