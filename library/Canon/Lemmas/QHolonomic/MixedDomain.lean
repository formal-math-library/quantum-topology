/-
The `q`-Weyl algebra on the functions of natural and integer variables.
-/
import Canon.QuantumGroup.QHolonomicOperator
import Canon.Lemmas.QHolonomic.Glue

/-!
# The `q`-Weyl algebra on the functions of natural and integer variables

The `q`-Weyl algebra of the variables `ι ⊕ κ` acts on the functions of natural variables
`ι → ℕ` and integer variables `κ → ℤ`.  This file computes the action of the generators, shows
that a linear map which intertwines the generators of two actions intertwines the actions, and
derives the two comparisons used to test `q`-holonomicity of such functions:

* `QHolonomic.isQHolonomicMixed_of_hasGrowth`: a function `x ↦ F (coordinates of x)`, with `F`
  a function on the lattice of all the variables whose spaces of shifts have the growth of a
  `q`-holonomic function, is `q`-holonomic;
* `QHolonomic.IsQHolonomicMixed.isQHolonomic_natRestrictMixed`,
  `QHolonomic.isQHolonomicMixed_iff_isQHolonomic`: the restriction of a `q`-holonomic function to
  the points with natural coordinates is a `q`-holonomic function of natural variables, and
  without integer variables the two notions agree.

It also contains `QHolonomic.linearIndependent_diagonal_shifts_indicator`, the linear
independence of a family of functions of six natural variables built from the indicator function
of the powers of two, which shows that a diagonal matrix with these entries is not
`q`-holonomic.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace QHolonomic

namespace QWeylAlgebra

section Intertwine

variable {R : Type*} [CommRing R] {q : R} {ι : Type*} {V W : Type*} [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W]

/-- A linear map that intertwines the generators of two actions of the `q`-Weyl algebra
intertwines the two actions. -/
theorem map_apply_of_forall_generators (φ : QWeylAlgebra R q ι →ₐ[R] Module.End R V)
    (ψ : QWeylAlgebra R q ι →ₐ[R] Module.End R W) (Φ : V →ₗ[R] W)
    (hQ : ∀ i f, Φ (φ (Q q i) f) = ψ (Q q i) (Φ f))
    (hE : ∀ i f, Φ (φ (E q i) f) = ψ (E q i) (Φ f)) (P : QWeylAlgebra R q ι) (f : V) :
    Φ (φ P f) = ψ P (Φ f) := by
  induction P using induction generalizing f with
  | h_alg r => simp [Algebra.algebraMap_eq_smul_one]
  | hQ i => exact hQ i f
  | hE i => exact hE i f
  | h_add x y hx hy => simp [hx, hy]
  | h_mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hx, hy]

end Intertwine

variable {R : Type*} [CommRing R] {q : Rˣ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- The generator `Q s` multiplies the value at `x` by `q ^ x_s`. -/
theorem mixedToEnd_Q_apply (s : ι ⊕ κ) (f : (ι → ℕ) × (κ → ℤ) → M) (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (Q (q : R) s) f x = ((q ^ mixedCoord x s : Rˣ) : R) • f x := by
  rw [mixedToEnd, lift_Q]
  rfl

/-- The generator `E s` shifts the variable `s` by one. -/
theorem mixedToEnd_E_apply (s : ι ⊕ κ) (f : (ι → ℕ) × (κ → ℤ) → M) (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (E (q : R) s) f x = f (mixedShift s x) := by
  rw [mixedToEnd, lift_E]
  rfl

/-- The values of the variables after raising the variable `s` by one. -/
theorem mixedCoord_mixedShift_eq (s : ι ⊕ κ) (x : (ι → ℕ) × (κ → ℤ)) :
    mixedCoord (mixedShift s x) = mixedCoord x + Pi.single s 1 := by
  funext t
  rw [mixedCoord_mixedShift, Pi.add_apply, Pi.single_apply]

/-- The power `Q s ^ a` multiplies the value at `x` by `q ^ (a * x_s)`. -/
theorem mixedToEnd_Q_pow_apply (s : ι ⊕ κ) (a : ℕ) (f : (ι → ℕ) × (κ → ℤ) → M)
    (x : (ι → ℕ) × (κ → ℤ)) :
    mixedToEnd M q (Q (q : R) s ^ a) f x = ((q ^ ((a : ℤ) * mixedCoord x s) : Rˣ) : R) • f x := by
  induction a generalizing f with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, map_mul, Module.End.mul_apply, ih, mixedToEnd_Q_apply, smul_smul,
      ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

/-- The power `E s ^ b` shifts the variable `s` of a function of the coordinates by `b`. -/
theorem mixedToEnd_E_pow_comp (s : ι ⊕ κ) (b : ℕ) (G : (ι ⊕ κ → ℤ) → M) :
    mixedToEnd M q (E (q : R) s ^ b) (fun x => G (mixedCoord x)) =
      fun x => G (mixedCoord x + Pi.single s (b : ℤ)) := by
  induction b generalizing G with
  | zero => simp
  | succ b ih =>
    have h1 : mixedToEnd M q (E (q : R) s) (fun x => G (mixedCoord x)) =
        fun x => (fun y => G (y + Pi.single s 1)) (mixedCoord x) := by
      funext x
      rw [mixedToEnd_E_apply, mixedCoord_mixedShift_eq]
    rw [pow_succ, map_mul, Module.End.mul_apply, h1]
    refine (ih fun y => G (y + Pi.single s 1)).trans (funext fun x => ?_)
    rw [add_assoc, ← Pi.single_add]
    push_cast
    rfl

/-- The power `Q s ^ a` has degree at most `a`. -/
theorem Q_pow_mem_degreeLE {q : R} {ι : Type*} (s : ι) (a : ℕ) :
    Q q s ^ a ∈ degreeLE q ι a := by
  have h := Q_pow_mul_E_pow_mem_degreeLE (q := q) s a 0
  rwa [pow_zero, mul_one, add_zero] at h

/-- The power `E s ^ b` has degree at most `b`. -/
theorem E_pow_mem_degreeLE {q : R} {ι : Type*} (s : ι) (b : ℕ) :
    E q s ^ b ∈ degreeLE q ι b := by
  have h := Q_pow_mul_E_pow_mem_degreeLE (q := q) s 0 b
  rwa [pow_zero, one_mul, zero_add] at h

end QWeylAlgebra

open QWeylAlgebra

section Field

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- The character whose exponent vector is `e` at the variable `s` and zero elsewhere is
`y ↦ (v ^ e) ^ y s`. -/
theorem qchar_single (v : Kˣ) (e : ℤ) (s : ι) (y : ι → ℤ) :
    qchar v (Pi.single s e) y = (((v ^ e) ^ y s : Kˣ) : K) := by
  rw [qchar, Finset.sum_eq_single s (fun t _ hts => by rw [Pi.single_eq_of_ne hts, zero_mul])
    (fun h => (h (Finset.mem_univ s)).elim), Pi.single_eq_same, zpow_mul]

/-- A product of generators of the `q`-Weyl algebra, for `q = v ^ e`, sends the function
`x ↦ F (coordinates of x)` to a multiple of the function
`x ↦ v ^ (a ⬝ y) * F (y + b)`, `y` the coordinates of `x`, with `a` and `b` bounded by the number
of factors. -/
theorem exists_mixedToEnd_listProd {q v : Kˣ} {e : ℕ} (hq : q = v ^ e) (F : (ι ⊕ κ → ℤ) → K)
    (l : List ((ι ⊕ κ) ⊕ (ι ⊕ κ))) :
    ∃ (c : K) (a b : ι ⊕ κ → ℤ), a ∈ box (ι ⊕ κ) (e * l.length) ∧ b ∈ box (ι ⊕ κ) l.length ∧
      mixedToEnd K q (l.map (Sum.elim (Q (q : K)) (E (q : K)))).prod
          (fun x => F (mixedCoord x)) =
        fun x => c * (qchar v a (mixedCoord x) * F (mixedCoord x + b)) := by
  induction l with
  | nil =>
    refine ⟨1, 0, 0, zero_mem_box _, zero_mem_box _, ?_⟩
    funext x
    simp [qchar_zero_left]
  | cons g l ih =>
    obtain ⟨c, a, b, ha, hb, h⟩ := ih
    have hsingle : ∀ (s : ι ⊕ κ) (d : ℕ), (Pi.single s (d : ℤ) : ι ⊕ κ → ℤ) ∈ box (ι ⊕ κ) d := by
      intro s d
      rw [mem_box]
      intro t
      by_cases hts : t = s
      · subst hts
        simp
      · simp [Pi.single_eq_of_ne hts]
    rcases g with s | s
    · refine ⟨c, a + Pi.single s (e : ℤ), b, ?_, box_mono (Nat.le_succ _) hb, ?_⟩
      · have h1 := add_mem_box ha (hsingle s e)
        rwa [List.length_cons, Nat.mul_succ]
      · simp only [List.map_cons, List.prod_cons, Sum.elim_inl, map_mul, Module.End.mul_apply]
        rw [h]
        funext x
        rw [mixedToEnd_Q_apply, qchar_add_left, qchar_single, zpow_natCast, hq, smul_eq_mul]
        ring
    · refine ⟨c * qchar v a (Pi.single s 1), a, b + Pi.single s 1, ?_, ?_, ?_⟩
      · refine box_mono ?_ ha
        rw [List.length_cons]
        exact Nat.mul_le_mul_left e (Nat.le_succ _)
      · have h1 := add_mem_box hb (hsingle s 1)
        rwa [List.length_cons]
      · simp only [List.map_cons, List.prod_cons, Sum.elim_inr, map_mul, Module.End.mul_apply]
        rw [h]
        funext x
        rw [mixedToEnd_E_apply, mixedCoord_mixedShift_eq, qchar_add_right, add_assoc,
          add_comm (Pi.single s 1) b]
        ring

/-- From growth to `q`-holonomicity: if the spaces of shifts of a function `F` on the lattice of
all the variables grow at most like `(m + 1) ^ r`, with `r` the number of variables, then the
function `x ↦ F (coordinates of x)` of natural and integer variables is `q`-holonomic for
`q = v ^ e`. -/
theorem isQHolonomicMixed_of_hasGrowth {q v : Kˣ} {e : ℕ} (hq : q = v ^ e)
    (hinj : Function.Injective fun k : ℕ => (q : K) ^ k)
    {F : (ι ⊕ κ → ℤ) → K} (hF : HasGrowth v (Fintype.card ι + Fintype.card κ) F) :
    IsQHolonomicMixed q fun x => F (mixedCoord x) := by
  obtain ⟨C, hC⟩ := hF
  refine ⟨inferInstance, hinj, C * (e + 1) ^ (Fintype.card ι + Fintype.card κ), fun m => ?_⟩
  let res : ((ι ⊕ κ → ℤ) → K) →ₗ[K] ((ι → ℕ) × (κ → ℤ) → K) :=
    LinearMap.funLeft K K mixedCoord
  set V' : Submodule K ((ι → ℕ) × (κ → ℤ) → K) :=
    Submodule.map res (shiftSpan v ((e + 1) * m) F) with hV'
  have hfd : FiniteDimensional K (shiftSpan v ((e + 1) * m) F) := finiteDimensional_shiftSpan _ _ _
  have hV'fd : Module.Finite K V' := Module.Finite.map _ _
  have hA : Submodule.map ((mixedToEnd K q).toLinearMap.flip fun x => F (mixedCoord x))
      (degreeLE (q : K) (ι ⊕ κ) m) ≤ V' := by
    rw [degreeLE, Submodule.map_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨c, a, b, ha, hb, h⟩ := exists_mixedToEnd_listProd hq F l
    change mixedToEnd K q _ (fun x => F (mixedCoord x)) ∈ V'
    rw [h]
    have h1 : (fun x : (ι → ℕ) × (κ → ℤ) =>
        c * (qchar v a (mixedCoord x) * F (mixedCoord x + b))) =
          c • res (fun y => qchar v a y * F (y + b)) := rfl
    rw [h1]
    refine Submodule.smul_mem _ _ (Submodule.mem_map_of_mem
      (Submodule.subset_span ⟨a, b, box_mono ?_ ha, box_mono ?_ hb, rfl⟩))
    · exact Nat.mul_le_mul (Nat.le_succ e) hl
    · exact hl.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos e))
  have h2 : Module.finrank K V' ≤ C * ((e + 1) * m + 1) ^ (Fintype.card ι + Fintype.card κ) :=
    (Submodule.finrank_map_le _ _).trans (hC _)
  have h3 : ((e + 1) * m + 1) ^ (Fintype.card ι + Fintype.card κ) ≤
      (e + 1) ^ (Fintype.card ι + Fintype.card κ) *
        (1 + m) ^ (Fintype.card ι + Fintype.card κ) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h4 : Module.finrank K V' ≤ C * (e + 1) ^ (Fintype.card ι + Fintype.card κ) *
      (1 + m) ^ (Fintype.card ι + Fintype.card κ) := by
    calc Module.finrank K V' ≤ C * ((e + 1) * m + 1) ^ (Fintype.card ι + Fintype.card κ) := h2
      _ ≤ C * ((e + 1) ^ (Fintype.card ι + Fintype.card κ) *
          (1 + m) ^ (Fintype.card ι + Fintype.card κ)) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  refine (Submodule.rank_mono hA).trans ?_
  rw [← Module.finrank_eq_rank K V']
  exact_mod_cast h4

end Field

section Restrict

universe u v₁ v₂ w

variable {R : Type u} [CommRing R] {q : Rˣ} {ι : Type v₁} {κ : Type v₂} [DecidableEq ι]
  [DecidableEq κ] {M : Type w} [AddCommGroup M] [Module R M]

/-- The point of `ℕ^ι × ℤ^κ` all of whose coordinates are the natural numbers `n`. -/
def natPoint (n : ι ⊕ κ → ℕ) : (ι → ℕ) × (κ → ℤ) :=
  (fun i => n (Sum.inl i), fun j => (n (Sum.inr j) : ℤ))

omit [DecidableEq ι] [DecidableEq κ] in
/-- The coordinates of the point `natPoint n` are the numbers `n`. -/
theorem mixedCoord_natPoint (n : ι ⊕ κ → ℕ) (s : ι ⊕ κ) :
    mixedCoord (natPoint n) s = (n s : ℤ) := by
  rcases s with i | j <;> rfl

/-- Raising a variable of the point `natPoint n` by one raises the number of this variable. -/
theorem mixedShift_natPoint (s : ι ⊕ κ) (n : ι ⊕ κ → ℕ) :
    mixedShift s (natPoint n) = natPoint (n + Pi.single s 1) := by
  rcases s with i | j
  · refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
    · by_cases h : i' = i
      · subst h
        simp [mixedShift, natPoint]
      · simp [mixedShift, natPoint, h]
    · simp [mixedShift, natPoint]
  · refine Prod.ext (funext fun i' => ?_) (funext fun j' => ?_)
    · simp [mixedShift, natPoint]
    · by_cases h : j' = j
      · subst h
        simp [mixedShift, natPoint]
      · simp [mixedShift, natPoint, h]

variable (R M) in
/-- Restriction of a function of natural and integer variables to the points all of whose
coordinates are natural numbers. -/
def natRestrictMixed : ((ι → ℕ) × (κ → ℤ) → M) →ₗ[R] ((ι ⊕ κ → ℕ) → M) :=
  LinearMap.funLeft R M natPoint

/-- The restriction to the points with natural coordinates intertwines the action of the
`q`-Weyl algebra on the functions of natural and integer variables with its action on the
functions of natural variables. -/
theorem natRestrictMixed_mixedToEnd (P : QWeylAlgebra R (q : R) (ι ⊕ κ))
    (f : (ι → ℕ) × (κ → ℤ) → M) :
    natRestrictMixed R M (mixedToEnd M q P f) = toEnd M (q : R) P (natRestrictMixed R M f) := by
  refine map_apply_of_forall_generators (mixedToEnd M q) (toEnd M (q : R))
    (natRestrictMixed R M) (fun s f => ?_) (fun s f => ?_) P f
  · funext n
    rw [toEnd_Q_apply]
    change mixedToEnd M q (Q (q : R) s) f (natPoint n) = _
    rw [mixedToEnd_Q_apply, mixedCoord_natPoint, zpow_natCast, Units.val_pow_eq_pow_val]
    rfl
  · funext n
    rw [toEnd_E_apply]
    change mixedToEnd M q (E (q : R) s) f (natPoint n) = _
    rw [mixedToEnd_E_apply, mixedShift_natPoint]
    rfl

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
/-- The operators of degree at most `m` send the restriction of `f` into the restriction of the
space into which they send `f`. -/
theorem map_evalAt_natRestrictMixed (f : (ι → ℕ) × (κ → ℤ) → M) (m : ℕ) :
    Submodule.map (evalAt (q : R) (natRestrictMixed R M f)) (degreeLE (q : R) (ι ⊕ κ) m) =
      Submodule.map (natRestrictMixed R M)
        (Submodule.map ((mixedToEnd M q).toLinearMap.flip f) (degreeLE (q : R) (ι ⊕ κ) m)) := by
  rw [← Submodule.map_comp]
  congr 1
  ext P : 1
  exact (natRestrictMixed_mixedToEnd P f).symm

/-- The restriction of a `q`-holonomic function of natural and integer variables to the points
with natural coordinates is a `q`-holonomic function of natural variables. -/
theorem IsQHolonomicMixed.isQHolonomic_natRestrictMixed [IsDomain R]
    (hq : Function.Injective fun k : ℕ => (q : R) ^ k) {f : (ι → ℕ) × (κ → ℤ) → M}
    (h : IsQHolonomicMixed q f) : IsQHolonomic (q : R) (natRestrictMixed R M f) := by
  obtain ⟨-, -, C, hC⟩ := h
  refine ⟨inferInstance, hq, C, fun m => ?_⟩
  have h1 := lift_rank_map_mkQ_degreeLE_le (q := (q : R)) (natRestrictMixed R M f) m
  rw [map_evalAt_natRestrictMixed] at h1
  have h2 := (rank_map_le (natRestrictMixed R M)
    (Submodule.map ((mixedToEnd M q).toLinearMap.flip f) (degreeLE (q : R) (ι ⊕ κ) m))).trans
      (hC m)
  have h3 := h1.trans (Cardinal.lift_le.2 h2)
  rw [Cardinal.lift_natCast] at h3
  rw [Fintype.card_sum, add_comm m 1]
  exact Cardinal.lift_le_nat_iff.1 h3

omit [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ] in
/-- Without integer variables every point has natural coordinates. -/
theorem natPoint_surjective [IsEmpty κ] :
    Function.Surjective (natPoint : (ι ⊕ κ → ℕ) → (ι → ℕ) × (κ → ℤ)) := fun x =>
  ⟨Sum.elim x.1 isEmptyElim, Prod.ext rfl (funext fun j => isEmptyElim j)⟩

/-- Without integer variables, over a domain and for a generic `q`, a function is `q`-holonomic
exactly when the function of natural variables that it restricts to is `q`-holonomic. -/
theorem isQHolonomicMixed_iff_isQHolonomic [IsEmpty κ] [IsDomain R]
    (hq : Function.Injective fun k : ℕ => (q : R) ^ k) (f : (ι → ℕ) × (κ → ℤ) → M) :
    IsQHolonomicMixed q f ↔ IsQHolonomic (q : R) (natRestrictMixed R M f) := by
  refine ⟨fun h => h.isQHolonomic_natRestrictMixed hq, ?_⟩
  rintro ⟨-, -, C, hC⟩
  refine ⟨inferInstance, hq, C, fun m => ?_⟩
  have hinj : Function.Injective (natRestrictMixed R M :
      ((ι → ℕ) × (κ → ℤ) → M) →ₗ[R] ((ι ⊕ κ → ℕ) → M)) :=
    LinearMap.funLeft_injective_of_surjective R M _ natPoint_surjective
  set g := natRestrictMixed R M f with hg
  have hker : (recursionIdeal (q : R) g).restrictScalars R = LinearMap.ker (evalAt (q : R) g) :=
    (ker_evalAt g).symm
  set J := (recursionIdeal (q : R) g).restrictScalars R
  set L := J.liftQ (evalAt (q : R) g) hker.le with hL
  have hLinj : Function.Injective L :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot' _ _ hker)
  have hmap : Submodule.map L (Submodule.map J.mkQ (degreeLE (q : R) (ι ⊕ κ) m)) =
      Submodule.map (evalAt (q : R) g) (degreeLE (q : R) (ι ⊕ κ) m) := by
    rw [← Submodule.map_comp, Submodule.liftQ_mkQ]
  have e1 := (Submodule.equivMapOfInjective L hLinj
    (Submodule.map J.mkQ (degreeLE (q : R) (ι ⊕ κ) m))).lift_rank_eq
  rw [hmap, map_evalAt_natRestrictMixed] at e1
  have e2 := (Submodule.equivMapOfInjective (natRestrictMixed R M) hinj
    (Submodule.map ((mixedToEnd M q).toLinearMap.flip f) (degreeLE (q : R) (ι ⊕ κ) m))).rank_eq
  have h3 := hC m
  rw [Fintype.card_sum, add_comm m 1] at h3
  rw [e2]
  have h4 := Cardinal.lift_le.2 h3
  rw [e1, Cardinal.lift_natCast] at h4
  exact Cardinal.lift_le_nat_iff.1 h4

end Restrict

section Indicator

variable {R : Type*} [CommRing R] {q : R}

/-- The functions
`z ↦ [p 4 = z 3, p 5 = z 4, p 6 = z 5] q ^ (p 0 * (z 0 + z 3)) * q ^ (p 1 * (z 1 + z 4)) *
  q ^ (p 2 * (z 2 + z 5)) * g (z 0 + z 3 + p 3)` of six natural variables, with `g` the
indicator function of the powers of two, are linearly independent for distinct `p`, when `R` is
a domain and the powers of `q` are pairwise distinct. -/
theorem linearIndependent_diagonal_shifts_indicator [IsDomain R]
    (hq : Function.Injective fun n : ℕ => q ^ n) :
    LinearIndependent R (fun p : Fin 7 → ℕ => fun z : Fin 6 → ℕ =>
      if p 4 = z 3 ∧ p 5 = z 4 ∧ p 6 = z 5 then
        q ^ (p 0 * (z 0 + z 3)) * (q ^ (p 1 * (z 1 + z 4)) * (q ^ (p 2 * (z 2 + z 5)) *
          Set.indicator {N : ℕ | ∃ k : ℕ, N = 2 ^ k} (fun _ => (1 : R)) (z 0 + z 3 + p 3)))
      else 0) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc p₀ hp₀
  set B := s.sup (fun p => p 3) with hB
  have hBle : ∀ p ∈ s, p 3 ≤ B := fun p hp => Finset.le_sup (f := fun p => p 3) hp
  set s' := s.filter (fun p => p 4 = p₀ 4 ∧ p 5 = p₀ 5 ∧ p 6 = p₀ 6) with hs'
  have hval : ∀ N0 N1 J : ℕ, ∑ p ∈ s', c p * (q ^ (p 0 * (N0 + p₀ 4)) *
      (q ^ (p 1 * (N1 + p₀ 5)) * (q ^ (p 2 * (J + p₀ 6)) *
        if ∃ k : ℕ, N0 + p₀ 4 + p 3 = 2 ^ k then (1 : R) else 0))) = 0 := by
    intro N0 N1 J
    have h1 := congrFun hc ![N0, N1, J, p₀ 4, p₀ 5, p₀ 6]
    rw [hs', Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (by simpa [Finset.sum_apply] using h1)
    by_cases hp : p 4 = p₀ 4 ∧ p 5 = p₀ 5 ∧ p 6 = p₀ 6
    · simp [hp, Set.indicator_apply]
    · simp [hp]
  set T := ((s'.filter fun p => p 3 = p₀ 3).filter fun p => p 2 = p₀ 2).filter
    fun p => p 1 = p₀ 1 with hT
  have key : ∑ p ∈ T with p 0 = p₀ 0, c p = 0 := by
    refine sum_filter_eq_zero_of_infinite hq T (fun p => p 0) c
      (Set.infinite_of_forall_exists_gt fun N₀ => ?_) (p₀ 0)
    set k := N₀ + B + p₀ 4 + 2 with hk
    have hpow : N₀ + B + p₀ 4 + 2 < 2 ^ k := Nat.lt_two_pow_self
    have hpow' : 2 ^ k = 2 * 2 ^ (N₀ + B + p₀ 4 + 1) := by rw [hk, pow_succ']
    have hpow'' : N₀ + B + p₀ 4 + 1 < 2 ^ (N₀ + B + p₀ 4 + 1) := Nat.lt_two_pow_self
    have hp₀B := hBle p₀ hp₀
    refine ⟨2 ^ k - p₀ 3, ?_, by omega⟩
    obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 + p₀ 4 = 2 ^ k - p₀ 3 := ⟨2 ^ k - p₀ 3 - p₀ 4, by omega⟩
    -- the values of the indicator function at the points that occur
    have h0 : ∀ N1 J : ℕ, ∑ p ∈ s' with p 3 = p₀ 3, c p * q ^ (p 0 * (2 ^ k - p₀ 3)) *
        q ^ (p 1 * (N1 + p₀ 5)) * q ^ (p 2 * (J + p₀ 6)) = 0 := by
      intro N1 J
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (hval N0 N1 J)
      have hpB := hBle p (Finset.mem_of_mem_filter p hp)
      rw [hN0]
      by_cases hp3 : p 3 = p₀ 3
      · have hex : ∃ j : ℕ, 2 ^ k - p₀ 3 + p 3 = 2 ^ j := ⟨k, by omega⟩
        rw [if_pos hp3, if_pos hex]
        ring
      · have hnex : ¬∃ j : ℕ, 2 ^ k - p₀ 3 + p 3 = 2 ^ j := by
          rintro ⟨j, hj⟩
          have hjk : j = k := by
            refine pow_two_eq_of_lt_of_lt ?_ ?_ <;> omega
          subst hjk
          omega
        rw [if_neg hp3, if_neg hnex]
        ring
    -- separate the variable `J`
    have h1 : ∀ N1 : ℕ, ∑ p ∈ (s'.filter fun p => p 3 = p₀ 3) with p 2 = p₀ 2,
        c p * q ^ (p 0 * (2 ^ k - p₀ 3)) * q ^ (p 1 * (N1 + p₀ 5)) = 0 := by
      intro N1
      refine sum_filter_eq_zero_of_infinite hq (s'.filter fun p => p 3 = p₀ 3) (fun p => p 2)
        (fun p => c p * q ^ (p 0 * (2 ^ k - p₀ 3)) * q ^ (p 1 * (N1 + p₀ 5)))
        (Set.infinite_of_forall_exists_gt fun J => ⟨J + 1 + p₀ 6, ?_, by omega⟩) (p₀ 2)
      exact h0 N1 (J + 1)
    -- separate the variable `N1`
    have h2 := sum_filter_eq_zero_of_infinite hq
      ((s'.filter fun p => p 3 = p₀ 3).filter fun p => p 2 = p₀ 2) (fun p => p 1)
      (fun p => c p * q ^ (p 0 * (2 ^ k - p₀ 3)))
      (Set.infinite_of_forall_exists_gt fun N1 => ⟨N1 + 1 + p₀ 5, h1 (N1 + 1), by omega⟩) (p₀ 1)
    exact h2
  rw [Finset.sum_eq_single_of_mem p₀] at key
  · exact key
  · simp [hT, hs', hp₀]
  · intro p hp hne
    simp only [hT, hs', Finset.mem_filter] at hp
    obtain ⟨⟨⟨⟨⟨-, h4, h5, h6⟩, h3⟩, h2⟩, h1⟩, h0⟩ := hp
    refine (hne (funext fun i => ?_)).elim
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6

end Indicator

end QHolonomic

end
