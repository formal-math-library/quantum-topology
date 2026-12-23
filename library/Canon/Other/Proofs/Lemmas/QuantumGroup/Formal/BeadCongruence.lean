import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClaspInvariant

/-!
# Congruences in the bead calculus over formal series

The value of the bead calculus on series is congruent modulo an ideal when the beads and the
crossing elements are.

## Main statements

* `Canon.FormalQuantumGroup.IsReadable.addWord_sub_mem`: congruent beads give congruent values.
-/

open scoped TensorProduct
open PowerSeries MulOpposite

noncomputable section

namespace Canon.FormalQuantumGroup

open SlicedTangle SlicedTangle.StrandTrace

variable {I : Type*} {k : Type*} [CommRing k]

/-- The product of the letters of a word, as a series. -/
def wordSeries : TensorAlgebra k (Polynomial (Free I k)) →ₐ[k] PowerSeries (Free I k) :=
  (polySeries (Free I k)).comp (TensorAlgebra.lift k LinearMap.id)

theorem pairFactors_tprod (f : Fin 2 → Free I k) :
    pairFactors (PiTensorProduct.tprod k f) = f 0 ⊗ₜ f 1 := by
  simp only [pairFactors, LinearMap.comp_apply, LinearEquiv.coe_coe]
  erw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquiv_symm_apply,
    TensorProduct.map_tmul]
  simp
  rfl

@[simp]
theorem wordSeries_ι (p : Polynomial (Free I k)) :
    wordSeries (TensorAlgebra.ι k p) = (p : PowerSeries (Free I k)) := by
  simp [wordSeries, polySeries]

/-- A linear map of series that commutes with `ℏ` and takes one ideal into another. -/
structure IsBeadMap {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (T₁ : TwoSidedIdeal (PowerSeries A)) (T : TwoSidedIdeal (PowerSeries B))
    (G : PowerSeries A →ₗ[k] PowerSeries B) : Prop where
  X_mul : ∀ u, G (X * u) = X * G u
  mem : ∀ u ∈ T₁, G u ∈ T

variable {n : ℕ} (T₁ : TwoSidedIdeal (PowerSeries (Free I k)))
  (T : TwoSidedIdeal (PowerSeries (⨂[k] _ : Fin n, Free I k)))

/-- A functional of words of beads that sees each word through its series, linearly over the
series of scalars and modulo the ideals. -/
def IsReadable {m : ℕ}
    (L : (⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)) : Prop :=
  ∀ (f : Fin m → TensorAlgebra k (Polynomial (Free I k))) (l : Fin m),
    ∃ G : PowerSeries (Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin n, Free I k),
      IsBeadMap T₁ T G ∧
        ∀ a, L (PiTensorProduct.tprod k (Function.update f l a)) = G (wordSeries a)

variable {T₁ T}

namespace IsBeadMap

variable {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  {U : TwoSidedIdeal (PowerSeries A)} {V : TwoSidedIdeal (PowerSeries B)}
  {W : TwoSidedIdeal (PowerSeries C)}

theorem comp {G : PowerSeries B →ₗ[k] PowerSeries C} (hG : IsBeadMap V W G)
    {F : PowerSeries A →ₗ[k] PowerSeries B} (hF : IsBeadMap U V F) : IsBeadMap U W (G ∘ₗ F) :=
  ⟨fun u ↦ by simp [hF.X_mul, hG.X_mul], fun u hu ↦ hG.mem _ (hF.mem u hu)⟩

theorem add {G G' : PowerSeries A →ₗ[k] PowerSeries B} (hG : IsBeadMap U V G)
    (hG' : IsBeadMap U V G') : IsBeadMap U V (G + G') :=
  ⟨fun u ↦ by simp [hG.X_mul, hG'.X_mul, mul_add],
    fun u hu ↦ V.add_mem (hG.mem u hu) (hG'.mem u hu)⟩

theorem zero : IsBeadMap U V (0 : PowerSeries A →ₗ[k] PowerSeries B) :=
  ⟨fun _ ↦ by simp, fun _ _ ↦ V.zero_mem⟩

theorem mulLeft (c : PowerSeries A) : IsBeadMap U U (LinearMap.mulLeft k c) :=
  ⟨fun u ↦ by
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc,
      (PowerSeries.commute_X c).eq, mul_assoc], fun u hu ↦ U.mul_mem_left _ _ hu⟩

theorem mulRight (c : PowerSeries A) : IsBeadMap U U (LinearMap.mulRight k c) :=
  ⟨fun u ↦ by simp [mul_assoc], fun u hu ↦ U.mul_mem_right _ _ hu⟩

/-- The values at multiples of a power of `ℏ`. -/
theorem X_pow_mul {G : PowerSeries A →ₗ[k] PowerSeries B} (hG : IsBeadMap U V G) (p : ℕ)
    (u : PowerSeries A) : G (X ^ p * u) = X ^ p * G u := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', mul_assoc, hG.X_mul, ih, ← mul_assoc, ← pow_succ']

end IsBeadMap

namespace IsReadable

variable {m : ℕ}
  {L L' : (⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
    PowerSeries (⨂[k] _ : Fin n, Free I k)}

theorem add (hL : IsReadable T₁ T L) (hL' : IsReadable T₁ T L') : IsReadable T₁ T (L + L') :=
  fun f l ↦ by
  obtain ⟨G, hG, e⟩ := hL f l
  obtain ⟨G', hG', e'⟩ := hL' f l
  exact ⟨G + G', hG.add hG', fun a ↦ by simp [e, e']⟩

theorem zero : IsReadable T₁ T (0 : (⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k)))
    →ₗ[k] PowerSeries (⨂[k] _ : Fin n, Free I k)) :=
  fun _ _ ↦ ⟨0, IsBeadMap.zero, fun _ ↦ by simp⟩

/-- A bead with series in the ideal gives a value in the ideal. -/
theorem putBead_mem (hL : IsReadable T₁ T L) (i : Fin m) (up : Bool)
    {c : TensorAlgebra k (Polynomial (Free I k))} (hc : wordSeries c ∈ T₁)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.putBead k i up c x) ∈ T := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    obtain ⟨G, hG, e⟩ := hL f i
    rw [map_smul, map_smul, BeadCalculus.putBead_tprod, e]
    refine HAdic.smul_mem_ideal T r (hG.mem _ ?_)
    cases up <;> simp [T₁.mul_mem_left _ _ hc, T₁.mul_mem_right _ _ hc]
  | add x y hx hy => rw [map_add, map_add]; exact T.add_mem hx hy

/-- Putting a bead first keeps a functional readable. -/
theorem putBead (hL : IsReadable T₁ T L) (i : Fin m) (up : Bool)
    (c : TensorAlgebra k (Polynomial (Free I k))) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.putBead k i up c) := fun f l ↦ by
  by_cases hil : i = l
  · subst hil
    obtain ⟨G, hG, e⟩ := hL f i
    cases up
    · exact ⟨G ∘ₗ LinearMap.mulRight k (wordSeries c), hG.comp (IsBeadMap.mulRight _), fun a ↦ by
        simp [BeadCalculus.putBead_tprod, e]⟩
    · exact ⟨G ∘ₗ LinearMap.mulLeft k (wordSeries c), hG.comp (IsBeadMap.mulLeft _), fun a ↦ by
        simp [BeadCalculus.putBead_tprod, e]⟩
  · obtain ⟨G, hG, e⟩ := hL (Function.update f i (if up then c * f i else f i * c)) l
    exact ⟨G, hG, fun a ↦ by
      rw [LinearMap.comp_apply, BeadCalculus.putBead_tprod, Function.update_of_ne hil,
        Function.update_comm (Ne.symm hil), e]⟩

/-- A change in the count of the pieces keeps a functional readable. -/
theorem recount {m' : ℕ} (hL : IsReadable T₁ T L) (h : m' = m) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.recount k h) := by
  subst h
  simpa [BeadCalculus.recount] using hL

end IsReadable

variable {p : ℕ}

/-- Adding a piece keeps a functional readable. -/
theorem IsReadable.appendPiece
    {L : (⨂[k] _ : Fin (p + 1), TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) (c : TensorAlgebra k (Polynomial (Free I k))) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.appendPiece k c) := fun f l ↦ by
  obtain ⟨G, hG, e⟩ := hL (Fin.snoc f c) l.castSucc
  exact ⟨G, hG, fun a ↦ by
    rw [LinearMap.comp_apply, BeadCalculus.appendPiece_tprod, Fin.snoc_update, e]⟩

/-- New pieces with congruent series give congruent values. -/
theorem IsReadable.appendPiece_sub_mem
    {L : (⨂[k] _ : Fin (p + 1), TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) {c c' : TensorAlgebra k (Polynomial (Free I k))}
    (hc : wordSeries c - wordSeries c' ∈ T₁)
    (x : ⨂[k] _ : Fin p, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.appendPiece k c x) - L (BeadCalculus.appendPiece k c' x) ∈ T := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    obtain ⟨G, hG, e⟩ := hL (Fin.snoc f 0) (Fin.last p)
    simp only [map_smul, BeadCalculus.appendPiece_tprod, ← smul_sub]
    refine HAdic.smul_mem_ideal T r ?_
    have hu : ∀ d, (Fin.snoc f d : Fin (p + 1) → TensorAlgebra k (Polynomial (Free I k))) =
        Function.update (Fin.snoc f 0) (Fin.last p) d := fun d ↦ (Fin.update_snoc_last _ _ _).symm
    rw [hu c, hu c', e, e, ← map_sub]
    exact hG.mem _ hc
  | add x y hx hy =>
    simp only [map_add]; rw [add_sub_add_comm]; exact T.add_mem hx hy

/-- Joining two pieces keeps a functional readable. -/
theorem IsReadable.joinPieces
    {L : (⨂[k] _ : Fin p, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) (i j : Fin (p + 1)) (h : i ≠ j) (up : Bool)
    (c : TensorAlgebra k (Polynomial (Free I k))) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.joinPieces k i j h up c) := fun f l ↦ by
  set t := absorb i j h i with ht
  obtain ⟨G₀, hG₀, e₀⟩ := hL (f ∘ j.succAbove) t
  rcases eq_or_ne l j with rfl | hlj
  · have e : ∀ a, Function.update f l a ∘ l.succAbove = f ∘ l.succAbove := fun a ↦
      funext fun q ↦ Function.update_of_ne (Fin.succAbove_ne l q) _ _
    have e' : ∀ a, Function.update f l a (l.succAbove t) = f (l.succAbove t) := fun a ↦
      Function.update_of_ne (Fin.succAbove_ne l t) _ _
    cases up
    · exact ⟨G₀ ∘ₗ LinearMap.mulLeft k (wordSeries (f (l.succAbove t)) * wordSeries c),
        hG₀.comp (IsBeadMap.mulLeft _), fun a ↦ by
          simp [BeadCalculus.joinPieces_tprod, e, ← ht, e₀]⟩
    · exact ⟨G₀ ∘ₗ LinearMap.mulRight k (wordSeries c * wordSeries (f (l.succAbove t))),
        hG₀.comp (IsBeadMap.mulRight _), fun a ↦ by
          simp [BeadCalculus.joinPieces_tprod, e, ← ht, e₀, mul_assoc]⟩
  obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hlj
  have e : ∀ a, Function.update f (j.succAbove s) a ∘ j.succAbove =
      Function.update (f ∘ j.succAbove) s a := fun a ↦
    Function.update_comp_eq_of_injective _ Fin.succAbove_right_injective s a
  have ej : ∀ a, Function.update f (j.succAbove s) a j = f j := fun a ↦
    Function.update_of_ne (Fin.ne_succAbove j s) _ _
  by_cases hst : s = t
  · subst hst
    cases up
    · exact ⟨G₀ ∘ₗ LinearMap.mulRight k (wordSeries c * wordSeries (f j)),
        hG₀.comp (IsBeadMap.mulRight _), fun a ↦ by
          simp [BeadCalculus.joinPieces_tprod, e, ← ht, e₀, mul_assoc]⟩
    · exact ⟨G₀ ∘ₗ LinearMap.mulLeft k (wordSeries (f j) * wordSeries c),
        hG₀.comp (IsBeadMap.mulLeft _), fun a ↦ by
          simp [BeadCalculus.joinPieces_tprod, e, ← ht, e₀, mul_assoc]⟩
  · have et : ∀ a, Function.update f (j.succAbove s) a (j.succAbove t) = f (j.succAbove t) :=
      fun a ↦ Function.update_of_ne (fun e ↦ hst (Fin.succAbove_right_injective e).symm) _ _
    obtain ⟨G, hG, eG⟩ := hL (Function.update (f ∘ j.succAbove) t
      (if up then f j * c * f (j.succAbove t) else f (j.succAbove t) * (c * f j))) s
    exact ⟨G, hG, fun a ↦ by
      rw [LinearMap.comp_apply, BeadCalculus.joinPieces_tprod, ← ht, e, ej, et,
        Function.update_comm hst, eG]⟩

/-- Joins through congruent beads give congruent values. -/
theorem IsReadable.joinPieces_sub_mem
    {L : (⨂[k] _ : Fin p, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) (i j : Fin (p + 1)) (h : i ≠ j) (up : Bool)
    {c c' : TensorAlgebra k (Polynomial (Free I k))} (hc : wordSeries c - wordSeries c' ∈ T₁)
    (x : ⨂[k] _ : Fin (p + 1), TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.joinPieces k i j h up c x) - L (BeadCalculus.joinPieces k i j h up c' x) ∈
      T := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    obtain ⟨G, hG, e⟩ := hL (f ∘ j.succAbove) (absorb i j h i)
    simp only [map_smul, BeadCalculus.joinPieces_tprod, ← smul_sub, e, ← map_sub G]
    refine HAdic.smul_mem_ideal T r (hG.mem _ ?_)
    cases up <;>
      simp only [Bool.false_eq_true, if_true, if_false, map_mul, ← mul_sub, ← sub_mul]
    exacts [T₁.mul_mem_left _ _ (T₁.mul_mem_right _ _ hc),
      T₁.mul_mem_right _ _ (T₁.mul_mem_left _ _ hc)]
  | add x y hx hy =>
    simp only [map_add]; rw [add_sub_add_comm]; exact T.add_mem hx hy

/-- Congruent beads put on a piece give congruent values. -/
theorem IsReadable.putBead_sub_mem {m : ℕ}
    {L : (⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) (i : Fin m) (up : Bool)
    {c c' : TensorAlgebra k (Polynomial (Free I k))} (hc : wordSeries c - wordSeries c' ∈ T₁)
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.putBead k i up c x) - L (BeadCalculus.putBead k i up c' x) ∈ T := by
  have h := hL.putBead_mem i up (c := c - c') (by rwa [map_sub]) x
  rwa [map_sub, LinearMap.sub_apply, map_sub] at h


section Crossing

/-- The extension to series of a linear map out of the coefficients. -/
def extendLinear {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (φ : A →ₗ[k] PowerSeries B) : PowerSeries A →ₗ[k] PowerSeries B where
  toFun u := PowerSeries.mk fun N ↦
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal N, coeff q.2 (φ (coeff q.1 u))
  map_add' u v := by ext N; simp [Finset.sum_add_distrib]
  map_smul' r u := by ext N; simp [Finset.smul_sum]

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem C_smul (c : k) (a : A) : (C (c • a) : PowerSeries A) = c • C a := by
  ext q; rcases q with _ | q <;> simp [coeff_C]

theorem extendLinear_C (φ : A →ₗ[k] PowerSeries B) (a : A) :
    extendLinear φ (C a) = φ a := by
  ext N
  simp only [extendLinear, LinearMap.coe_mk, AddHom.coe_mk, coeff_mk]
  rw [Finset.sum_eq_single (0, N)]
  · simp
  · intro q hq hne
    have : q.1 ≠ 0 := fun h ↦
      hne (Prod.ext h (by simpa [h] using Finset.HasAntidiagonal.mem_antidiagonal.1 hq))
    simp [coeff_C, this]
  · simp

theorem extendLinear_X_mul (φ : A →ₗ[k] PowerSeries B) (u : PowerSeries A) :
    extendLinear φ (X * u) = X * extendLinear φ u := by
  ext N
  rcases N with _ | N
  · simp [extendLinear]
  · simp [extendLinear, Finset.Nat.sum_antidiagonal_succ, coeff_succ_X_mul]

/-- A linear map of series that commutes with `ℏ` has values in an ideal with a power of `ℏ` if
its values at constants are there. -/
theorem mem_of_apply_C {U : TwoSidedIdeal (PowerSeries B)} {N : ℕ}
    (hN : (X : PowerSeries B) ^ N ∈ U)
    (G : PowerSeries A →ₗ[k] PowerSeries B) (hX : ∀ u, G (X * u) = X * G u)
    (h : ∀ a, G (C a) ∈ U) (u : PowerSeries A) : G u ∈ U := by
  have key : ∀ M u, ∃ v ∈ U, ∃ w, G u = v + X ^ M * w := by
    intro M
    induction M with
    | zero => exact fun u ↦ ⟨0, U.zero_mem, G u, by simp⟩
    | succ M ih =>
      intro u
      have e : u = C (coeff 0 u) + X * PowerSeries.mk fun j ↦ coeff (j + 1) u := by
        ext j; rcases j with _ | j <;> simp
      obtain ⟨v, hv, w, hw⟩ := ih (PowerSeries.mk fun j ↦ coeff (j + 1) u)
      refine ⟨G (C (coeff 0 u)) + X * v, U.add_mem (h _) (U.mul_mem_left _ _ hv), w, ?_⟩
      conv_lhs => rw [e, map_add, hX, hw]
      rw [pow_succ', mul_assoc, mul_add, add_assoc]
  obtain ⟨v, hv, w, hw⟩ := key N u
  rw [hw]
  exact U.add_mem hv (U.mul_mem_right _ _ hN)

/-- Right multiplication by a series, as a linear map. -/
def seriesMulRight (z : PowerSeries A) : PowerSeries A →ₗ[k] PowerSeries A :=
  LinearMap.mulRight k z

@[simp]
theorem seriesMulRight_apply (z w : PowerSeries A) : seriesMulRight (k := k) z w = w * z := rfl

/-- The series in the ideal of a power of `ℏ` have no terms below it. -/
theorem mem_span_X_pow {M m : ℕ} {u : PowerSeries A}
    (hu : u ∈ TwoSidedIdeal.span {(X : PowerSeries A) ^ M}) (hm : m < M) : coeff m u = 0 := by
  let J : TwoSidedIdeal (PowerSeries A) := .mk' {y | ∀ i < M, coeff i y = 0}
    (fun i _ ↦ by simp) (fun hx hy i hi ↦ by simp [hx i hi, hy i hi])
    (fun hx i hi ↦ by simp [hx i hi])
    (fun {y z} hz i hi ↦ by
      rw [coeff_mul]
      exact Finset.sum_eq_zero fun q hq ↦ by
        rw [hz q.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega), mul_zero])
    (fun {y z} hy i hi ↦ by
      rw [coeff_mul]
      exact Finset.sum_eq_zero fun q hq ↦ by
        rw [hy q.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega), zero_mul])
  have h : TwoSidedIdeal.span {(X : PowerSeries A) ^ M} ≤ J := TwoSidedIdeal.span_le.2 <| by
    rintro _ rfl
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    exact fun i hi ↦ by simp [coeff_X_pow, hi.ne]
  have := h hu
  rw [TwoSidedIdeal.mem_mk'] at this
  exact this m hm

/-- A linear map of series that commutes with `ℏ` maps a two-sided span into an ideal with a power
of `ℏ` if it maps the generators there between any two constants. -/
theorem mem_of_span {U : TwoSidedIdeal (PowerSeries B)} {N : ℕ}
    (hN : (X : PowerSeries B) ^ N ∈ U) (G : PowerSeries A →ₗ[k] PowerSeries B)
    (hX : ∀ u, G (X * u) = X * G u) {S : Set (PowerSeries A)}
    (hS : ∀ g ∈ S, ∀ a b, G (C a * g * C b) ∈ U) {u : PowerSeries A}
    (hu : u ∈ TwoSidedIdeal.span S) : G u ∈ U := by
  let K : TwoSidedIdeal (PowerSeries A) :=
    .mk' {u | ∀ x y, G (x * u * y) ∈ U} (fun x y ↦ by simp [U.zero_mem])
      (fun hu hv x y ↦ by rw [mul_add, add_mul, map_add]; exact U.add_mem (hu x y) (hv x y))
      (fun hu x y ↦ by rw [mul_neg, neg_mul, map_neg]; exact U.neg_mem (hu x y))
      (fun {c u} hu x y ↦ by rw [← mul_assoc x c u]; exact hu _ _)
      (fun {u c} hu x y ↦ by rw [← mul_assoc x u c, mul_assoc (x * u) c y]; exact hu _ _)
  have hle : TwoSidedIdeal.span S ≤ K := by
    refine TwoSidedIdeal.span_le.2 fun g hg ↦ ?_
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_mk']
    intro x y
    refine mem_of_apply_C hN (G ∘ₗ seriesMulRight y ∘ₗ seriesMulRight g)
      (fun u ↦ by simp [mul_assoc, hX]) (fun a ↦ ?_) x
    refine mem_of_apply_C hN (G ∘ₗ HAdic.seriesMulLeft (C a * g))
      (fun u ↦ by
        simp only [LinearMap.comp_apply, HAdic.seriesMulLeft_apply]
        rw [← mul_assoc, (PowerSeries.commute_X (C a * g)).eq, mul_assoc, hX]) (hS g hg a) y
  have := hle hu
  rw [TwoSidedIdeal.mem_mk'] at this
  simpa using this 1 1

variable {m : ℕ} {L : (⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) →ₗ[k]
    PowerSeries (⨂[k] _ : Fin n, Free I k)}
  {leg leg' : Bool → Polynomial (Free I k) →ₗ[k] TensorAlgebra k (Polynomial (Free I k))}
  {σ : Bool → PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k)}

/-- A series in one leg between constant elementary tensors. -/
theorem C_leg_C (g g' : Fin 2 → Free I k) (l : Fin 2) (r : PowerSeries (Free I k)) :
    C (PiTensorProduct.tprod k g) * legSeries (k := k) l r * C (PiTensorProduct.tprod k g') =
      if l = 0 then legSeries 0 (C (g 0) * r * C (g' 0)) * legSeries 1 (C (g 1 * g' 1))
      else legSeries 0 (C (g 0 * g' 0)) * legSeries 1 (C (g 1) * r * C (g' 1)) := by
  have hc : ∀ u v : PowerSeries (Free I k), legSeries (k := k) (1 : Fin 2) v * legSeries 0 u =
      legSeries (k := k) 0 u * legSeries 1 v :=
    fun u v ↦ (commute_legSeries u v).eq.symm
  rw [C_tprod_two g, C_tprod_two g']
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · rw [if_pos rfl]
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (legSeries 1 (C (g 1))) (legSeries 0 r), hc, mul_assoc,
      ← mul_assoc (legSeries 1 (C (g 1))) (legSeries 0 (C (g' 0))), hc, mul_assoc]
  · rw [if_neg (by decide)]
    simp only [map_mul, mul_assoc]
    rw [← mul_assoc (legSeries 1 r) (legSeries 0 (C (g' 0))), hc, mul_assoc,
      ← mul_assoc (legSeries 1 (C (g 1))) (legSeries 0 (C (g' 0))), hc, mul_assoc]

/-- The legs put as beads. -/
theorem putLegs_tmul
    (leg : Bool → Polynomial (Free I k) →ₗ[k] TensorAlgebra k (Polynomial (Free I k)))
    (i j : Fin m) (upi upj : Bool) (a b : Polynomial (Free I k))
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    BeadCalculus.putLegs k leg i j upi upj (a ⊗ₜ b) x =
      BeadCalculus.putBead k i upi (leg upi a) (BeadCalculus.putBead k j upj (leg upj b) x) := by
  simp [BeadCalculus.putLegs]

/-- Putting the two legs of a crossing first keeps a functional readable. -/
theorem IsReadable.putLegs (hL : IsReadable T₁ T L)
    (leg : Bool → Polynomial (Free I k) →ₗ[k] TensorAlgebra k (Polynomial (Free I k)))
    (i j : Fin m) (upi upj : Bool) (z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k)) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.putLegs k leg i j upi upj z) := by
  induction z using TensorProduct.induction_on with
  | zero => simpa using IsReadable.zero
  | tmul a b =>
    rw [show L ∘ₗ BeadCalculus.putLegs k leg i j upi upj (a ⊗ₜ b) =
      (L ∘ₗ BeadCalculus.putBead k i upi (leg upi a)) ∘ₗ
        BeadCalculus.putBead k j upj (leg upj b) from
          LinearMap.ext fun x ↦ by simp [putLegs_tmul]]
    exact (hL.putBead i upi _).putBead j upj _
  | add y z hy hz => rw [map_add, LinearMap.comp_add]; exact hy.add hz

/-- Congruent leg maps give congruent values. -/
theorem IsReadable.putLegs_sub_putLegs (hL : IsReadable T₁ T L) (i j : Fin m) (upi upj : Bool)
    (hleg : ∀ b z, wordSeries (leg b z) - wordSeries (leg' b z) ∈ T₁)
    (z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k))
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.putLegs k leg i j upi upj z x) -
      L (BeadCalculus.putLegs k leg' i j upi upj z x) ∈ T := by
  induction z using TensorProduct.induction_on with
  | zero => simp [T.zero_mem]
  | tmul a b =>
    have h₁ : L (BeadCalculus.putBead k i upi (leg upi a - leg' upi a)
        (BeadCalculus.putBead k j upj (leg upj b) x)) ∈ T :=
      hL.putBead_mem i upi (by rw [map_sub]; exact hleg _ _) _
    have h₂ : (L ∘ₗ BeadCalculus.putBead k i upi (leg' upi a))
        (BeadCalculus.putBead k j upj (leg upj b - leg' upj b) x) ∈ T :=
      (hL.putBead i upi _).putBead_mem j upj (by rw [map_sub]; exact hleg _ _) _
    have := T.add_mem h₁ h₂
    simpa [putLegs_tmul] using this
  | add y z hy hz =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_sub_add_comm]
    exact T.add_mem hy hz

variable {N : ℕ}

/-- Crossing elements that are congruent as series over the square give congruent values. -/
theorem IsReadable.putLegs_mem (hL : IsReadable T₁ T L) (hN : (X : PowerSeries _) ^ N ∈ T)
    (hσ : ∀ b, IsBeadMap T₁ T₁ (σ b))
    (hleg : ∀ b z, wordSeries (leg b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁)
    (i j : Fin m) (upi upj : Bool) {z : Polynomial (Free I k) ⊗[k] Polynomial (Free I k)}
    (hz : pairSeries z ∈ TwoSidedIdeal.span
      {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x})
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.putLegs k leg i j upi upj z x) ∈ T := by
  induction x using PiTensorProduct.induction_on with
  | add x y hx hy => rw [map_add, map_add]; exact T.add_mem hx hy
  | smul_tprod r f =>
  rw [map_smul, map_smul]
  refine HAdic.smul_mem_ideal T r ?_
  set V : Polynomial (Free I k) ⊗[k] Polynomial (Free I k) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k) :=
    L ∘ₗ LinearMap.applyₗ (PiTensorProduct.tprod k f) ∘ₗ
      BeadCalculus.putLegs k leg i j upi upj with hV
  change V z ∈ T
  have hfst : ∀ b, ∃ G, IsBeadMap T₁ T G ∧
      ∀ a : Polynomial (Free I k), V (a ⊗ₜ b) - G (a : PowerSeries (Free I k)) ∈ T := fun b ↦ by
    set f' := Function.update f j
      (if upj then leg upj b * f j else f j * leg upj b) with hf'
    obtain ⟨G, hG, e⟩ := hL f' i
    set side : PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k) :=
      if upi then LinearMap.mulRight k (wordSeries (f' i))
      else LinearMap.mulLeft k (wordSeries (f' i)) with hs
    have hside : IsBeadMap T₁ T₁ side := by
      cases upi
      · exact IsBeadMap.mulLeft _
      · exact IsBeadMap.mulRight _
    refine ⟨G ∘ₗ side ∘ₗ σ upi, hG.comp (hside.comp (hσ _)), fun a ↦ ?_⟩
    have e₁ : V (a ⊗ₜ b) = G (side (wordSeries (leg upi a))) := by
      simp only [hV, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, putLegs_tmul,
        BeadCalculus.putBead_tprod, ← hf', e, hs]
      cases upi <;> simp
    rw [e₁, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← map_sub]
    exact hG.mem _ (hside.mem _ (hleg _ _))
  have hsnd : ∀ a, ∃ G, IsBeadMap T₁ T G ∧
      ∀ b : Polynomial (Free I k), V (a ⊗ₜ b) - G (b : PowerSeries (Free I k)) ∈ T := fun a ↦ by
    obtain ⟨G, hG, e⟩ := hL.putBead i upi (leg upi a) f j
    set side : PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k) :=
      if upj then LinearMap.mulRight k (wordSeries (f j))
      else LinearMap.mulLeft k (wordSeries (f j)) with hs
    have hside : IsBeadMap T₁ T₁ side := by
      cases upj
      · exact IsBeadMap.mulLeft _
      · exact IsBeadMap.mulRight _
    refine ⟨G ∘ₗ side ∘ₗ σ upj, hG.comp (hside.comp (hσ _)), fun b ↦ ?_⟩
    have e₁ : V (a ⊗ₜ b) = G (side (wordSeries (leg upj b))) := by
      simp only [hV, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, putLegs_tmul, hs]
      rw [BeadCalculus.putBead_tprod k j upj, ← LinearMap.comp_apply L, e]
      cases upj <;> simp
    rw [e₁, LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← map_sub]
    exact hG.mem _ (hside.mem _ (hleg _ _))
  set φ : (⨂[k] _ : Fin 2, Free I k) →ₗ[k] PowerSeries (⨂[k] _ : Fin n, Free I k) :=
    V ∘ₗ TensorProduct.map ((Polynomial.monomial 0).restrictScalars k)
      ((Polynomial.monomial 0).restrictScalars k) ∘ₗ pairFactors with hφ
  set M := extendLinear φ
  have hMX : ∀ p u, M (X ^ p * u) = X ^ p * M u := fun p u ↦ by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ', mul_assoc, extendLinear_X_mul, ih, ← mul_assoc, ← pow_succ']
  have hM : ∀ a b : Free I k, M (legSeries 0 (C a) * legSeries 1 (C b)) =
      V ((Polynomial.C a) ⊗ₜ (Polynomial.C b)) := fun a b ↦ by
    have hab := C_tprod_two (k := k) ![a, b]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hab
    rw [← hab, extendLinear_C, hφ]
    simp [pairFactors_tprod]
  have hleft : ∀ b, ∀ r ∈ T₁, M (legSeries 0 r * legSeries 1 (C b)) ∈ T := fun b r hr ↦ by
    obtain ⟨G, hG, e⟩ := hfst (Polynomial.C b)
    have := mem_of_apply_C hN (M ∘ₗ seriesMulRight (legSeries (k := k) 1 (C b)) ∘ₗ
        (legSeries (k := k) (0 : Fin 2)).toLinearMap - G)
      (fun u ↦ by
        simp [legSeries, mapAlgHom_apply, mul_assoc, M, extendLinear_X_mul, hG.X_mul, mul_sub])
      (fun a ↦ by simpa [hM] using e (Polynomial.C a)) r
    have := T.add_mem this (hG.mem r hr)
    simpa using this
  have hright : ∀ a, ∀ r ∈ T₁, M (legSeries 0 (C a) * legSeries 1 r) ∈ T := fun a r hr ↦ by
    obtain ⟨G, hG, e⟩ := hsnd (Polynomial.C a)
    have := mem_of_apply_C hN (M ∘ₗ HAdic.seriesMulLeft (legSeries (k := k) 0 (C a)) ∘ₗ
        (legSeries (k := k) (1 : Fin 2)).toLinearMap - G)
      (fun u ↦ by
        have hc : ∀ w : PowerSeries (⨂[k] _ : Fin 2, Free I k),
            legSeries (k := k) 0 (C a) * (X * w) = X * (legSeries (k := k) 0 (C a) * w) :=
          fun w ↦ by rw [← mul_assoc, (PowerSeries.commute_X _).eq, mul_assoc]
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
          HAdic.seriesMulLeft_apply, hG.X_mul, mul_sub]
        rw [show legSeries (k := k) (1 : Fin 2) (X : PowerSeries (Free I k)) = X by
          simp [legSeries, mapAlgHom_apply], hc, extendLinear_X_mul])
      (fun b ↦ by simpa [hM] using e (Polynomial.C b)) r
    have := T.add_mem this (hG.mem r hr)
    simpa using this
  have hspan : M (pairSeries z) ∈ T := by
    refine mem_of_span hN M (fun u ↦ extendLinear_X_mul φ u) ?_ hz
    rintro _ ⟨l, r, hr, rfl⟩ a b
    induction a using PiTensorProduct.induction_on with
    | add a a' ha ha' => rw [map_add, add_mul, add_mul, map_add]; exact T.add_mem ha ha'
    | smul_tprod c g =>
    rw [C_smul, smul_mul_assoc, smul_mul_assoc, map_smul]
    refine HAdic.smul_mem_ideal T c ?_
    induction b using PiTensorProduct.induction_on with
    | add b b' hb hb' => rw [map_add, mul_add, map_add]; exact T.add_mem hb hb'
    | smul_tprod c g' =>
    rw [C_smul, mul_smul_comm, map_smul]
    refine HAdic.smul_mem_ideal T c ?_
    rw [C_leg_C g g' l r]
    fin_cases l
    · exact hleft _ _ (T₁.mul_mem_right _ _ (T₁.mul_mem_left _ _ hr))
    · exact hright _ _ (T₁.mul_mem_right _ _ (T₁.mul_mem_left _ _ hr))
  have hdiff : ∀ d, V d - M (pairSeries d) ∈ T := by
    intro d
    induction d using TensorProduct.induction_on with
    | zero => simp [T.zero_mem]
    | add y z hy hz => rw [map_add, map_add, map_add, add_sub_add_comm]; exact T.add_mem hy hz
    | tmul a b =>
    induction a using Polynomial.induction_on' with
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, add_sub_add_comm]
      exact T.add_mem ha ha'
    | monomial p a =>
    induction b using Polynomial.induction_on' with
    | add b b' hb hb' =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, add_sub_add_comm]
      exact T.add_mem hb hb'
    | monomial q b =>
    obtain ⟨G, hG, e⟩ := hfst (Polynomial.monomial q b)
    obtain ⟨G', hG', e'⟩ := hsnd (Polynomial.C a)
    have hmon : ∀ (p : ℕ) (a : Free I k), ((Polynomial.monomial p a : Polynomial (Free I k)) :
        PowerSeries (Free I k)) = X ^ p * C a := fun p a ↦ by
      rw [Polynomial.coe_monomial, monomial_eq_C_mul_X_pow, (PowerSeries.commute_X_pow _ _).eq]
    have h₁ := e (Polynomial.monomial p a)
    have h₂ := T.mul_mem_left (X ^ p) _ (e (Polynomial.C a))
    have h₃ := T.mul_mem_left (X ^ p) _ (e' (Polynomial.monomial q b))
    have h₄ := T.mul_mem_left (X ^ p * X ^ q) _ (e' (Polynomial.C b))
    rw [hmon, hG.X_pow_mul] at h₁
    rw [hmon, hG'.X_pow_mul] at h₃
    simp only [Polynomial.coe_C] at h₂ h₄
    have := T.add_mem (T.sub_mem h₁ h₂) (T.sub_mem h₃ h₄)
    convert this using 1
    have hX : ∀ (l : Fin 2) (p : ℕ) (u : PowerSeries (Free I k)),
        legSeries (k := k) l (X ^ p * u) = X ^ p * legSeries l u := fun l p u ↦ by
      simp [legSeries, mapAlgHom_apply]
    rw [pairSeries_tmul, hmon, hmon, hX, hX, mul_assoc (X ^ p),
      ← mul_assoc (legSeries 0 (C a)), (PowerSeries.commute_X_pow _ q).eq,
      mul_assoc (X ^ q), hMX, hMX, hM]
    simp only [mul_sub, ← mul_assoc]
    abel
  have := T.add_mem (hdiff z) hspan
  simpa using this

/-- Congruent leg maps and crossing elements give congruent values. -/
theorem IsReadable.putLegs_sub_mem (hL : IsReadable T₁ T L) (hN : (X : PowerSeries _) ^ N ∈ T)
    (hσ : ∀ b, IsBeadMap T₁ T₁ (σ b))
    (hleg : ∀ b z, wordSeries (leg b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁)
    (hleg' : ∀ b z, wordSeries (leg' b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁)
    (i j : Fin m) (upi upj : Bool) {z z' : Polynomial (Free I k) ⊗[k] Polynomial (Free I k)}
    (hz : pairSeries z - pairSeries z' ∈ TwoSidedIdeal.span
      {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x})
    (x : ⨂[k] _ : Fin m, TensorAlgebra k (Polynomial (Free I k))) :
    L (BeadCalculus.putLegs k leg i j upi upj z x) -
      L (BeadCalculus.putLegs k leg' i j upi upj z' x) ∈ T := by
  have h₁ := hL.putLegs_sub_putLegs i j upi upj (leg := leg) (leg' := leg')
    (fun b w ↦ by simpa using T₁.sub_mem (hleg b w) (hleg' b w)) z x
  have h₂ := hL.putLegs_mem hN hσ hleg' i j upi upj (z := z - z') (by rwa [map_sub]) x
  rw [map_sub, LinearMap.sub_apply, map_sub] at h₂
  have h := T.add_mem h₁ h₂
  rwa [sub_add_sub_cancel] at h

end Crossing

section Word

variable {s : List (TangleEnd Unit)}
  {leg leg' : Bool → Polynomial (Free I k) →ₗ[k] TensorAlgebra k (Polynomial (Free I k))}
  {σ : Bool → PowerSeries (Free I k) →ₗ[k] PowerSeries (Free I k)}
  {cr cr' : Bool → Polynomial (Free I k) ⊗[k] Polynomial (Free I k)}
  {cup cup' cap cap' : TangleEnd Unit → TensorAlgebra k (Polynomial (Free I k))}

/-- A slice keeps a functional readable. -/
theorem IsReadable.addSlice (x : Slice Unit (NoCoupon Unit)) (p : StrandTrace s x.src)
    {L : BeadCalculus.Words k (Polynomial (Free I k)) (StrandTrace.addSlice x p) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) :
    IsReadable T₁ T (L ∘ₗ BeadCalculus.addSlice leg cr cup cap x p) := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing a b o =>
    simp only [BeadCalculus.addSlice, BeadCalculus.addCrossing]
    cases o
    · exact hL.putLegs leg _ _ _ _ _
    · exact hL.putLegs leg _ _ _ _ _
  | cup a => exact hL.appendPiece (cup a)
  | cap a =>
    obtain ⟨_ | q, top, bottom⟩ := p
    · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
    simp only [BeadCalculus.addSlice, BeadCalculus.addCap]
    split_ifs with h
    · exact (hL.recount _).putBead _ _ _
    · exact (hL.recount _).joinPieces _ _ _ _ _
  | coupon box => exact nomatch box

variable {N : ℕ} (hN : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ^ N ∈ T)
  (hσ : ∀ b, IsBeadMap T₁ T₁ (σ b))
  (hleg : ∀ b z, wordSeries (leg b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁)
  (hleg' : ∀ b z, wordSeries (leg' b z) - σ b (z : PowerSeries (Free I k)) ∈ T₁)
  (hcr : ∀ o, pairSeries (cr o) - pairSeries (cr' o) ∈ TwoSidedIdeal.span
    {x | ∃ (l : Fin 2) (r : _), r ∈ T₁ ∧ legSeries (k := k) l r = x})
  (hcup : ∀ a, wordSeries (cup a) - wordSeries (cup' a) ∈ T₁)
  (hcap : ∀ a, wordSeries (cap a) - wordSeries (cap' a) ∈ T₁)

include hN hσ hleg hleg' hcr hcup hcap

/-- Congruent beads on a slice give congruent values. -/
theorem IsReadable.addSlice_sub_mem (x : Slice Unit (NoCoupon Unit)) (p : StrandTrace s x.src)
    {L : BeadCalculus.Words k (Polynomial (Free I k)) (StrandTrace.addSlice x p) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)}
    (hL : IsReadable T₁ T L) (u : BeadCalculus.Words k (Polynomial (Free I k)) p) :
    L (BeadCalculus.addSlice leg cr cup cap x p u) -
      L (BeadCalculus.addSlice leg' cr' cup' cap' x p u) ∈ T := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | crossing a b o =>
    simp only [BeadCalculus.addSlice, BeadCalculus.addCrossing]
    cases o
    · exact hL.putLegs_sub_mem hN hσ hleg hleg' _ _ _ _ (hcr _) u
    · exact hL.putLegs_sub_mem hN hσ hleg hleg' _ _ _ _ (hcr _) u
  | cup a => exact hL.appendPiece_sub_mem (hcup a) u
  | cap a =>
    obtain ⟨_ | q, top, bottom⟩ := p
    · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
    simp only [BeadCalculus.addSlice, BeadCalculus.addCap]
    split_ifs with h
    · exact (hL.recount _).putBead_sub_mem _ _ (hcap a) u
    · exact (hL.recount _).joinPieces_sub_mem _ _ _ _ (hcap a) u
  | coupon box => exact nomatch box

omit hN hσ hleg hleg' hcr hcup hcap in
/-- A word of slices keeps a functional readable. -/
theorem IsReadable.addWord : ∀ {t u : List (TangleEnd Unit)}
    (w : List (Slice Unit (NoCoupon Unit))) (h : IsPath t w u) (p : StrandTrace s t)
    {L : BeadCalculus.Words k (Polynomial (Free I k)) (StrandTrace.addWord w h p) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)},
    IsReadable T₁ T L → IsReadable T₁ T (L ∘ₗ BeadCalculus.addWord leg cr cup cap w h p) := by
  intro t u w
  induction w generalizing t with
  | nil => intro h p L hL; exact hL.recount _
  | cons y w ih =>
    intro h p L hL
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    simp only [BeadCalculus.addWord]
    exact (IsReadable.addSlice y p (ih h₂ _ hL)).recount _

/-- Congruent beads give congruent values of the calculus on a word of slices. -/
theorem IsReadable.addWord_sub_mem : ∀ {t u : List (TangleEnd Unit)}
    (w : List (Slice Unit (NoCoupon Unit))) (h : IsPath t w u) (p : StrandTrace s t)
    {L : BeadCalculus.Words k (Polynomial (Free I k)) (StrandTrace.addWord w h p) →ₗ[k]
      PowerSeries (⨂[k] _ : Fin n, Free I k)},
    IsReadable T₁ T L → ∀ v,
      L (BeadCalculus.addWord leg cr cup cap w h p v) -
        L (BeadCalculus.addWord leg' cr' cup' cap' w h p v) ∈ T := by
  intro t u w
  induction w generalizing t with
  | nil => intro h p L _ v; simp [BeadCalculus.addWord, T.zero_mem]
  | cons y w ih =>
    intro h p L hL v
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    simp only [BeadCalculus.addWord, LinearMap.comp_apply]
    have e₁ := ih h₂ _ hL (BeadCalculus.addSlice leg cr cup cap y p (BeadCalculus.recount k rfl v))
    have e₂ := IsReadable.addSlice_sub_mem hN hσ hleg hleg' hcr hcup hcap y p
      (IsReadable.addWord (leg := leg') (cr := cr') (cup := cup') (cap := cap') w h₂ _ hL)
      (BeadCalculus.recount k rfl v)
    have e := T.add_mem e₁ e₂
    convert e using 1
    exact (sub_add_sub_cancel _ _ _).symm

end Word

end Canon.FormalQuantumGroup

end
