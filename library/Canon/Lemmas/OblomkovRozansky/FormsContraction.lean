import Canon.Lemmas.MatrixFactorization.KoszulOperators
import Canon.Lemmas.OblomkovRozansky.HyperDifferential
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Contracting the Chevalley–Eilenberg forms with a family of operators

Let `C` be operators indexed by the roots whose commutators with the infinitesimal action are those
of the entries of `γ⁻¹ H γ - H` for an upper triangular normaliser `γ`.  The anticommutator of the
differential of forms with the contraction by `C` is the operator `∑ C a X a` on the values plus
the weight of the form (`ceMap_contractForms_add`).  So if `∑ C a X a` is locally finite with
natural eigenvalues, the forms of positive degree are exact (`exists_ceMap_eq`).
-/

noncomputable section

open MatrixFactorization Polynomial

namespace OblomkovRozansky

variable {n : ℕ} {I W : Type*} [LinearOrder I] [AddCommGroup W] [Module ℂ W]

/-! ### Operators on forms with values in a vector space -/

/-- Left multiplication by a generator. -/
def formsExt (a : I) : Module.End ℂ (Finset I → W) where
  toFun x T := if a ∈ T then Forms.shuffle {a} (T.erase a) • x (T.erase a) else 0
  map_add' x y := funext fun T => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := funext fun T => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm r]

/-- The derivation that removes a generator from the left. -/
def formsInt (a : I) : Module.End ℂ (Finset I → W) where
  toFun x T := if a ∈ T then 0 else Forms.shuffle {a} T • x (insert a T)
  map_add' x y := funext fun T => by
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r x := funext fun T => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm r]

variable (I) in
/-- An operator on the values, on forms. -/
def formsMap : Module.End ℂ W →ₐ[ℂ] Module.End ℂ (Finset I → W) where
  toFun F := LinearMap.pi fun T => F ∘ₗ LinearMap.proj T
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [LinearOrder I] in
/-- An operator on the values, on a component. -/
theorem formsMap_apply (F : Module.End ℂ W) (x : Finset I → W) (T : Finset I) :
    formsMap I F x T = F (x T) :=
  rfl

/-- The generators commute with operators on the values. -/
theorem commute_formsExt_formsMap (a : I) (F : Module.End ℂ W) :
    Commute (formsExt a) (formsMap I F) :=
  LinearMap.ext fun x => funext fun T => by
    show (if a ∈ T then _ else _) = F (if a ∈ T then _ else _)
    split_ifs <;> simp [formsMap_apply]

/-- The derivations that remove generators commute with operators on the values. -/
theorem commute_formsInt_formsMap (a : I) (F : Module.End ℂ W) :
    Commute (formsInt a) (formsMap I F) :=
  LinearMap.ext fun x => funext fun T => by
    show (if a ∈ T then _ else _) = F (if a ∈ T then _ else _)
    split_ifs <;> simp [formsMap_apply]

/-- The left product with a generator, on constant forms. -/
theorem formsExt_apply {Z : Type*} (a : I) (m : Finset I → Z → W) (T : Finset I) (z : Z) :
    Forms.ext a m T z = formsExt a (fun U => m U z) T :=
  Forms.ext_apply a m T z

/-- The derivation that removes a generator, on constant forms. -/
theorem formsInt_apply {Z : Type*} (a : I) (m : Finset I → Z → W) (T : Finset I) (z : Z) :
    Forms.int a m T z = formsInt a (fun U => m U z) T :=
  rfl

/-- A generator times the derivation that removes it counts the generator. -/
theorem formsExt_mul_formsInt (a : I) (x : Finset I → W) (T : Finset I) :
    (formsExt a * formsInt a : Module.End ℂ (Finset I → W)) x T = if a ∈ T then x T else 0 := by
  show (if a ∈ T then _ else _) = _
  split_ifs with h
  · show Forms.shuffle {a} (T.erase a) • (if a ∈ T.erase a then _ else _) = _
    rw [if_neg (Finset.notMem_erase a T), Finset.insert_erase h, smul_smul,
      Forms.shuffle_mul_self, one_smul]
  · rfl

/-- A generator and a derivation that removes one anticommute up to the pairing. -/
theorem formsInt_mul_formsExt [Fintype I] (a b : I) :
    (formsInt b * formsExt a : Module.End ℂ (Finset I → W)) =
      (if a = b then 1 else 0) - formsExt a * formsInt b := by
  have hs : Forms.totalSign LinearMap.id (Forms.single {a} fun _ : Unit => (1 : ℂ)) =
      -Forms.single {a} fun _ : Unit => (1 : ℂ) := by
    rw [Forms.totalSign_single]
    funext S z
    by_cases hS : S = {a}
    · subst hS
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne hS]
  refine LinearMap.ext fun x => funext fun T => ?_
  have h := Forms.int_mul (LinearMap.lsmul ℂ W) LinearMap.id b
    (Forms.single {a} fun _ : Unit => (1 : ℂ)) fun U _ => x U
  rw [← Forms.ext, hs, Forms.neg_mul, ← Forms.ext, ← sub_eq_add_neg, Forms.int_single] at h
  have h' := congrFun (congrFun h T) ()
  rw [formsInt_apply, Pi.sub_apply, Pi.sub_apply, formsExt_apply] at h'
  simp only [formsExt_apply, formsInt_apply] at h'
  rw [Module.End.mul_apply, LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply]
  refine h'.trans (congrArg (· - _) ?_)
  by_cases hab : a = b
  · subst hab
    rw [if_pos (Finset.mem_singleton_self a), if_pos rfl, Finset.erase_singleton,
      Forms.shuffle_empty_right, one_smul, Forms.single_empty_mul]
    simp
  · rw [if_neg (by simpa [eq_comm] using hab), if_neg hab, Forms.zero_mul]
    rfl

/-- The derivations that remove generators anticommute. -/
theorem formsInt_mul_formsInt (a b : I) :
    (formsInt a * formsInt b : Module.End ℂ (Finset I → W)) =
      (-(formsInt b * formsInt a) : Module.End ℂ (Finset I → W)) := by
  refine LinearMap.ext fun x => funext fun S => ?_
  exact congrFun (congrFun (Forms.int_int a b fun U (_ : Unit) => x U) S) ()

/-- The anticommutator of a generator with values acted on, and a contraction. -/
theorem formsExt_anticommutator [Fintype I] (a c : I) (X C : Module.End ℂ W) :
    formsExt a * formsMap I X * (formsMap I C * formsInt c) +
        formsMap I C * formsInt c * (formsExt a * formsMap I X) =
      formsMap I (X * C - C * X) * (formsExt a * formsInt c) +
        if a = c then formsMap I (C * X) else 0 := by
  have hE := (commute_formsExt_formsMap (I := I) a (X * C)).eq
  have hι : formsInt c * formsExt a * formsMap I X =
      (if a = c then formsMap I X else 0) - formsMap I X * (formsExt a * formsInt c) := by
    rw [formsInt_mul_formsExt, sub_mul, ite_mul, one_mul, zero_mul,
      ((commute_formsExt_formsMap a X).mul_left (commute_formsInt_formsMap c X)).eq]
  calc _ = formsExt a * formsMap I (X * C) * formsInt c +
        formsMap I C * (formsInt c * formsExt a * formsMap I X) := by
        rw [map_mul]; simp only [mul_assoc]
    _ = _ := by
        rw [hE, hι, map_sub, map_mul, map_mul, mul_sub, sub_mul, mul_ite, mul_zero]
        simp only [mul_assoc]
        abel

/-- The anticommutator of the bracket with a contraction. -/
theorem bracket_anticommutator [Fintype I] (p q a c : I) (C : Module.End ℂ W) :
    formsExt p * formsExt q * formsInt a * (formsMap I C * formsInt c) +
        formsMap I C * formsInt c * (formsExt p * formsExt q * formsInt a) =
      (if p = c then formsMap I C * (formsExt q * formsInt a) else 0) -
        if q = c then formsMap I C * (formsExt p * formsInt a) else 0 := by
  have hC : formsExt p * formsExt q * formsInt a * formsMap I C =
      formsMap I C * (formsExt p * formsExt q * formsInt a) :=
    (((commute_formsExt_formsMap p C).mul_left (commute_formsExt_formsMap q C)).mul_left
      (commute_formsInt_formsMap a C)).eq
  have hι : (formsInt c * (formsExt p * formsExt q * formsInt a) : Module.End ℂ (Finset I → W)) =
      (if p = c then formsExt q * formsInt a else 0) -
        ((if q = c then formsExt p * formsInt a else 0) -
          formsExt p * formsExt q * (formsInt c * formsInt a)) := by
    rw [← mul_assoc, ← mul_assoc, formsInt_mul_formsExt, sub_mul, sub_mul, ite_mul, ite_mul,
      one_mul, zero_mul, zero_mul, mul_assoc (formsExt p) (formsInt c), formsInt_mul_formsExt,
      mul_sub, sub_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
    simp only [mul_assoc]
  rw [← mul_assoc, hC, mul_assoc (formsMap I C), mul_assoc (formsMap I C), hι,
    mul_assoc (formsExt p * formsExt q) (formsInt a), formsInt_mul_formsInt a c]
  have hneg : ∀ u v w : Module.End ℂ (Finset I → W), u * (v * -w) = -(u * (v * w)) :=
    fun u v w => LinearMap.ext fun x => by simp [Module.End.mul_apply]
  rw [hneg, mul_sub, mul_sub, mul_ite, mul_ite, mul_zero]
  abel

/-- The contraction of forms with operators indexed by the generators. -/
def contractForms [Fintype I] (C : I → Module.End ℂ W) : Module.End ℂ (Finset I → W) :=
  ∑ c, formsMap I (C c) * formsInt c

/-- The anticommutator of the differential of forms for any operators of the roots with a
contraction. -/
theorem forms_contraction_anticommutator {ℓ : ℕ} (X C : Root n ℓ → Module.End ℂ W) :
    (∑ a : Root n ℓ, (formsExt a * formsMap (Root n ℓ) (X a) -
        ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
            formsInt a)) * contractForms C +
      contractForms C * ∑ a : Root n ℓ, (formsExt a * formsMap (Root n ℓ) (X a) -
        ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
            formsInt a) =
      ∑ b, ∑ c, formsMap (Root n ℓ) (X b * C c - C c * X b) * (formsExt b * formsInt c) +
          formsMap (Root n ℓ) (∑ a, C a * X a) -
        (∑ a : Root n ℓ, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            formsMap (Root n ℓ) (C (Root.mk a.copy a.row j j.2.1)) *
              (formsExt (Root.mk a.copy j a.col j.2.2) * formsInt a) -
          ∑ a : Root n ℓ, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            formsMap (Root n ℓ) (C (Root.mk a.copy j a.col j.2.2)) *
              (formsExt (Root.mk a.copy a.row j j.2.1) * formsInt a)) := by
  classical
  let V := formsMap (I := Root n ℓ) (W := W)
  let E : Root n ℓ → Module.End ℂ (Finset (Root n ℓ) → W) := formsExt
  let ι : Root n ℓ → Module.End ℂ (Finset (Root n ℓ) → W) := formsInt
  have e2 : ∑ a, ∑ c, (if a = c then V (C c * X a) else 0) = V (∑ a, C a * X a) := by
    simp [V, map_sum]
  have e3 : ∑ a, ∑ c, (E a * V (X a) * (V (C c) * ι c) +
      V (C c) * ι c * (E a * V (X a))) =
      ∑ b, ∑ c, V (X b * C c - C c * X b) * (E b * ι c) +
        V (∑ a, C a * X a) := by
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => formsExt_anticommutator a c _ _
  have e4 : ∑ a : Root n ℓ, ∑ c, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
      (E (Root.mk a.copy a.row j j.2.1) * E (Root.mk a.copy j a.col j.2.2) * ι a * (V (C c) * ι c) +
        V (C c) * ι c *
          (E (Root.mk a.copy a.row j j.2.1) * E (Root.mk a.copy j a.col j.2.2) * ι a)) =
      ∑ a : Root n ℓ, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          V (C (Root.mk a.copy a.row j j.2.1)) * (E (Root.mk a.copy j a.col j.2.2) * ι a) -
        ∑ a : Root n ℓ, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          V (C (Root.mk a.copy j a.col j.2.2)) * (E (Root.mk a.copy a.row j j.2.1) * ι a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_congr rfl fun c _ => bracket_anticommutator _ _ _ _ _).trans ?_
    simp [V, E, ι]
  refine Eq.trans (?_ : _ =
      ∑ a, ∑ c, (E a * V (X a) * (V (C c) * ι c) +
          V (C c) * ι c * (E a * V (X a))) -
        ∑ a : Root n ℓ, ∑ c, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          (E (Root.mk a.copy a.row j j.2.1) * E (Root.mk a.copy j a.col j.2.2) * ι a *
              (V (C c) * ι c) +
            V (C c) * ι c *
              (E (Root.mk a.copy a.row j j.2.1) * E (Root.mk a.copy j a.col j.2.2) * ι a))) ?_
  swap
  · rw [e3, e4]
  rw [contractForms, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum]
  abel

/-- The anticommutator of the differential of forms with a contraction by operators of the roots of
one copy that have the commutators of the entries of `γ⁻¹ H γ - H`. -/
theorem forms_sliceCommutators_anticommutator {ℓ : ℕ} (X C : Root n ℓ → Module.End ℂ W)
    (k : Fin ℓ) (hoff : ∀ a, a.copy ≠ k → C a = 0) (wt : Root n 1 → ℕ)
    (hC : ∀ b c : Root n 1, X (b.moveTo k) * C (c.moveTo k) - C (c.moveTo k) * X (b.moveTo k) =
      (if c = b then (wt b : ℂ) • 1 else 0) +
        (if h : c.row < b.row ∧ c.col = b.col then C ⟨k, c.row, b.row, h.1⟩ else 0) -
        if h : c.row = b.row ∧ b.col < c.col then C ⟨k, b.col, c.col, h.2⟩ else 0) :
    (∑ a : Root n ℓ, (formsExt a * formsMap (Root n ℓ) (X a) -
        ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
            formsInt a)) * contractForms C +
      contractForms C * ∑ a : Root n ℓ, (formsExt a * formsMap (Root n ℓ) (X a) -
        ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
          formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
            formsInt a) =
      formsMap (Root n ℓ) (∑ a : Root n 1, C (a.moveTo k) * X (a.moveTo k)) +
        ∑ b : Root n 1, (wt b : ℂ) • (formsExt (b.moveTo k) * formsInt (b.moveTo k)) +
        ∑ b : Root n ℓ, if b.copy = k then 0 else ∑ c : Root n 1,
          formsMap (Root n ℓ) (X b * C (c.moveTo k) - C (c.moveTo k) * X b) *
            (formsExt b * formsInt (c.moveTo k)) := by
  classical
  let V := formsMap (I := Root n ℓ) (W := W)
  have hinj : Function.Injective fun a : Root n 1 => (a.moveTo k : Root n ℓ) := fun a b e =>
    Root.ext (Subsingleton.elim _ _) (congrArg Root.row e :) (congrArg Root.col e :)
  have hres : ∀ {M : Type _} [AddCommMonoid M] (f : Root n ℓ → M),
      (∀ a, a.copy ≠ k → f a = 0) → ∑ a, f a = ∑ a : Root n 1, f (a.moveTo k) :=
    fun f hf => (Fintype.sum_of_injective _ hinj _ _
      (fun a ha => hf a fun e => ha ⟨a.moveTo 0, Root.ext e.symm rfl rfl⟩) fun a => rfl).symm
  have e1 : ∑ b : Root n 1, ∑ c : Root n 1,
      V (X (b.moveTo k) * C (c.moveTo k) - C (c.moveTo k) * X (b.moveTo k)) *
        (formsExt (b.moveTo k) * formsInt (c.moveTo k)) =
      ∑ b : Root n 1, (wt b : ℂ) • (formsExt (b.moveTo k) * formsInt (b.moveTo k)) +
        (∑ a : Root n 1, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            V (C (Root.mk k a.row j j.2.1)) *
              (formsExt (Root.mk k j a.col j.2.2) * formsInt (a.moveTo k)) -
          ∑ a : Root n 1, ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
            V (C (Root.mk k j a.col j.2.2)) *
              (formsExt (Root.mk k a.row j j.2.1) * formsInt (a.moveTo k))) := by
    simp only [hC _ _, map_sub, map_add, sub_mul, add_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [add_sub_assoc]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun b _ => ?_) ?_
    · simp only [apply_ite V, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, map_smul, map_one, smul_mul_assoc, one_mul]
    refine congrArg₂ (· - ·) ?_ ?_ <;> rw [Finset.sum_comm] <;>
      refine Finset.sum_congr rfl fun a _ => ?_
    · refine (Fintype.sum_of_injective
        (fun j : {j : Fin n // a.row < j ∧ j < a.col} => Root.mk (0 : Fin 1) j a.col j.2.2)
        (fun j k e => Subtype.ext (congrArg Root.row e)) _ _ (fun b hb => ?_) fun j => ?_).symm
      · rw [dif_neg, map_zero, zero_mul]
        rintro ⟨h, h'⟩
        exact hb ⟨⟨b.row, h, h' ▸ b.row_lt_col⟩, Root.ext (Subsingleton.elim _ _) rfl h'⟩
      · rw [dif_pos ⟨j.2.1, rfl⟩]
    · refine (Fintype.sum_of_injective
        (fun j : {j : Fin n // a.row < j ∧ j < a.col} => Root.mk (0 : Fin 1) a.row j j.2.1)
        (fun j k e => Subtype.ext (congrArg Root.col e)) _ _ (fun b hb => ?_) fun j => ?_).symm
      · rw [dif_neg, map_zero, zero_mul]
        rintro ⟨h, h'⟩
        exact hb ⟨⟨b.col, h ▸ b.row_lt_col, h'⟩, Root.ext (Subsingleton.elim _ _) h rfl⟩
      · rw [dif_pos ⟨rfl, j.2.2⟩]
  have e2 : ∑ b, ∑ c, V (X b * C c - C c * X b) * (formsExt b * formsInt c) =
      (∑ b : Root n 1, ∑ c : Root n 1,
        V (X (b.moveTo k) * C (c.moveTo k) - C (c.moveTo k) * X (b.moveTo k)) *
          (formsExt (b.moveTo k) * formsInt (c.moveTo k))) +
        ∑ b : Root n ℓ, if b.copy = k then 0 else ∑ c : Root n 1,
          V (X b * C (c.moveTo k) - C (c.moveTo k) * X b) *
            (formsExt b * formsInt (c.moveTo k)) := by
    have hin : ∀ b, (∑ c, V (X b * C c - C c * X b) * (formsExt b * formsInt c)) =
        ∑ c : Root n 1, V (X b * C (c.moveTo k) - C (c.moveTo k) * X b) *
          (formsExt b * formsInt (c.moveTo k)) := fun b =>
      hres _ fun c hc => by simp [hoff c hc]
    simp only [hin]
    conv_rhs =>
      arg 1
      rw [show (∑ b : Root n 1, _) = ∑ b : Root n ℓ, if b.copy = k then ∑ c : Root n 1,
          V (X b * C (c.moveTo k) - C (c.moveTo k) * X b) *
            (formsExt b * formsInt (c.moveTo k)) else 0 from
        ((hres _ fun a ha => if_neg ha).trans (Finset.sum_congr rfl fun a _ => if_pos rfl)).symm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  rw [forms_contraction_anticommutator, e2, e1, hres (fun a => C a * X a) fun a ha => by
      rw [hoff a ha, zero_mul],
    hres _ fun a ha => Finset.sum_eq_zero fun j _ => by
      rw [hoff _ (show (Root.mk a.copy a.row j.1 j.2.1).copy ≠ k from ha), map_zero, zero_mul],
    hres _ fun a ha => Finset.sum_eq_zero fun j _ => by
      rw [hoff _ (show (Root.mk a.copy j.1 a.col j.2.2).copy ≠ k from ha), map_zero, zero_mul]]
  abel

/-! ### The Chevalley–Eilenberg differential -/

section Root

variable {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)

/-- The infinitesimal action of a root on a rational representation. -/
def rootLie (a : Root n 1) : Module.End ℂ W where
  toFun w := (trivialSpace n).lie ρ a (fun _ => w) ()
  map_add' v w := congrFun (BorelSpace.lie_add (S := trivialSpace n) hρ a
    (const_mem_regularMaps v) (const_mem_regularMaps w)) ()
  map_smul' c w := congrFun (BorelSpace.lie_smul (S := trivialSpace n) hρ a c
    (const_mem_regularMaps w)) ()

/-- The differential of forms in terms of the operators on forms. -/
theorem ceMap_eq : ceMap hρ = ∑ a, (formsExt a * formsMap (Root n 1) (rootLie hρ a) -
    ∑ j : {j : Fin n // a.row < j ∧ j < a.col},
      formsExt (Root.mk a.copy a.row j j.2.1) * formsExt (Root.mk a.copy j a.col j.2.2) *
        formsInt a) := by
  refine LinearMap.ext fun x => funext fun T => ?_
  show BorelSpace.ce (trivialSpace n) ρ (fun U _ => x U) T () = _
  simp only [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Finset.mem_univ,
    Finset.filter_true, LinearMap.sum_apply, LinearMap.sub_apply, Finset.sum_apply, Pi.sub_apply,
    Module.End.mul_apply]
  refine (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine congrArg₂ (fun u v : W => u - v) (formsExt_apply _ _ _ _)
    ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun j _ => ?_))
  exact (formsExt_apply _ _ _ _).trans
    (congrArg (fun y => formsExt _ y T) (funext fun U => formsExt_apply _ _ _ _))

/-- The differential raises the degree of the forms by exactly one. -/
theorem ceMap_eq_zero_of_card {x : Finset (Root n 1) → W} {T : Finset (Root n 1)}
    (hx : ∀ U, U.card + 1 = T.card → x U = 0) : ceMap hρ x T = 0 := by
  classical
  rw [ceMap_eq, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply]
  have h1 : (formsExt a * formsMap (Root n 1) (rootLie hρ a) :
      Module.End ℂ (Finset (Root n 1) → W)) x T = 0 := by
    show (if a ∈ T then _ • rootLie hρ a (x (T.erase a)) else (0 : W)) = 0
    split_ifs with h
    · rw [hx _ (Finset.card_erase_add_one h), map_zero, smul_zero]
    · rfl
  rw [h1, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  show (if _ ∈ T then _ • (if _ ∈ _ then _ • (if a ∈ _ then 0 else _ • x _) else (0 : W))
    else 0) = 0
  split_ifs with hp hq ha <;> try simp only [smul_zero]
  rw [hx _ (by
    rw [Finset.card_insert_of_notMem ha, Finset.card_erase_add_one hq,
      Finset.card_erase_add_one hp]), smul_zero, smul_zero, smul_zero]

variable (C : Root n 1 → Module.End ℂ W)

/-- The sum `∑ C a X a`. -/
def eulerLie : Module.End ℂ W := ∑ a, C a * rootLie hρ a

variable {hρ C}

variable (hρ C) in
/-- The commutators of the entries of `γ⁻¹ H γ - H` with the infinitesimal action. -/
def HasSliceCommutators (wt : Root n 1 → ℕ) : Prop :=
  ∀ b c, rootLie hρ b * C c - C c * rootLie hρ b =
    (if c = b then (wt b : ℂ) • 1 else 0) +
      (if h : c.row < b.row ∧ c.col = b.col then C ⟨0, c.row, b.row, h.1⟩ else 0) -
      if h : c.row = b.row ∧ b.col < c.col then C ⟨0, b.col, c.col, h.2⟩ else 0

/-- **The anticommutator of the differential and the contraction.** -/
theorem ceMap_contractForms_add (wt : Root n 1 → ℕ) (hC : HasSliceCommutators hρ C wt) :
    ceMap hρ * contractForms C + contractForms C * ceMap hρ =
      formsMap (Root n 1) (eulerLie hρ C) +
        ∑ b, (wt b : ℂ) • (formsExt b * formsInt b) := by
  rw [ceMap_eq]
  have hmove : ∀ a : Root n 1, (a.moveTo 0 : Root n 1) = a := fun a =>
    Root.ext (Subsingleton.elim _ _) rfl rfl
  have h := forms_sliceCommutators_anticommutator (rootLie hρ) C 0
    (fun a ha => absurd (Subsingleton.elim a.copy 0) ha) wt fun b c => by
      rw [hmove, hmove]; exact hC b c
  simp only [hmove, Subsingleton.elim (Root.copy _) (0 : Fin 1), if_true, Finset.sum_const_zero,
    add_zero] at h ⊢
  exact h

/-- **Forms of positive degree are exact.**  If the operators have the commutators of a normaliser
and `∑ C a X a` is locally finite with natural eigenvalues, a cocycle with no part of degree `0`
is a coboundary. -/
theorem exists_ceMap_eq (wt : Root n 1 → ℕ) (hwt : ∀ b, 0 < wt b)
    (hC : HasSliceCommutators hρ C wt)
    (hfin : ∀ w, ∃ p : ℂ[X], (∀ r : ℂ, (∀ k : ℕ, r ≠ k) → p.eval r ≠ 0) ∧
      aeval (eulerLie hρ C) p w = 0)
    {x : Finset (Root n 1) → W} (hx₀ : x ∅ = 0) (hx : ceMap hρ x = 0) :
    ∃ y, ceMap hρ y = x := by
  classical
  set d := ceMap hρ
  set L : Module.End ℂ (Finset (Root n 1) → W) :=
    d * contractForms C + contractForms C * d with hL
  let N : Finset (Root n 1) → ℕ := fun T => ∑ b ∈ T, wt b
  have hLT : ∀ y T, L y T = eulerLie hρ C (y T) + (N T : ℂ) • y T := fun y T => by
    rw [hL, ceMap_contractForms_add wt hC, LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply,
      Finset.sum_apply]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Nat.cast_sum, Finset.sum_smul]
    simp only [LinearMap.smul_apply, Pi.smul_apply, formsExt_mul_formsInt, smul_ite, smul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  choose p hp hpx using fun T => hfin (x T)
  let Q : ℂ[X] :=
    ∏ T ∈ Finset.univ.erase ∅, (p T).comp (Polynomial.X - Polynomial.C (N T : ℂ))
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.2 fun T hT => ?_
    rw [eval_comp, eval_sub, eval_X, eval_C]
    refine hp T _ fun k hk => ?_
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT)
    have h0 : ((N T + k : ℕ) : ℂ) = 0 := by
      rw [Nat.cast_add, ← hk]
      ring
    have hpos : 0 < N T := lt_of_lt_of_le (hwt b)
      (Finset.single_le_sum (f := wt) (fun _ _ => Nat.zero_le _) hb)
    rw [Nat.cast_eq_zero] at h0
    omega
  have happly : ∀ (q : ℂ[X]) (y : Finset (Root n 1) → W) (T : Finset (Root n 1)),
      aeval L q y T = aeval (eulerLie hρ C + (N T : ℂ) • 1) q (y T) := fun q y T => by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp [hq, hr]
    | monomial k c =>
      simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply]
      congr 1
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hLT, ih]
        rfl
  have hQx : aeval L Q x = 0 := by
    funext T
    rw [happly]
    by_cases hT : T = ∅
    · subst hT
      rw [hx₀, map_zero]
      rfl
    rw [show Q = (∏ U ∈ (Finset.univ.erase ∅).erase T,
          (p U).comp (Polynomial.X - Polynomial.C (N U : ℂ))) *
        (p T).comp (Polynomial.X - Polynomial.C (N T : ℂ)) from
      (Finset.prod_erase_mul _ _ (Finset.mem_erase.2 ⟨hT, Finset.mem_univ T⟩)).symm, map_mul,
      Module.End.mul_apply, aeval_comp]
    rw [show aeval (eulerLie hρ C + (N T : ℂ) • 1) (Polynomial.X - Polynomial.C (N T : ℂ)) =
      eulerLie hρ C by simp [Algebra.smul_def], hpx, map_zero]
    rfl
  obtain ⟨R, hR⟩ : Polynomial.X ∣ Q - Polynomial.C (Q.eval 0) := by
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, coeff_zero_eq_eval_zero, sub_self]
  have hdL : Commute d L := by
    rw [hL, commute_iff_eq, mul_add, add_mul, ← mul_assoc, show d * d = 0 from
      LinearMap.ext (ceMap_ceMap hρ), zero_mul, zero_add, mul_assoc, mul_assoc, show d * d = 0 from
      LinearMap.ext (ceMap_ceMap hρ), mul_zero, add_zero]
  have hdy : d (aeval L R x) = 0 := by
    have hc : ∀ q : ℂ[X], Commute d (aeval L q) := fun q => by
      induction q using Polynomial.induction_on' with
      | add q r hq hr => rw [map_add]; exact hq.add_right hr
      | monomial k c =>
        rw [aeval_monomial]
        exact Commute.mul_right (Algebra.commutes c d).symm (hdL.pow_right k)
    rw [← Module.End.mul_apply, (hc R).eq, Module.End.mul_apply, hx, map_zero]
  refine ⟨-(Q.eval 0)⁻¹ • contractForms C (aeval L R x), ?_⟩
  have h1 : d (contractForms C (aeval L R x)) = L (aeval L R x) := by
    rw [hL, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hdy, map_zero,
      add_zero]
  have h2 : L (aeval L R x) = -(Q.eval 0 • x) := by
    have := congrArg (fun q => aeval L q x) hR
    simp only [map_sub, map_mul, aeval_X, aeval_C, LinearMap.sub_apply, hQx,
      Module.algebraMap_end_apply, Module.End.mul_apply, zero_sub] at this
    exact this.symm
  rw [map_smul, h1, h2, smul_neg, ← neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hQ0, one_smul]

end Root

end OblomkovRozansky
