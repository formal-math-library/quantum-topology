import Canon.Lemmas.Soergel.Model
import Canon.Lemmas.Soergel.Cartan.Reflection

/-!
# Models for tensoring with the Rouquier complex of a simple reflection

For a Cartan datum, a simple reflection `s = s_i` with root `α = α_i` and a complex `X` of graded
bimodules, the tensor product of `B_s = R ⊗_{R^s} R(1)` with `X` is free of rank two over `X`
with basis `1 ⊗ 1`, `α ⊗ 1`.  This file builds the corresponding explicit complexes:

* `Soergel.BimoduleComplex.CBfun C i X`: the model of `B_s ⊗ X` on `X × X`;
* `Soergel.BimoduleComplex.CFp C i X`, `Soergel.BimoduleComplex.CFm C i X`: the models of
  `F_s ⊗ X` and `F_s⁻¹ ⊗ X`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [Field k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n)) (i : Fin n)

section Bfun

/-- The operator on `X × X` which models, in the basis `1 ⊗ 1`, `α ⊗ 1`, the difference between
the left multiplication by `α` on `(R ⊗_{R^s} R) ⊗ X` and the multiplication by `α` on the factor
`X`. -/
def cartanOp (X : BimoduleComplex k n) : X.carrier × X.carrier →ₗ[k] X.carrier × X.carrier :=
  LinearMap.prod
    (-(X.xl i ∘ₗ LinearMap.fst k X.carrier X.carrier) +
      X.xl i ∘ₗ X.xl i ∘ₗ LinearMap.snd k X.carrier X.carrier)
    (LinearMap.fst k X.carrier X.carrier - X.xl i ∘ₗ LinearMap.snd k X.carrier X.carrier)

/-- The operator `cartanOp i X` commutes with the left multiplication by every variable on both
components. -/
theorem cartanOp_commute (p : Fin n) (X : BimoduleComplex k n) :
    Commute ((X.xl p).prodMap (X.xl p)) (cartanOp i X) := by
  show (X.xl p).prodMap (X.xl p) ∘ₗ cartanOp i X = cartanOp i X ∘ₗ (X.xl p).prodMap (X.xl p)
  ext x <;> simp [cartanOp, X.xl_comm_apply p i]

/-- The explicit model of `(R ⊗_{R^s} R)(1) ⊗ X` for `s = s_i`: the pair `(x₀, x₁)` stands for
`(1 ⊗ 1) ⊗ x₀ + (α_i ⊗ 1) ⊗ x₁`. -/
def CBfun (X : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := X.carrier × X.carrier
  xl p := (X.xl p).prodMap (X.xl p) + halfCartan k C i p • cartanOp i X
  xr p := (X.xr p).prodMap (X.xr p)
  xl_comm p q := by
    have h : Commute ((X.xl p).prodMap (X.xl p) + halfCartan k C i p • cartanOp i X)
        ((X.xl q).prodMap (X.xl q) + halfCartan k C i q • cartanOp i X) := by
      refine Commute.add_left (Commute.add_right (prodMap_xl_commute p q X) ?_)
        (Commute.add_right ?_ ?_)
      · exact (cartanOp_commute i p X).smul_right _
      · exact ((cartanOp_commute i q X).symm).smul_left _
      · exact ((Commute.refl (cartanOp i X)).smul_right _).smul_left _
    exact h
  xr_comm p q := by
    ext x <;> simp [X.xr_comm_apply p q]
  xl_xr_comm p q := by
    ext x <;> simp [cartanOp, X.xl_xr_comm_apply]
  piece a b := (X.piece (a + 1) b).prod (X.piece (a - 1) b)
  isInternal := Internal.isInternal_prod (fun p : ℤ × ℤ => X.piece (p.1 + 1) p.2)
    (fun p : ℤ × ℤ => X.piece (p.1 - 1) p.2)
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => X.piece p.1 p.2) X.isInternal
      ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2), fun p => by simp, fun p => by simp⟩)
    (Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => X.piece p.1 p.2) X.isInternal
      ⟨fun p => (p.1 - 1, p.2), fun p => (p.1 + 1, p.2), fun p => by simp, fun p => by simp⟩)
  xl_mem p a b m hm := by
    obtain ⟨h1, h2⟩ := hm
    have e1 : a + 1 + 2 = a + 2 + 1 := by ring
    have e2 : a - 1 + 2 = a + 2 - 1 := by ring
    have e3 : a - 1 + 2 + 2 = a + 2 + 1 := by ring
    have e4 : a + 1 = a + 2 - 1 := by ring
    have h3 := X.xl_mem p _ _ _ h1
    have h4 := X.xl_mem i _ _ _ h1
    have h5 := X.xl_mem i _ _ _ (X.xl_mem i _ _ _ h2)
    have h6 := X.xl_mem p _ _ _ h2
    have h7 := X.xl_mem i _ _ _ h2
    rw [e1] at h3 h4
    rw [e3] at h5
    rw [e2] at h6 h7
    rw [e4] at h1
    refine ⟨?_, ?_⟩
    · simp only [cartanOp, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.prod_apply, Prod.fst_add, Prod.smul_fst]
      exact add_mem h3 (Submodule.smul_mem _ _ (add_mem (neg_mem h4) h5))
    · simp only [cartanOp, LinearMap.add_apply, LinearMap.prodMap_apply, LinearMap.smul_apply,
        LinearMap.prod_apply, Prod.snd_add, Prod.smul_snd]
      exact add_mem h6 (Submodule.smul_mem _ _ (sub_mem h1 h7))
  xr_mem p a b m hm := by
    obtain ⟨h1, h2⟩ := hm
    have e1 : a + 1 + 2 = a + 2 + 1 := by ring
    have e2 : a - 1 + 2 = a + 2 - 1 := by ring
    have h3 := X.xr_mem p _ _ _ h1
    have h4 := X.xr_mem p _ _ _ h2
    rw [e1] at h3
    rw [e2] at h4
    exact ⟨h3, h4⟩
  d := X.d.prodMap X.d
  d_xl p := by
    ext x <;> simp [cartanOp, X.d_xl_apply]
  d_xr p := by
    ext x <;> simp [X.d_xr_apply]
  d_mem a b m hm := ⟨X.d_mem _ _ _ hm.1, X.d_mem _ _ _ hm.2⟩
  d_comp_d := by
    ext x <;> simp [X.d_d_apply]

namespace CBfun

variable {C i} {X : BimoduleComplex k n}

/-- The coefficient of `1 ⊗ 1`. -/
def fst : (CBfun C i X).carrier →ₗ[k] X.carrier := LinearMap.fst k X.carrier X.carrier

/-- The coefficient of `α ⊗ 1`. -/
def snd : (CBfun C i X).carrier →ₗ[k] X.carrier := LinearMap.snd k X.carrier X.carrier

/-- The map `x ↦ (1 ⊗ 1) ⊗ x`. -/
def inl : X.carrier →ₗ[k] (CBfun C i X).carrier := LinearMap.inl k X.carrier X.carrier

/-- The map `x ↦ (α ⊗ 1) ⊗ x`. -/
def inr : X.carrier →ₗ[k] (CBfun C i X).carrier := LinearMap.inr k X.carrier X.carrier

/-- Two elements of `CBfun C i X` with the same two coefficients are equal. -/
theorem ext {u v : (CBfun C i X).carrier} (h1 : fst u = fst v) (h2 : snd u = snd v) : u = v :=
  Prod.ext h1 h2

/-- The coefficient of `1 ⊗ 1` in `(1 ⊗ 1) ⊗ x` is `x`. -/
@[simp]
theorem fst_inl (x : X.carrier) : fst (inl x : (CBfun C i X).carrier) = x := rfl

/-- The coefficient of `1 ⊗ 1` in `(α ⊗ 1) ⊗ x` is zero. -/
@[simp]
theorem fst_inr (x : X.carrier) : fst (inr x : (CBfun C i X).carrier) = 0 := rfl

/-- The coefficient of `α ⊗ 1` in `(1 ⊗ 1) ⊗ x` is zero. -/
@[simp]
theorem snd_inl (x : X.carrier) : snd (inl x : (CBfun C i X).carrier) = 0 := rfl

/-- The coefficient of `α ⊗ 1` in `(α ⊗ 1) ⊗ x` is `x`. -/
@[simp]
theorem snd_inr (x : X.carrier) : snd (inr x : (CBfun C i X).carrier) = x := rfl

/-- The coefficient of `1 ⊗ 1` after left multiplication by the `p`-th variable. -/
theorem fst_xl (p : Fin n) (u : (CBfun C i X).carrier) :
    fst ((CBfun C i X).xl p u) =
      X.xl p (fst u) + halfCartan k C i p • (-X.xl i (fst u) + X.xl i (X.xl i (snd u))) := rfl

/-- The coefficient of `α ⊗ 1` after left multiplication by the `p`-th variable. -/
theorem snd_xl (p : Fin n) (u : (CBfun C i X).carrier) :
    snd ((CBfun C i X).xl p u) =
      X.xl p (snd u) + halfCartan k C i p • (fst u - X.xl i (snd u)) := rfl

/-- The right multiplications act on the coefficient of `1 ⊗ 1` through those of `X`. -/
theorem fst_xr (p : Fin n) (u : (CBfun C i X).carrier) :
    fst ((CBfun C i X).xr p u) = X.xr p (fst u) := rfl

/-- The right multiplications act on the coefficient of `α ⊗ 1` through those of `X`. -/
theorem snd_xr (p : Fin n) (u : (CBfun C i X).carrier) :
    snd ((CBfun C i X).xr p u) = X.xr p (snd u) := rfl

/-- The differential acts on the coefficient of `1 ⊗ 1` through that of `X`. -/
theorem fst_d (u : (CBfun C i X).carrier) : fst ((CBfun C i X).d u) = X.d (fst u) := rfl

/-- The differential acts on the coefficient of `α ⊗ 1` through that of `X`. -/
theorem snd_d (u : (CBfun C i X).carrier) : snd ((CBfun C i X).d u) = X.d (snd u) := rfl

/-- An element of `CBfun C i X` has bidegree `(a, b)` exactly when its coefficient of `1 ⊗ 1` has
bidegree `(a + 1, b)` and its coefficient of `α ⊗ 1` has bidegree `(a - 1, b)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (CBfun C i X).carrier) :
    u ∈ (CBfun C i X).piece a b ↔ fst u ∈ X.piece (a + 1) b ∧ snd u ∈ X.piece (a - 1) b :=
  Iff.rfl

/-- The coefficient of `1 ⊗ 1` is a map of right modules of bidegree `(1, 0)`. -/
theorem fst_isRHom :
    IsRHom (CBfun C i X) X 1 0 (fst : (CBfun C i X).carrier →ₗ[k] X.carrier) where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero]
    exact hu.1

/-- The coefficient of `α ⊗ 1` is a map of right modules of bidegree `(-1, 0)`. -/
theorem snd_isRHom :
    IsRHom (CBfun C i X) X (-1) 0 (snd : (CBfun C i X).carrier →ₗ[k] X.carrier) where
  xr _ _ := rfl
  mem p q u hu := by
    rw [add_zero, ← sub_eq_add_neg]
    exact hu.2

/-- The map `x ↦ (1 ⊗ 1) ⊗ x` is a map of right modules of bidegree `(-1, 0)`. -/
theorem inl_isRHom :
    IsRHom X (CBfun C i X) (-1) 0 (inl : X.carrier →ₗ[k] (CBfun C i X).carrier) where
  xr p x := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inl, fst_inl]
    · rw [snd_xr, snd_inl, snd_inl, map_zero]
  mem p q x hx := by
    rw [add_zero, mem_piece_iff, fst_inl, snd_inl]
    refine ⟨?_, zero_mem _⟩
    have e : p + -1 + 1 = p := by ring
    rw [e]
    exact hx

/-- The map `x ↦ (α ⊗ 1) ⊗ x` is a map of right modules of bidegree `(1, 0)`. -/
theorem inr_isRHom :
    IsRHom X (CBfun C i X) 1 0 (inr : X.carrier →ₗ[k] (CBfun C i X).carrier) where
  xr p x := by
    refine ext ?_ ?_
    · rw [fst_xr, fst_inr, fst_inr, map_zero]
    · rw [snd_xr, snd_inr, snd_inr]
  mem p q x hx := by
    rw [add_zero, mem_piece_iff, fst_inr, snd_inr]
    refine ⟨zero_mem _, ?_⟩
    have e : p + 1 - 1 = p := by ring
    rw [e]
    exact hx

end CBfun

end Bfun

section Rouquier

variable (X : BimoduleComplex k n)

/-- The model of the multiplication `B_s ⊗ X → X(1)`. -/
def cfpMap : TwistMap (CBfun C i X) (shift (-1) 1 X) where
  toFun := shiftIn (-1) 1 X ∘ₗ (CBfun.fst + X.xl i ∘ₗ CBfun.snd)
  isBimodHom := (((shiftIn_isRHom (-1) 1 X).comp (CBfun.fst_isRHom.add
      (((IsRHom.xl X i).comp CBfun.snd_isRHom).congr_deg (by norm_num) (by norm_num)))).congr_deg
      (by norm_num) (by norm_num)).isBimodHom (fun p u => by
    show shiftIn (-1) 1 X (CBfun.fst ((CBfun C i X).xl p u) +
        X.xl i (CBfun.snd ((CBfun C i X).xl p u))) =
      shiftIn (-1) 1 X (X.xl p (CBfun.fst u + X.xl i (CBfun.snd u)))
    rw [CBfun.fst_xl, CBfun.snd_xl]
    congr 1
    simp only [map_add, map_smul, map_sub, X.xl_comm_apply i p, smul_add, smul_sub, smul_neg]
    abel)
  anti u := by
    show shiftIn (-1) 1 X (CBfun.fst ((CBfun C i X).d u) +
        X.xl i (CBfun.snd ((CBfun C i X).d u))) +
      shiftIn (-1) 1 X ((((1 : ℤ).negOnePow : ℤ) : k) •
        X.d (CBfun.fst u + X.xl i (CBfun.snd u))) = 0
    rw [CBfun.fst_d, CBfun.snd_d, ← map_add]
    simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_smul, one_smul, map_add, map_neg, X.d_xl_apply]
    abel

/-- The model of the map `X(-1) → B_s ⊗ X`, `x ↦ (α ⊗ 1 + 1 ⊗ α) ⊗ x`. -/
def cfmMap : TwistMap (shift 1 (-1) X) (CBfun C i X) where
  toFun := (CBfun.inl ∘ₗ X.xl i + CBfun.inr) ∘ₗ shiftOut 1 (-1) X
  isBimodHom := ((((((CBfun.inl_isRHom (C := C) (i := i)).comp (IsRHom.xl X i)).congr_deg
      (by norm_num) (by norm_num)).add CBfun.inr_isRHom).comp
      (shiftOut_isRHom 1 (-1) X)).congr_deg (by norm_num) (by norm_num)).isBimodHom (fun p u => by
    refine CBfun.ext ?_ ?_
    · rw [CBfun.fst_xl]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
        CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, shiftOut_xl,
        X.xl_comm_apply i p]
      simp
    · rw [CBfun.snd_xl]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
        CBfun.fst_inl, CBfun.fst_inr, CBfun.snd_inl, CBfun.snd_inr, shiftOut_xl]
      simp)
  anti u := by
    refine CBfun.ext ?_ ?_
    · simp only [map_add, CBfun.fst_d]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        map_add, CBfun.fst_inl, CBfun.fst_inr, shiftOut_d]
      simp [X.d_xl_apply]
    · simp only [map_add, CBfun.snd_d]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        map_add, CBfun.snd_inl, CBfun.snd_inr, shiftOut_d]
      simp

/-- The explicit model of `F_s ⊗ X`, where `F_s = (B_s → R(1))`. -/
def CFp : BimoduleComplex k n := twist (CBfun C i X) (shift (-1) 1 X) (cfpMap C i X)

/-- The explicit model of `F_s⁻¹ ⊗ X`, where `F_s⁻¹ = (R(-1) → B_s)`. -/
def CFm : BimoduleComplex k n := twist (shift 1 (-1) X) (CBfun C i X) (cfmMap C i X)

end Rouquier

namespace CFp

variable {X : BimoduleComplex k n}

/-- The coefficient of `1 ⊗ 1` in the first term of `CFp C i X`. -/
def p0 : (CFp C i X).carrier →ₗ[k] X.carrier := CBfun.fst ∘ₗ twist.fst

/-- The coefficient of `α ⊗ 1` in the first term of `CFp C i X`. -/
def p1 : (CFp C i X).carrier →ₗ[k] X.carrier := CBfun.snd ∘ₗ twist.fst

/-- The component in the second term of `CFp C i X`. -/
def p2 : (CFp C i X).carrier →ₗ[k] X.carrier := shiftOut (-1) 1 X ∘ₗ twist.snd

/-- Two elements of `CFp C i X` with the same three components are equal. -/
theorem ext {u v : (CFp C i X).carrier} (h0 : p0 C i u = p0 C i v) (h1 : p1 C i u = p1 C i v)
    (h2 : p2 C i u = p2 C i v) : u = v :=
  twist.ext (CBfun.ext h0 h1) h2

/-- The component `p0` after left multiplication by the `p`-th variable. -/
theorem p0_xl (p : Fin n) (u : (CFp C i X).carrier) :
    p0 C i ((CFp C i X).xl p u) = X.xl p (p0 C i u) +
      halfCartan k C i p • (-X.xl i (p0 C i u) + X.xl i (X.xl i (p1 C i u))) := by rfl

/-- The component `p1` after left multiplication by the `p`-th variable. -/
theorem p1_xl (p : Fin n) (u : (CFp C i X).carrier) :
    p1 C i ((CFp C i X).xl p u) = X.xl p (p1 C i u) +
      halfCartan k C i p • (p0 C i u - X.xl i (p1 C i u)) := by rfl

/-- On the component `p2` the left multiplications are those of `X`. -/
theorem p2_xl (p : Fin n) (u : (CFp C i X).carrier) :
    p2 C i ((CFp C i X).xl p u) = X.xl p (p2 C i u) := by rfl

/-- The differential acts on the component `p0` through that of `X`. -/
theorem p0_d (u : (CFp C i X).carrier) : p0 C i ((CFp C i X).d u) = X.d (p0 C i u) := by rfl

/-- The differential acts on the component `p1` through that of `X`. -/
theorem p1_d (u : (CFp C i X).carrier) : p1 C i ((CFp C i X).d u) = X.d (p1 C i u) := by rfl

/-- The component `p2` of the differential: the multiplication applied to the first term, minus
the differential of `X`. -/
theorem p2_d (u : (CFp C i X).carrier) :
    p2 C i ((CFp C i X).d u) = p0 C i u + X.xl i (p1 C i u) - X.d (p2 C i u) := by
  show (p0 C i u + X.xl i (p1 C i u)) + (((1 : ℤ).negOnePow : ℤ) : k) • X.d (p2 C i u) = _
  simp [sub_eq_add_neg]

/-- The right multiplications act on the component `p0` through those of `X`. -/
theorem p0_xr (p : Fin n) (u : (CFp C i X).carrier) :
    p0 C i ((CFp C i X).xr p u) = X.xr p (p0 C i u) := by rfl

/-- The right multiplications act on the component `p1` through those of `X`. -/
theorem p1_xr (p : Fin n) (u : (CFp C i X).carrier) :
    p1 C i ((CFp C i X).xr p u) = X.xr p (p1 C i u) := by rfl

/-- The right multiplications act on the component `p2` through those of `X`. -/
theorem p2_xr (p : Fin n) (u : (CFp C i X).carrier) :
    p2 C i ((CFp C i X).xr p u) = X.xr p (p2 C i u) := by rfl

/-- An element of `CFp C i X` has bidegree `(a, b)` exactly when its three components have
bidegrees `(a + 1, b)`, `(a - 1, b)` and `(a + 1, b - 1)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (CFp C i X).carrier) :
    u ∈ (CFp C i X).piece a b ↔ p0 C i u ∈ X.piece (a + 1) b ∧ p1 C i u ∈ X.piece (a - 1) b ∧
      p2 C i u ∈ X.piece (a - -1) (b - 1) :=
  ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map into `CFp C i X` with the given three components. -/
def lift (a b c : V →ₗ[k] X.carrier) : V →ₗ[k] (CFp C i X).carrier :=
  LinearMap.prod (LinearMap.prod a b) (shiftIn (-1) 1 X ∘ₗ c)

/-- The component `p0` of the map with three given components is the first of them. -/
theorem p0_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p0 C i (lift C i a b c v) = a v := by rfl

/-- The component `p1` of the map with three given components is the second of them. -/
theorem p1_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p1 C i (lift C i a b c v) = b v := by rfl

/-- The component `p2` of the map with three given components is the third of them. -/
theorem p2_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p2 C i (lift C i a b c v) = c v := by rfl

end Lift

/-- The map into `CFp C i X` with three given components is a map of right modules of bidegree
`(a', b')` when the components are maps of right modules of bidegrees `(a' + 1, b')`,
`(a' - 1, b')` and `(a' + 1, b' - 1)`. -/
theorem lift_isRHom {M : BimoduleComplex k n} {a' b' : ℤ} {a b c : M.carrier →ₗ[k] X.carrier}
    (ha : IsRHom M X (a' + 1) b' a) (hb : IsRHom M X (a' - 1) b' b)
    (hc : IsRHom M X (a' + 1) (b' - 1) c) : IsRHom M (CFp C i X) a' b' (lift C i a b c) where
  xr p m := by
    refine ext C i ?_ ?_ ?_
    · rw [p0_xr, p0_lift, p0_lift, ha.xr]
    · rw [p1_xr, p1_lift, p1_lift, hb.xr]
    · rw [p2_xr, p2_lift, p2_lift, hc.xr]
  mem p q m hm := by
    rw [mem_piece_iff, p0_lift, p1_lift, p2_lift]
    refine ⟨?_, ?_, ?_⟩
    · have h := ha.mem p q m hm
      rw [← add_assoc] at h
      exact h
    · have h := hb.mem p q m hm
      rw [← add_sub_assoc] at h
      exact h
    · have h := hc.mem p q m hm
      have e1 : p + a' - -1 = p + (a' + 1) := by ring
      have e2 : q + b' - 1 = q + (b' - 1) := by ring
      rw [e1, e2]
      exact h

/-- The component `p0` is a map of right modules of bidegree `(1, 0)`. -/
theorem p0_isRHom : IsRHom (CFp C i X) X 1 0 (p0 C i) :=
  (CBfun.fst_isRHom.comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p1` is a map of right modules of bidegree `(-1, 0)`. -/
theorem p1_isRHom : IsRHom (CFp C i X) X (-1) 0 (p1 C i) :=
  (CBfun.snd_isRHom.comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p2` is a map of right modules of bidegree `(1, -1)`. -/
theorem p2_isRHom : IsRHom (CFp C i X) X 1 (-1) (p2 C i) :=
  ((shiftOut_isRHom (-1) 1 X).comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

end CFp

namespace CFm

variable {X : BimoduleComplex k n}

/-- The component in the first term of `CFm C i X`. -/
def p0 : (CFm C i X).carrier →ₗ[k] X.carrier := shiftOut 1 (-1) X ∘ₗ twist.fst

/-- The coefficient of `1 ⊗ 1` in the second term of `CFm C i X`. -/
def p1 : (CFm C i X).carrier →ₗ[k] X.carrier := CBfun.fst ∘ₗ twist.snd

/-- The coefficient of `α ⊗ 1` in the second term of `CFm C i X`. -/
def p2 : (CFm C i X).carrier →ₗ[k] X.carrier := CBfun.snd ∘ₗ twist.snd

/-- Two elements of `CFm C i X` with the same three components are equal. -/
theorem ext {u v : (CFm C i X).carrier} (h0 : p0 C i u = p0 C i v) (h1 : p1 C i u = p1 C i v)
    (h2 : p2 C i u = p2 C i v) : u = v :=
  twist.ext h0 (CBfun.ext h1 h2)

/-- On the component `p0` the left multiplications are those of `X`. -/
theorem p0_xl (p : Fin n) (u : (CFm C i X).carrier) :
    p0 C i ((CFm C i X).xl p u) = X.xl p (p0 C i u) := by rfl

/-- The component `p1` after left multiplication by the `p`-th variable. -/
theorem p1_xl (p : Fin n) (u : (CFm C i X).carrier) :
    p1 C i ((CFm C i X).xl p u) = X.xl p (p1 C i u) +
      halfCartan k C i p • (-X.xl i (p1 C i u) + X.xl i (X.xl i (p2 C i u))) := by rfl

/-- The component `p2` after left multiplication by the `p`-th variable. -/
theorem p2_xl (p : Fin n) (u : (CFm C i X).carrier) :
    p2 C i ((CFm C i X).xl p u) = X.xl p (p2 C i u) +
      halfCartan k C i p • (p1 C i u - X.xl i (p2 C i u)) := by rfl

/-- The component `p0` of the differential is minus the differential of `X`. -/
theorem p0_d (u : (CFm C i X).carrier) : p0 C i ((CFm C i X).d u) = -X.d (p0 C i u) := by
  show (((-1 : ℤ).negOnePow : ℤ) : k) • X.d (p0 C i u) = _
  simp

/-- The component `p1` of the differential: the differential of `X` plus the root times the first
term. -/
theorem p1_d (u : (CFm C i X).carrier) :
    p1 C i ((CFm C i X).d u) = X.xl i (p0 C i u) + X.d (p1 C i u) := by
  show (X.xl i (p0 C i u) + 0) + X.d (p1 C i u) = _
  rw [add_zero]

/-- The component `p2` of the differential: the differential of `X` plus the first term. -/
theorem p2_d (u : (CFm C i X).carrier) :
    p2 C i ((CFm C i X).d u) = p0 C i u + X.d (p2 C i u) := by
  show ((0 : X.carrier) + p0 C i u) + X.d (p2 C i u) = _
  rw [zero_add]

/-- The right multiplications act on the component `p0` through those of `X`. -/
theorem p0_xr (p : Fin n) (u : (CFm C i X).carrier) :
    p0 C i ((CFm C i X).xr p u) = X.xr p (p0 C i u) := by rfl

/-- The right multiplications act on the component `p1` through those of `X`. -/
theorem p1_xr (p : Fin n) (u : (CFm C i X).carrier) :
    p1 C i ((CFm C i X).xr p u) = X.xr p (p1 C i u) := by rfl

/-- The right multiplications act on the component `p2` through those of `X`. -/
theorem p2_xr (p : Fin n) (u : (CFm C i X).carrier) :
    p2 C i ((CFm C i X).xr p u) = X.xr p (p2 C i u) := by rfl

/-- An element of `CFm C i X` has bidegree `(a, b)` exactly when its three components have
bidegrees `(a - 1, b + 1)`, `(a + 1, b)` and `(a - 1, b)`. -/
theorem mem_piece_iff (a b : ℤ) (u : (CFm C i X).carrier) :
    u ∈ (CFm C i X).piece a b ↔ p0 C i u ∈ X.piece (a - 1) (b - -1) ∧
      p1 C i u ∈ X.piece (a + 1) b ∧ p2 C i u ∈ X.piece (a - 1) b :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

section Lift

variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The linear map into `CFm C i X` with the given three components. -/
def lift (a b c : V →ₗ[k] X.carrier) : V →ₗ[k] (CFm C i X).carrier :=
  LinearMap.prod (shiftIn 1 (-1) X ∘ₗ a) (LinearMap.prod b c)

/-- The component `p0` of the map with three given components is the first of them. -/
theorem p0_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p0 C i (lift C i a b c v) = a v := by rfl

/-- The component `p1` of the map with three given components is the second of them. -/
theorem p1_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p1 C i (lift C i a b c v) = b v := by rfl

/-- The component `p2` of the map with three given components is the third of them. -/
theorem p2_lift (a b c : V →ₗ[k] X.carrier) (v : V) : p2 C i (lift C i a b c v) = c v := by rfl

end Lift

/-- The map into `CFm C i X` with three given components is a map of right modules of bidegree
`(a', b')` when the components are maps of right modules of bidegrees `(a' - 1, b' + 1)`,
`(a' + 1, b')` and `(a' - 1, b')`. -/
theorem lift_isRHom {M : BimoduleComplex k n} {a' b' : ℤ} {a b c : M.carrier →ₗ[k] X.carrier}
    (ha : IsRHom M X (a' - 1) (b' + 1) a) (hb : IsRHom M X (a' + 1) b' b)
    (hc : IsRHom M X (a' - 1) b' c) : IsRHom M (CFm C i X) a' b' (lift C i a b c) where
  xr p m := by
    refine ext C i ?_ ?_ ?_
    · rw [p0_xr, p0_lift, p0_lift, ha.xr]
    · rw [p1_xr, p1_lift, p1_lift, hb.xr]
    · rw [p2_xr, p2_lift, p2_lift, hc.xr]
  mem p q m hm := by
    rw [mem_piece_iff, p0_lift, p1_lift, p2_lift]
    refine ⟨?_, ?_, ?_⟩
    · have h := ha.mem p q m hm
      have e1 : p + a' - 1 = p + (a' - 1) := by ring
      have e2 : q + b' - -1 = q + (b' + 1) := by ring
      rw [e1, e2]
      exact h
    · have h := hb.mem p q m hm
      rw [← add_assoc] at h
      exact h
    · have h := hc.mem p q m hm
      rw [← add_sub_assoc] at h
      exact h

/-- The component `p0` is a map of right modules of bidegree `(-1, 1)`. -/
theorem p0_isRHom : IsRHom (CFm C i X) X (-1) 1 (p0 C i) :=
  ((shiftOut_isRHom 1 (-1) X).comp twist.fst_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p1` is a map of right modules of bidegree `(1, 0)`. -/
theorem p1_isRHom : IsRHom (CFm C i X) X 1 0 (p1 C i) :=
  (CBfun.fst_isRHom.comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

/-- The component `p2` is a map of right modules of bidegree `(-1, 0)`. -/
theorem p2_isRHom : IsRHom (CFm C i X) X (-1) 0 (p2 C i) :=
  (CBfun.snd_isRHom.comp twist.snd_isRHom).congr_deg (by norm_num) (by norm_num)

end CFm

end BimoduleComplex

end Soergel
