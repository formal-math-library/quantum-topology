import Canon.Lemmas.Soergel.Model
import Canon.Lemmas.Soergel.Demazure
import Canon.Soergel.Rouquier

/-!
# Tensoring with the complex of a crossing

The complexes `B_i → R(1)` and `R(-1) → B_i` of the two crossings are cones of maps between
the Soergel bimodule `B_i` and a shift of the polynomial ring `R`.  This file identifies their
tensor products with an arbitrary complex `X` with the explicit models `Fp lo hi X` and
`Fm lo hi X`:

* `HtpyData.coneTensor`: `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)`, the cone of `f ⊗ 1`;
* `HtpyData.shift`, `HtpyData.shiftTensor`: homotopy equivalences can be shifted, and
  `(Q^a T^b M) ⊗ X ≃ Q^a T^b (M ⊗ X)`;
* `HtpyEquiv.shiftRegularTensor`: `(Q^a T^b R) ⊗ X ≃ Q^a T^b X`;
* `HtpyData.coneTwist`: a cone is a twisted direct sum;
* `kappaZero`, `kappaOne`: the coefficients of an element of `R ⊗_{R^s} R` in the basis
  `1 ⊗ 1`, `x_lo ⊗ 1` of this right `R`-module, given by the Demazure operator;
* `soergelTensorEquiv`: `B_i ⊗ X` is the model `Bfun lo hi X` on `X × X`;
* `positiveEH_tensor`, `negativeEH_tensor`: the two identifications.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Cone

variable (A B X : BimoduleComplex k n) (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
  (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)

/-- The projection of a cone `(A → B)` onto `A`, as a linear map. -/
def coneFst : (cone A B f hf hd).carrier →ₗ[k] A.carrier :=
  LinearMap.fst k A.carrier B.carrier

/-- The projection of a cone `(A → B)` onto `B`, as a linear map. -/
def coneSnd : (cone A B f hf hd).carrier →ₗ[k] B.carrier :=
  LinearMap.snd k A.carrier B.carrier

/-- The inclusion of `A` into the cone `(A → B)`, as a linear map. -/
def coneInl : A.carrier →ₗ[k] (cone A B f hf hd).carrier :=
  LinearMap.inl k A.carrier B.carrier

/-- The inclusion of `B` into the cone `(A → B)`, as a linear map. -/
def coneInr : B.carrier →ₗ[k] (cone A B f hf hd).carrier :=
  LinearMap.inr k A.carrier B.carrier

/-- An element of a cone is the sum of its two components. -/
theorem coneInl_coneFst_add_coneInr_coneSnd (m : (cone A B f hf hd).carrier) :
    coneInl A B f hf hd (coneFst A B f hf hd m) + coneInr A B f hf hd (coneSnd A B f hf hd m) =
      m := by
  change ((m.1, (0 : B.carrier)) : A.carrier × B.carrier) + ((0 : A.carrier), m.2) = m
  ext <;> simp

/-- The differential of a cone: `d (x, y) = (d x, f x + d y)`. -/
theorem cone_d_apply (m : (cone A B f hf hd).carrier) :
    (cone A B f hf hd).d m =
      coneInl A B f hf hd (A.d (coneFst A B f hf hd m)) +
        coneInr A B f hf hd (f (coneFst A B f hf hd m) + B.d (coneSnd A B f hf hd m)) := by
  change ((A.d m.1, f m.1 + B.d m.2) : A.carrier × B.carrier) =
    ((A.d m.1, (0 : B.carrier)) : A.carrier × B.carrier) + ((0 : A.carrier), f m.1 + B.d m.2)
  ext <;> simp

/-- The sign operator of a cone acts on each of the two summands by its own sign operator. -/
theorem cone_sign_apply (m : (cone A B f hf hd).carrier) :
    (cone A B f hf hd).sign m =
      coneInl A B f hf hd (A.sign (coneFst A B f hf hd m)) +
        coneInr A B f hf hd (B.sign (coneSnd A B f hf hd m)) := by
  have key : (cone A B f hf hd).sign =
      coneInl A B f hf hd ∘ₗ A.sign ∘ₗ coneFst A B f hf hd +
        coneInr A B f hf hd ∘ₗ B.sign ∘ₗ coneSnd A B f hf hd := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (cone A B f hf hd).piece p.1 p.2)
      (cone A B f hf hd).isInternal ?_
    rintro ⟨a, b⟩ m hm
    rw [(cone A B f hf hd).sign_of_mem hm]
    have h1 : coneFst A B f hf hd m ∈ A.piece a b := hm.1
    have h2 : coneSnd A B f hf hd m ∈ B.piece a b := hm.2
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply]
    rw [A.sign_of_mem h1, B.sign_of_mem h2, map_smul, map_smul, ← smul_add,
      coneInl_coneFst_add_coneInr_coneSnd]
  rw [key]
  rfl

/-- The projection of a cone onto its first summand is a bimodule map preserving both
degrees. -/
theorem isBimodHom_coneFst : IsBimodHom (cone A B f hf hd) A 0 0 (coneFst A B f hf hd) where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by
    rw [add_zero, add_zero]
    exact hm.1

/-- The projection of a cone onto its second summand is a bimodule map preserving both
degrees. -/
theorem isBimodHom_coneSnd : IsBimodHom (cone A B f hf hd) B 0 0 (coneSnd A B f hf hd) where
  xl _ _ := rfl
  xr _ _ := rfl
  mem p q m hm := by
    rw [add_zero, add_zero]
    exact hm.2

/-- The inclusion of the first summand of a cone is a bimodule map preserving both degrees. -/
theorem isBimodHom_coneInl : IsBimodHom A (cone A B f hf hd) 0 0 (coneInl A B f hf hd) where
  xl i m := by
    change ((A.xl i m, (0 : B.carrier)) : A.carrier × B.carrier) = (A.xl i m, B.xl i 0)
    rw [map_zero]
  xr i m := by
    change ((A.xr i m, (0 : B.carrier)) : A.carrier × B.carrier) = (A.xr i m, B.xr i 0)
    rw [map_zero]
  mem p q m hm := by
    rw [add_zero, add_zero]
    exact ⟨hm, zero_mem _⟩

/-- The inclusion of the second summand of a cone is a bimodule map preserving both degrees. -/
theorem isBimodHom_coneInr : IsBimodHom B (cone A B f hf hd) 0 0 (coneInr A B f hf hd) where
  xl i m := by
    change (((0 : A.carrier), B.xl i m) : A.carrier × B.carrier) = (A.xl i 0, B.xl i m)
    rw [map_zero]
  xr i m := by
    change (((0 : A.carrier), B.xr i m) : A.carrier × B.carrier) = (A.xr i 0, B.xr i m)
    rw [map_zero]
  mem p q m hm := by
    rw [add_zero, add_zero]
    exact ⟨zero_mem _, hm⟩

/-- The first component of an element of the first summand. -/
@[simp]
theorem coneFst_coneInl (a : A.carrier) :
    coneFst A B f hf hd (coneInl A B f hf hd a) = a := rfl

/-- The second component of an element of the first summand vanishes. -/
@[simp]
theorem coneSnd_coneInl (a : A.carrier) :
    coneSnd A B f hf hd (coneInl A B f hf hd a) = 0 := rfl

/-- The first component of an element of the second summand vanishes. -/
@[simp]
theorem coneFst_coneInr (b : B.carrier) :
    coneFst A B f hf hd (coneInr A B f hf hd b) = 0 := rfl

/-- The second component of an element of the second summand. -/
@[simp]
theorem coneSnd_coneInr (b : B.carrier) :
    coneSnd A B f hf hd (coneInr A B f hf hd b) = b := rfl

/-- Two elements of a cone with the same components are equal. -/
theorem cone_ext {m m' : (cone A B f hf hd).carrier}
    (h1 : coneFst A B f hf hd m = coneFst A B f hf hd m')
    (h2 : coneSnd A B f hf hd m = coneSnd A B f hf hd m') : m = m' :=
  Prod.ext h1 h2

/-- The map `f ⊗ 1 : A ⊗ X → B ⊗ X` induced by a homomorphism of bimodules `f : A → B`. -/
def tensorRightMap {q : ℤ} (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B q f) :
    (A.tensor X).carrier →ₗ[k] (B.tensor X).carrier :=
  tensorMap f LinearMap.id (fun i m => LinearMap.congr_fun (hf.2.1 i) m) (fun _ _ => rfl)

/-- The map `f ⊗ 1` on pure tensors. -/
@[simp]
theorem tensorRightMap_tmul {q : ℤ} (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B q f)
    (a : A.carrier) (x : X.carrier) :
    tensorRightMap A B X f hf (tmul A X a x) = tmul B X (f a) x := rfl

/-- If `f` is a homomorphism of bimodules of homological degree `q`, so is `f ⊗ 1`. -/
theorem isHom_tensorRightMap {q : ℤ} (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B q f) :
    (A.tensor X).IsHom (B.tensor X) q (tensorRightMap A B X f hf) := by
  have h := ((isBimodHom_zero_iff_isHom q f).2 hf).tensorMap (IsBimodHom.id X)
  exact (isBimodHom_zero_iff_isHom q _).1 (h.congr_deg (by simp) (by simp))

include hd in
/-- If `f` has homological degree one and anticommutes with the differentials, then so does
`f ⊗ 1`. -/
theorem tensorRightMap_anticomm :
    (B.tensor X).d ∘ₗ tensorRightMap A B X f hf + tensorRightMap A B X f hf ∘ₗ (A.tensor X).d =
      0 := by
  refine tensor_ext A X fun a x => ?_
  have h1 : B.d (f a) + f (A.d a) = 0 := LinearMap.congr_fun hd a
  have h2 : B.sign (f a) = -f (A.sign a) :=
    ((isBimodHom_zero_iff_isHom 1 f).2 hf).sign_apply_one a
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, tensor_d_tmul,
    tensorRightMap_tmul, map_add, LinearMap.zero_apply, h2, neg_tmul]
  rw [show tmul B X (B.d (f a)) x + -tmul B X (f (A.sign a)) (X.d x) +
      (tmul B X (f (A.d a)) x + tmul B X (f (A.sign a)) (X.d x)) =
      tmul B X (B.d (f a) + f (A.d a)) x by rw [add_tmul]; abel, h1, zero_tmul]

/-- The cone of `f ⊗ 1 : A ⊗ X → B ⊗ X`. -/
abbrev coneTensor : BimoduleComplex k n :=
  cone (A.tensor X) (B.tensor X) (tensorRightMap A B X f hf) (isHom_tensorRightMap A B X f hf)
    (tensorRightMap_anticomm A B X f hf hd)

/-- The map `(a, b) ⊗ x ↦ (a ⊗ x, b ⊗ x)` from `(A → B) ⊗ X` to the cone of `f ⊗ 1`. -/
def coneTensorHom :
    ((cone A B f hf hd).tensor X).carrier →ₗ[k] (coneTensor A B X f hf hd).carrier :=
  coneInl (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) ∘ₗ
      tensorMap (coneFst A B f hf hd) LinearMap.id (isBimodHom_coneFst A B f hf hd).xr
        (fun _ _ => rfl) +
    coneInr (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) ∘ₗ
      tensorMap (coneSnd A B f hf hd) LinearMap.id (isBimodHom_coneSnd A B f hf hd).xr
        (fun _ _ => rfl)

/-- The map `(A → B) ⊗ X → (A ⊗ X → B ⊗ X)` on pure tensors. -/
theorem coneTensorHom_tmul (m : (cone A B f hf hd).carrier) (x : X.carrier) :
    coneTensorHom A B X f hf hd (tmul (cone A B f hf hd) X m x) =
      coneInl (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd)
          (tmul A X (coneFst A B f hf hd m) x) +
        coneInr (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd)
          (tmul B X (coneSnd A B f hf hd m) x) := rfl

/-- The map `(a ⊗ x, b ⊗ y) ↦ (a, 0) ⊗ x + (0, b) ⊗ y` from the cone of `f ⊗ 1` to
`(A → B) ⊗ X`. -/
def coneTensorInv :
    (coneTensor A B X f hf hd).carrier →ₗ[k] ((cone A B f hf hd).tensor X).carrier :=
  tensorMap (coneInl A B f hf hd) LinearMap.id (isBimodHom_coneInl A B f hf hd).xr
        (fun _ _ => rfl) ∘ₗ
      coneFst (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) +
    tensorMap (coneInr A B f hf hd) LinearMap.id (isBimodHom_coneInr A B f hf hd).xr
        (fun _ _ => rfl) ∘ₗ
      coneSnd (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd)

/-- The isomorphism `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)` of the underlying modules. -/
def coneTensorEquiv :
    ((cone A B f hf hd).tensor X).carrier ≃ₗ[k] (coneTensor A B X f hf hd).carrier :=
  LinearEquiv.ofLinearMap (coneTensorHom A B X f hf hd) (coneTensorInv A B X f hf hd)
    (by
      have h1 : coneTensorHom A B X f hf hd ∘ₗ
          tensorMap (coneInl A B f hf hd) LinearMap.id (isBimodHom_coneInl A B f hf hd).xr
            (fun _ _ => rfl) =
          coneInl (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) :=
        tensor_ext A X fun a x => by
          simp only [LinearMap.coe_comp, Function.comp_apply, tensorMap_tmul, LinearMap.id_coe,
            id_eq, coneTensorHom_tmul, coneFst_coneInl, coneSnd_coneInl, zero_tmul, map_zero,
            add_zero]
      have h2 : coneTensorHom A B X f hf hd ∘ₗ
          tensorMap (coneInr A B f hf hd) LinearMap.id (isBimodHom_coneInr A B f hf hd).xr
            (fun _ _ => rfl) =
          coneInr (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) :=
        tensor_ext B X fun b x => by
          simp only [LinearMap.coe_comp, Function.comp_apply, tensorMap_tmul, LinearMap.id_coe,
            id_eq, coneTensorHom_tmul, coneFst_coneInr, coneSnd_coneInr, zero_tmul, map_zero,
            zero_add]
      ext u
      have e1 := LinearMap.congr_fun h1
        (coneFst (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) u)
      have e2 := LinearMap.congr_fun h2
        (coneSnd (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd) u)
      simp only [LinearMap.coe_comp, Function.comp_apply] at e1 e2
      simp only [coneTensorInv, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply,
        map_add, LinearMap.id_coe, id_eq]
      rw [e1, e2]
      exact coneInl_coneFst_add_coneInr_coneSnd _ _ _ _ _ u)
    (tensor_ext (cone A B f hf hd) X fun m x => by
      simp only [LinearMap.coe_comp, Function.comp_apply, coneTensorHom_tmul, coneTensorInv,
        LinearMap.add_apply, map_add, coneFst_coneInl, coneSnd_coneInl, coneFst_coneInr,
        coneSnd_coneInr, tensorMap_tmul, LinearMap.id_coe, id_eq, map_zero, add_zero, zero_add]
      rw [← add_tmul, coneInl_coneFst_add_coneInr_coneSnd])

/-- The isomorphism `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)` on pure tensors. -/
theorem coneTensorEquiv_tmul (m : (cone A B f hf hd).carrier) (x : X.carrier) :
    coneTensorEquiv A B X f hf hd (tmul (cone A B f hf hd) X m x) =
      coneInl (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd)
          (tmul A X (coneFst A B f hf hd m) x) +
        coneInr (A.tensor X) (B.tensor X) _ _ (tensorRightMap_anticomm A B X f hf hd)
          (tmul B X (coneSnd A B f hf hd m) x) := rfl

/-- The isomorphism `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)` is a bimodule map preserving both
degrees. -/
theorem coneTensorEquiv_isBimodHom :
    IsBimodHom ((cone A B f hf hd).tensor X) (coneTensor A B X f hf hd) 0 0
      (coneTensorEquiv A B X f hf hd).toLinearMap := by
  have h1 := ((isBimodHom_coneInl (A.tensor X) (B.tensor X) (tensorRightMap A B X f hf)
    (isHom_tensorRightMap A B X f hf) (tensorRightMap_anticomm A B X f hf hd)).comp
    ((isBimodHom_coneFst A B f hf hd).tensorMap (IsBimodHom.id X))).congr_deg
    (show (0 : ℤ) + 0 + 0 = 0 by norm_num) (show (0 : ℤ) + 0 + 0 = 0 by norm_num)
  have h2 := ((isBimodHom_coneInr (A.tensor X) (B.tensor X) (tensorRightMap A B X f hf)
    (isHom_tensorRightMap A B X f hf) (tensorRightMap_anticomm A B X f hf hd)).comp
    ((isBimodHom_coneSnd A B f hf hd).tensorMap (IsBimodHom.id X))).congr_deg
    (show (0 : ℤ) + 0 + 0 = 0 by norm_num) (show (0 : ℤ) + 0 + 0 = 0 by norm_num)
  exact h1.add h2

/-- The isomorphism `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)` commutes with the differentials. -/
theorem coneTensorEquiv_d (t : ((cone A B f hf hd).tensor X).carrier) :
    coneTensorEquiv A B X f hf hd (((cone A B f hf hd).tensor X).d t) =
      (coneTensor A B X f hf hd).d (coneTensorEquiv A B X f hf hd t) := by
  have key : (coneTensorEquiv A B X f hf hd).toLinearMap ∘ₗ ((cone A B f hf hd).tensor X).d =
      (coneTensor A B X f hf hd).d ∘ₗ (coneTensorEquiv A B X f hf hd).toLinearMap :=
    tensor_ext (cone A B f hf hd) X fun m x => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
        map_add, coneTensorEquiv_tmul]
      rw [cone_d_apply (A.tensor X) (B.tensor X), cone_d_apply A B f hf hd m,
        cone_sign_apply A B f hf hd m]
      simp only [map_add, coneFst_coneInl, coneSnd_coneInl, coneFst_coneInr, coneSnd_coneInr,
        add_zero, zero_add, tensor_d_tmul, tensorRightMap_tmul, add_tmul]
      abel
  exact LinearMap.congr_fun key t

/-- Tensoring a cone with a complex on the right gives the cone of the tensored map, up to
isomorphism: `(A → B) ⊗ X ≃ (A ⊗ X → B ⊗ X)`. -/
def HtpyData.coneTensor :
    HtpyData ((cone A B f hf hd).tensor X) (coneTensor A B X f hf hd) :=
  HtpyData.ofEquiv' (coneTensorEquiv A B X f hf hd) (coneTensorEquiv_isBimodHom A B X f hf hd)
    (coneTensorEquiv_d A B X f hf hd)

end Cone

section Shift

variable (M N X : BimoduleComplex k n) (a b : ℤ)

/-- The square of the sign `(-1)^b` is one. -/
theorem negOnePow_mul_self (b : ℤ) : ((b.negOnePow : ℤ) : k) * ((b.negOnePow : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add, Int.negOnePow_even _ (by simp)]
  simp

/-- A shifted complex has the same underlying module as the complex: the identity, as a linear
equivalence between the two. -/
def unshift : (M.shift a b).carrier ≃ₗ[k] M.carrier :=
  LinearEquiv.refl k M.carrier

/-- The left action of a variable on a shifted complex is the original one. -/
theorem unshift_xl (i : Fin n) (m : (M.shift a b).carrier) :
    unshift M a b ((M.shift a b).xl i m) = M.xl i (unshift M a b m) := rfl

/-- The right action of a variable on a shifted complex is the original one. -/
theorem unshift_xr (i : Fin n) (m : (M.shift a b).carrier) :
    unshift M a b ((M.shift a b).xr i m) = M.xr i (unshift M a b m) := rfl

/-- The differential of a shifted complex is `(-1)^b` times the original one. -/
theorem unshift_d (m : (M.shift a b).carrier) :
    unshift M a b ((M.shift a b).d m) = ((b.negOnePow : ℤ) : k) • M.d (unshift M a b m) := rfl

/-- The part of bidegree `(p, q)` of a shifted complex is the part of bidegree `(p - a, q - b)`
of the complex. -/
theorem mem_shift_piece_iff {p q : ℤ} {m : (M.shift a b).carrier} :
    m ∈ (M.shift a b).piece p q ↔ unshift M a b m ∈ M.piece (p - a) (q - b) := Iff.rfl

/-- The sign operator of a shifted complex is `(-1)^b` times the original one. -/
theorem unshift_sign (m : (M.shift a b).carrier) :
    unshift M a b ((M.shift a b).sign m) = ((b.negOnePow : ℤ) : k) • M.sign (unshift M a b m) := by
  have key : (unshift M a b).toLinearMap ∘ₗ (M.shift a b).sign =
      ((b.negOnePow : ℤ) : k) • (M.sign ∘ₗ (unshift M a b).toLinearMap) := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (M.shift a b).piece p.1 p.2)
      (M.shift a b).isInternal ?_
    rintro ⟨p, q⟩ m hm
    have hm' : unshift M a b m ∈ M.piece (p - a) (q - b) := (mem_shift_piece_iff M a b).1 hm
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.smul_apply]
    rw [(M.shift a b).sign_of_mem hm, map_smul, M.sign_of_mem hm', smul_smul]
    congr 1
    have : q = b + (q - b) := by ring
    conv_lhs => rw [this, Int.negOnePow_add]
    push_cast
    ring
  exact LinearMap.congr_fun key m

/-- The identity from a shifted complex to the complex is a bimodule map of bidegree
`(-a, -b)`. -/
theorem isBimodHom_unshift :
    IsBimodHom (M.shift a b) M (-a) (-b) (unshift M a b).toLinearMap where
  xl i m := unshift_xl M a b i m
  xr i m := unshift_xr M a b i m
  mem p q m hm := by
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact (mem_shift_piece_iff M a b).1 hm

/-- The identity from a complex to its shift is a bimodule map of bidegree `(a, b)`. -/
theorem isBimodHom_unshift_symm :
    IsBimodHom M (M.shift a b) a b (unshift M a b).symm.toLinearMap where
  xl i m := rfl
  xr i m := rfl
  mem p q m hm := by
    refine (mem_shift_piece_iff M a b).2 ?_
    rw [add_sub_cancel_right, add_sub_cancel_right]
    exact hm

variable {M N} in
/-- A linear map between two complexes, as a linear map between their shifts. -/
def shiftMap (f : M.carrier →ₗ[k] N.carrier) (a b : ℤ) :
    (M.shift a b).carrier →ₗ[k] (N.shift a b).carrier :=
  (unshift N a b).symm.toLinearMap ∘ₗ f ∘ₗ (unshift M a b).toLinearMap

variable {M N} in
/-- The map between the shifts is the original map on the underlying modules. -/
@[simp]
theorem unshift_shiftMap (f : M.carrier →ₗ[k] N.carrier) (m : (M.shift a b).carrier) :
    unshift N a b (shiftMap f a b m) = f (unshift M a b m) := rfl

variable {M N} in
/-- A homogeneous bimodule map stays one, of the same bidegree, between the shifted complexes. -/
theorem IsBimodHom.shiftMap {c e : ℤ} {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsBimodHom M N c e f) (a b : ℤ) :
    IsBimodHom (M.shift a b) (N.shift a b) c e (BimoduleComplex.shiftMap f a b) :=
  ((isBimodHom_unshift_symm N a b).comp (hf.comp (isBimodHom_unshift M a b))).congr_deg
    (by ring) (by ring)

variable {M N} in
/-- A homotopy equivalence between two complexes gives one between their shifts, with the same
chain maps and the homotopies multiplied by `(-1)^b`. -/
def HtpyData.shift (e : HtpyData M N) (a b : ℤ) : HtpyData (M.shift a b) (N.shift a b) where
  f := shiftMap e.f a b
  g := shiftMap e.g a b
  h := ((b.negOnePow : ℤ) : k) • shiftMap e.h a b
  h' := ((b.negOnePow : ℤ) : k) • shiftMap e.h' a b
  hf := e.hf.shiftMap a b
  hg := e.hg.shiftMap a b
  hh := (e.hh.shiftMap a b).smul _
  hh' := (e.hh'.shiftMap a b).smul _
  f_d m := by
    apply (unshift N a b).injective
    rw [unshift_shiftMap, unshift_d, unshift_d, unshift_shiftMap, map_smul, e.f_d]
  g_d m := by
    apply (unshift M a b).injective
    rw [unshift_shiftMap, unshift_d, unshift_d, unshift_shiftMap, map_smul, e.g_d]
  gf m := by
    apply (unshift M a b).injective
    simp only [map_sub, map_add, unshift_shiftMap, unshift_d, LinearMap.smul_apply, map_smul,
      smul_smul, negOnePow_mul_self, one_smul]
    exact e.gf _
  fg m := by
    apply (unshift N a b).injective
    simp only [map_sub, map_add, unshift_shiftMap, unshift_d, LinearMap.smul_apply, map_smul,
      smul_smul, negOnePow_mul_self, one_smul]
    exact e.fg _

/-- Homotopy equivalent complexes have homotopy equivalent shifts. -/
theorem HtpyEquiv.shift {M N : BimoduleComplex k n} (h : HtpyEquiv M N) (a b : ℤ) :
    HtpyEquiv (M.shift a b) (N.shift a b) :=
  h.elim fun e => ⟨e.shift a b⟩

variable {M N} in
/-- A linear equivalence of the first factors that respects the right actions of the variables
induces a linear equivalence of tensor products over the polynomial ring. -/
def tensorEquivLeft (e : M.carrier ≃ₗ[k] N.carrier)
    (he : ∀ i m, e (M.xr i m) = N.xr i (e m)) (X : BimoduleComplex k n) :
    (M.tensor X).carrier ≃ₗ[k] (N.tensor X).carrier :=
  LinearEquiv.ofLinearMap
    (tensorMap e.toLinearMap LinearMap.id he (fun _ _ => rfl))
    (tensorMap e.symm.toLinearMap LinearMap.id
      (fun i m => by
        apply e.injective
        simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he])
      (fun _ _ => rfl))
    (tensor_ext N X fun m x => by simp)
    (tensor_ext M X fun m x => by simp)

variable {M N} in
/-- The induced equivalence of tensor products on pure tensors. -/
@[simp]
theorem tensorEquivLeft_tmul (e : M.carrier ≃ₗ[k] N.carrier)
    (he : ∀ i m, e (M.xr i m) = N.xr i (e m)) (X : BimoduleComplex k n) (m : M.carrier)
    (x : X.carrier) : tensorEquivLeft e he X (tmul M X m x) = tmul N X (e m) x := rfl

/-- The identification of `(Q^a T^b M) ⊗ X` with `Q^a T^b (M ⊗ X)`: on the underlying modules
it is the identity of `M ⊗ X`. -/
def shiftTensorEquiv :
    ((M.shift a b).tensor X).carrier ≃ₗ[k] ((M.tensor X).shift a b).carrier :=
  (tensorEquivLeft (unshift M a b) (unshift_xr M a b) X).trans (unshift (M.tensor X) a b).symm

/-- The identification of `(Q^a T^b M) ⊗ X` with `Q^a T^b (M ⊗ X)` on pure tensors. -/
theorem unshift_shiftTensorEquiv_tmul (m : (M.shift a b).carrier) (x : X.carrier) :
    unshift (M.tensor X) a b (shiftTensorEquiv M X a b (tmul (M.shift a b) X m x)) =
      tmul M X (unshift M a b m) x := rfl

/-- The identification of `(Q^a T^b M) ⊗ X` with `Q^a T^b (M ⊗ X)` is a bimodule map preserving
both degrees. -/
theorem shiftTensorEquiv_isBimodHom :
    IsBimodHom ((M.shift a b).tensor X) ((M.tensor X).shift a b) 0 0
      (shiftTensorEquiv M X a b).toLinearMap :=
  ((isBimodHom_unshift_symm (M.tensor X) a b).comp
    ((isBimodHom_unshift M a b).tensorMap (IsBimodHom.id X))).congr_deg (by ring) (by ring)

/-- The identification of `(Q^a T^b M) ⊗ X` with `Q^a T^b (M ⊗ X)` commutes with the
differentials. -/
theorem shiftTensorEquiv_d (t : ((M.shift a b).tensor X).carrier) :
    shiftTensorEquiv M X a b (((M.shift a b).tensor X).d t) =
      ((M.tensor X).shift a b).d (shiftTensorEquiv M X a b t) := by
  apply (unshift (M.tensor X) a b).injective
  rw [unshift_d]
  have key : (unshift (M.tensor X) a b).toLinearMap ∘ₗ (shiftTensorEquiv M X a b).toLinearMap ∘ₗ
      ((M.shift a b).tensor X).d =
      ((b.negOnePow : ℤ) : k) • ((M.tensor X).d ∘ₗ (unshift (M.tensor X) a b).toLinearMap ∘ₗ
        (shiftTensorEquiv M X a b).toLinearMap) :=
    tensor_ext (M.shift a b) X fun m x => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
        map_add, unshift_shiftTensorEquiv_tmul, unshift_d, unshift_sign, smul_tmul,
        LinearMap.smul_apply, smul_add]
  exact LinearMap.congr_fun key t

/-- Shifts can be taken out of the left factor of a tensor product:
`(Q^a T^b M) ⊗ X ≃ Q^a T^b (M ⊗ X)`. -/
def HtpyData.shiftTensor : HtpyData ((M.shift a b).tensor X) ((M.tensor X).shift a b) :=
  HtpyData.ofEquiv' (shiftTensorEquiv M X a b) (shiftTensorEquiv_isBimodHom M X a b)
    (shiftTensorEquiv_d M X a b)

variable {M N} in
/-- A linear equivalence between two complexes, as a linear equivalence between their
shifts. -/
def shiftEquiv (e : M.carrier ≃ₗ[k] N.carrier) (a b : ℤ) :
    (M.shift a b).carrier ≃ₗ[k] (N.shift a b).carrier :=
  (unshift M a b).trans (e.trans (unshift N a b).symm)

variable {M N} in
/-- The equivalence between the shifts is the original one on the underlying modules. -/
theorem unshift_shiftEquiv (e : M.carrier ≃ₗ[k] N.carrier) (m : (M.shift a b).carrier) :
    unshift N a b (shiftEquiv e a b m) = e (unshift M a b m) := rfl

variable {M N} in
/-- A degree-preserving bimodule isomorphism stays one between the shifted complexes. -/
theorem shiftEquiv_isBimodHom (e : M.carrier ≃ₗ[k] N.carrier)
    (he : IsBimodHom M N 0 0 e.toLinearMap) :
    IsBimodHom (M.shift a b) (N.shift a b) 0 0 (shiftEquiv e a b).toLinearMap :=
  he.shiftMap a b

variable {M N} in
/-- An isomorphism commuting with the differentials still does so between the shifted
complexes. -/
theorem shiftEquiv_d (e : M.carrier ≃ₗ[k] N.carrier) (hd : ∀ m, e (M.d m) = N.d (e m))
    (m : (M.shift a b).carrier) :
    shiftEquiv e a b ((M.shift a b).d m) = (N.shift a b).d (shiftEquiv e a b m) := by
  apply (unshift N a b).injective
  rw [unshift_shiftEquiv, unshift_d, unshift_d, unshift_shiftEquiv, map_smul, hd]

/-- The isomorphism `(Q^a T^b R) ⊗ X ≃ Q^a T^b X` of the underlying modules: `r ⊗ x ↦ r x`. -/
def shiftRegularTensorEquiv :
    (((regular k n).shift a b).tensor X).carrier ≃ₗ[k] (X.shift a b).carrier :=
  (shiftTensorEquiv (regular k n) X a b).trans (shiftEquiv (leftUnitEquiv X).symm a b)

/-- The isomorphism `(Q^a T^b R) ⊗ X ≃ Q^a T^b X` on pure tensors. -/
theorem shiftRegularTensorEquiv_tmul (r : MvPolynomial (Fin n) k) (x : X.carrier) :
    shiftRegularTensorEquiv X a b
        (tmul ((regular k n).shift a b) X ((unshift (regular k n) a b).symm (ofPoly r)) x) =
      (unshift X a b).symm (lact X r x) := rfl

/-- The isomorphism `(Q^a T^b R) ⊗ X ≃ Q^a T^b X` is a bimodule map preserving both degrees. -/
theorem shiftRegularTensorEquiv_isBimodHom :
    IsBimodHom (((regular k n).shift a b).tensor X) (X.shift a b) 0 0
      (shiftRegularTensorEquiv X a b).toLinearMap :=
  ((shiftEquiv_isBimodHom a b (leftUnitEquiv X).symm
    (IsBimodHom.symm (leftUnitEquiv X) (leftUnitEquiv_isBimodHom X))).comp
    (shiftTensorEquiv_isBimodHom (regular k n) X a b)).congr_deg (by ring) (by ring)

/-- The isomorphism `(Q^a T^b R) ⊗ X ≃ Q^a T^b X` commutes with the differentials. -/
theorem shiftRegularTensorEquiv_d (t : (((regular k n).shift a b).tensor X).carrier) :
    shiftRegularTensorEquiv X a b ((((regular k n).shift a b).tensor X).d t) =
      (X.shift a b).d (shiftRegularTensorEquiv X a b t) := by
  have h : ∀ m, (leftUnitEquiv X).symm (((regular k n).tensor X).d m) =
      X.d ((leftUnitEquiv X).symm m) := by
    intro m
    apply (leftUnitEquiv X).injective
    rw [LinearEquiv.apply_symm_apply, leftUnitEquiv_d, LinearEquiv.apply_symm_apply]
  change shiftEquiv (leftUnitEquiv X).symm a b (shiftTensorEquiv (regular k n) X a b _) =
    (X.shift a b).d (shiftEquiv (leftUnitEquiv X).symm a b
      (shiftTensorEquiv (regular k n) X a b t))
  rw [shiftTensorEquiv_d, shiftEquiv_d a b _ h]

/-- Tensoring with a shift of the polynomial ring on the left shifts a complex:
`(Q^a T^b R) ⊗ X ≃ Q^a T^b X`. -/
theorem HtpyEquiv.shiftRegularTensor :
    HtpyEquiv (((regular k n).shift a b).tensor X) (X.shift a b) :=
  ⟨HtpyData.ofEquiv' (shiftRegularTensorEquiv X a b) (shiftRegularTensorEquiv_isBimodHom X a b)
    (shiftRegularTensorEquiv_d X a b)⟩

end Shift

section ConeTwist

variable {A B A' B' : BimoduleComplex k n} (f : A.carrier →ₗ[k] B.carrier)
  (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) (φ : TwistMap A' B')
  (eA : A.carrier ≃ₗ[k] A'.carrier) (eB : B.carrier ≃ₗ[k] B'.carrier)

/-- Linear equivalences of the two terms induce a linear equivalence from a cone to a twisted
direct sum. -/
def coneTwistEquiv : (cone A B f hf hd).carrier ≃ₗ[k] (twist A' B' φ).carrier :=
  LinearEquiv.ofLinearMap
    (twist.inl ∘ₗ eA.toLinearMap ∘ₗ coneFst A B f hf hd +
      twist.inr ∘ₗ eB.toLinearMap ∘ₗ coneSnd A B f hf hd)
    (coneInl A B f hf hd ∘ₗ eA.symm.toLinearMap ∘ₗ twist.fst +
      coneInr A B f hf hd ∘ₗ eB.symm.toLinearMap ∘ₗ twist.snd)
    (by
      ext u
      refine twist.ext ?_ ?_ <;>
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.add_apply, map_add, twist.fst_inl, twist.fst_inr, twist.snd_inl,
          twist.snd_inr, coneFst_coneInl, coneFst_coneInr, coneSnd_coneInl, coneSnd_coneInr,
          map_zero, add_zero, zero_add, LinearEquiv.apply_symm_apply, LinearMap.id_coe, id_eq])
    (by
      ext m
      refine cone_ext A B f hf hd ?_ ?_ <;>
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.add_apply, map_add, twist.fst_inl, twist.fst_inr, twist.snd_inl,
          twist.snd_inr, coneFst_coneInl, coneFst_coneInr, coneSnd_coneInl, coneSnd_coneInr,
          map_zero, add_zero, zero_add, LinearEquiv.symm_apply_apply, LinearMap.id_coe, id_eq])

/-- The first component of the image of an element of a cone. -/
theorem fst_coneTwistEquiv (m : (cone A B f hf hd).carrier) :
    twist.fst (coneTwistEquiv f hf hd φ eA eB m) = eA (coneFst A B f hf hd m) := by
  have h : coneTwistEquiv f hf hd φ eA eB m =
      twist.inl (eA (coneFst A B f hf hd m)) + twist.inr (eB (coneSnd A B f hf hd m)) := rfl
  rw [h, map_add, twist.fst_inl, twist.fst_inr, add_zero]

/-- The second component of the image of an element of a cone. -/
theorem snd_coneTwistEquiv (m : (cone A B f hf hd).carrier) :
    twist.snd (coneTwistEquiv f hf hd φ eA eB m) = eB (coneSnd A B f hf hd m) := by
  have h : coneTwistEquiv f hf hd φ eA eB m =
      twist.inl (eA (coneFst A B f hf hd m)) + twist.inr (eB (coneSnd A B f hf hd m)) := rfl
  rw [h, map_add, twist.snd_inl, twist.snd_inr, zero_add]

/-- The equivalence from a cone to a twisted direct sum induced by degree-preserving bimodule
isomorphisms of the terms is a bimodule map preserving both degrees. -/
theorem coneTwistEquiv_isBimodHom (hA : IsBimodHom A A' 0 0 eA.toLinearMap)
    (hB : IsBimodHom B B' 0 0 eB.toLinearMap) :
    IsBimodHom (cone A B f hf hd) (twist A' B' φ) 0 0
      (coneTwistEquiv f hf hd φ eA eB).toLinearMap where
  xl p m := by
    refine twist.ext ?_ ?_
    · rw [twist.fst_xl, LinearEquiv.coe_coe, fst_coneTwistEquiv, fst_coneTwistEquiv,
        (isBimodHom_coneFst A B f hf hd).xl]
      exact hA.xl p _
    · rw [twist.snd_xl, LinearEquiv.coe_coe, snd_coneTwistEquiv, snd_coneTwistEquiv,
        (isBimodHom_coneSnd A B f hf hd).xl]
      exact hB.xl p _
  xr p m := by
    refine twist.ext ?_ ?_
    · rw [twist.fst_xr, LinearEquiv.coe_coe, fst_coneTwistEquiv, fst_coneTwistEquiv,
        (isBimodHom_coneFst A B f hf hd).xr]
      exact hA.xr p _
    · rw [twist.snd_xr, LinearEquiv.coe_coe, snd_coneTwistEquiv, snd_coneTwistEquiv,
        (isBimodHom_coneSnd A B f hf hd).xr]
      exact hB.xr p _
  mem a b m hm := by
    rw [twist.mem_piece_iff, LinearEquiv.coe_coe, fst_coneTwistEquiv, snd_coneTwistEquiv]
    exact ⟨hA.mem a b _ hm.1, hB.mem a b _ hm.2⟩

/-- The equivalence from a cone to a twisted direct sum commutes with the differentials when
the equivalences of the terms do and intertwine the two connecting maps. -/
theorem coneTwistEquiv_d (hAd : ∀ m, eA (A.d m) = A'.d (eA m))
    (hBd : ∀ m, eB (B.d m) = B'.d (eB m)) (hφ : ∀ m, φ.toFun (eA m) = eB (f m))
    (m : (cone A B f hf hd).carrier) :
    coneTwistEquiv f hf hd φ eA eB ((cone A B f hf hd).d m) =
      (twist A' B' φ).d (coneTwistEquiv f hf hd φ eA eB m) := by
  refine twist.ext ?_ ?_
  · rw [twist.fst_d, fst_coneTwistEquiv, fst_coneTwistEquiv, cone_d_apply, map_add,
      coneFst_coneInl, coneFst_coneInr, add_zero, hAd]
  · rw [twist.snd_d, snd_coneTwistEquiv, fst_coneTwistEquiv, snd_coneTwistEquiv, cone_d_apply,
      map_add, coneSnd_coneInl, coneSnd_coneInr, zero_add, map_add, hφ, hBd]

/-- A cone is isomorphic to a twisted direct sum whose terms are isomorphic to the terms of the
cone, compatibly with the connecting maps. -/
def HtpyData.coneTwist (hA : IsBimodHom A A' 0 0 eA.toLinearMap)
    (hB : IsBimodHom B B' 0 0 eB.toLinearMap) (hAd : ∀ m, eA (A.d m) = A'.d (eA m))
    (hBd : ∀ m, eB (B.d m) = B'.d (eB m)) (hφ : ∀ m, φ.toFun (eA m) = eB (f m)) :
    HtpyData (cone A B f hf hd) (twist A' B' φ) :=
  HtpyData.ofEquiv' (coneTwistEquiv f hf hd φ eA eB)
    (coneTwistEquiv_isBimodHom f hf hd φ eA eB hA hB)
    (coneTwistEquiv_d f hf hd φ eA eB hAd hBd hφ)

end ConeTwist

end BimoduleComplex

section Kappa

variable (k : Type) [CommRing k] (n : ℕ) (i : Fin (n - 1))

/-- The two strands of a crossing are different. -/
theorem lo_ne_hi : lo n i ≠ hi n i := by
  intro h
  have := congrArg Fin.val h
  simp [lo, hi] at this

/-- The Demazure operator of the `i`-th transposition, as a linear map over the invariants. -/
def demazureInv : MvPolynomial (Fin n) k →ₗ[invariants k n i] MvPolynomial (Fin n) k where
  toFun := demazure (lo n i) (hi n i)
  map_add' := map_add _
  map_smul' s f := by
    rw [RingHom.id_apply, Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul]
    exact demazure_invariant_mul (lo_ne_hi n i) ((mem_invariants k n i _).1 s.2) f

/-- The map `f ⊗ g ↦ D f * g` on `R ⊗ R` over the invariants, for a map `D` that is linear over
the invariants. -/
def kappa (D : MvPolynomial (Fin n) k →ₗ[invariants k n i] MvPolynomial (Fin n) k) :
    MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
      MvPolynomial (Fin n) k :=
  (TensorProduct.lift ((LinearMap.mul (invariants k n i) (MvPolynomial (Fin n) k)).comp
    D)).restrictScalars k

/-- The value of `kappa D` on a pure tensor. -/
theorem kappa_tmul (D : MvPolynomial (Fin n) k →ₗ[invariants k n i] MvPolynomial (Fin n) k)
    (f g : MvPolynomial (Fin n) k) : kappa k n i D (f ⊗ₜ[invariants k n i] g) = D f * g := rfl

/-- The map `kappa D` is linear for the multiplication by the right factor. -/
theorem kappa_one_tmul_mul
    (D : MvPolynomial (Fin n) k →ₗ[invariants k n i] MvPolynomial (Fin n) k)
    (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappa k n i D ((1 ⊗ₜ[invariants k n i] g) * t) = g * kappa k n i D t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g' =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, kappa_tmul, kappa_tmul]
    ring
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- The coefficient of `x_lo ⊗ 1` in the basis `1 ⊗ 1`, `x_lo ⊗ 1` of `R ⊗ R` over the right
factor: `f ⊗ g ↦ ∂f * g`. -/
def kappaOne : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k :=
  kappa k n i (demazureInv k n i)

/-- The coefficient of `1 ⊗ 1` in the basis `1 ⊗ 1`, `x_lo ⊗ 1` of `R ⊗ R` over the right
factor: `f ⊗ g ↦ (f - x_lo * ∂f) * g`. -/
def kappaZero : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k →ₗ[k]
    MvPolynomial (Fin n) k :=
  kappa k n i (LinearMap.id -
    (LinearMap.mulLeft (invariants k n i) (MvPolynomial.X (lo n i))).comp (demazureInv k n i))

/-- The value of `kappaOne` on a pure tensor. -/
theorem kappaOne_tmul (f g : MvPolynomial (Fin n) k) :
    kappaOne k n i (f ⊗ₜ[invariants k n i] g) = demazure (lo n i) (hi n i) f * g := rfl

/-- The value of `kappaZero` on a pure tensor. -/
theorem kappaZero_tmul (f g : MvPolynomial (Fin n) k) :
    kappaZero k n i (f ⊗ₜ[invariants k n i] g) =
      (f - MvPolynomial.X (lo n i) * demazure (lo n i) (hi n i) f) * g := rfl

/-- The Demazure operator on a multiple of a variable, in terms of the coefficient `eps`. -/
theorem demazure_X_mul (p : Fin n) (f : MvPolynomial (Fin n) k) :
    demazure (lo n i) (hi n i) (MvPolynomial.X p * f) =
      BimoduleComplex.eps k (lo n i) (hi n i) p • f +
        (MvPolynomial.X p * demazure (lo n i) (hi n i) f -
        BimoduleComplex.eps k (lo n i) (hi n i) p •
          ((MvPolynomial.X (lo n i) - MvPolynomial.X (hi n i)) *
            demazure (lo n i) (hi n i) f)) := by
  have h := lo_ne_hi n i
  rw [demazure_mul h]
  by_cases h1 : p = lo n i
  · subst h1
    rw [demazure_X_left h, MvPolynomial.rename_X, Equiv.swap_apply_left,
      BimoduleComplex.eps_left h, one_smul, one_smul]
    ring
  by_cases h2 : p = hi n i
  · subst h2
    rw [demazure_X_right h, MvPolynomial.rename_X, Equiv.swap_apply_right,
      BimoduleComplex.eps_right h, neg_smul, neg_smul, one_smul, one_smul]
    ring
  · rw [demazure_X_of_ne h h1 h2, MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne h1 h2,
      BimoduleComplex.eps_of_ne h1 h2, zero_smul, zero_smul]
    ring

/-- The coefficient `kappaOne` of a left multiple by a variable. -/
theorem kappaOne_X_tmul_one_mul (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaOne k n i ((MvPolynomial.X p ⊗ₜ[invariants k n i] 1) * t) =
      MvPolynomial.X p * kappaOne k n i t + BimoduleComplex.eps k (lo n i) (hi n i) p •
        (kappaZero k n i t + MvPolynomial.X (hi n i) * kappaOne k n i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, kappaOne_tmul, kappaOne_tmul,
      kappaZero_tmul, demazure_X_mul]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

/-- The coefficient `kappaZero` of a left multiple by a variable. -/
theorem kappaZero_X_tmul_one_mul (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    kappaZero k n i ((MvPolynomial.X p ⊗ₜ[invariants k n i] 1) * t) =
      MvPolynomial.X p * kappaZero k n i t + BimoduleComplex.eps k (lo n i) (hi n i) p •
        (-(MvPolynomial.X (lo n i) * kappaZero k n i t) -
          MvPolynomial.X (lo n i) * (MvPolynomial.X (hi n i) * kappaOne k n i t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, kappaZero_tmul, kappaOne_tmul,
      kappaZero_tmul, demazure_X_mul]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring
  | add x y hx hy =>
    rw [mul_add, map_add, hx, hy, map_add, map_add]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

/-- An invariant polynomial can be moved across the tensor sign. -/
theorem tmul_invariant_mul (s : MvPolynomial (Fin n) k) (hs : s ∈ invariants k n i)
    (f g : MvPolynomial (Fin n) k) :
    f ⊗ₜ[invariants k n i] (s * g) = (s * f) ⊗ₜ[invariants k n i] g :=
  (TensorProduct.smul_tmul (R := invariants k n i) (⟨s, hs⟩ : invariants k n i) f g).symm

/-- Every element of `R ⊗ R` over the invariants is a combination of `1 ⊗ 1` and `x_lo ⊗ 1`
with coefficients in the right factor, given by `kappaZero` and `kappaOne`. -/
theorem eq_one_tmul_kappaZero_add
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    t = (1 ⊗ₜ[invariants k n i] kappaZero k n i t) +
      (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) *
        (1 ⊗ₜ[invariants k n i] kappaOne k n i t) := by
  have h := lo_ne_hi n i
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    have h1 : demazure (lo n i) (hi n i) f ∈ invariants k n i :=
      (mem_invariants k n i _).2 (rename_swap_demazure h f)
    have h0 : f - demazure (lo n i) (hi n i) f * MvPolynomial.X (lo n i) ∈ invariants k n i :=
      (mem_invariants k n i _).2 (rename_swap_sub_demazure_mul_X h f)
    rw [kappaZero_tmul, kappaOne_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      show f - MvPolynomial.X (lo n i) * demazure (lo n i) (hi n i) f =
        f - demazure (lo n i) (hi n i) f * MvPolynomial.X (lo n i) by ring,
      tmul_invariant_mul k n i _ h0, tmul_invariant_mul k n i _ h1, ← TensorProduct.add_tmul]
    congr 1
    ring
  | add x y hx hy =>
    rw [map_add, map_add, TensorProduct.tmul_add, TensorProduct.tmul_add, mul_add]
    conv_lhs => rw [hx, hy]
    abel

/-- The coefficient of `1 ⊗ 1` in `1 ⊗ 1` is one. -/
theorem kappaZero_one : kappaZero k n i (1 ⊗ₜ[invariants k n i] 1) = 1 := by
  rw [kappaZero_tmul, demazure_one (lo_ne_hi n i)]
  ring

/-- The coefficient of `x_lo ⊗ 1` in `1 ⊗ 1` is zero. -/
theorem kappaOne_one : kappaOne k n i (1 ⊗ₜ[invariants k n i] 1) = 0 := by
  rw [kappaOne_tmul, demazure_one (lo_ne_hi n i)]
  ring

/-- The coefficient of `1 ⊗ 1` in `x_lo ⊗ 1` is zero. -/
theorem kappaZero_X_lo :
    kappaZero k n i (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) = 0 := by
  rw [kappaZero_tmul, demazure_X_left (lo_ne_hi n i)]
  ring

/-- The coefficient of `x_lo ⊗ 1` in `x_lo ⊗ 1` is one. -/
theorem kappaOne_X_lo :
    kappaOne k n i (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1) = 1 := by
  rw [kappaOne_tmul, demazure_X_left (lo_ne_hi n i)]
  ring

/-- The multiplication map in terms of the two coefficients. -/
theorem mulMap_eq_kappa
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    mulMap k n i t = kappaZero k n i t + MvPolynomial.X (lo n i) * kappaOne k n i t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g =>
    rw [mulMap_tmul, kappaZero_tmul, kappaOne_tmul]
    ring
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy]
    ring

/-- On multiples of `x_lo ⊗ 1 - 1 ⊗ x_hi` the left and the right multiplication by a polynomial
agree. -/
theorem tmul_one_mul_unitElement (r : MvPolynomial (Fin n) k) :
    (r ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k)) * unitElement k n i =
      ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] r) * unitElement k n i := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul, TensorProduct.smul_tmul]
  | add p q hp hq => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, add_mul, add_mul, hp, hq]
  | mul_X p j hp =>
    have e1 : (p * MvPolynomial.X j) ⊗ₜ[invariants k n i] (1 : MvPolynomial (Fin n) k) =
        (p ⊗ₜ[invariants k n i] 1) * (MvPolynomial.X j ⊗ₜ[invariants k n i] 1) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    have e2 : (1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] (p * MvPolynomial.X j) =
        (1 ⊗ₜ[invariants k n i] MvPolynomial.X j) * (1 ⊗ₜ[invariants k n i] p) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
    rw [e1, e2, mul_assoc, X_tmul_one_mul_unitElement, ← mul_assoc,
      mul_comm (p ⊗ₜ[invariants k n i] 1), mul_assoc, hp, mul_assoc]

/-- The coefficient of `1 ⊗ 1` in the image of a polynomial `r` under the map
`1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi` is `-x_hi r`. -/
theorem kappaZero_unitMap (r : MvPolynomial (Fin n) k) :
    kappaZero k n i (unitMap k n i r) = -(MvPolynomial.X (hi n i) * r) := by
  rw [unitMap_apply, tmul_one_mul_unitElement, kappaZero, kappa_one_tmul_mul, ← kappaZero,
    unitElement, map_sub, kappaZero_X_lo, kappaZero_tmul, demazure_one (lo_ne_hi n i)]
  ring

/-- The coefficient of `x_lo ⊗ 1` in the image of a polynomial `r` under the map
`1 ↦ x_lo ⊗ 1 - 1 ⊗ x_hi` is `r`. -/
theorem kappaOne_unitMap (r : MvPolynomial (Fin n) k) :
    kappaOne k n i (unitMap k n i r) = r := by
  rw [unitMap_apply, tmul_one_mul_unitElement, kappaOne, kappa_one_tmul_mul, ← kappaOne,
    unitElement, map_sub, kappaOne_X_lo, kappaOne_tmul, demazure_one (lo_ne_hi n i)]
  ring

end Kappa

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- A polynomial acting on the right of the first factor of a pure tensor can be moved to the
left of the second factor. -/
theorem ract_tmul (M X : BimoduleComplex k n) (g : MvPolynomial (Fin n) k) (m : M.carrier)
    (x : X.carrier) : tmul M X (ract M g m) x = tmul M X m (lact X g x) := by
  induction g using MvPolynomial.induction_on generalizing m x with
  | C a => rw [ract_C, lact_C, smul_tmul, tmul_smul]
  | add p q hp hq =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, add_tmul, tmul_add, hp, hq]
  | mul_X p j hp => rw [ract_mul_X, hp, xr_tmul, mul_comm, lact_X_mul]

end BimoduleComplex

open BimoduleComplex

section SoergelTensor

variable {k : Type} [CommRing k] {n : ℕ} (i : Fin (n - 1))

/-- An element of `R ⊗ R` over the invariants, as an element of the bimodule `B_i`. -/
def ofTensor : (MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) ≃ₗ[k]
    (soergel k n i).carrier :=
  LinearEquiv.refl k _

/-- The left action of a variable on `B_i` is the multiplication by `x_p ⊗ 1`. -/
theorem soergel_xl_ofTensor (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xl p (ofTensor i t) =
      ofTensor i ((MvPolynomial.X p ⊗ₜ[invariants k n i] 1) * t) := rfl

/-- The right action of a variable on `B_i` is the multiplication by `1 ⊗ x_p`. -/
theorem soergel_xr_ofTensor (p : Fin n)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    (soergel k n i).xr p (ofTensor i t) =
      ofTensor i ((1 ⊗ₜ[invariants k n i] MvPolynomial.X p) * t) := rfl

/-- The differential of `B_i` is zero. -/
theorem soergel_d_apply (t : (soergel k n i).carrier) : (soergel k n i).d t = 0 := rfl

/-- The sign operator of `B_i` is the identity, because `B_i` lies in homological degree
zero. -/
theorem soergel_sign_apply (t : (soergel k n i).carrier) : (soergel k n i).sign t = t := by
  have key : (soergel k n i).sign = LinearMap.id := by
    refine Internal.ext_of_isInternal (fun p : ℤ × ℤ => (soergel k n i).piece p.1 p.2)
      (soergel k n i).isInternal ?_
    rintro ⟨a, b⟩ m hm
    rw [(soergel k n i).sign_of_mem hm, LinearMap.id_apply]
    by_cases hb : b = 0
    · subst hb
      simp
    · have hpiece : (soergel k n i).piece a b = ⊥ := if_neg hb
      rw [hpiece, Submodule.mem_bot] at hm
      rw [hm, smul_zero]
  rw [key, LinearMap.id_apply]

/-- The element `1 ⊗ 1` of `B_i` has bidegree `(-1, 0)`. -/
theorem ofTensor_one_mem_piece :
    ofTensor i ((1 : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] 1) ∈
      (soergel k n i).piece (-1) 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then soergelPiece k n i (-1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨0, 1, 1, one_mem_polyPiece k n, ?_, rfl⟩
  rw [show (-1 : ℤ) + 1 - 0 = 0 by norm_num]
  exact one_mem_polyPiece k n

/-- The element `x_lo ⊗ 1` of `B_i` has bidegree `(1, 0)`. -/
theorem ofTensor_X_lo_mem_piece :
    ofTensor i ((MvPolynomial.X (lo n i) : MvPolynomial (Fin n) k) ⊗ₜ[invariants k n i] 1) ∈
      (soergel k n i).piece 1 0 := by
  change _ ∈ (if (0 : ℤ) = 0 then soergelPiece k n i (1 + 1) else ⊥)
  rw [if_pos rfl]
  refine Submodule.subset_span ⟨2, _, 1, X_mem_polyPiece k n (lo n i), ?_, rfl⟩
  rw [show (1 : ℤ) + 1 - 2 = 0 by norm_num]
  exact one_mem_polyPiece k n

/-- The right action of a polynomial on `B_i` is the multiplication by `1 ⊗ g`. -/
theorem ract_soergel (g : MvPolynomial (Fin n) k)
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) :
    ract (soergel k n i) g (ofTensor i t) = ofTensor i ((1 ⊗ₜ[invariants k n i] g) * t) := by
  induction g using MvPolynomial.induction_on generalizing t with
  | C a =>
    rw [ract_C, ← mul_one (MvPolynomial.C a), ← MvPolynomial.smul_eq_C_mul,
      TensorProduct.tmul_smul, smul_mul_assoc, ← Algebra.TensorProduct.one_def, one_mul,
      map_smul]
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, TensorProduct.tmul_add, add_mul, map_add]
  | mul_X p j hp =>
    rw [ract_mul_X, soergel_xr_ofTensor, hp, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]

variable (X : BimoduleComplex k n)

/-- The map `(x₀, x₁) ↦ (1 ⊗ 1) ⊗ x₀ + (x_lo ⊗ 1) ⊗ x₁` from the model to `B_i ⊗ X`. -/
def soergelTensorHom :
    (Bfun (lo n i) (hi n i) X).carrier →ₗ[k] ((soergel k n i).tensor X).carrier :=
  tmulₗ (soergel k n i) X (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) ∘ₗ Bfun.fst +
    tmulₗ (soergel k n i) X (ofTensor i (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1)) ∘ₗ
      Bfun.snd

/-- The map from the model to `B_i ⊗ X` in terms of pure tensors. -/
theorem soergelTensorHom_apply (u : (Bfun (lo n i) (hi n i) X).carrier) :
    soergelTensorHom i X u =
      tmul (soergel k n i) X (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) (Bfun.fst u) +
        tmul (soergel k n i) X (ofTensor i (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1))
          (Bfun.snd u) := rfl

/-- The map `t ⊗ x ↦ (κ₀(t) x, κ₁(t) x)` from `B_i ⊗ X` to the model. -/
def soergelTensorInv :
    ((soergel k n i).tensor X).carrier →ₗ[k] (Bfun (lo n i) (hi n i) X).carrier :=
  tensorLift (soergel k n i) X
    (LinearMap.llcomp k X.carrier X.carrier (Bfun (lo n i) (hi n i) X).carrier Bfun.inl ∘ₗ
        (lact X).toLinearMap ∘ₗ kappaZero k n i ∘ₗ (ofTensor i).symm.toLinearMap +
      LinearMap.llcomp k X.carrier X.carrier (Bfun (lo n i) (hi n i) X).carrier Bfun.inr ∘ₗ
        (lact X).toLinearMap ∘ₗ kappaOne k n i ∘ₗ (ofTensor i).symm.toLinearMap)
    (fun p t x => by
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      simp only [LinearMap.add_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        Function.comp_apply, soergel_xr_ofTensor, LinearEquiv.symm_apply_apply,
        AlgHom.toLinearMap_apply, LinearMap.llcomp_apply]
      rw [kappaZero, kappaOne, kappa_one_tmul_mul, kappa_one_tmul_mul, mul_comm, lact_mul_X,
        mul_comm, lact_mul_X])

/-- The map from `B_i ⊗ X` to the model on pure tensors. -/
theorem soergelTensorInv_tmul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) (x : X.carrier) :
    soergelTensorInv i X (tmul (soergel k n i) X (ofTensor i t) x) =
      Bfun.inl (lact X (kappaZero k n i t) x) + Bfun.inr (lact X (kappaOne k n i t) x) := rfl

/-- The isomorphism of the model `Bfun lo hi X` with `B_i ⊗ X`, on the underlying modules. -/
def soergelTensorEquiv :
    (Bfun (lo n i) (hi n i) X).carrier ≃ₗ[k] ((soergel k n i).tensor X).carrier :=
  LinearEquiv.ofLinearMap (soergelTensorHom i X) (soergelTensorInv i X)
    (tensor_ext (soergel k n i) X fun t x => by
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      simp only [LinearMap.coe_comp, Function.comp_apply, soergelTensorInv_tmul,
        soergelTensorHom_apply, map_add, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr,
        BimoduleComplex.tmul_zero, add_zero, zero_add, LinearMap.id_coe, id_eq]
      rw [← ract_tmul, ← ract_tmul, ract_soergel, ract_soergel, ← BimoduleComplex.add_tmul,
        ← map_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        mul_comm (1 ⊗ₜ[invariants k n i] kappaOne k n i t),
        ← eq_one_tmul_kappaZero_add k n i t])
    (by
      ext u
      simp only [LinearMap.coe_comp, Function.comp_apply, soergelTensorHom_apply, map_add,
        soergelTensorInv_tmul, kappaZero_one, kappaOne_one, kappaZero_X_lo, kappaOne_X_lo,
        map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply, LinearMap.id_coe, id_eq]
      refine Bfun.ext ?_ ?_
      · simp only [map_add, Bfun.fst_inl, Bfun.fst_inr, map_zero, add_zero]
      · simp only [map_add, Bfun.snd_inl, Bfun.snd_inr, add_zero, zero_add])

/-- The isomorphism from the model to `B_i ⊗ X` in terms of pure tensors. -/
theorem soergelTensorEquiv_apply (u : (Bfun (lo n i) (hi n i) X).carrier) :
    soergelTensorEquiv i X u =
      tmul (soergel k n i) X (ofTensor i (1 ⊗ₜ[invariants k n i] 1)) (Bfun.fst u) +
        tmul (soergel k n i) X (ofTensor i (MvPolynomial.X (lo n i) ⊗ₜ[invariants k n i] 1))
          (Bfun.snd u) := rfl

/-- The inverse isomorphism from `B_i ⊗ X` to the model on pure tensors. -/
theorem soergelTensorEquiv_symm_tmul
    (t : MvPolynomial (Fin n) k ⊗[invariants k n i] MvPolynomial (Fin n) k) (x : X.carrier) :
    (soergelTensorEquiv i X).symm (tmul (soergel k n i) X (ofTensor i t) x) =
      Bfun.inl (lact X (kappaZero k n i t) x) + Bfun.inr (lact X (kappaOne k n i t) x) := rfl

/-- The inverse isomorphism from `B_i ⊗ X` to the model commutes with the left actions of the
variables. -/
theorem soergelTensorEquiv_symm_xl (p : Fin n) (w : ((soergel k n i).tensor X).carrier) :
    (soergelTensorEquiv i X).symm (((soergel k n i).tensor X).xl p w) =
      (Bfun (lo n i) (hi n i) X).xl p ((soergelTensorEquiv i X).symm w) := by
  have key : (soergelTensorEquiv i X).symm.toLinearMap ∘ₗ ((soergel k n i).tensor X).xl p =
      (Bfun (lo n i) (hi n i) X).xl p ∘ₗ (soergelTensorEquiv i X).symm.toLinearMap :=
    tensor_ext (soergel k n i) X fun t x => by
      obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_xl_tmul,
        soergel_xl_ofTensor, soergelTensorEquiv_symm_tmul]
      refine Bfun.ext ?_ ?_
      · rw [Bfun.fst_xl]
        simp only [map_add, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr, add_zero,
          zero_add, kappaZero_X_tmul_one_mul, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
          lact_X_mul]
      · rw [Bfun.snd_xl]
        simp only [map_add, Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr, add_zero,
          zero_add, kappaOne_X_tmul_one_mul, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, lact_X_mul]
  exact LinearMap.congr_fun key w

/-- The isomorphism of the model with `B_i ⊗ X` is a bimodule map preserving both degrees. -/
theorem soergelTensorEquiv_isBimodHom :
    IsBimodHom (Bfun (lo n i) (hi n i) X) ((soergel k n i).tensor X) 0 0
      (soergelTensorEquiv i X).toLinearMap where
  xl p u := by
    apply (soergelTensorEquiv i X).symm.injective
    rw [soergelTensorEquiv_symm_xl]
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  xr p u := by
    simp only [LinearEquiv.coe_coe, soergelTensorEquiv_apply, map_add, tensor_xr_tmul,
      Bfun.fst_xr, Bfun.snd_xr]
  mem a b u hu := by
    rw [add_zero, add_zero]
    obtain ⟨h1, h2⟩ := (Bfun.mem_piece_iff a b u).1 hu
    have e1 := tmul_mem_piece (soergel k n i) X (ofTensor_one_mem_piece i) h1
    have e2 := tmul_mem_piece (soergel k n i) X (ofTensor_X_lo_mem_piece i) h2
    rw [show (-1 : ℤ) + (a + 1) = a by ring, zero_add] at e1
    rw [show (1 : ℤ) + (a - 1) = a by ring, zero_add] at e2
    exact add_mem e1 e2

/-- The isomorphism of the model with `B_i ⊗ X` commutes with the differentials. -/
theorem soergelTensorEquiv_d (u : (Bfun (lo n i) (hi n i) X).carrier) :
    soergelTensorEquiv i X ((Bfun (lo n i) (hi n i) X).d u) =
      ((soergel k n i).tensor X).d (soergelTensorEquiv i X u) := by
  simp only [soergelTensorEquiv_apply, map_add, tensor_d_tmul, soergel_d_apply,
    BimoduleComplex.zero_tmul, zero_add, soergel_sign_apply, Bfun.fst_d, Bfun.snd_d]

end SoergelTensor

section Crossing

variable {k : Type} [CommRing k] {n : ℕ}

/-- Tensoring a cone `A → B` with a complex `X` gives a twisted direct sum `A' ⊕ B'` as soon as
`A ⊗ X` and `B ⊗ X` are isomorphic to `A'` and `B'`, compatibly with the connecting maps on pure
tensors. -/
theorem BimoduleComplex.HtpyEquiv.cone_tensor_twist {A B A' B' X : BimoduleComplex k n}
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0)
    (φ : TwistMap A' B') (eA : (A.tensor X).carrier ≃ₗ[k] A'.carrier)
    (eB : (B.tensor X).carrier ≃ₗ[k] B'.carrier)
    (hA : IsBimodHom (A.tensor X) A' 0 0 eA.toLinearMap)
    (hB : IsBimodHom (B.tensor X) B' 0 0 eB.toLinearMap)
    (hAd : ∀ m, eA ((A.tensor X).d m) = A'.d (eA m))
    (hBd : ∀ m, eB ((B.tensor X).d m) = B'.d (eB m))
    (hφ : ∀ a x, φ.toFun (eA (tmul A X a x)) = eB (tmul B X (f a) x)) :
    HtpyEquiv ((cone A B f hf hd).tensor X) (twist A' B' φ) := by
  refine HtpyEquiv.trans ⟨HtpyData.coneTensor A B X f hf hd⟩
    ⟨HtpyData.coneTwist _ _ _ φ eA eB hA hB hAd hBd ?_⟩
  have key : φ.toFun ∘ₗ eA.toLinearMap = eB.toLinearMap ∘ₗ tensorRightMap A B X f hf :=
    tensor_ext A X fun a x => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        tensorRightMap_tmul, hφ]
  exact fun m => LinearMap.congr_fun key m

variable (k n) (i : Fin (n - 1)) (X : BimoduleComplex k n)

/-- Tensoring the complex `B_i → R(1)` of a positive crossing with a complex `X` gives the
explicit model `Fp lo hi X`. -/
theorem positiveEH_tensor :
    HtpyEquiv ((positiveEH k n i).tensor X) (Fp (lo n i) (hi n i) X) := by
  unfold positiveEH Fp
  refine HtpyEquiv.cone_tensor_twist _ _ _ (fpMap (lo n i) (hi n i) X)
    (soergelTensorEquiv i X).symm (shiftRegularTensorEquiv X (-1) 1)
    (IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i X))
    (shiftRegularTensorEquiv_isBimodHom X (-1) 1) ?_ (shiftRegularTensorEquiv_d X (-1) 1) ?_
  · intro m
    apply (soergelTensorEquiv i X).injective
    rw [LinearEquiv.apply_symm_apply, soergelTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · intro t x
    obtain ⟨t, rfl⟩ := (ofTensor i).surjective t
    have h : tmul ((regular k n).shift (-1) 1) X (mulMap k n i (ofTensor i t)) x =
        tmul ((regular k n).shift (-1) 1) X
          ((unshift (regular k n) (-1) 1).symm (ofPoly (mulMap k n i t))) x := rfl
    refine Eq.trans ?_ (congrArg (shiftRegularTensorEquiv X (-1) 1) h.symm)
    rw [soergelTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul, mulMap_eq_kappa]
    simp only [fpMap, LinearMap.coe_comp, Function.comp_apply, LinearMap.add_apply, map_add,
      Bfun.fst_inl, Bfun.fst_inr, Bfun.snd_inl, Bfun.snd_inr, map_zero, add_zero, zero_add,
      lact_X_mul]
    rfl

/-- Tensoring the complex `R(-1) → B_i` of a negative crossing with a complex `X` gives the
explicit model `Fm lo hi X`. -/
theorem negativeEH_tensor :
    HtpyEquiv ((negativeEH k n i).tensor X) (Fm (lo n i) (hi n i) X) := by
  unfold negativeEH Fm
  refine HtpyEquiv.cone_tensor_twist _ _ _ (fmMap (lo n i) (hi n i) X)
    (shiftRegularTensorEquiv X 1 (-1)) (soergelTensorEquiv i X).symm
    (shiftRegularTensorEquiv_isBimodHom X 1 (-1))
    (IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i X)) (shiftRegularTensorEquiv_d X 1 (-1))
    ?_ ?_
  · intro m
    apply (soergelTensorEquiv i X).injective
    rw [LinearEquiv.apply_symm_apply, soergelTensorEquiv_d, LinearEquiv.apply_symm_apply]
  · intro r x
    obtain ⟨r, rfl⟩ := (unshift (regular k n) 1 (-1)).symm.surjective r
    obtain ⟨r, rfl⟩ := (ofPoly (k := k) (n := n)).surjective r
    have h : tmul (soergel k n i) X
          (unitMap k n i ((unshift (regular k n) 1 (-1)).symm (ofPoly r))) x =
        tmul (soergel k n i) X (ofTensor i (unitMap k n i r)) x := rfl
    refine Eq.trans ?_ (congrArg (soergelTensorEquiv i X).symm h.symm)
    rw [soergelTensorEquiv_symm_tmul, shiftRegularTensorEquiv_tmul, kappaZero_unitMap,
      kappaOne_unitMap, map_neg, LinearMap.neg_apply, lact_X_mul, map_neg]
    rfl

end Crossing

end Soergel
