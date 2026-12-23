import Canon.Lemmas.Soergel.MinimalEquiv
import Canon.Lemmas.Soergel.NullHom
import Canon.Lemmas.Soergel.TensorShift
import Canon.Lemmas.Soergel.Symmetrizer.Invertible

/-!
# Twisted direct sums in the right factor of a tensor product

The tensor product of complexes of graded bimodules commutes with twisted direct sums, and hence
with mapping cones, in its right factor: `P ⊗ (A ⊕ B, φ) ≃ (P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)`, where `ε` is
the sign operator of `P`: the twisting map has homological degree one, so moving it past an
element of `P` of homological degree `q` costs the sign `(-1)^q`. The isomorphism itself is
`p ⊗ (a, b) ↦ (p ⊗ a, p ⊗ b)`. The same statement for the left factor needs no sign.

## Main results

* `TwistMap.tensorLeft`: the twisting map `ε ⊗ φ`.
* `HtpyEquiv.tensor_twist`: `P ⊗ (A ⊕ B, φ) ≃ (P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)`.
* `tensor_mcone_htpyEquiv`: `P ⊗ Cone(f) ≃ Cone(1 ⊗ f)`.
* `HtpyEquiv.twist_tensor`: `(A ⊕ B, φ) ⊗ P ≃ (A ⊗ P ⊕ B ⊗ P, φ ⊗ 1)`, the statement for the left
  factor in the same form.
* `htpyEquiv_tensor_positiveEH_of_contractible`, `htpyEquiv_tensor_negativeEH_of_contractible`:
  a complex `P` with `P ⊗ B_i` contractible absorbs the complexes of the crossings of the strands
  `i`, `i + 1` on its right, up to the shift of the term `R`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section TensorTwist

variable (P : BimoduleComplex k n) {A B : BimoduleComplex k n}

/-- The twisting map `ε ⊗ φ : P ⊗ A → P ⊗ B` induced by a twisting map `φ : A → B`, with `ε` the
sign operator of `P`: it sends `p ⊗ a` to `(-1)^q p ⊗ φ a` for `p` of homological degree `q`. -/
def TwistMap.tensorLeft (φ : TwistMap A B) : TwistMap (P.tensor A) (P.tensor B) where
  toFun := tensorMap P.sign φ.toFun (IsBimodHom.sign P).xr φ.isBimodHom.xl
  isBimodHom := ((IsBimodHom.sign P).tensorMap φ.isBimodHom).congr_deg (zero_add 0) (zero_add 1)
  anti t := by
    induction t using tensor_induction with
    | tmul p a =>
      have e : tmul P B p (φ.toFun (A.d a)) + tmul P B p (B.d (φ.toFun a)) = 0 := by
        rw [← tmul_add, φ.anti, tmul_zero]
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, sign_sign_apply, sign_d_apply, neg_tmul]
      linear_combination (norm := module) e
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy, add_zero]

/-- The twisting map `ε ⊗ φ` on pure tensors. -/
theorem TwistMap.tensorLeft_tmul (φ : TwistMap A B) (p : P.carrier) (a : A.carrier) :
    (φ.tensorLeft P).toFun (tmul P A p a) = tmul P B (P.sign p) (φ.toFun a) := rfl

variable (φ : TwistMap A B)

/-- The map `p ⊗ (a, b) ↦ (p ⊗ a, p ⊗ b)` from `P ⊗ (A ⊕ B, φ)` to `(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)`. -/
def tensorTwistHom :
    (P.tensor (twist A B φ)).carrier →ₗ[k]
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)).carrier :=
  twist.inl ∘ₗ tensorMap LinearMap.id twist.fst (fun _ _ => rfl) (fun _ _ => rfl) +
    twist.inr ∘ₗ tensorMap LinearMap.id twist.snd (fun _ _ => rfl) (fun _ _ => rfl)

/-- The map `P ⊗ (A ⊕ B, φ) → (P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)` on pure tensors. -/
theorem tensorTwistHom_tmul (p : P.carrier) (u : (twist A B φ).carrier) :
    tensorTwistHom P φ (tmul P (twist A B φ) p u) =
      twist.inl (tmul P A p (twist.fst u)) + twist.inr (tmul P B p (twist.snd u)) := rfl

/-- The map `(p ⊗ a, p' ⊗ b) ↦ p ⊗ (a, 0) + p' ⊗ (0, b)` from `(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)` to
`P ⊗ (A ⊕ B, φ)`. -/
def tensorTwistInv :
    (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)).carrier →ₗ[k]
      (P.tensor (twist A B φ)).carrier :=
  tensorMap LinearMap.id (twist.inl : A.carrier →ₗ[k] (twist A B φ).carrier) (fun _ _ => rfl)
      (twist.inl_isBimodHom (φ := φ)).xl ∘ₗ twist.fst +
    tensorMap LinearMap.id (twist.inr : B.carrier →ₗ[k] (twist A B φ).carrier) (fun _ _ => rfl)
      (twist.inr_isBimodHom (φ := φ)).xl ∘ₗ twist.snd

/-- The inverse map on the first summand. -/
theorem tensorTwistInv_inl (p : P.carrier) (a : A.carrier) :
    tensorTwistInv P φ (twist.inl (tmul P A p a)) = tmul P (twist A B φ) p (twist.inl a) := by
  simp only [tensorTwistInv, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    twist.fst_inl, twist.snd_inl, map_zero, add_zero, tensorMap_tmul, LinearMap.id_coe, id_eq]

/-- The inverse map on the second summand. -/
theorem tensorTwistInv_inr (p : P.carrier) (b : B.carrier) :
    tensorTwistInv P φ (twist.inr (tmul P B p b)) = tmul P (twist A B φ) p (twist.inr b) := by
  simp only [tensorTwistInv, LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
    twist.fst_inr, twist.snd_inr, map_zero, zero_add, tensorMap_tmul, LinearMap.id_coe, id_eq]

/-- The linear equivalence `p ⊗ (a, b) ↦ (p ⊗ a, p ⊗ b)` between `P ⊗ (A ⊕ B, φ)` and
`(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)`. -/
def tensorTwistEquiv :
    (P.tensor (twist A B φ)).carrier ≃ₗ[k]
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)).carrier :=
  LinearEquiv.ofLinearMap (tensorTwistHom P φ) (tensorTwistInv P φ)
    (by
      have h1 : tensorTwistHom P φ ∘ₗ tensorTwistInv P φ ∘ₗ twist.inl = twist.inl :=
        tensor_ext P A fun p a => by
          simp only [LinearMap.coe_comp, Function.comp_apply, tensorTwistInv_inl,
            tensorTwistHom_tmul, twist.fst_inl, twist.snd_inl, tmul_zero, map_zero, add_zero]
      have h2 : tensorTwistHom P φ ∘ₗ tensorTwistInv P φ ∘ₗ twist.inr = twist.inr :=
        tensor_ext P B fun p b => by
          simp only [LinearMap.coe_comp, Function.comp_apply, tensorTwistInv_inr,
            tensorTwistHom_tmul, twist.fst_inr, twist.snd_inr, tmul_zero, map_zero, zero_add]
      ext u
      have e1 := LinearMap.congr_fun h1 (twist.fst u)
      have e2 := LinearMap.congr_fun h2 (twist.snd u)
      simp only [LinearMap.coe_comp, Function.comp_apply] at e1 e2
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      conv_lhs => rw [← twist.inl_fst_add_inr_snd u]
      rw [map_add, map_add, e1, e2, twist.inl_fst_add_inr_snd])
    (tensor_ext P (twist A B φ) fun p u => by
      rw [LinearMap.comp_apply, LinearMap.id_apply, tensorTwistHom_tmul, map_add,
        tensorTwistInv_inl, tensorTwistInv_inr, ← tmul_add, twist.inl_fst_add_inr_snd])

/-- The equivalence between `P ⊗ (A ⊕ B, φ)` and `(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)` on pure tensors. -/
theorem tensorTwistEquiv_tmul (p : P.carrier) (u : (twist A B φ).carrier) :
    tensorTwistEquiv P φ (tmul P (twist A B φ) p u) =
      twist.inl (tmul P A p (twist.fst u)) + twist.inr (tmul P B p (twist.snd u)) := rfl

/-- The equivalence between `P ⊗ (A ⊕ B, φ)` and `(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)` is a bimodule map
preserving both degrees. -/
theorem tensorTwistEquiv_isBimodHom :
    IsBimodHom (P.tensor (twist A B φ)) (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)) 0 0
      (tensorTwistEquiv P φ).toLinearMap := by
  have h1 : IsBimodHom (P.tensor (twist A B φ))
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)) 0 0
      (twist.inl ∘ₗ tensorMap LinearMap.id twist.fst (fun _ _ => rfl) (fun _ _ => rfl)) :=
    ((twist.inl_isBimodHom (φ := φ.tensorLeft P)).comp
      ((IsBimodHom.id P).tensorMap (twist.fst_isBimodHom (φ := φ)))).congr_deg (by norm_num)
      (by norm_num)
  have h2 : IsBimodHom (P.tensor (twist A B φ))
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)) 0 0
      (twist.inr ∘ₗ tensorMap LinearMap.id twist.snd (fun _ _ => rfl) (fun _ _ => rfl)) :=
    ((twist.inr_isBimodHom (φ := φ.tensorLeft P)).comp
      ((IsBimodHom.id P).tensorMap (twist.snd_isBimodHom (φ := φ)))).congr_deg (by norm_num)
      (by norm_num)
  exact h1.add h2

/-- The equivalence between `P ⊗ (A ⊕ B, φ)` and `(P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)` commutes with the
differentials. -/
theorem tensorTwistEquiv_d (t : (P.tensor (twist A B φ)).carrier) :
    tensorTwistEquiv P φ ((P.tensor (twist A B φ)).d t) =
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)).d (tensorTwistEquiv P φ t) := by
  have key : (tensorTwistEquiv P φ).toLinearMap ∘ₗ (P.tensor (twist A B φ)).d =
      (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)).d ∘ₗ
        (tensorTwistEquiv P φ).toLinearMap :=
    tensor_ext P (twist A B φ) fun p u => by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, tensor_d_tmul,
        map_add, tensorTwistEquiv_tmul, twist.d_inl, twist.d_inr, twist.fst_d, twist.snd_d,
        TwistMap.tensorLeft_tmul, tmul_add]
      abel
  exact LinearMap.congr_fun key t

/-- A twisted direct sum in the right factor of a tensor product can be taken out, as an
isomorphism of complexes: `P ⊗ (A ⊕ B, φ) ≃ (P ⊗ A ⊕ P ⊗ B, ε ⊗ φ)`. -/
def HtpyData.tensorTwist :
    HtpyData (P.tensor (twist A B φ)) (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)) :=
  HtpyData.ofEquiv' (tensorTwistEquiv P φ) (tensorTwistEquiv_isBimodHom P φ)
    (tensorTwistEquiv_d P φ)

/-- A twisted direct sum in the right factor of a tensor product can be taken out, up to homotopy
equivalence. -/
theorem HtpyEquiv.tensor_twist :
    HtpyEquiv (P.tensor (twist A B φ)) (twist (P.tensor A) (P.tensor B) (φ.tensorLeft P)) :=
  ⟨HtpyData.tensorTwist P φ⟩

variable {P} in
/-- Chain maps out of `P ⊗ (A ⊕ B, φ)` are all null-homotopic as soon as those out of `P ⊗ A`
and out of `P ⊗ B` are. -/
theorem NullHom.tensor_twist_left {T : BimoduleComplex k n} {a b : ℤ}
    (hA : NullHom (P.tensor A) T a b) (hB : NullHom (P.tensor B) T a b) :
    NullHom (P.tensor (twist A B φ)) T a b :=
  NullHom.of_htpyEquiv_left (HtpyEquiv.tensor_twist P φ).symm
    (NullHom.twist_left (φ.tensorLeft P) hA hB)

variable {P} in
/-- The complex `P ⊗ (A ⊕ B, φ)` is contractible as soon as `P ⊗ A` and `P ⊗ B` are. -/
theorem Contractible.tensor_twist (hA : Contractible (P.tensor A))
    (hB : Contractible (P.tensor B)) : Contractible (P.tensor (BimoduleComplex.twist A B φ)) :=
  Contractible.of_htpyEquiv (HtpyEquiv.tensor_twist P φ).symm
    (Contractible.twist (φ.tensorLeft P) hA hB)

end TensorTwist

section TensorCone

variable (P : BimoduleComplex k n) {A B M N : BimoduleComplex k n}

/-- Two twisting maps with the same underlying linear map are equal. -/
theorem TwistMap.ext_toFun {φ ψ : TwistMap A B} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- The twisting map of a cone: a bimodule map of homological degree one that anticommutes with
the differentials. -/
def TwistMap.ofCone (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) : TwistMap A B where
  toFun := f
  isBimodHom := (isBimodHom_zero_iff_isHom 1 f).2 hf
  anti m := by
    have h := LinearMap.congr_fun hd m
    simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.zero_apply] at h
    rw [add_comm]
    exact h

/-- A cone in the right factor of a tensor product can be taken out, up to homotopy
equivalence. -/
theorem HtpyEquiv.tensor_cone (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f)
    (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) :
    HtpyEquiv (P.tensor (cone A B f hf hd))
      (twist (P.tensor A) (P.tensor B) ((TwistMap.ofCone f hf hd).tensorLeft P)) :=
  HtpyEquiv.tensor_twist P (TwistMap.ofCone f hf hd)

/-- A twisted direct sum is isomorphic to the twisted direct sum obtained by replacing its first
summand by an isomorphic complex. -/
theorem HtpyEquiv.twist_precomp {A' : BimoduleComplex k n} (φ : TwistMap A B)
    (e : A'.carrier ≃ₗ[k] A.carrier) (he : IsBimodHom A' A 0 0 e.toLinearMap)
    (hd : ∀ x, e (A'.d x) = A.d (e x)) :
    HtpyEquiv (twist A' B (φ.precomp e.toLinearMap he hd)) (twist A B φ) := by
  have hIsHom : A'.IsHom B 1 (φ.precomp e.toLinearMap he hd).toFun :=
    (isBimodHom_zero_iff_isHom 1 _).1 (φ.precomp e.toLinearMap he hd).isBimodHom
  have hd' : B.d ∘ₗ (φ.precomp e.toLinearMap he hd).toFun +
      (φ.precomp e.toLinearMap he hd).toFun ∘ₗ A'.d = 0 :=
    LinearMap.ext fun m => by
      have h := (φ.precomp e.toLinearMap he hd).anti m
      rw [add_comm] at h
      exact h
  exact ⟨HtpyData.coneTwist (φ.precomp e.toLinearMap he hd).toFun hIsHom hd' φ e
    (LinearEquiv.refl k _) he (IsBimodHom.id _) hd (fun _ => rfl) (fun _ => rfl)⟩

/-- The twisting map `(P ⊗ M)[1] → P ⊗ N` induced by a twisting map `M[1] → N`: on
`p ⊗ m` it is `p ⊗ φ m`, the sign of `TwistMap.tensorLeft` cancelling against the sign of the
identification of `P ⊗ M[1]` with `(P ⊗ M)[1]`. -/
def TwistMap.tensorLeftShift (φ : TwistMap (M.shift 0 (-1)) N) :
    TwistMap ((P.tensor M).shift 0 (-1)) (P.tensor N) :=
  (φ.tensorLeft P).precomp (tensorShiftEquiv P M 0 (-1)).symm.toLinearMap
    (IsBimodHom.symm _ (tensorShiftEquiv_isBimodHom P M 0 (-1))) fun x => by
      apply (tensorShiftEquiv P M 0 (-1)).injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, tensorShiftEquiv_d]

/-- A mapping cone in the right factor of a tensor product can be taken out, in the form of a
twisted direct sum: `P ⊗ (M[1] ⊕ N, φ) ≃ ((P ⊗ M)[1] ⊕ P ⊗ N, φ')`. -/
theorem HtpyEquiv.tensor_twist_shift (φ : TwistMap (M.shift 0 (-1)) N) :
    HtpyEquiv (P.tensor (twist (M.shift 0 (-1)) N φ))
      (twist ((P.tensor M).shift 0 (-1)) (P.tensor N) (φ.tensorLeftShift P)) :=
  (HtpyEquiv.tensor_twist P φ).trans
    (HtpyEquiv.twist_precomp (φ.tensorLeft P) (tensorShiftEquiv P M 0 (-1)).symm
      (IsBimodHom.symm _ (tensorShiftEquiv_isBimodHom P M 0 (-1))) _).symm

/-- The operator `(-1)^(b q)` for `b = -1` is the sign operator. -/
theorem signPow_neg_one (p : P.carrier) : signPow P (-1) p = P.sign p := by
  unfold signPow
  rw [if_neg (by decide)]

/-- Tensoring a mapping cone on the left with a complex gives the mapping cone of the tensored
map, up to isomorphism: `P ⊗ Cone(f) ≃ Cone(1 ⊗ f)`. -/
theorem tensor_mcone_htpyEquiv {f : M.carrier →ₗ[k] N.carrier} (hf : IsChainMap M N 0 0 f) :
    HtpyEquiv (P.tensor (mcone f hf))
      (mcone (tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl) (hf.tensorLeft P)) := by
  have key : hf.twistMap.tensorLeftShift P = (hf.tensorLeft P).twistMap := by
    have h : (hf.twistMap.tensorLeftShift P).toFun = (hf.tensorLeft P).twistMap.toFun := by
      have h' : (hf.twistMap.tensorLeftShift P).toFun ∘ₗ
            (tensorShiftEquiv P M 0 (-1)).toLinearMap =
          (hf.tensorLeft P).twistMap.toFun ∘ₗ (tensorShiftEquiv P M 0 (-1)).toLinearMap :=
        tensor_ext P (M.shift 0 (-1)) fun p x => by
          change (hf.twistMap.tensorLeft P).toFun ((tensorShiftEquiv P M 0 (-1)).symm
              (tensorShiftEquiv P M 0 (-1) (tmul P (M.shift 0 (-1)) p x))) =
            tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl
              (unshift (P.tensor M) 0 (-1)
                (tensorShiftEquiv P M 0 (-1) (tmul P (M.shift 0 (-1)) p x)))
          rw [LinearEquiv.symm_apply_apply, unshift_tensorShiftEquiv_tmul, tensorMap_tmul,
            TwistMap.tensorLeft_tmul, signPow_neg_one]
          rfl
      ext y
      obtain ⟨x, rfl⟩ := (tensorShiftEquiv P M 0 (-1)).surjective y
      exact LinearMap.congr_fun h' x
    exact TwistMap.ext_toFun h
  have h := HtpyEquiv.tensor_twist_shift P hf.twistMap
  rw [key] at h
  exact h

/-- The tensor product of a complex with a mapping cone on the right is contractible exactly when
the tensored map is a homotopy equivalence. -/
theorem contractible_tensor_mcone_iff {f : M.carrier →ₗ[k] N.carrier}
    (hf : IsChainMap M N 0 0 f) :
    Contractible (P.tensor (mcone f hf)) ↔
      IsHtpyEquivMap (P.tensor M) (P.tensor N)
        (tensorMap LinearMap.id f (fun _ _ => rfl) hf.xl) :=
  ⟨fun h => (contractible_mcone_iff (hf.tensorLeft P)).1
      (Contractible.of_htpyEquiv (tensor_mcone_htpyEquiv P hf) h),
    fun h => Contractible.of_htpyEquiv (tensor_mcone_htpyEquiv P hf).symm
      ((contractible_mcone_iff (hf.tensorLeft P)).2 h)⟩

end TensorCone

section TwistTensor

variable {A B : BimoduleComplex k n} (φ : TwistMap A B) (P : BimoduleComplex k n)

/-- The twisting map `φ ⊗ 1 : A ⊗ P → B ⊗ P` induced by a twisting map `φ : A → B`. -/
def TwistMap.tensorRight : TwistMap (A.tensor P) (B.tensor P) where
  toFun := tensorMap φ.toFun LinearMap.id φ.isBimodHom.xr (fun _ _ => rfl)
  isBimodHom := (φ.isBimodHom.tensorMap (IsBimodHom.id P)).congr_deg (add_zero 0) (add_zero 1)
  anti t := by
    induction t using tensor_induction with
    | tmul a p =>
      have e : tmul B P (φ.toFun (A.d a)) p + tmul B P (B.d (φ.toFun a)) p = 0 := by
        rw [← add_tmul, φ.anti, zero_tmul]
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        φ.isBimodHom.sign_apply_one, neg_tmul]
      linear_combination (norm := module) e
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy, add_zero]

/-- A twisted direct sum in the left factor of a tensor product can be taken out, up to homotopy
equivalence: `(A ⊕ B, φ) ⊗ P ≃ (A ⊗ P ⊕ B ⊗ P, φ ⊗ 1)`. -/
theorem HtpyEquiv.twist_tensor :
    HtpyEquiv ((twist A B φ).tensor P) (twist (A.tensor P) (B.tensor P) (φ.tensorRight P)) := by
  have hd : B.d ∘ₗ φ.toFun + φ.toFun ∘ₗ A.d = 0 := LinearMap.ext fun m => by
    have h := φ.anti m
    rw [add_comm] at h
    exact h
  exact HtpyEquiv.cone_tensor_twist (X := P) φ.toFun
    ((isBimodHom_zero_iff_isHom 1 _).1 φ.isBimodHom) hd (φ.tensorRight P) (LinearEquiv.refl k _)
    (LinearEquiv.refl k _) (IsBimodHom.id _) (IsBimodHom.id _) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl)

variable {P} in
/-- Chain maps out of `(A ⊕ B, φ) ⊗ P` are all null-homotopic as soon as those out of `A ⊗ P`
and out of `B ⊗ P` are. -/
theorem NullHom.twist_tensor_left {T : BimoduleComplex k n} {a b : ℤ}
    (hA : NullHom (A.tensor P) T a b) (hB : NullHom (B.tensor P) T a b) :
    NullHom ((twist A B φ).tensor P) T a b :=
  NullHom.of_htpyEquiv_left (HtpyEquiv.twist_tensor φ P).symm
    (NullHom.twist_left (φ.tensorRight P) hA hB)

end TwistTensor

section Absorption

variable (P : BimoduleComplex k n) (i : Fin (n - 1))

/-- A complex `P` with `P ⊗ B_i` contractible absorbs the complex of the positive crossing of the
strands `i`, `i + 1` on its right, up to the shift of the term `R(1)` in homological degree one. -/
theorem htpyEquiv_tensor_positiveEH_of_contractible
    (h : Contractible (P.tensor (soergel k n i))) :
    HtpyEquiv (P.tensor (positiveEH k n i)) (P.shift (-1) 1) :=
  (HtpyEquiv.tensor_cone P _ _ _).trans
    ((HtpyEquiv.twist_of_contractible_left _ h).trans
      ((HtpyEquiv.tensorShift P (regular k n) (-1) 1).trans
        (HtpyEquiv.shift (HtpyEquiv.rightUnit P) (-1) 1)))

/-- A complex `P` with `P ⊗ B_i` contractible absorbs the complex of the negative crossing of the
strands `i`, `i + 1` on its right, up to the shift of the term `R(-1)` in homological degree
minus one. -/
theorem htpyEquiv_tensor_negativeEH_of_contractible
    (h : Contractible (P.tensor (soergel k n i))) :
    HtpyEquiv (P.tensor (negativeEH k n i)) (P.shift 1 (-1)) :=
  (HtpyEquiv.tensor_cone P _ _ _).trans
    ((HtpyEquiv.twist_of_contractible_right _ h).trans
      ((HtpyEquiv.tensorShift P (regular k n) 1 (-1)).trans
        (HtpyEquiv.shift (HtpyEquiv.rightUnit P) 1 (-1))))

end Absorption

end BimoduleComplex

end Soergel
