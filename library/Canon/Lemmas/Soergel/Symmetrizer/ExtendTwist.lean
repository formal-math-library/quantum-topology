import Canon.Lemmas.Soergel.Symmetrizer.Interface
import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.TensorTwist

/-!
# Adding a variable to shifts, twisted direct sums and cones

The functor `M ↦ M[y]` that adds a variable to a complex of graded bimodules over the polynomial
ring (`Soergel.BimoduleComplex.extend`) commutes with the grading shifts and with twisted direct
sums, hence with mapping cones.

## Main results

* `Soergel.BimoduleComplex.HtpyEquiv.extend_shift`: `(M.shift a b)[y] ≅ M[y].shift a b`.
* `Soergel.BimoduleComplex.TwistMap.extend`: a twisting map `A → B` acts on the coefficients of
  the polynomials in the new variable and gives a twisting map `A[y] → B[y]`.
* `Soergel.BimoduleComplex.HtpyEquiv.extend_twist`: `(A ⊕ B, φ)[y] ≅ (A[y] ⊕ B[y], φ[y])`.
* `Soergel.BimoduleComplex.IsCone.extend`: if `C` is a mapping cone of a map `M → N`, then `C[y]`
  is a mapping cone of a map `M[y] → N[y]`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {A B : BimoduleComplex k n}

/-- A twisting map applied to the coefficients of the polynomials in the new variable is a
twisting map between the extended complexes. -/
def TwistMap.extend (φ : TwistMap A B) : TwistMap A.extend B.extend where
  toFun := Finsupp.mapRange.linearMap φ.toFun
  isBimodHom := φ.isBimodHom.extend
  anti u := Finsupp.ext fun m => φ.anti ((show ℕ →₀ A.carrier from u) m)

section Twist

variable (φ : TwistMap A B)

/-- The comparison map `(A ⊕ B, φ)[y] → (A[y] ⊕ B[y], φ[y])`, coefficient by coefficient. -/
def extendTwistHom :
    (twist A B φ).extend.carrier →ₗ[k] (twist A.extend B.extend φ.extend).carrier :=
  LinearMap.prod (Finsupp.mapRange.linearMap (twist.fst (φ := φ)))
    (Finsupp.mapRange.linearMap (twist.snd (φ := φ)))

/-- The inverse comparison map `(A[y] ⊕ B[y], φ[y]) → (A ⊕ B, φ)[y]`. -/
def extendTwistInv :
    (twist A.extend B.extend φ.extend).carrier →ₗ[k] (twist A B φ).extend.carrier :=
  Finsupp.mapRange.linearMap (twist.inl (φ := φ)) ∘ₗ twist.fst (φ := φ.extend) +
    Finsupp.mapRange.linearMap (twist.inr (φ := φ)) ∘ₗ twist.snd (φ := φ.extend)

/-- The first component of the comparison map. -/
theorem fst_extendTwistHom (u : (twist A B φ).extend.carrier) :
    twist.fst (extendTwistHom φ u) = Finsupp.mapRange.linearMap (twist.fst (φ := φ)) u :=
  rfl

/-- The second component of the comparison map. -/
theorem snd_extendTwistHom (u : (twist A B φ).extend.carrier) :
    twist.snd (extendTwistHom φ u) = Finsupp.mapRange.linearMap (twist.snd (φ := φ)) u :=
  rfl

/-- Adding a variable commutes with twisted direct sums, as an isomorphism of modules. -/
def extendTwistEquiv :
    (twist A B φ).extend.carrier ≃ₗ[k] (twist A.extend B.extend φ.extend).carrier :=
  LinearEquiv.ofLinearMap (extendTwistHom φ) (extendTwistInv φ)
    (LinearMap.ext fun v => twist.ext
      (Finsupp.ext fun m => by
        show twist.fst (φ := φ) (twist.inl _ + twist.inr _) = _
        rw [map_add, twist.fst_inl, twist.fst_inr, add_zero]
        rfl)
      (Finsupp.ext fun m => by
        show twist.snd (φ := φ) (twist.inl _ + twist.inr _) = _
        rw [map_add, twist.snd_inl, twist.snd_inr, zero_add]
        rfl))
    (LinearMap.ext fun u => Finsupp.ext fun m => by
      show twist.inl (φ := φ) (twist.fst _) + twist.inr (twist.snd _) = _
      refine twist.ext ?_ ?_
      · rw [map_add, twist.fst_inl, twist.fst_inr, add_zero]
        rfl
      · rw [map_add, twist.snd_inl, twist.snd_inr, zero_add]
        rfl)

/-- The comparison map `(A ⊕ B, φ)[y] → (A[y] ⊕ B[y], φ[y])` is a degree-preserving bimodule
map. -/
theorem extendTwistHom_isBimodHom :
    IsBimodHom (twist A B φ).extend (twist A.extend B.extend φ.extend) 0 0
      (extendTwistHom φ) where
  xl p u := by
    induction p using Fin.lastCases with
    | last =>
      refine twist.ext ?_ ?_
      · rw [twist.fst_xl, fst_extendTwistHom, fst_extendTwistHom, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange twist.fst u).symm
      · rw [twist.snd_xl, snd_extendTwistHom, snd_extendTwistHom, extend_xl_last, extend_xl_last]
        exact (mulVar_mapRange twist.snd u).symm
    | cast p =>
      refine twist.ext ?_ ?_
      · rw [twist.fst_xl, fst_extendTwistHom, fst_extendTwistHom]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => rfl
      · rw [twist.snd_xl, snd_extendTwistHom, snd_extendTwistHom]
        simp only [extend_xl_castSucc]
        exact Finsupp.ext fun m => rfl
  xr p u := by
    induction p using Fin.lastCases with
    | last =>
      refine twist.ext ?_ ?_
      · rw [twist.fst_xr, fst_extendTwistHom, fst_extendTwistHom, extend_xr_last, extend_xr_last]
        exact (mulVar_mapRange twist.fst u).symm
      · rw [twist.snd_xr, snd_extendTwistHom, snd_extendTwistHom, extend_xr_last, extend_xr_last]
        exact (mulVar_mapRange twist.snd u).symm
    | cast p =>
      refine twist.ext ?_ ?_
      · rw [twist.fst_xr, fst_extendTwistHom, fst_extendTwistHom]
        simp only [extend_xr_castSucc]
        exact Finsupp.ext fun m => rfl
      · rw [twist.snd_xr, snd_extendTwistHom, snd_extendTwistHom]
        simp only [extend_xr_castSucc]
        exact Finsupp.ext fun m => rfl
  mem a b u hu := by
    rw [add_zero, add_zero, twist.mem_piece_iff, fst_extendTwistHom, snd_extendTwistHom]
    exact ⟨fun m => (hu m).1, fun m => (hu m).2⟩

/-- The comparison map `(A ⊕ B, φ)[y] → (A[y] ⊕ B[y], φ[y])` commutes with the differentials. -/
theorem extendTwistHom_d (u : (twist A B φ).extend.carrier) :
    extendTwistHom φ ((twist A B φ).extend.d u) =
      (twist A.extend B.extend φ.extend).d (extendTwistHom φ u) := by
  refine twist.ext ?_ ?_
  · rw [twist.fst_d, fst_extendTwistHom, fst_extendTwistHom]
    exact Finsupp.ext fun m => rfl
  · rw [twist.snd_d, snd_extendTwistHom, snd_extendTwistHom, fst_extendTwistHom]
    exact Finsupp.ext fun m => rfl

/-- Adding a variable commutes with twisted direct sums. -/
theorem HtpyEquiv.extend_twist :
    HtpyEquiv (twist A B φ).extend (twist A.extend B.extend φ.extend) :=
  ⟨HtpyData.ofEquiv' (extendTwistEquiv φ) (extendTwistHom_isBimodHom φ) (extendTwistHom_d φ)⟩

end Twist

/-- The identity of the polynomials in the new variable with coefficients in `M`, from the
extension of `M` moved by a shift to the extension of the moved complex. -/
def extendShiftEquiv (M : BimoduleComplex k n) (a b : ℤ) :
    (M.extend.shift a b).carrier ≃ₗ[k] (M.shift a b).extend.carrier :=
  LinearEquiv.refl k (ℕ →₀ M.carrier)

/-- The identity from the extension of `M` moved by a shift to the extension of the moved
complex is a degree-preserving bimodule map. -/
theorem extendShiftEquiv_isBimodHom (M : BimoduleComplex k n) (a b : ℤ) :
    IsBimodHom (M.extend.shift a b) (M.shift a b).extend 0 0
      (extendShiftEquiv M a b).toLinearMap := by
  refine ⟨fun i m => rfl, fun i m => rfl, fun p q m hm j => ?_⟩
  have h := hm j
  have e1 : p - a - 2 * (j : ℤ) = p + 0 - 2 * (j : ℤ) - a := by ring
  have e2 : q - b = q + 0 - b := by ring
  change _ ∈ M.piece (p - a - 2 * (j : ℤ)) (q - b) at h
  change _ ∈ M.piece (p + 0 - 2 * (j : ℤ) - a) (q + 0 - b)
  rw [← e1, ← e2]
  exact h

/-- The identity from the extension of `M` moved by a shift to the extension of the moved
complex commutes with the differentials. -/
theorem extendShiftEquiv_d (M : BimoduleComplex k n) (a b : ℤ)
    (x : (M.extend.shift a b).carrier) :
    extendShiftEquiv M a b ((M.extend.shift a b).d x) =
      (M.shift a b).extend.d (extendShiftEquiv M a b x) :=
  Finsupp.ext fun _ => rfl

/-- Adding a variable commutes with the grading shifts. -/
theorem HtpyEquiv.extend_shift (M : BimoduleComplex k n) (a b : ℤ) :
    HtpyEquiv (M.shift a b).extend (M.extend.shift a b) :=
  HtpyEquiv.symm ⟨HtpyData.ofEquiv' (extendShiftEquiv M a b) (extendShiftEquiv_isBimodHom M a b)
    (extendShiftEquiv_d M a b)⟩

/-- Adding a variable to a mapping cone of a map `M → N` gives a mapping cone of a map
`M[y] → N[y]`. -/
theorem IsCone.extend {C M N : BimoduleComplex k n} (h : IsCone C M N) :
    IsCone C.extend M.extend N.extend := by
  obtain ⟨φ, hφ⟩ := h
  have h1 : HtpyEquiv C.extend (twist (M.shift 0 (-1)).extend N.extend φ.extend) :=
    hφ.extend.trans (HtpyEquiv.extend_twist φ)
  have h2 := HtpyEquiv.twist_precomp φ.extend (extendShiftEquiv M 0 (-1))
    (extendShiftEquiv_isBimodHom M 0 (-1)) (extendShiftEquiv_d M 0 (-1))
  exact ⟨_, h1.trans h2.symm⟩

end BimoduleComplex

end Soergel
