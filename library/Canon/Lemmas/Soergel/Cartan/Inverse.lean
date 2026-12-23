import Canon.Lemmas.Soergel.Cartan.Tensor

/-!
# The Rouquier complexes of a simple reflection are inverse to each other

For a Cartan datum over a field of characteristic zero and a simple reflection `s`, the complexes
`F_s = (B_s → R(1))` and `F_s⁻¹ = (R(-1) → B_s)` satisfy `F_s ⊗ F_s⁻¹ ≃ R ≃ F_s⁻¹ ⊗ F_s`.  The
homotopy equivalences are explicit in the coordinates of the models of
`Canon.Lemmas.Soergel.Cartan.Model`.

* `Soergel.BimoduleComplex.cfpCfmData`, `Soergel.BimoduleComplex.cfmCfpData`: the equivalences of
  the models;
* `Soergel.cartanPositive_tensor_cartanNegative`,
  `Soergel.cartanNegative_tensor_cartanPositive`: the two relations.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
    (i : Fin n)

/-- The chain map `CFp C i (CFm C i R) → R`. -/
def cfpCfmF : (CFp C i (CFm C i (regular k n))).carrier →ₗ[k] (regular k n).carrier :=
  -(CFm.p2 C i ∘ₗ CFp.p0 C i) - (regular k n).xl i ∘ₗ CFm.p2 C i ∘ₗ CFp.p1 C i +
    CFm.p0 C i ∘ₗ CFp.p2 C i

/-- The chain map `R → CFp C i (CFm C i R)`. -/
def cfpCfmG : (regular k n).carrier →ₗ[k] (CFp C i (CFm C i (regular k n))).carrier :=
  CFp.lift C i (CFm.lift C i 0 ((regular k n).xl i) 0) (CFm.lift C i 0 LinearMap.id 0)
    (CFm.lift C i LinearMap.id 0 0)

/-- The homotopy on `CFp C i (CFm C i R)`. -/
def cfpCfmH : (CFp C i (CFm C i (regular k n))).carrier →ₗ[k]
    (CFp C i (CFm C i (regular k n))).carrier :=
  CFp.lift C i
    (CFm.lift C i (-(CFm.p2 C i ∘ₗ CFp.p0 C i)) (-(CFm.p1 C i ∘ₗ CFp.p2 C i)) 0)
    (CFm.lift C i (-(CFm.p2 C i ∘ₗ CFp.p1 C i)) (-(CFm.p2 C i ∘ₗ CFp.p2 C i)) 0)
    (CFm.lift C i 0 0 0)

/-- The chain map `CFm C i (CFp C i R) → R`. -/
def cfmCfpF : (CFm C i (CFp C i (regular k n))).carrier →ₗ[k] (regular k n).carrier :=
  CFp.p2 C i ∘ₗ CFm.p0 C i + CFp.p1 C i ∘ₗ CFm.p1 C i +
    (regular k n).xl i ∘ₗ CFp.p1 C i ∘ₗ CFm.p2 C i

/-- The chain map `R → CFm C i (CFp C i R)`. -/
def cfmCfpG : (regular k n).carrier →ₗ[k] (CFm C i (CFp C i (regular k n))).carrier :=
  CFm.lift C i (CFp.lift C i 0 0 LinearMap.id) (CFp.lift C i (-(regular k n).xl i) 0 0)
    (CFp.lift C i (-LinearMap.id) 0 0)

/-- The homotopy on `CFm C i (CFp C i R)`. -/
def cfmCfpH : (CFm C i (CFp C i (regular k n))).carrier →ₗ[k]
    (CFm C i (CFp C i (regular k n))).carrier :=
  CFm.lift C i
    (CFp.lift C i (-(CFp.p1 C i ∘ₗ CFm.p1 C i)) (-(CFp.p1 C i ∘ₗ CFm.p2 C i)) 0)
    (CFp.lift C i (-(CFp.p2 C i ∘ₗ CFm.p1 C i)) 0 0)
    (CFp.lift C i (-(CFp.p2 C i ∘ₗ CFm.p2 C i)) 0 0)

attribute [local simp] cfpCfmF cfpCfmG cfpCfmH cfmCfpF cfmCfpG cfmCfpH CFp.p0_lift CFp.p1_lift
  CFp.p2_lift CFm.p0_lift CFm.p1_lift CFm.p2_lift CFp.p0_xl CFp.p1_xl CFp.p2_xl CFm.p0_xl CFm.p1_xl
  CFm.p2_xl CFp.p0_d CFp.p1_d CFp.p2_d CFm.p0_d CFm.p1_d CFm.p2_d toPoly_xl toPoly_d
  MvPolynomial.smul_eq_C_mul halfCartan_self

/-- The models of `F_s ⊗ F_s⁻¹` and of `R` are homotopy equivalent. -/
def cfpCfmData : HtpyData (CFp C i (CFm C i (regular k n))) (regular k n) where
  f := cfpCfmF C i
  g := cfpCfmG C i
  h := cfpCfmH C i
  h' := 0
  hf := (((((CFm.p2_isRHom C i).comp (CFp.p0_isRHom C i)).congr_deg (by norm_num)
      (by norm_num)).neg.sub (((IsRHom.xl (regular k n) i).comp ((CFm.p2_isRHom C i).comp
      (CFp.p1_isRHom C i))).congr_deg (by norm_num) (by norm_num))).add
      (((CFm.p0_isRHom C i).comp (CFp.p2_isRHom C i)).congr_deg (by norm_num) (by norm_num))
      : IsRHom _ _ 0 0 (cfpCfmF C i)).isBimodHom (fun p v => by
          (refine toPoly_injective ?_; simp; try ring))
  hg := (CFp.lift_isRHom C i
    (CFm.lift_isRHom C i (IsRHom.zero _ _ _ _)
      ((IsRHom.xl (regular k n) i).congr_deg (by norm_num) (by norm_num))
      (IsRHom.zero _ _ _ _))
    (CFm.lift_isRHom C i (IsRHom.zero _ _ _ _)
      ((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)) (IsRHom.zero _ _ _ _))
    (CFm.lift_isRHom C i ((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num))
      (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
      : IsRHom _ _ 0 0 (cfpCfmG C i)).isBimodHom (fun p v => by
    refine CFp.ext C i (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring))
  hh := (CFp.lift_isRHom C i
    (CFm.lift_isRHom C i
      (((CFm.p2_isRHom C i).comp (CFp.p0_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (((CFm.p1_isRHom C i).comp (CFp.p2_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _))
    (CFm.lift_isRHom C i
      (((CFm.p2_isRHom C i).comp (CFp.p1_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (((CFm.p2_isRHom C i).comp (CFp.p2_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _))
    (CFm.lift_isRHom C i (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
      : IsRHom _ _ 0 (-1) (cfpCfmH C i)).isBimodHom (fun p v => by
    refine CFp.ext C i (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring))
  hh' := IsBimodHom.zero _ _ _ _
  f_d v := by (refine toPoly_injective ?_; simp; try ring)
  g_d v := by
    refine CFp.ext C i (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring)
  gf v := by
    refine CFp.ext C i (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_) (CFm.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring)
  fg v := by (refine toPoly_injective ?_; simp; try ring)

/-- The models of `F_s⁻¹ ⊗ F_s` and of `R` are homotopy equivalent. -/
def cfmCfpData : HtpyData (CFm C i (CFp C i (regular k n))) (regular k n) where
  f := cfmCfpF C i
  g := cfmCfpG C i
  h := cfmCfpH C i
  h' := 0
  hf := (((((CFp.p2_isRHom C i).comp (CFm.p0_isRHom C i)).congr_deg (by norm_num)
      (by norm_num)).add (((CFp.p1_isRHom C i).comp (CFm.p1_isRHom C i)).congr_deg (by norm_num)
      (by norm_num))).add (((IsRHom.xl (regular k n) i).comp ((CFp.p1_isRHom C i).comp
      (CFm.p2_isRHom C i))).congr_deg (by norm_num) (by norm_num))
      : IsRHom _ _ 0 0 (cfmCfpF C i)).isBimodHom (fun p v => by
          (refine toPoly_injective ?_; simp; try ring))
  hg := (CFm.lift_isRHom C i
    (CFp.lift_isRHom C i (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _)
      ((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)))
    (CFp.lift_isRHom C i ((IsRHom.xl (regular k n) i).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
    (CFp.lift_isRHom C i ((IsRHom.id (regular k n)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
      : IsRHom _ _ 0 0 (cfmCfpG C i)).isBimodHom (fun p v => by
    refine CFm.ext C i (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring))
  hh := (CFm.lift_isRHom C i
    (CFp.lift_isRHom C i
      (((CFp.p1_isRHom C i).comp (CFm.p1_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (((CFp.p1_isRHom C i).comp (CFm.p2_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _))
    (CFp.lift_isRHom C i
      (((CFp.p2_isRHom C i).comp (CFm.p1_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
    (CFp.lift_isRHom C i
      (((CFp.p2_isRHom C i).comp (CFm.p2_isRHom C i)).congr_deg (by norm_num) (by norm_num)).neg
      (IsRHom.zero _ _ _ _) (IsRHom.zero _ _ _ _))
      : IsRHom _ _ 0 (-1) (cfmCfpH C i)).isBimodHom (fun p v => by
    refine CFm.ext C i (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring))
  hh' := IsBimodHom.zero _ _ _ _
  f_d v := by (refine toPoly_injective ?_; simp; try ring)
  g_d v := by
    refine CFm.ext C i (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring)
  gf v := by
    refine CFm.ext C i (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_) (CFp.ext C i ?_ ?_ ?_)
    all_goals (refine toPoly_injective ?_; simp; try ring)
  fg v := by (refine toPoly_injective ?_; simp; try ring)

end BimoduleComplex

open BimoduleComplex

variable (k : Type) [Field k] [CharZero k] {n : ℕ} (C : QuantumGroup.CartanDatum (Fin n))
  (i : Fin n)

/-- Rouquier's relation `F_s ⊗ F_s⁻¹ ≃ R`. -/
theorem cartanPositive_tensor_cartanNegative :
    HtpyEquiv ((cartanPositive k (C.rootRealization k) i).tensor
        (cartanNegative k (C.rootRealization k) i)) (regular k n) :=
  ((HtpyEquiv.refl _).tensor
      ((HtpyEquiv.rightUnit (cartanNegative k (C.rootRealization k) i)).symm.trans
        (cartanNegative_tensor k C i (regular k n)))).trans
    ((cartanPositive_tensor k C i _).trans ⟨cfpCfmData C i⟩)

/-- Rouquier's relation `F_s⁻¹ ⊗ F_s ≃ R`. -/
theorem cartanNegative_tensor_cartanPositive :
    HtpyEquiv ((cartanNegative k (C.rootRealization k) i).tensor
        (cartanPositive k (C.rootRealization k) i)) (regular k n) :=
  ((HtpyEquiv.refl _).tensor
      ((HtpyEquiv.rightUnit (cartanPositive k (C.rootRealization k) i)).symm.trans
        (cartanPositive_tensor k C i (regular k n)))).trans
    ((cartanNegative_tensor k C i _).trans ⟨cfmCfpData C i⟩)

end Soergel
