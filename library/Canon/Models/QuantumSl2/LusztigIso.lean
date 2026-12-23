import Canon.Models.QuantumSl2.LusztigSpecialisation


noncomputable section
open FreeAlgebra QuantumGroup

namespace UqSl2
universe u
variable {k : Type u} [Field k]

section Scalars
variable (k)

abbrev laurentSub : Subalgebra k (RatFunc k) :=
  Algebra.adjoin k {RatFunc.X, RatFunc.X⁻¹}

theorem adjoin_algHom_ext {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Algebra R A] [Algebra R B] {s : Set A} {f g : Algebra.adjoin R s →ₐ[R] B}
    (h : ∀ x (hx : x ∈ s), f ⟨x, Algebra.subset_adjoin hx⟩ = g ⟨x, Algebra.subset_adjoin hx⟩) :
    f = g := by
  ext ⟨x, hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact (f.commutes r).trans (g.commutes r).symm
  | add x y hx hy ihx ihy =>
    exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ _ ihx ihy).trans
      (map_add g ⟨x, hx⟩ ⟨y, hy⟩).symm)
  | mul x y hx hy ihx ihy =>
    exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ _ ihx ihy).trans
      (map_mul g ⟨x, hx⟩ ⟨y, hy⟩).symm)

def vL : (laurentSub k)ˣ where
  val := ⟨RatFunc.X, Algebra.subset_adjoin (Or.inl rfl)⟩
  inv := ⟨RatFunc.X⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ RatFunc.X_ne_zero)
  inv_val := Subtype.ext (inv_mul_cancel₀ RatFunc.X_ne_zero)

theorem laurentSub_le_lusztig : laurentSub k ≤ (QuantumGroup.lusztigForm k sl2Cartan sl2Sym).comap
    ((Algebra.ofId (RatFunc k) (Uvrat k sl2Cartan sl2Sym)).restrictScalars k) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr rfl))

def lscal : laurentSub k →ₐ[k] QuantumGroup.lusztigForm k sl2Cartan sl2Sym :=
  (((Algebra.ofId (RatFunc k) (Uvrat k sl2Cartan sl2Sym)).restrictScalars k).comp
    (laurentSub k).val).codRestrict _ fun x => laurentSub_le_lusztig k x.2

@[simp] theorem val_lscal (f : laurentSub k) :
    (lscal k f : Uvrat k sl2Cartan sl2Sym) = algebraMap (RatFunc k) _ (f : RatFunc k) := rfl

variable {k}

theorem laurentSub_le_regularAt (q : kˣ) : laurentSub k ≤ regularAt k (q : k) := by
  refine Algebra.adjoin_le ?_
  rintro x (rfl | rfl)
  · exact X_mem_regularAt q
  · exact (((vO q)⁻¹ : (regularAt k (q : k))ˣ) : regularAt k (q : k)).2

def evL (q : kˣ) : laurentSub k →ₐ[k] k :=
  (evalAt k (q : k)).comp (Subalgebra.inclusion (laurentSub_le_regularAt q))

theorem evL_X (q : kˣ) : evL q ((vL k : (laurentSub k)ˣ) : laurentSub k) = q := by
  simp [evL, vL, evalAt]

theorem map_vL_ev (q : kˣ) : Units.map (evL q).toMonoidHom (vL k) = q :=
  Units.ext (evL_X q)

abbrev lmk (q : kˣ) : QuantumGroup.lusztigForm k sl2Cartan sl2Sym →ₐ[k]
    LusztigAt k sl2Cartan sl2Sym q :=
  RingQuot.mkAlgHom k _

theorem lmk_param (q : kˣ) :
    lmk q (lusztigParam k sl2Cartan sl2Sym) = algebraMap k _ (q : k) := by
  rw [← AlgHom.commutes (lmk q)]
  exact RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩

theorem lmk_lscal (q : kˣ) (f : laurentSub k) :
    lmk q (lscal k f) = algebraMap k _ (evL q f) := by
  have h : (lmk q).comp (lscal k) = (Algebra.ofId k _).comp (evL q) := by
    apply adjoin_algHom_ext
    rintro x (rfl | rfl)
    · change lmk q (lusztigParam k sl2Cartan sl2Sym) = algebraMap k _ (evL q
        ((vL k : (laurentSub k)ˣ) : laurentSub k))
      rw [lmk_param, evL_X]
    · have h1 : lmk q (lscal k ((vL k : (laurentSub k)ˣ) : laurentSub k)) *
          lmk q (lscal k (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k)) = 1 := by
        rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      have h2 : lmk q (lscal k ((vL k : (laurentSub k)ˣ) : laurentSub k)) =
          algebraMap k _ (q : k) := lmk_param q
      have h3 : evL q (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k) = (q : k)⁻¹ := by
        have h4 := congrArg (evL q) (Units.mul_inv (vL k))
        rw [map_mul, map_one, evL_X] at h4
        exact eq_inv_of_mul_eq_one_right h4
      change lmk q (lscal k (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k)) = algebraMap k _
        (evL q (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k))
      rw [h2] at h1; rw [h3]
      calc _ = algebraMap k _ (((q : k)⁻¹ * q)) *
            lmk q (lscal k (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k)) := by
              rw [inv_mul_cancel₀ q.ne_zero, map_one, one_mul]
        _ = _ := by rw [map_mul, mul_assoc, h1, mul_one]
  exact congrArg (fun φ => φ f) h

theorem evL_Xinv (q : kˣ) :
    evL q (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k) = (q : k)⁻¹ := by
  have h4 := congrArg (evL q) (Units.mul_inv (vL k))
  rw [map_mul, map_one, evL_X] at h4
  exact eq_inv_of_mul_eq_one_right h4

end Scalars

section Relations

theorem coe_ratParam : ((ratParam k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl

def toLGen : Gen → QuantumGroup.Gen (Fin 1)
  | .E => .E 0
  | .F => .F 0
  | .K => .K 0
  | .Kinv => .Kinv 0

abbrev lg (g : Gen) : QuantumGroup.lusztigForm k sl2Cartan sl2Sym :=
  lusztigGen k sl2Cartan sl2Sym (toLGen g) 1

abbrev vg (g : QuantumGroup.Gen (Fin 1)) : Uvrat k sl2Cartan sl2Sym :=
  UqAt.gen sl2Cartan sl2Sym (ratParam k) g

theorem val_lg (g : Gen) : ((lg g : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) :
    Uvrat k sl2Cartan sl2Sym) = vg (toLGen g) := by
  cases g <;> simp [lg, vg, toLGen, lusztigGen, Uvrat.dividedPower, balancedFactorial,
    balancedInt]

theorem vrel {x y : FreeAlgebra (RatFunc k) (QuantumGroup.Gen (Fin 1))}
    (h : UqAt.Rel sl2Cartan sl2Sym (ratParam k) x y) :
    RingQuot.mkAlgHom (RatFunc k) (UqAt.Rel sl2Cartan sl2Sym (ratParam k)) x =
      RingQuot.mkAlgHom (RatFunc k) _ y :=
  RingQuot.mkAlgHom_rel _ h

theorem lK_lKinv : (lg .K * lg .Kinv : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) = 1 :=
  Subtype.ext (by simpa [val_lg, toLGen, vg, UqAt.gen] using vrel (k := k) (.K_Kinv 0))

theorem lKinv_lK : (lg .Kinv * lg .K : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) = 1 :=
  Subtype.ext (by simpa [val_lg, toLGen, vg, UqAt.gen] using vrel (k := k) (.Kinv_K 0))

theorem lK_lE : (lg .K * lg .E : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) =
    lscal k ((vL k : (laurentSub k)ˣ) ^ 2 : laurentSub k) * (lg .E * lg .K) := by
  apply Subtype.ext
  have h := vrel (k := k) (.K_E 0 0)
  rw [sl2_coeff] at h
  simp only [map_mul, map_smul] at h
  simpa [val_lg, toLGen, vg, UqAt.gen, vL, Algebra.smul_def, coe_ratParam] using h

theorem lK_lF : (lg .K * lg .F : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) =
    lscal k (((vL k)⁻¹ : (laurentSub k)ˣ) ^ 2 : laurentSub k) * (lg .F * lg .K) := by
  apply Subtype.ext
  have h := vrel (k := k) (.K_F 0 0)
  rw [zpow_neg, sl2_coeff] at h
  simp only [map_mul, map_smul] at h
  simpa [val_lg, toLGen, vg, UqAt.gen, vL, Algebra.smul_def, coe_ratParam] using h

theorem lE_lF : lscal k ((vL k : (laurentSub k)ˣ) - ((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k) *
    (lg .E * lg .F - lg .F * lg .E : QuantumGroup.lusztigForm k sl2Cartan sl2Sym) =
      lg .K - lg .Kinv := by
  apply Subtype.ext
  have h := vrel (k := k) (.E_F 0)
  simp only [map_mul, map_smul, map_sub] at h
  simpa [val_lg, toLGen, vg, UqAt.gen, vL, Algebra.smul_def, coe_ratParam] using h

end Relations

section Iso
variable (q : kˣ)

def uToL : U q →ₐ[k] LusztigAt k sl2Cartan sl2Sym q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun g => lmk q (lg g), by
    intro x y h
    cases h with
    | K_Kinv => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply]; rw [← map_mul, lK_lKinv,
        map_one]
    | Kinv_K => simp only [map_mul, map_one, FreeAlgebra.lift_ι_apply]; rw [← map_mul, lKinv_lK,
        map_one]
    | K_E =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, lK_lE, map_mul, lmk_lscal, map_mul, Algebra.smul_def, map_pow, evL_X,
        Units.val_pow_eq_pow_val]
    | K_F =>
      simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
      rw [← map_mul, lK_lF, map_mul, lmk_lscal, map_mul, Algebra.smul_def, map_pow, evL_Xinv,
        zpow_neg, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, inv_pow, zpow_ofNat]
    | E_F =>
      simp only [map_mul, map_smul, map_sub, FreeAlgebra.lift_ι_apply]
      rw [← map_sub, ← lE_lF, map_mul, lmk_lscal]
      simp only [map_sub, evL_X, evL_Xinv, Algebra.smul_def, Units.val_inv_eq_inv_val]
      rw [map_sub (lmk q), map_mul (lmk q), map_mul (lmk q)]⟩

theorem uToL_gen (g : Gen) : uToL q (gen g) = lmk q (lg g) := by
  simp [uToL]

variable {q}

theorem evL_bf (n : ℕ) : evL q (balancedFactorial (vL k) n) = balancedFactorial q n := by
  rw [← AlgHom.coe_toRingHom, map_balancedFactorial]
  congr 1
  exact map_vL_ev q

theorem bf_vL_ne (hfac : ∀ n, balancedFactorial q n ≠ 0) (n : ℕ) :
    balancedFactorial (ratParam k) n ≠ 0 := by
  intro h
  apply hfac n
  have hv : balancedFactorial (vL k) n = 0 := by
    apply Subtype.ext
    rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, map_balancedFactorial]
    exact h
  have := congrArg (evL q) hv
  rwa [map_zero, evL_bf] at this

theorem lg_pow_E (hfac : ∀ n, balancedFactorial q n ≠ 0) (g : QuantumGroup.Gen (Fin 1))
    (hg : g = .E 0 ∨ g = .F 0) (n : ℕ) :
    lusztigGen k sl2Cartan sl2Sym g 1 ^ n =
      lscal k (balancedFactorial (vL k) n) * lusztigGen k sl2Cartan sl2Sym g n := by
  apply Subtype.ext
  have hv : ((balancedFactorial (vL k) n : laurentSub k) : RatFunc k) =
      balancedFactorial (ratParam k) n := by
    rw [← Subalgebra.coe_val, ← AlgHom.coe_toRingHom, map_balancedFactorial]; rfl
  have h1 := bf_vL_ne hfac n
  rcases hg with rfl | rfl
  · have h2 := val_lg (k := k) .E
    simp only [lg, toLGen] at h2
    simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, val_lscal, hv, h2]
    simp only [lusztigGen, Uvrat.dividedPower, Matrix.cons_val_zero, pow_one, Algebra.smul_def, vg]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h1, map_one, one_mul]
  · have h2 := val_lg (k := k) .F
    simp only [lg, toLGen] at h2
    simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, val_lscal, hv, h2]
    simp only [lusztigGen, Uvrat.dividedPower, Matrix.cons_val_zero, pow_one, Algebra.smul_def, vg]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h1, map_one, one_mul]

variable (hq : (q : k) ^ 2 ≠ 1) (hfac : ∀ n, balancedFactorial q n ≠ 0)

theorem lusztigToU_uToL : (lusztigToU hq hfac).comp (uToL q) = AlgHom.id k (U q) := by
  apply algHom_ext
  intro g
  rw [AlgHom.comp_apply, uToL_gen, AlgHom.id_apply]
  change lusztigToU hq hfac (LusztigAt.gen k sl2Cartan sl2Sym q (toLGen g) 1) = _
  rw [lusztigToU_gen]
  cases g <;> simp [lTarget, toLGen, balancedFactorial, balancedInt]

theorem uToL_lusztigToU :
    (uToL q).comp (lusztigToU hq hfac) = AlgHom.id k (LusztigAt k sl2Cartan sl2Sym q) := by
  apply RingQuot.ringQuot_ext' k
  have hsc (f : laurentSub k) : (uToL q).comp (lusztigToU hq hfac) (lmk q (lscal k f)) =
      lmk q (lscal k f) := by
    rw [AlgHom.comp_apply, lmk_lscal, AlgHom.commutes, AlgHom.commutes]
  apply adjoin_algHom_ext
  rintro x ((rfl | rfl) | ⟨⟨g, n⟩, rfl⟩)
  · exact hsc ((vL k : (laurentSub k)ˣ) : laurentSub k)
  · exact hsc (((vL k)⁻¹ : (laurentSub k)ˣ) : laurentSub k)
  · change (uToL q) (lusztigToU hq hfac (LusztigAt.gen k sl2Cartan sl2Sym q g n)) =
      lmk q (lusztigGen k sl2Cartan sl2Sym g n)
    rw [lusztigToU_gen]
    rcases g with i | i | i | i <;> obtain rfl := Subsingleton.elim i 0
    · have h := congrArg (lmk q) (lg_pow_E hfac (.E 0) (Or.inl rfl) n)
      rw [map_pow, map_mul, lmk_lscal, evL_bf] at h
      simp only [lTarget, map_smul, map_pow]
      rw [show uToL q (gen .E) = lmk q (lusztigGen k sl2Cartan sl2Sym (.E 0) 1) from
        uToL_gen q .E, h, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hfac n),
        map_one, one_mul]
    · have h := congrArg (lmk q) (lg_pow_E hfac (.F 0) (Or.inr rfl) n)
      rw [map_pow, map_mul, lmk_lscal, evL_bf] at h
      simp only [lTarget, map_smul, map_pow]
      rw [show uToL q (gen .F) = lmk q (lusztigGen k sl2Cartan sl2Sym (.F 0) 1) from
        uToL_gen q .F, h, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hfac n),
        map_one, one_mul]
    · simp only [lTarget, map_pow, uToL_gen]
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      simp [lg, toLGen, lusztigGen, Uvrat.dividedPower]
    · simp only [lTarget, map_pow, uToL_gen]
      rw [← map_pow]
      congr 1
      apply Subtype.ext
      simp [lg, toLGen, lusztigGen, Uvrat.dividedPower]

def lusztigEquiv : LusztigAt k sl2Cartan sl2Sym q ≃ₐ[k] U q :=
  AlgEquiv.ofAlgHom (lusztigToU hq hfac) (uToL q) (lusztigToU_uToL hq hfac)
    (uToL_lusztigToU hq hfac)

end Iso

end UqSl2
