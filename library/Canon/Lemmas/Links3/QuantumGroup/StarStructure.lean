/-
The star structures of a quantum group: existence and uniqueness.
-/
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.PBW.AntiInvolution
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.UqBar
import Mathlib.Algebra.Star.Basic

/-!
# The star structures of a quantum group

Let `σ` be an involution of the ground field with `σ q = q⁻¹`. The quantum group has exactly one
star structure that is semilinear along `σ`, exchanges `E_i` and `F_i` and inverts the `K_μ`. For
the field `ℚ(q)` and the involution that sends `q` to `q⁻¹` it maps Lusztig's integral form to
itself, and it gives a star structure on the specialisations of the integral form.
-/

noncomputable section

namespace Published3.StarStructure

open _root_.QuantumGroup

/-- Two star ring structures with the same star are equal. -/
theorem starRing_ext {A : Type*} [Ring A] {s t : StarRing A} (h : ∀ x, s.star x = t.star x) :
    s = t := by
  obtain @⟨@⟨@⟨⟨f⟩, hf⟩, hf'⟩, hf''⟩ := s
  obtain @⟨@⟨@⟨⟨g⟩, hg⟩, hg'⟩, hg''⟩ := t
  obtain rfl : f = g := funext h
  rfl

section Generic

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} (R : LatticeDatum C Λ) (σ : k →+* k)
  (hq : Units.map (σ : k →* k) q = q⁻¹)

/-- The additive map of the quantum group that is semilinear along `σ`, reverses products, exchanges
`E_i` and `F_i` and inverts the `K_μ`: the bar involution, followed by the Chevalley involution and
by the antiinvolution `σ`. -/
def starMap : Uq k q R →+ Uq k q R :=
  ((Uq.sigma k q R).toAddMonoidHom.comp (Uq.chevalleyHom k q R).toAddMonoidHom).comp
    (Uq.barHom R σ hq).toAddMonoidHom

theorem starMap_apply (x : Uq k q R) :
    starMap R σ hq x = Uq.sigma k q R (Uq.chevalleyHom k q R (Uq.barHom R σ hq x)) :=
  rfl

theorem starMap_one : starMap R σ hq 1 = 1 := by
  rw [starMap_apply, map_one, map_one, Uq.sigma_one]

theorem starMap_mul (x y : Uq k q R) :
    starMap R σ hq (x * y) = starMap R σ hq y * starMap R σ hq x := by
  simp only [starMap_apply, map_mul, Uq.sigma_mul]

theorem starMap_smul (c : k) (x : Uq k q R) :
    starMap R σ hq (c • x) = σ c • starMap R σ hq x := by
  simp only [starMap_apply, Uq.barHom_smul, map_smul]

theorem starMap_E (i : I) : starMap R σ hq (Uq.E k q R i) = Uq.F k q R i := by
  rw [starMap_apply, Uq.barHom_E, Uq.chevalleyHom_E, Uq.sigma_F]

theorem starMap_F (i : I) : starMap R σ hq (Uq.F k q R i) = Uq.E k q R i := by
  rw [starMap_apply, Uq.barHom_F, Uq.chevalleyHom_F, Uq.sigma_E]

theorem starMap_K (μ : Λ) : starMap R σ hq (Uq.K k q R μ) = Uq.K k q R (-μ) := by
  rw [starMap_apply, Uq.barHom_K, Uq.chevalleyHom_K, Uq.sigma_K, neg_neg]

theorem starMap_algebraMap (c : k) :
    starMap R σ hq (algebraMap k (Uq k q R) c) = algebraMap k (Uq k q R) (σ c) := by
  rw [Algebra.algebraMap_eq_smul_one, starMap_smul, starMap_one, Algebra.algebraMap_eq_smul_one]

theorem starMap_starMap (hσ : ∀ c, σ (σ c) = c) (x : Uq k q R) :
    starMap R σ hq (starMap R σ hq x) = x := by
  induction x using Uq.induction_on with
  | algebraMap r => rw [starMap_algebraMap, starMap_algebraMap, hσ]
  | E i => rw [starMap_E, starMap_F]
  | F i => rw [starMap_F, starMap_E]
  | K μ => rw [starMap_K, starMap_K, neg_neg]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [starMap_mul, starMap_mul, hx, hy]

/-- A star structure that is semilinear along `σ`, exchanges `E_i` and `F_i` and inverts the `K_μ`
is the star map. -/
theorem star_eq_starMap {s : StarRing (Uq k q R)} (h : (∀ c x, s.star (c • x) = σ c • s.star x) ∧
    (∀ i, s.star (Uq.E k q R i) = Uq.F k q R i) ∧ ∀ μ, s.star (Uq.K k q R μ) = Uq.K k q R (-μ))
    (x : Uq k q R) : s.star x = starMap R σ hq x := by
  obtain ⟨h1, h2, h3⟩ := h
  let := s
  change star x = starMap R σ hq x
  induction x using Uq.induction_on with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, starMap_smul, starMap_one]
    exact (h1 r 1).trans (congrArg (σ r • ·) (star_one _))
  | E i => exact (h2 i).trans (starMap_E R σ hq i).symm
  | F i =>
    rw [starMap_F, ← star_star (Uq.E k q R i)]
    exact congrArg star (h2 i).symm
  | K μ => exact (h3 μ).trans (starMap_K R σ hq μ).symm
  | add x y hx hy => rw [star_add, map_add, hx, hy]
  | mul x y hx hy => rw [star_mul, starMap_mul, hx, hy]

include hq in
/-- The quantum group has exactly one star structure that is semilinear along `σ`, exchanges `E_i`
and `F_i` and inverts the `K_μ`. -/
theorem existsUnique_starRing (hσ : ∀ c, σ (σ c) = c) :
    ∃! s : StarRing (Uq k q R), (∀ c x, s.star (c • x) = σ c • s.star x) ∧
      (∀ i, s.star (Uq.E k q R i) = Uq.F k q R i) ∧
      ∀ μ, s.star (Uq.K k q R μ) = Uq.K k q R (-μ) :=
  ⟨{ star := starMap R σ hq
     star_involutive := starMap_starMap R σ hq hσ
     star_mul := starMap_mul R σ hq
     star_add := map_add _ }, ⟨starMap_smul R σ hq, starMap_E R σ hq, starMap_K R σ hq⟩,
    fun _ hs => starRing_ext (star_eq_starMap R σ hq hs)⟩

/-- The star map on divided powers, for a unit `v` with `σ v = v⁻¹`. -/
theorem starMap_dividedPower (v : kˣ) (hv : Units.map (σ : k →* k) v = v⁻¹) (x : Uq k q R) (n : ℕ) :
    starMap R σ hq (dividedPowerB v x n) = dividedPowerB v (starMap R σ hq x) n := by
  have hpow : ∀ m : ℕ, starMap R σ hq (x ^ m) = starMap R σ hq x ^ m := fun m => by
    induction m with
    | zero => rw [pow_zero, pow_zero, starMap_one]
    | succ m ih => rw [pow_succ, pow_succ', starMap_mul, ih]
  have hfac : σ (qFactorial v n) = qFactorial v n := by
    rw [map_qFactorial, hv, qFactorial_inv]
  rw [dividedPowerB, dividedPowerB, starMap_smul, hpow, Ring.inverse_eq_inv', map_inv₀, hfac]

end Generic

section Integral

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The bar involution of `ℚ(q)` sends the variable to its inverse. -/
theorem units_map_ratFuncBar :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ) = (genericParameter ℚ)⁻¹ :=
  Uq.units_map_ratFuncBar_indeterminate

/-- The bar involution of `ℚ(q)` maps the ring `ℤ[q, q⁻¹]` to itself. -/
theorem ratFuncBar_mem {a : RatFunc ℚ} (ha : a ∈ laurentSubalgebra ℤ ℚ) :
    ratFuncBar a ∈ laurentSubalgebra ℤ ℚ := by
  refine Algebra.adjoin_induction (p := fun x _ => ratFuncBar x ∈ laurentSubalgebra ℤ ℚ)
    ?_ ?_ ?_ ?_ ha
  · rintro x (rfl | rfl)
    · have h : ratFuncBar ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) :=
        congrArg Units.val units_map_ratFuncBar
      rw [h]
      exact Algebra.subset_adjoin (Or.inr rfl)
    · have h : ratFuncBar (((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
          ((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
        have h := congrArg (fun u : (RatFunc ℚ)ˣ => ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))
          units_map_ratFuncBar
        rwa [← map_inv, inv_inv] at h
      rw [h]
      exact Algebra.subset_adjoin (Or.inl rfl)
  · intro n
    rw [eq_intCast, map_intCast]
    exact intCast_mem _ n
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [map_mul]
    exact mul_mem hx hy

/-- The star map of the generic quantum group maps Lusztig's integral form to itself. -/
theorem starMap_mem {x : Uq (RatFunc ℚ) (genericParameter ℚ) R} (hx : x ∈ Uq.lusztigForm ℤ ℚ R) :
    starMap R ratFuncBar units_map_ratFuncBar x ∈ Uq.lusztigForm ℤ ℚ R := by
  have hv : ∀ d : ℕ, Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ ^ d) =
      (genericParameter ℚ ^ d)⁻¹ := fun d => by rw [map_pow, units_map_ratFuncBar, inv_pow]
  refine Algebra.adjoin_induction (p := fun x _ =>
    starMap R ratFuncBar units_map_ratFuncBar x ∈ Uq.lusztigForm ℤ ℚ R) ?_ ?_ ?_ ?_ hx
  · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · rw [starMap_dividedPower _ _ _ _ (hv _), starMap_E]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))
    · rw [starMap_dividedPower _ _ _ _ (hv _), starMap_F]
      exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))
    · rw [starMap_K]
      exact Algebra.subset_adjoin (Or.inr ⟨-μ, rfl⟩)
  · intro a
    change starMap R ratFuncBar units_map_ratFuncBar
      (algebraMap (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) R) (a : RatFunc ℚ)) ∈ _
    rw [starMap_algebraMap]
    exact (Uq.lusztigForm ℤ ℚ R).algebraMap_mem ⟨_, ratFuncBar_mem a.2⟩
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x y _ _ hx hy
    rw [starMap_mul]
    exact mul_mem hy hx

/-- The star map on Lusztig's integral form. -/
def integralStarMap : Uq.lusztigForm ℤ ℚ R →+ Uq.lusztigForm ℤ ℚ R where
  toFun x := ⟨starMap R ratFuncBar units_map_ratFuncBar x, starMap_mem R x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem coe_integralStarMap (x : Uq.lusztigForm ℤ ℚ R) :
    (integralStarMap R x : Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      starMap R ratFuncBar units_map_ratFuncBar x :=
  rfl

theorem integralStarMap_mul (x y : Uq.lusztigForm ℤ ℚ R) :
    integralStarMap R (x * y) = integralStarMap R y * integralStarMap R x :=
  Subtype.ext (starMap_mul _ _ _ _ _)

theorem integralStarMap_one : integralStarMap R 1 = 1 :=
  Subtype.ext (starMap_one _ _ _)

theorem integralStarMap_integralStarMap (x : Uq.lusztigForm ℤ ℚ R) :
    integralStarMap R (integralStarMap R x) = x :=
  Subtype.ext (starMap_starMap _ _ _ ratFuncBar_ratFuncBar _)

theorem integralStarMap_smul (a : laurentSubalgebra ℤ ℚ) (x : Uq.lusztigForm ℤ ℚ R) :
    integralStarMap R (a • x) =
      (⟨ratFuncBar a, ratFuncBar_mem a.2⟩ : laurentSubalgebra ℤ ℚ) • integralStarMap R x :=
  Subtype.ext (starMap_smul _ _ _ (a : RatFunc ℚ) (x : Uq (RatFunc ℚ) (genericParameter ℚ) R))

/-- A star structure `t` of the generic quantum group with the values of the star map on the
generators restricts to Lusztig's integral form. -/
theorem existsUnique_integral_starRing (t : StarRing (Uq (RatFunc ℚ) (genericParameter ℚ) R))
    (ht : (∀ c x, t.star (c • x) = ratFuncBar c • t.star x) ∧
      (∀ i, t.star (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) =
        Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) ∧
      ∀ μ, t.star (Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ) =
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-μ)) :
    ∃! s : StarRing (Uq.lusztigForm ℤ ℚ R), ∀ x,
      ((s.star x : Uq.lusztigForm ℤ ℚ R) : Uq (RatFunc ℚ) (genericParameter ℚ) R) = t.star x := by
  have ht' := star_eq_starMap R ratFuncBar units_map_ratFuncBar ht
  refine ⟨{ star := integralStarMap R
            star_involutive := integralStarMap_integralStarMap R
            star_mul := integralStarMap_mul R
            star_add := map_add _ }, fun x => (ht' x).symm, fun s hs => ?_⟩
  exact starRing_ext fun x => Subtype.ext ((hs x).trans (ht' x))

end Integral

section Specialisation

open TensorProduct

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  {B : Type*} [CommRing B] (ζ : Bˣ) (σ : B →+* B) (hζ : Units.map (σ : B →* B) ζ = ζ⁻¹)

/-- The bar involution of `ℤ[q, q⁻¹]`. -/
def laurentBar : laurentSubalgebra ℤ ℚ →+* laurentSubalgebra ℤ ℚ :=
  (ratFuncBar.comp (laurentSubalgebra ℤ ℚ).val.toRingHom).codRestrict (laurentSubalgebra ℤ ℚ)
    fun a => ratFuncBar_mem a.2

include hζ in
/-- The bar involution of `ℤ[q, q⁻¹]` and the involution `σ` of `B` correspond to each other under
the map `q ↦ ζ`. -/
theorem apply_specializationHom (a : laurentSubalgebra ℤ ℚ) :
    σ (RestrictedUq.specializationHom B ζ a) = RestrictedUq.specializationHom B ζ (laurentBar a) := by
  obtain ⟨a, ha⟩ := a
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have h1 : laurentBar ⟨((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ),
          Algebra.subset_adjoin (Or.inl rfl)⟩ =
          ⟨(((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ),
            Algebra.subset_adjoin (Or.inr rfl)⟩ :=
        Subtype.ext (congrArg Units.val units_map_ratFuncBar)
      exact (congrArg σ (adjoinUnitEval_unit _ _ ζ)).trans ((congrArg Units.val hζ).trans
        ((adjoinUnitEval_unit_inv _ transcendental_int_ratFunc_X ζ).symm.trans
          (congrArg (RestrictedUq.specializationHom B ζ) h1.symm)))
    · have h1 : laurentBar ⟨(((genericParameter ℚ)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ),
          Algebra.subset_adjoin (Or.inr rfl)⟩ =
          ⟨((genericParameter ℚ : (RatFunc ℚ)ˣ) : RatFunc ℚ),
            Algebra.subset_adjoin (Or.inl rfl)⟩ := by
        refine Subtype.ext ?_
        have h := congrArg (fun u : (RatFunc ℚ)ˣ => ((u⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))
          units_map_ratFuncBar
        rwa [← map_inv, inv_inv] at h
      have h2 : σ ((ζ⁻¹ : Bˣ) : B) = (ζ : B) := by
        have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) hζ
        rwa [← map_inv, inv_inv] at h
      exact (congrArg σ (adjoinUnitEval_unit_inv _ _ ζ)).trans (h2.trans
        ((adjoinUnitEval_unit _ transcendental_int_ratFunc_X ζ).symm.trans
          (congrArg (RestrictedUq.specializationHom B ζ) h1.symm)))
  | algebraMap r =>
    have h : (⟨algebraMap ℤ (RatFunc ℚ) r, Subalgebra.algebraMap_mem _ r⟩ : laurentSubalgebra ℤ ℚ) =
        (r : laurentSubalgebra ℤ ℚ) := Subtype.ext (eq_intCast _ r)
    rw [h, map_intCast, map_intCast, map_intCast, map_intCast]
  | add x y hx hy h1 h2 =>
    have h := congrArg₂ (· + ·) h1 h2
    simp only [← map_add] at h
    exact h
  | mul x y hx hy h1 h2 =>
    have h := congrArg₂ (· * ·) h1 h2
    simp only [← map_mul] at h
    exact h

/-- The star map on the specialisation at `ζ`. -/
def specialisationStarMap : RestrictedUq R B ζ →+ RestrictedUq R B ζ :=
  letI := specializationAlgebra B ζ
  TensorProduct.liftAddHom (R := laurentSubalgebra ℤ ℚ) (M := B) (N := Uq.lusztigForm ℤ ℚ R)
    (P := B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R)
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
        (fun x => (σ b) ⊗ₜ[laurentSubalgebra ℤ ℚ] integralStarMap R x)
        fun x y => by rw [map_add, tmul_add])
      fun b c => AddMonoidHom.ext fun x => by
        simp only [AddMonoidHom.mk'_apply, map_add, add_tmul, AddMonoidHom.add_apply])
    fun a b x => by
      simp only [AddMonoidHom.mk'_apply]
      rw [Algebra.smul_def, map_mul, integralStarMap_smul, tmul_smul, smul_tmul', Algebra.smul_def]
      exact congrArg (fun c => (c * σ b) ⊗ₜ[laurentSubalgebra ℤ ℚ] integralStarMap R x)
        (apply_specializationHom ζ σ hζ a)

variable {R} {ζ} in
/-- The specialisation is spanned over `B` by the image of the integral form. -/
theorem induction_smul {P : RestrictedUq R B ζ → Prop} (x : RestrictedUq R B ζ)
    (hs : ∀ (b : B) (u : Uq.lusztigForm ℤ ℚ R), P (b • RestrictedUq.ofLusztigForm R B ζ u))
    (ha : ∀ x y, P x → P y → P (x + y)) : P x := by
  let := specializationAlgebra B ζ
  refine TensorProduct.induction_on (motive := P) x ?_ (fun b u => ?_) ha
  · exact (zero_smul B (RestrictedUq.ofLusztigForm R B ζ 0)) ▸ hs 0 0
  · have h : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u : B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R) =
        b • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    exact (congrArg P h).mpr (hs b u)

theorem specialisationStarMap_smul_of (b : B) (u : Uq.lusztigForm ℤ ℚ R) :
    specialisationStarMap R ζ σ hζ (b • RestrictedUq.ofLusztigForm R B ζ u) =
      σ b • RestrictedUq.ofLusztigForm R B ζ (integralStarMap R u) := by
  let := specializationAlgebra B ζ
  have h : ∀ (c : B) (v : Uq.lusztigForm ℤ ℚ R),
      (c • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] v) :
        B ⊗[laurentSubalgebra ℤ ℚ] Uq.lusztigForm ℤ ℚ R) = c ⊗ₜ[laurentSubalgebra ℤ ℚ] v :=
    fun c v => by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  exact (congrArg (specialisationStarMap R ζ σ hζ) (h b u)).trans (h (σ b) (integralStarMap R u)).symm

theorem specialisationStarMap_of (u : Uq.lusztigForm ℤ ℚ R) :
    specialisationStarMap R ζ σ hζ (RestrictedUq.ofLusztigForm R B ζ u) =
      RestrictedUq.ofLusztigForm R B ζ (integralStarMap R u) := by
  have h := specialisationStarMap_smul_of R ζ σ hζ 1 u
  rwa [map_one, one_smul, one_smul] at h

theorem specialisationStarMap_mul (x y : RestrictedUq R B ζ) :
    specialisationStarMap R ζ σ hζ (x * y) =
      specialisationStarMap R ζ σ hζ y * specialisationStarMap R ζ σ hζ x := by
  induction x using induction_smul with
  | hs b u =>
    induction y using induction_smul with
    | hs c v =>
      rw [smul_mul_smul_comm, ← map_mul (RestrictedUq.ofLusztigForm R B ζ),
        specialisationStarMap_smul_of, specialisationStarMap_smul_of, specialisationStarMap_smul_of,
        smul_mul_smul_comm, ← map_mul (RestrictedUq.ofLusztigForm R B ζ), ← map_mul σ,
        integralStarMap_mul, mul_comm b]
    | ha y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, add_mul]
  | ha x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, mul_add]

theorem specialisationStarMap_smul (b : B) (x : RestrictedUq R B ζ) :
    specialisationStarMap R ζ σ hζ (b • x) = σ b • specialisationStarMap R ζ σ hζ x := by
  induction x using induction_smul with
  | hs c u =>
    rw [smul_smul, specialisationStarMap_smul_of, specialisationStarMap_smul_of, map_mul, smul_smul]
  | ha x₁ x₂ h₁ h₂ => rw [smul_add, map_add, map_add, h₁, h₂, smul_add]

theorem specialisationStarMap_specialisationStarMap (hσ : ∀ b, σ (σ b) = b)
    (x : RestrictedUq R B ζ) :
    specialisationStarMap R ζ σ hζ (specialisationStarMap R ζ σ hζ x) = x := by
  induction x using induction_smul with
  | hs c u =>
    rw [specialisationStarMap_smul_of, specialisationStarMap_smul_of, hσ,
      integralStarMap_integralStarMap]
  | ha x₁ x₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

theorem units_map_ratFuncBar_pow (d : ℕ) :
    Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ) (genericParameter ℚ ^ d) =
      (genericParameter ℚ ^ d)⁻¹ := by
  rw [map_pow, units_map_ratFuncBar, inv_pow]

theorem specialisationStarMap_E (i : I) (n : ℕ) :
    specialisationStarMap R ζ σ hζ (RestrictedUq.E R B ζ i n) = RestrictedUq.F R B ζ i n := by
  refine (specialisationStarMap_of R ζ σ hζ _).trans (congrArg _ (Subtype.ext ?_))
  exact (starMap_dividedPower _ _ _ _ (units_map_ratFuncBar_pow _) _ _).trans
    (by rw [starMap_E])

theorem specialisationStarMap_F (i : I) (n : ℕ) :
    specialisationStarMap R ζ σ hζ (RestrictedUq.F R B ζ i n) = RestrictedUq.E R B ζ i n := by
  refine (specialisationStarMap_of R ζ σ hζ _).trans (congrArg _ (Subtype.ext ?_))
  exact (starMap_dividedPower _ _ _ _ (units_map_ratFuncBar_pow _) _ _).trans
    (by rw [starMap_F])

theorem specialisationStarMap_K (μ : Λ) :
    specialisationStarMap R ζ σ hζ (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
  (specialisationStarMap_of R ζ σ hζ _).trans (congrArg _ (Subtype.ext (starMap_K _ _ _ μ)))

/-- A star structure of the specialisation that is semilinear along `σ`, exchanges the divided
powers `E_i^(n)` and `F_i^(n)` and inverts the `K_μ` is the star map. -/
theorem star_eq_specialisationStarMap {s : StarRing (RestrictedUq R B ζ)}
    (h : (∀ b x, s.star (b • x) = σ b • s.star x) ∧
      (∀ i n, s.star (RestrictedUq.E R B ζ i n) = RestrictedUq.F R B ζ i n) ∧
      ∀ μ, s.star (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ)) (x : RestrictedUq R B ζ) :
    s.star x = specialisationStarMap R ζ σ hζ x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : s.star 1 = 1 := by
    have e := s.star_mul (s.star 1) 1
    rw [mul_one, s.star_involutive 1, mul_one] at e
    exact e.symm
  let := s
  change star x = specialisationStarMap R ζ σ hζ x
  have hx : x ∈ Algebra.adjoin B (Set.range (fun p : I × ℕ => RestrictedUq.E R B ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => RestrictedUq.F R B ζ p.1 p.2) ∪
        Set.range (RestrictedUq.K R B ζ)) := by
    rw [RestrictedUq.adjoin_generators]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩
    · exact (h2 p.1 p.2).trans (specialisationStarMap_E R ζ σ hζ p.1 p.2).symm
    · beta_reduce
      rw [specialisationStarMap_F, ← star_star (RestrictedUq.E R B ζ p.1 p.2)]
      exact congrArg star (h2 p.1 p.2).symm
    · exact (h3 μ).trans (specialisationStarMap_K R ζ σ hζ μ).symm
  | algebraMap r =>
    have h := specialisationStarMap_of R ζ σ hζ 1
    rw [integralStarMap_one, map_one] at h
    rw [Algebra.algebraMap_eq_smul_one, specialisationStarMap_smul, h]
    exact (h1 r 1).trans (congrArg (σ r • ·) h4)
  | add x y _ _ hx hy => rw [star_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [star_mul, specialisationStarMap_mul, hx, hy]

include hζ in
/-- The specialisation at `ζ` has exactly one star structure that is semilinear along `σ`, exchanges
the divided powers `E_i^(n)` and `F_i^(n)` and inverts the `K_μ`. -/
theorem existsUnique_specialisation_starRing (hσ : ∀ b, σ (σ b) = b) :
    ∃! s : StarRing (RestrictedUq R B ζ), (∀ b x, s.star (b • x) = σ b • s.star x) ∧
      (∀ i n, s.star (RestrictedUq.E R B ζ i n) = RestrictedUq.F R B ζ i n) ∧
      ∀ μ, s.star (RestrictedUq.K R B ζ μ) = RestrictedUq.K R B ζ (-μ) :=
  ⟨{ star := specialisationStarMap R ζ σ hζ
     star_involutive := specialisationStarMap_specialisationStarMap R ζ σ hζ hσ
     star_mul := specialisationStarMap_mul R ζ σ hζ
     star_add := map_add _ }, ⟨specialisationStarMap_smul R ζ σ hζ, specialisationStarMap_E R ζ σ hζ,
      specialisationStarMap_K R ζ σ hζ⟩,
    fun _ hs => starRing_ext (star_eq_specialisationStarMap R ζ σ hζ hs)⟩

end Specialisation

end Published3.StarStructure

end
