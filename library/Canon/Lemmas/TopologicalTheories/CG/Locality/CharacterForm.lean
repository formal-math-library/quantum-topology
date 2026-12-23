/-
The form of a character of a group of isometries.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenSignature

/-!
# The form of a character

Let a finite commutative group act by isometries of a real symmetric form `C` and let `χ` be a
character, not necessarily faithful.  The real part of `(u, v) ↦ ∑ χ g · C(ū, g v)` on the
complexification is, written on pairs of real vectors, a form whose signature times the number of
characters `χ`, `χ⁻¹` is twice the signature of `C` on their real eigenspace.

## Main definitions

* `FarTopology.CG.reWeight`, `FarTopology.CG.imWeight`, `FarTopology.CG.characterForm`.

## Main results

* `FarTopology.CG.mult_mul_signatureOn_characterForm`.
-/

open Finset MonoidAlgebra LinearMap LinearMap.BilinForm

noncomputable section

namespace FarTopology.CG

variable {G : Type*} [CommGroup G] [Fintype G] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real parts of a character as a weight. -/
def reWeight (χ : G →* Circle) : ℝ[G] := ∑ g, single g (χ g : ℂ).re

/-- The imaginary parts of a character as a weight. -/
def imWeight (χ : G →* Circle) : ℝ[G] := ∑ g, single g (χ g : ℂ).im

/-- The coefficients of the real parts. -/
theorem coeff_reWeight (χ : G →* Circle) (g : G) : (reWeight χ).coeff g = (χ g : ℂ).re := by
  classical
  simp [reWeight, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The coefficients of the imaginary parts. -/
theorem coeff_imWeight (χ : G →* Circle) (g : G) : (imWeight χ).coeff g = (χ g : ℂ).im := by
  classical
  simp [imWeight, coeff_sum, coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The real parts are a multiple of the idempotent. -/
theorem reWeight_eq (χ : G →* Circle) :
    reWeight χ = ((Fintype.card G : ℝ) / eigenMultiplicity χ 1) • eigenIdempotent χ 1 := by
  ext g
  have hm : (eigenMultiplicity χ 1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (eigenMultiplicity_pos χ 1).ne'
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [coeff_smul, Finsupp.smul_apply, coeff_eigenIdempotent, coeff_reWeight, pow_one, smul_eq_mul]
  field_simp

/-- The imaginary parts are odd. -/
theorem mapDomain_inv_imWeight (χ : G →* Circle) :
    (imWeight χ).mapDomain (·⁻¹) = -imWeight χ := by
  ext g
  show Finsupp.mapDomain (·⁻¹) (imWeight χ).coeff g = _
  conv_lhs => rw [← inv_inv g]
  rw [Finsupp.mapDomain_apply inv_injective, coeff_neg, Finsupp.neg_apply, coeff_imWeight,
    coeff_imWeight, map_inv, Circle.coe_inv_eq_conj, Complex.conj_im]

/-- A real character has no imaginary parts. -/
theorem imWeight_eq_zero {χ : G →* Circle} (h : eigenMultiplicity χ 1 = 1) : imWeight χ = 0 := by
  have hall : ∀ g, (χ g : ℂ) ^ (2 * 1) = 1 := by
    by_contra hne
    rw [eigenMultiplicity, if_neg hne] at h
    omega
  ext g
  rw [coeff_imWeight, coeff_zero, Finsupp.zero_apply]
  have hn : Complex.normSq (χ g : ℂ) = 1 := Circle.normSq_coe _
  rw [Complex.normSq_apply] at hn
  have h2 := congrArg Complex.re (hall g)
  rw [mul_one, sq, Complex.mul_re, Complex.one_re] at h2
  exact mul_self_eq_zero.1 (by linarith)

/-- The multiplicity is one or two. -/
theorem eigenMultiplicity_eq_one_or_two (χ : G →* Circle) (j : ℕ) :
    eigenMultiplicity χ j = 1 ∨ eigenMultiplicity χ j = 2 := by
  unfold eigenMultiplicity
  split_ifs <;> simp

/-- The sums of the products of the two parts of a character which is not real. -/
theorem sum_parts {χ : G →* Circle} (h : eigenMultiplicity χ 1 = 2) :
    ∑ g, (χ g : ℂ).re * (χ g : ℂ).im = 0 ∧
      ∑ g, (χ g : ℂ).re * (χ g : ℂ).re = (Fintype.card G : ℝ) / 2 ∧
      ∑ g, (χ g : ℂ).im * (χ g : ℂ).im = (Fintype.card G : ℝ) / 2 := by
  have hne : ¬∀ g, (χ g : ℂ) ^ (2 * 1) = 1 := fun hall => by
    rw [eigenMultiplicity, if_pos hall] at h
    omega
  have hxx : ∑ g, (χ g : ℂ).re * (χ g : ℂ).re = (Fintype.card G : ℝ) / 2 := by
    have := sum_re_sq χ 1
    rw [h] at this
    simpa using this
  refine ⟨?_, hxx, ?_⟩
  · have h2 := congrArg Complex.im (sum_pow_eq_zero χ hne)
    rw [Complex.im_sum, Complex.zero_im] at h2
    simp only [mul_one, sq, Complex.mul_im] at h2
    rw [Finset.sum_add_distrib] at h2
    simp only [mul_comm ((χ _ : ℂ).im)] at h2
    linarith
  · have hone : ∀ g, (χ g : ℂ).im * (χ g : ℂ).im = 1 - (χ g : ℂ).re * (χ g : ℂ).re := fun g => by
      have hn : Complex.normSq (χ g : ℂ) = 1 := Circle.normSq_coe _
      rw [Complex.normSq_apply] at hn
      linarith
    rw [Finset.sum_congr rfl fun g _ => hone g, Finset.sum_sub_distrib, hxx, Finset.sum_const,
      Finset.card_univ, nsmul_one]
    ring

/-- The idempotent fixes the imaginary parts, and their square is a negative multiple of it. -/
theorem imWeight_mul {χ : G →* Circle} (h : eigenMultiplicity χ 1 = 2) :
    eigenIdempotent χ 1 * imWeight χ = imWeight χ ∧
      imWeight χ * imWeight χ =
        -(((Fintype.card G : ℝ) / 2) ^ 2) • eigenIdempotent χ 1 := by
  obtain ⟨hxy, hxx, hyy⟩ := sum_parts h
  have hn : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  constructor
  · ext k
    rw [coeff_mul_eq_sum]
    simp only [coeff_imWeight, coeff_eigenIdempotent, map_mul, Circle.coe_mul, map_inv,
      Circle.coe_inv_eq_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_one, h,
      Nat.cast_ofNat]
    calc _ = 2 / (Fintype.card G : ℝ) * ((∑ g, (χ g : ℂ).re * (χ g : ℂ).re) * (χ k : ℂ).im -
          (∑ g, (χ g : ℂ).re * (χ g : ℂ).im) * (χ k : ℂ).re) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
          exact sum_congr rfl fun g _ => by ring
      _ = _ := by rw [hxx, hxy]; field_simp; ring
  · ext k
    rw [coeff_mul_eq_sum, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [coeff_imWeight, coeff_eigenIdempotent, map_mul, Circle.coe_mul, map_inv,
      Circle.coe_inv_eq_conj, Complex.mul_im, Complex.conj_re, Complex.conj_im, pow_one, h,
      Nat.cast_ofNat]
    calc _ = (∑ g, (χ g : ℂ).re * (χ g : ℂ).im) * (χ k : ℂ).im -
          (∑ g, (χ g : ℂ).im * (χ g : ℂ).im) * (χ k : ℂ).re := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact sum_congr rfl fun g _ => by ring
      _ = _ := by rw [hxy, hyy]; field_simp; ring

variable (C : LinearMap.BilinForm ℝ V) (σ : Representation ℝ G V)

/-- The real part of the hermitian form of a character, on pairs of real vectors. -/
def characterForm (χ : G →* Circle) : LinearMap.BilinForm ℝ (V × V) :=
  LinearMap.compl₁₂ C (LinearMap.fst ℝ V V) (σ.asAlgebraHom (reWeight χ) ∘ₗ LinearMap.fst ℝ V V -
      σ.asAlgebraHom (imWeight χ) ∘ₗ LinearMap.snd ℝ V V) +
    LinearMap.compl₁₂ C (LinearMap.snd ℝ V V) (σ.asAlgebraHom (reWeight χ) ∘ₗ LinearMap.snd ℝ V V +
      σ.asAlgebraHom (imWeight χ) ∘ₗ LinearMap.fst ℝ V V)

/-- The value of the form of a character. -/
theorem characterForm_apply (χ : G →* Circle) (u v : V × V) :
    characterForm C σ χ u v =
      C u.1 (σ.asAlgebraHom (reWeight χ) v.1 - σ.asAlgebraHom (imWeight χ) v.2) +
        C u.2 (σ.asAlgebraHom (reWeight χ) v.2 + σ.asAlgebraHom (imWeight χ) v.1) := by
  simp [characterForm]

/-- The values of the real and the imaginary part as sums over the group. -/
theorem apply_weights (χ : G →* Circle) (x y : V) :
    C x (σ.asAlgebraHom (reWeight χ) y) = ∑ g, (χ g : ℂ).re * C x (σ g y) ∧
      C x (σ.asAlgebraHom (imWeight χ) y) = ∑ g, (χ g : ℂ).im * C x (σ g y) := by
  constructor <;>
  simp [reWeight, imWeight, map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single]

variable {C σ}

/-- The adjoint of the imaginary parts is their negative. -/
theorem apply_imWeight (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (χ : G →* Circle) (x y : V) :
    C x (σ.asAlgebraHom (imWeight χ) y) = -C (σ.asAlgebraHom (imWeight χ) x) y := by
  have key : ∀ v : ℝ[G], C x (σ.asAlgebraHom v y) =
      C (σ.asAlgebraHom (v.mapDomain (·⁻¹)) x) y := fun v => by
    induction v using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, σ.asAlgebraHom_single_one,
        σ.asAlgebraHom_single_one, ← hσ g⁻¹ x (σ g y), σ.inv_self_apply]
    | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
    | smul r a ha => simp [MonoidAlgebra.mapDomain_smul, ha]
  rw [key, mapDomain_inv_imWeight, map_neg, LinearMap.neg_apply, map_neg, LinearMap.neg_apply]

/-- The form of a character is symmetric. -/
theorem characterForm_isSymm (hC : C.IsSymm) (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y)
    (χ : G →* Circle) : (characterForm C σ χ).IsSymm := by
  refine ⟨fun u v => ?_⟩
  have hre : ∀ x y, C x (σ.asAlgebraHom (reWeight χ) y) = C y (σ.asAlgebraHom (reWeight χ) x) :=
    fun x y => by
      rw [reWeight_eq, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
        apply_asAlgebraHom_real hσ (mapDomain_inv_eigenIdempotent χ 1), hC.eq]
  have him : ∀ x y, C x (σ.asAlgebraHom (imWeight χ) y) = -C y (σ.asAlgebraHom (imWeight χ) x) :=
    fun x y => by rw [apply_imWeight hσ, hC.eq]
  simp only [characterForm_apply, map_sub, map_add]
  rw [hre u.1 v.1, hre u.2 v.2, him u.1 v.2, him u.2 v.1]
  ring

/-- **The form of a character has, up to the multiplicity, twice the signature of the form on the
real eigenspace.** -/
theorem mult_mul_signatureOn_characterForm [FiniteDimensional ℝ V] (hC : C.IsSymm)
    (hσ : ∀ g x y, C (σ g x) (σ g y) = C x y) (χ : G →* Circle) :
    (eigenMultiplicity χ 1 : ℤ) * (characterForm C σ χ).signatureOn ⊤ =
      2 * C.signatureOn (eigenPart χ σ 1) := by
  set e := σ.asAlgebraHom (eigenIdempotent χ 1) with he
  set S := σ.asAlgebraHom (imWeight χ) with hS
  set κ : ℝ := (Fintype.card G : ℝ) / eigenMultiplicity χ 1 with hκ
  have hκpos : 0 < κ :=
    div_pos (Nat.cast_pos.2 Fintype.card_pos) (Nat.cast_pos.2 (eigenMultiplicity_pos χ 1))
  have hre : σ.asAlgebraHom (reWeight χ) = κ • e := by rw [reWeight_eq, map_smul]
  have hadj : ∀ x y, C x (e y) = C (e x) y :=
    apply_asAlgebraHom_real hσ (mapDomain_inv_eigenIdempotent χ 1)
  have hee : ∀ x, e (e x) = e x := fun x => by
    rw [he, ← Module.End.mul_apply, ← map_mul, eigenIdempotent_mul_self]
  have hsgn : ((SignType.sign κ : SignType) : ℤ) = 1 := by rw [sign_pos hκpos]; rfl
  rcases eigenMultiplicity_eq_one_or_two χ 1 with h | h
  · have hS0 : S = 0 := by rw [hS, imWeight_eq_zero h, map_zero]
    have hval : ∀ u v, characterForm C σ χ u v =
        κ * C (e u.1) (e v.1) + κ * C (e u.2) (e v.2) := fun u v => by
      rw [characterForm_apply, ← hS, hS0, hre]
      simp [← hadj, hee]
    set L := LinearMap.range (LinearMap.inl ℝ V V) with hL
    set R := LinearMap.range (LinearMap.inr ℝ V V) with hR
    have hone : ∀ (ι : V →ₗ[ℝ] V × V), (∀ x y, characterForm C σ χ (ι x) (ι y) =
        κ * C (e x) (e y)) →
        (characterForm C σ χ).signatureOn (LinearMap.range ι) =
          C.signatureOn (eigenPart χ σ 1) := fun ι hι => by
      have h1 : (κ • C).signatureOn (eigenPart χ σ 1) = C.signatureOn (eigenPart χ σ 1) := by
        rw [signatureOn_eq_sign_mul (B := C) hκpos.ne' fun x _ => rfl, hsgn, one_mul]
      rw [← h1]
      exact signatureOn_eq_of_pullback _ _ (p := ι) (p' := e) rfl rfl fun x => by
        rw [hι]; rfl
    rw [h, Nat.cast_one, one_mul, ← LinearMap.sup_range_inl_inr,
      signatureOn_sup (characterForm_isSymm hC hσ χ) ?_,
      hone _ fun x y => by rw [hval]; simp, hone _ fun x y => by rw [hval]; simp, two_mul]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [hval]
    simp
  obtain ⟨heS, hSS⟩ := imWeight_mul h
  have heS' : ∀ x, e (S x) = S x := fun x => by
    rw [he, hS, ← Module.End.mul_apply, ← map_mul, heS]
  have hSS' : ∀ x, S (S x) = -(κ ^ 2) • e x := fun x => by
    rw [he, hS, ← Module.End.mul_apply, ← map_mul, hSS, hκ, h, map_smul, LinearMap.smul_apply]
    norm_num
  let z : V × V →ₗ[ℝ] V := e ∘ₗ LinearMap.fst ℝ V V - κ⁻¹ • (S ∘ₗ LinearMap.snd ℝ V V)
  have hz : LinearMap.range z = eigenPart χ σ 1 := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      exact sub_mem ⟨x, rfl⟩ (Submodule.smul_mem _ _ ⟨S y, heS' y⟩)
    · rintro _ ⟨x, rfl⟩
      exact ⟨(x, 0), by simp [z, e]⟩
  have hval : ∀ u, characterForm C σ χ u u = κ * C (z u) (z u) := fun u => by
    have hSS'' : C (S u.2) (S u.2) = κ ^ 2 * C u.2 (e u.2) := by
      rw [← neg_neg (C (S u.2) (S u.2)), ← apply_imWeight hσ χ, ← hS, hSS']
      simp
    have hcross : C (e u.1) (S u.2) = C u.1 (S u.2) := by rw [← hadj, heS']
    have hback : C u.2 (S u.1) = -C u.1 (S u.2) := by rw [apply_imWeight hσ, ← hS, hC.eq]
    rw [characterForm_apply, hre, ← hS]
    show _ = κ * C (e u.1 - κ⁻¹ • S u.2) (e u.1 - κ⁻¹ • S u.2)
    simp only [map_sub, map_add, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, smul_eq_mul]
    rw [hSS'', hback, hC.eq (S u.2) (e u.1), hcross, ← hadj u.1 (e u.1), hee]
    field_simp
    ring
  have h1 : (κ • C).signatureOn (eigenPart χ σ 1) = C.signatureOn (eigenPart χ σ 1) := by
    rw [signatureOn_eq_sign_mul (B := C) hκpos.ne' fun x _ => rfl, hsgn, one_mul]
  rw [h, Nat.cast_ofNat, ← h1]
  exact congrArg _ (signatureOn_eq_of_pullback _ _ (p := LinearMap.id) (p' := z)
    LinearMap.range_id hz hval)

end FarTopology.CG

end
