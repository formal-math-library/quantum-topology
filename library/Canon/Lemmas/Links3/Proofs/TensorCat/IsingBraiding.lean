import Canon.Anyon.Basic
import Canon.Bridge.Proofs.TensorCat.Fusion
import Canon.Lemmas.TensorCat.IsingFPdim
import Canon.Other.Proofs.Lemmas.Category.FusionBases.StandardBraiding
import Canon.Other.Proofs.Lemmas.Category.Ising.Braiding
import Canon.StandardForms.SixteenFold

/-!
# The braidings of the Ising categories

Some proofs give the Tambara–Yamagami categories over the complex numbers of the group of order two
a braiding with explicit scalars, which depend on a square root `j` of `-1` and a root `r`. These
are Kitaev's R-symbols of the Ising anyons, and the braided category is an official Ising category.

## Main results

* `Published3.Links.IsingBraiding.braidingScalar_eq`: the scalars are the official ones of
  `Anyon.Ising.kitaevR`, with the parameters of one of the eight solutions by
  `Published3.Links.IsingBraiding.parameters`.
* `Published3.Links.IsingBraiding.exists_isIsingCategory`: the braided category of the proofs is an
  Ising category `I_ζ`, where `ζ` is a square root of `(1 - i) τ`.
-/

open CategoryTheory Limits MonoidalCategory

namespace Published3.Links.IsingBraiding

open Canon Canon.Test.Ising TensorCat StandardForms.SixteenFold
open TambaraYamagamiDatum (fusion)

variable (D : TambaraYamagamiDatum ℂ (Multiplicative (ZMod 2)))

/-- The Ising anyon of a label: the group elements are the vacuum and the fermion, and the other
label is the anyon `σ`. -/
def anyon : Option (Multiplicative (ZMod 2)) → Anyon.Ising
  | none => .σ
  | some a => if a = 1 then .one else .ε

/-- The sign `√2 τ` of a datum. -/
noncomputable def sign : ℂ := Real.sqrt 2 * D.tau

/-- The sign of a datum is `1` or `-1`. -/
theorem sign_mul_self : sign D * sign D = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]
    norm_num
  rw [sign]
  linear_combination D.tau * D.tau * h + 2 * tau_mul_tau D

/-- **The braiding scalars** of the proofs are Kitaev's R-symbols of the Ising anyons. -/
theorem braidingScalar_eq (j r : ℂˣ) {x y z : Option (Multiplicative (ZMod 2))}
    (hz : z ∈ D.fusionSymbols.fusion x y) :
    (braidingScalar D j r x y z : ℂ) = Anyon.Ising.kitaevR (sign D * r) (-(Complex.I * j)) (sign D)
      (anyon x) (anyon y) (anyon z) := by
  have hs := sign_mul_self D
  have hr : (r : ℂ) ≠ 0 := r.ne_zero
  have hs0 : sign D ≠ 0 := fun h => by simp [h] at hs
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    (try rcases eq_one_or_psi x with rfl | rfl) <;> (try rcases eq_one_or_psi y with rfl | rfl) <;>
    (try rcases eq_one_or_psi z with rfl | rfl) <;>
    simp [TambaraYamagamiDatum.fusionSymbols, fusion, psi_ne_one.symm, psi_mul_psi] at hz <;>
    simp [anyon, Anyon.Ising.kitaevR, braidingScalar, chi_psi]
  · field_simp
  · linear_combination (-(r : ℂ) ^ 3 * (sign D * sign D + 1)) * hs
  · linear_combination (-(j : ℂ)) * Complex.I_mul_I
  · linear_combination (-(j : ℂ)) * Complex.I_mul_I

/-- The braiding of the proofs has the parameters of one of Kitaev's eight solutions. -/
theorem parameters {j r : ℂˣ} (hj : (j : ℂ) ^ 2 = -1) (hr : (r : ℂ) ^ 2 = (1 + j) * D.tau) :
    sign D ^ 2 = 1 ∧ (-(Complex.I * j)) ^ 2 = 1 ∧
      (sign D * r) ^ 2 = sign D * (1 + Complex.I * -(Complex.I * j)) / Real.sqrt 2 := by
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
  have hs := sign_mul_self D
  refine ⟨(sq _).trans hs, ?_, ?_⟩
  · linear_combination (Complex.I ^ 2) * hj - Complex.I_sq
  · rw [eq_div_iff h0]
    have h : sign D = Real.sqrt 2 * D.tau := rfl
    linear_combination ((r : ℂ) ^ 2 * Real.sqrt 2) * hs + (Real.sqrt 2 : ℝ) * hr +
      sign D * j * Complex.I_mul_I - (1 + (j : ℂ)) * h

section

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

/-- An endomorphism of a sum of two objects that acts on each summand by a scalar. -/
theorem eq_smul_add_smul {X Y : C} (b : BinaryBicone X Y)
    (hb : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt) {f : b.pt ⟶ b.pt} {s t : ℂ}
    (h1 : b.inl ≫ f = s • b.inl) (h2 : b.inr ≫ f = t • b.inr) :
    f = s • (b.fst ≫ b.inl) + t • (b.snd ≫ b.inr) := by
  rw [← Category.id_comp f, ← hb, Preadditive.add_comp, Category.assoc, Category.assoc, h1, h2,
    Linear.comp_smul, Linear.comp_smul]

variable [MonoidalCategory C] (B : FusionBases ℂ C (fusion (A := Multiplicative (ZMod 2))) (some 1))

/-- A product with one summand is isomorphic to this summand. -/
def productIso {x y z : Option (Multiplicative (ZMod 2))} (h : fusion x y = {z}) :
    B.obj x ⊗ B.obj y ≅ B.obj z where
  hom := B.proj x y z
  inv := B.incl x y z
  hom_inv_id := by simpa [h] using B.total x y
  inv_hom_id := B.incl_proj x y z (by simp [h])

/-- The square of `σ` as the sum of the unit and the fermion. -/
def squareBicone : BinaryBicone (𝟙_ C) (B.obj (some psi)) where
  pt := B.obj none ⊗ B.obj none
  fst := B.proj none none (some 1) ≫ B.unitIso.hom
  snd := B.proj none none (some psi)
  inl := B.unitIso.inv ≫ B.incl none none (some 1)
  inr := B.incl none none (some psi)
  inl_fst := by
    rw [Category.assoc, reassoc_of% B.incl_proj none none (some 1) (by simp [fusion])]
    exact B.unitIso.inv_hom_id
  inl_snd := by
    rw [Category.assoc, B.incl_proj_of_ne _ _ (by simp [psi_ne_one.symm]), comp_zero]
  inr_fst := by
    rw [← Category.assoc, B.incl_proj_of_ne _ _ (by simp), zero_comp]
  inr_snd := B.incl_proj _ _ _ (by simp [fusion])

/-- The two summands fill the square of `σ`. -/
theorem squareBicone_total : (squareBicone B).fst ≫ (squareBicone B).inl +
    (squareBicone B).snd ≫ (squareBicone B).inr = 𝟙 (squareBicone B).pt := by
  have h := B.total none none
  rw [fusion, Finset.sum_map, univ_two, Finset.sum_pair psi_ne_one.symm] at h
  change (B.proj none none (some 1) ≫ B.unitIso.hom) ≫ B.unitIso.inv ≫ B.incl none none (some 1) +
    B.proj none none (some psi) ≫ B.incl none none (some psi) = 𝟙 _
  rw [Category.assoc, B.unitIso.hom_inv_id_assoc]
  exact h

/-- A braided fusion category with the Ising fusion rules is `I_ζ` if the braiding of `σ` with
itself has the scalars `ζ` and `ζ⁻³`. -/
theorem isIsingCategory_of_hasBraiding [BraidedCategory C] [IsFusion ℂ C]
    {R : Option (Multiplicative (ZMod 2)) → Option (Multiplicative (ZMod 2)) →
      Option (Multiplicative (ZMod 2)) → ℂˣ} (hR : B.HasBraiding R)
    (h : (R none none (some psi) : ℂ) = (R none none (some 1) : ℂ) ^ (-3 : ℤ)) :
    IsIsingCategory C (R none none (some 1)) := by
  have hB := B.isSplittingFamily
  have hb : (squareBicone B).IsBilimit := isBinaryBilimitOfTotal _ (squareBicone_total B)
  have h1 : IsEmpty (B.obj (some psi) ≅ 𝟙_ C) :=
    ⟨fun e => (hB.isEmpty_iso (by simp : some psi ≠ some 1)).false (e ≪≫ B.unitIso.symm)⟩
  refine ⟨inferInstance, (isIsing_iff_FPdimCat_eq_four ℂ).1 ⟨IsFusion.simple_unit ℂ C,
    B.obj (some psi), B.obj none, hB.simple _, hB.simple _, h1, fun Y hY => ?_,
    ⟨productIso B (by simp [fusion, psi_mul_psi]) ≪≫ B.unitIso⟩,
    ⟨productIso B (by simp [fusion])⟩, ⟨productIso B (by simp [fusion])⟩, squareBicone B, ⟨hb⟩,
    ⟨Iso.refl _⟩⟩, B.obj (some psi), B.obj none, hB.simple _, hB.simple _, h1, squareBicone B,
    ⟨hb⟩, Iso.refl _, ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := hB.exists_iso_of_simple Y
    rcases x with _ | x
    · exact .inr (.inr ⟨e⟩)
    · rcases eq_one_or_psi x with rfl | rfl
      · exact .inl ⟨e ≪≫ B.unitIso⟩
      · exact .inr (.inl ⟨e⟩)
  · have h2 : (B.unitIso.inv ≫ B.incl none none (some 1)) ≫ (β_ (B.obj none) (B.obj none)).hom =
        (R none none (some 1) : ℂ) • (B.unitIso.inv ≫ B.incl none none (some 1)) := by
      rw [Category.assoc, hR _ _ _ (by simp [fusion]), Linear.comp_smul]
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    rw [← h]
    exact eq_smul_add_smul (squareBicone B) (squareBicone_total B) h2 (hR _ _ _ (by simp [fusion]))

end

/-- **The braided category** of the proofs is an official Ising category `I_ζ`. -/
theorem exists_isIsingCategory :
    letI := braidedCategory D
    ∃ ζ : ℂ, ζ ^ 2 = (1 - Complex.I) * D.tau ∧ IsIsingCategory (TambaraYamagami D) ζ := by
  let := braidedCategory D
  have := IsFusion.of_otherFusionCategory ℂ (TambaraYamagami D)
  let j : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hj : (j : ℂ) ^ 2 = -1 := Complex.I_sq
  have hr := inv_root D hj (exists_root D).choose_spec
  let B : FusionBases ℂ (TambaraYamagami D) (fusion (A := Multiplicative (ZMod 2))) (some 1) :=
    FusionBases.standard D.fusionSymbols
  have hB : B.HasBraiding (braidingScalar D j (exists_root D).choose) :=
    FusionBases.hasBraiding_standard D.fusionSymbols _ _ (hexagon D hj (exists_root D).choose_spec)
      (braidingScalar_inv D _ _ hj ▸ hexagon D (by simp [hj]) hr)
  refine ⟨_, ?_, isIsingCategory_of_hasBraiding B hB ?_⟩
  · simpa [braidingScalar, j, sub_eq_add_neg] using hr
  · simp [braidingScalar, zpow_neg, zpow_ofNat]

end Published3.Links.IsingBraiding
