import Canon.AlgebraicGeometry.Shimura.CanonicalModel
import Canon.AlgebraicGeometry.Shimura.CanonicalModel.Sanity
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct LinearMap.GeneralLinearGroup NumberField
open LinearMap (GeneralLinearGroup)
open CategoryTheory.Limits Complex

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace NT.Witnesses.AlgebraicGeometry.Shimura.CanonicalModel

open ShimuraDatum ShimuraDatum.Sanity ShimuraDatum.Sanity.Gm

section Descent

variable {R : Type} [CommRing R] (τ : R →+* R)

/-- The ring `R^τ` of `τ`-invariants. -/
abbrev Inv : Subring R := τ.eqLocus (RingHom.id R)

/-- `Spec R → Spec R^τ`. -/
abbrev piInv : Spec (.of R) ⟶ Spec (.of (Inv τ)) := Spec.map (CommRingCat.ofHom (Inv τ).subtype)

/-- The ring map `A → Γ(Z, ⊤)` of a morphism `Z → Spec A`. -/
def ringOf {Z : Scheme.{0}} {A : CommRingCat.{0}} (g : Z ⟶ Spec A) : A →+* Γ(Z, ⊤) :=
  ((Scheme.ΓSpecIso A).inv ≫ g.appTop).hom

theorem ringOf_ext {Z : Scheme.{0}} {A : CommRingCat.{0}} {g₁ g₂ : Z ⟶ Spec A}
    (h : ringOf g₁ = ringOf g₂) : g₁ = g₂ := by
  refine ext_of_isAffine ?_
  have e : (Scheme.ΓSpecIso A).inv ≫ g₁.appTop = (Scheme.ΓSpecIso A).inv ≫ g₂.appTop :=
    CommRingCat.hom_ext h
  simpa using congrArg ((Scheme.ΓSpecIso A).hom ≫ ·) e

theorem ringOf_comp {W Z : Scheme.{0}} {A : CommRingCat.{0}} (k : W ⟶ Z) (g : Z ⟶ Spec A) :
    ringOf (k ≫ g) = k.appTop.hom.comp (ringOf g) := by
  simp only [ringOf, Scheme.Hom.comp_appTop]
  rfl

theorem ringOf_spec {Z : Scheme.{0}} {A B : CommRingCat.{0}} (g : Z ⟶ Spec A) (φ : B ⟶ A) :
    ringOf (g ≫ Spec.map φ) = (ringOf g).comp φ.hom := by
  simp only [ringOf, Scheme.Hom.comp_appTop]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

variable {τ} (hτ : ∀ x, τ (τ x) = x) {I c : R} (hI : I * I = -1) (hτI : τ I = -I)
  (hc : c + c = 1) (hτc : τ c = c)
include hτ hτc

/-- The `R^τ`-coordinate `c (x + τ x)` of `x` on `1`. -/
def partA (x : R) : Inv τ :=
  ⟨c * (x + τ x), by
    change τ (c * (x + τ x)) = c * (x + τ x)
    rw [map_mul, map_add, hτ, hτc, add_comm (τ x)]⟩

include hτI in
/-- The `R^τ`-coordinate `-c (x - τ x) I` of `x` on `I`. -/
def partB (x : R) : Inv τ :=
  ⟨-(c * (x - τ x) * I), by
    change τ (-(c * (x - τ x) * I)) = -(c * (x - τ x) * I)
    rw [map_neg, map_mul, map_mul, map_sub, hτ, hτc, hτI]
    ring⟩

omit hτ hτc in
include hI hc in
theorem decomp (x : R) : x = c * (x + τ x) + -(c * (x - τ x) * I) * I := by
  linear_combination (c * (x - τ x)) * hI - x * hc

include hI hτI hc in
theorem hom_eq_of {T : Type} [CommRing T] (f₁ f₂ : R →+* T) (hS : ∀ s : Inv τ, f₁ s = f₂ s)
    (hI' : f₁ I = f₂ I) : f₁ = f₂ := RingHom.ext fun x => by
  have h₁ := hS (partA hτ hτc x)
  have h₂ := hS (partB hτ hτI hτc x)
  simp only [partA, partB] at h₁ h₂
  calc f₁ x = f₁ (c * (x + τ x) + -(c * (x - τ x) * I) * I) := by rw [← decomp hI hc x]
    _ = f₂ (c * (x + τ x) + -(c * (x - τ x) * I) * I) := by
      rw [map_add, map_add, map_mul f₁ _ I, map_mul f₂ _ I, h₁, h₂, hI']
    _ = f₂ x := by rw [← decomp hI hc x]

include hI hτI hc in
theorem partA_mk (a b : Inv τ) : (partA hτ hτc ((a : R) + b * I) : R) = a := by
  have ha : τ (a : R) = a := a.2
  have hb : τ (b : R) = b := b.2
  change c * (((a : R) + b * I) + τ ((a : R) + b * I)) = a
  rw [map_add, map_mul, ha, hb, hτI]
  linear_combination (a : R) * hc

include hI hτI hc in
theorem partB_mk (a b : Inv τ) : (partB hτ hτI hτc ((a : R) + b * I) : R) = b := by
  have ha : τ (a : R) = a := a.2
  have hb : τ (b : R) = b := b.2
  change -(c * (((a : R) + b * I) - τ ((a : R) + b * I)) * I) = b
  rw [map_add, map_mul, ha, hb, hτI]
  linear_combination (-(2 * c * (b : R))) * hI + (b : R) * hc

include hI hτI hc in
theorem part_eq (a b : Inv τ) {x : R} (hx : x = a + b * I) :
    partA hτ hτc x = a ∧ partB hτ hτI hτc x = b := by
  subst hx
  exact ⟨Subtype.ext (partA_mk hτ hI hτI hc hτc a b), Subtype.ext (partB_mk hτ hI hτI hc hτc a b)⟩

include hI hτI hc in
theorem exists_coords (x : R) : ∃ a b : Inv τ, x = a + b * I ∧ partA hτ hτc x = a ∧
    partB hτ hτI hτc x = b :=
  ⟨_, _, decomp hI hc x, rfl, rfl⟩

include hI hτI hc in
/-- A ring map `R^τ → T` extended to `R` by `I ↦ j`, `j² = -1`. -/
def extHom {T : Type} [CommRing T] (χ : Inv τ →+* T) (j : T) (hj : j * j = -1) : R →+* T where
  toFun x := χ (partA hτ hτc x) + χ (partB hτ hτI hτc x) * j
  map_one' := by
    obtain ⟨h1, h2⟩ := part_eq hτ hI hτI hc hτc 1 0 (x := 1) (by simp)
    rw [h1, h2, map_one, map_zero, zero_mul, add_zero]
  map_zero' := by
    obtain ⟨h1, h2⟩ := part_eq hτ hI hτI hc hτc 0 0 (x := 0) (by simp)
    rw [h1, h2, map_zero, zero_mul, add_zero]
  map_mul' x y := by
    obtain ⟨a, b, hx, ha, hb⟩ := exists_coords hτ hI hτI hc hτc x
    obtain ⟨a', b', hy, ha', hb'⟩ := exists_coords hτ hI hτI hc hτc y
    obtain ⟨h1, h2⟩ := part_eq hτ hI hτI hc hτc (a * a' - b * b') (a * b' + b * a') (x := x * y)
      (by rw [hx, hy]; push_cast; linear_combination ((b : R) * b') * hI)
    rw [h1, h2, ha, hb, ha', hb', map_sub, map_add, map_mul, map_mul, map_mul, map_mul]
    linear_combination (-(χ b * χ b')) * hj
  map_add' x y := by
    obtain ⟨a, b, hx, ha, hb⟩ := exists_coords hτ hI hτI hc hτc x
    obtain ⟨a', b', hy, ha', hb'⟩ := exists_coords hτ hI hτI hc hτc y
    obtain ⟨h1, h2⟩ := part_eq hτ hI hτI hc hτc (a + a') (b + b') (x := x + y)
      (by rw [hx, hy]; push_cast; ring)
    rw [h1, h2, ha, hb, ha', hb', map_add, map_add]
    ring

include hI hτI hc in
theorem extHom_mk {T : Type} [CommRing T] (χ : Inv τ →+* T) (j : T) (hj : j * j = -1)
    (a b : Inv τ) : extHom hτ hI hτI hc hτc χ j hj (a + b * I) = χ a + χ b * j := by
  obtain ⟨h1, h2⟩ := part_eq hτ hI hτI hc hτc a b (x := (a : R) + b * I) rfl
  change χ (partA hτ hτc _) + χ (partB hτ hτI hτc _) * j = _
  rw [h1, h2]

include hI hτI hc in
theorem extHom_inv {T : Type} [CommRing T] (χ : Inv τ →+* T) (j : T) (hj : j * j = -1)
    (a : Inv τ) : extHom hτ hI hτI hc hτc χ j hj a = χ a := by
  have := extHom_mk hτ hI hτI hc hτc χ j hj a 0
  rw [Subring.coe_zero, zero_mul, add_zero, map_zero, zero_mul, add_zero] at this
  exact this

include hI hτI hc in
/-- `R` is free over `R^τ` on `1, I`. -/
def coordEquiv :
    letI := (Inv τ).subtype.toAlgebra
    R ≃ₗ[Inv τ] (Fin 2 → Inv τ) :=
  letI := (Inv τ).subtype.toAlgebra
  { toFun x := ![partA hτ hτc x, partB hτ hτI hτc x]
    invFun v := (v 0 : R) + (v 1 : R) * I
    map_add' x y := by
      ext i; fin_cases i <;> simp [partA, partB] <;> ring
    map_smul' s x := by
      have hs : τ (s : R) = s := s.2
      ext i; fin_cases i
      · change c * ((s : R) * x + τ ((s : R) * x)) = (s : R) * (c * (x + τ x))
        rw [map_mul, hs]; ring
      · change -(c * ((s : R) * x - τ ((s : R) * x)) * I) = (s : R) * -(c * (x - τ x) * I)
        rw [map_mul, hs]; ring
    left_inv x := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, partA, partB]
      exact (decomp hI hc x).symm
    right_inv v := by
      have h0 : τ (v 0 : R) = v 0 := (v 0).2
      have h1 : τ (v 1 : R) = v 1 := (v 1).2
      ext i; fin_cases i
      · simp only [partA, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [map_add, map_mul, h0, h1, hτI]
        linear_combination (v 0 : R) * hc
      · simp only [partB, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [map_add, map_mul, h0, h1, hτI]
        linear_combination (-(2 * c * (v 1 : R))) * hI + (v 1 : R) * hc }

include hI hτI hc in
theorem faithfullyFlat_inv [Nontrivial R] : (Inv τ).subtype.FaithfullyFlat := by
  letI := (Inv τ).subtype.toAlgebra
  have : Module.Free (Inv τ) R :=
    Module.Free.of_basis (Module.Basis.ofEquivFun (coordEquiv hτ hI hτI hc hτc))
  exact (inferInstance : Module.FaithfullyFlat (Inv τ) R)

include hI hτI hc in
theorem hom_eq_same {T : Type} [CommRing T] (f₁ f₂ : R →+* T) (hS : ∀ s : Inv τ, f₁ s = f₂ s)
    (h12 : f₁ I * f₂ I = -1) (h22 : f₂ I * f₂ I = -1) : f₁ = f₂ :=
  hom_eq_of hτ hI hτI hc hτc f₁ f₂ hS (by linear_combination f₁ I * h22 - f₂ I * h12)

include hI hτI hc in
theorem hom_eq_twist {T : Type} [CommRing T] (f₁ f₂ : R →+* T) (hS : ∀ s : Inv τ, f₁ s = f₂ s)
    (h12 : f₁ I * f₂ I = 1) (h22 : f₂ I * f₂ I = -1) : f₁ = f₂.comp τ :=
  hom_eq_of hτ hI hτI hc hτc f₁ (f₂.comp τ) (fun s => by
    rw [RingHom.comp_apply, show τ s = s from s.2]; exact hS s) (by
    rw [RingHom.comp_apply, hτI, map_neg]
    linear_combination f₁ I * h22 - f₂ I * h12)

omit hτ hτc in
theorem eq_one_of_idem {T : Type} [CommRing T] {x : T} (hu : IsUnit x) (hx : x * x = x) : x = 1 :=
  hu.mul_left_cancel (by rw [mul_one, hx])

omit hτ hτc in
theorem isUnit_ι_basicOpen {Z : Scheme.{0}} (e : Γ(Z, ⊤)) :
    IsUnit ((Z.basicOpen e).ι.appTop.hom e) := by
  rw [Scheme.Opens.ι_appTop]
  have h1 : (Z.basicOpen e).ι ''ᵁ ⊤ ≤ Z.basicOpen e := by simp
  rw [show homOfLE (x := (Z.basicOpen e).ι ''ᵁ ⊤) le_top =
    homOfLE h1 ≫ homOfLE (Z.basicOpen_le e) from Subsingleton.elim _ _, op_comp,
    Functor.map_comp]
  exact (Z.toRingedSpace.isUnit_res_basicOpen e).map (Z.presheaf.map (homOfLE h1).op).hom

include hI hτI hc in
theorem kernelPair {Y Z : Scheme.{0}} (u : Spec (.of R) ⟶ Y)
    (hu : Spec.map (CommRingCat.ofHom τ) ≫ u = u) (g₁ g₂ : Z ⟶ Spec (.of R))
    (h : g₁ ≫ piInv τ = g₂ ≫ piInv τ) : g₁ ≫ u = g₂ ≫ u := by
  have hS : ∀ s : Inv τ, ringOf g₁ s = ringOf g₂ s := fun s => by
    have := congrArg ringOf h
    rw [ringOf_spec, ringOf_spec] at this
    exact congrArg (fun f => f s) this
  set r₁ := ringOf g₁
  set r₂ := ringOf g₂
  set t := r₁ I * r₂ I
  set e := r₁ c * (1 - t)
  have hc' : r₁ c + r₁ c = 1 := by rw [← map_add, hc, map_one]
  have h11 : r₁ I * r₁ I = -1 := by rw [← map_mul, hI, map_neg, map_one]
  have h22 : r₂ I * r₂ I = -1 := by rw [← map_mul, hI, map_neg, map_one]
  have ht : t * t = 1 := by linear_combination (r₂ I * r₂ I) * h11 - h22
  have he : e * e = e := by linear_combination (r₁ c * (1 - t)) * hc' + (r₁ c) ^ 2 * ht
  have hsq : ∀ {T : Type} [CommRing T] (ρ : Γ(Z, ⊤) →+* T), ρ (r₂ I) * ρ (r₂ I) = -1 :=
    fun ρ => by rw [← map_mul, h22, map_neg, map_one]
  refine Scheme.hom_ext_of_forall _ _ fun z => ?_
  have hz : z ∈ Z.basicOpen e ⊔ Z.basicOpen (1 - e) := by
    refine Scheme.basicOpen_add_le (f := e) (g := 1 - e) Z ?_
    rw [add_sub_cancel, Scheme.basicOpen_of_isUnit _ isUnit_one]
    trivial
  rcases hz with hz | hz
  · refine ⟨_, hz, ?_⟩
    set ρ := (Z.basicOpen e).ι.appTop.hom
    have h1 : ρ e = 1 := eq_one_of_idem (isUnit_ι_basicOpen e) (by rw [← map_mul, he])
    have hρc : ρ (r₁ c) + ρ (r₁ c) = 1 := by rw [← map_add, hc', map_one]
    have hρt : ρ t = -1 := by
      have : ρ (r₁ c) * (1 - ρ t) = 1 := by
        have h' : ρ (r₁ c * (1 - t)) = 1 := h1
        rwa [map_mul, map_sub, map_one] at h'
      linear_combination (1 - ρ t) * hρc - 2 * this
    have h12 : ρ (r₁ I) * ρ (r₂ I) = -1 := by rw [← map_mul]; exact hρt
    have h22' : ρ (r₂ I) * ρ (r₂ I) = -1 := hsq ρ
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine ringOf_ext ?_
    rw [ringOf_comp, ringOf_comp]
    exact hom_eq_same hτ hI hτI hc hτc (ρ.comp r₁) (ρ.comp r₂) (fun s => congrArg ρ (hS s))
      h12 h22'
  · refine ⟨_, hz, ?_⟩
    set ρ := (Z.basicOpen (1 - e)).ι.appTop.hom
    have h1 : ρ (1 - e) = 1 := eq_one_of_idem (isUnit_ι_basicOpen _)
      (by rw [← map_mul]; congr 1; linear_combination he)
    have hρc : ρ (r₁ c) + ρ (r₁ c) = 1 := by rw [← map_add, hc', map_one]
    have hρe : ρ (r₁ c) * (1 - ρ t) = 0 := by
      have : ρ e = 0 := by rw [map_sub, map_one] at h1; linear_combination -h1
      have h' : ρ (r₁ c * (1 - t)) = 0 := this
      rwa [map_mul, map_sub, map_one] at h'
    have hρt : ρ t = 1 := by linear_combination (1 - ρ t) * hρc - 2 * hρe
    have h12 : ρ (r₁ I) * ρ (r₂ I) = 1 := by rw [← map_mul]; exact hρt
    have h22' : ρ (r₂ I) * ρ (r₂ I) = -1 := hsq ρ
    have key : (Z.basicOpen (1 - e)).ι ≫ g₁ =
        ((Z.basicOpen (1 - e)).ι ≫ g₂) ≫ Spec.map (CommRingCat.ofHom τ) := by
      refine ringOf_ext ?_
      rw [ringOf_spec, ringOf_comp, ringOf_comp]
      exact hom_eq_twist hτ hI hτI hc hτc (ρ.comp r₁) (ρ.comp r₂) (fun s => congrArg ρ (hS s))
        h12 h22'
    rw [← Category.assoc, key]
    simp only [Category.assoc, hu]

include hI hτI hc in
theorem piInv_epi [Nontrivial R] : Epi (piInv τ) := by
  have hfs := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (Inv τ).subtype)).2
    (faithfullyFlat_inv hτ hI hτI hc hτc)
  have := hfs.1
  have := hfs.2
  exact Flat.epi_of_flat_of_surjective _

include hI hτI hc in
/-- Galois descent along `Spec R → Spec R^τ` for an involution `τ` with `I² = -1`, `τ I = -I`:
`τ`-invariant morphisms `Spec R → Y` descend uniquely, `Y` any scheme. -/
theorem descend [Nontrivial R] (Y : Scheme.{0}) (u : Spec (.of R) ⟶ Y)
    (hu : Spec.map (CommRingCat.ofHom τ) ≫ u = u) :
    ∃! v : Spec (.of (Inv τ)) ⟶ Y, piInv τ ≫ v = u := by
  have hfs := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (Inv τ).subtype)).2
    (faithfullyFlat_inv hτ hI hτI hc hτc)
  have := hfs.1
  have := hfs.2
  have := isRegularEpi_of_flat_of_surjective_of_isAffine (piInv τ)
  have : Epi (piInv τ) := Flat.epi_of_flat_of_surjective _
  refine ⟨EffectiveEpi.desc (piInv τ) u fun g₁ g₂ h => kernelPair hτ hI hτI hc hτc u hu g₁ g₂ h,
    EffectiveEpi.fac _ _ _, fun v hv => ?_⟩
  rw [← cancel_epi (piInv τ), hv, EffectiveEpi.fac]

end Descent

section Gauss

/-- The Gaussian rationals `ℚ + ℚ i ⊆ ℂ` as a set. -/
def gaussSet : Set ℂ := {z | ∃ x y : ℚ, z = x + y * I}

theorem gauss_mul (x y x' y' : ℚ) :
    ((x : ℂ) + y * I) * (x' + y' * I) =
      ((x * x' - y * y' : ℚ) : ℂ) + ((x * y' + y * x' : ℚ) : ℂ) * I := by
  push_cast
  linear_combination ((y : ℂ) * y') * I_sq

theorem inv_mem_gauss (x y : ℚ) : ∃ a b : ℚ, ((x : ℂ) + y * I)⁻¹ = a + b * I := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx hy
    exact ⟨0, 0, by simp⟩
  · refine ⟨x / (x ^ 2 + y ^ 2), -y / (x ^ 2 + y ^ 2), ?_⟩
    refine inv_eq_of_mul_eq_one_right ?_
    rw [gauss_mul]
    have e₁ : x * (x / (x ^ 2 + y ^ 2)) - y * (-y / (x ^ 2 + y ^ 2)) = 1 := by
      field_simp
      ring
    have e₂ : x * (-y / (x ^ 2 + y ^ 2)) + y * (x / (x ^ 2 + y ^ 2)) = 0 := by
      field_simp
      ring
    rw [e₁, e₂]
    simp

/-- The Gaussian field `F = ℚ(i) ⊆ ℂ`. -/
def F : Subfield ℂ where
  carrier := gaussSet
  mul_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨_, _, gauss_mul x y x' y'⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨x', y', rfl⟩
    exact ⟨x + x', y + y', by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by push_cast; ring⟩
  inv_mem' := by
    rintro _ ⟨x, y, rfl⟩
    exact inv_mem_gauss x y

theorem mem_F {z : ℂ} : z ∈ F ↔ ∃ x y : ℚ, z = x + y * I := Iff.rfl

theorem I_mem_F : I ∈ F := ⟨0, 1, by simp⟩

theorem conj_mem_F (z : F) : starRingEnd ℂ (z : ℂ) ∈ F := by
  obtain ⟨x, y, hz⟩ := z.2
  refine ⟨x, -y, ?_⟩
  rw [hz]
  simp only [map_add, map_mul, map_ratCast, conj_I]
  push_cast
  ring

/-- Complex conjugation on `F`. -/
def conjF : F →+* F :=
  ((starRingEnd ℂ).comp F.subtype).codRestrict F conj_mem_F

theorem coe_conjF (z : F) : (conjF z : ℂ) = starRingEnd ℂ (z : ℂ) := rfl

theorem conjF_conjF (z : F) : conjF (conjF z) = z := Subtype.ext (Complex.conj_conj (z : ℂ))

theorem rat_of_conjF {z : F} (h : conjF z = z) : ∃ q : ℚ, (z : ℂ) = q := by
  obtain ⟨x, y, hz⟩ := z.2
  refine ⟨x, ?_⟩
  have h' := congrArg (fun w : F => (w : ℂ).im) h
  simp only [coe_conjF, conj_im] at h'
  have hy : (z : ℂ).im = 0 := by linarith
  rw [hz] at hy ⊢
  simp at hy
  simp [hy]

/-- `ℚ = ⊥ ⊆ F`. -/
def botF : (⊥ : Subfield ℂ) →+* F := Subfield.inclusion bot_le

theorem coe_botF (c : (⊥ : Subfield ℂ)) : (botF c : ℂ) = c := rfl

theorem bot_rat (c : (⊥ : Subfield ℂ)) : ∃ q : ℚ, (c : ℂ) = q := by
  obtain ⟨q, rfl⟩ := ShimuraDatum.Sanity.Degenerate.algebraMap_bot_surjective c
  exact ⟨q, by simp⟩

theorem conjF_botF (c : (⊥ : Subfield ℂ)) : conjF (botF c) = botF c := by
  obtain ⟨q, hq⟩ := bot_rat c
  refine Subtype.ext ?_
  rw [coe_conjF, coe_botF, hq]
  simp

end Gauss

section Eps

open IsDedekindDomain

/-- The place `2` of `ℚ`. -/
def v₂ : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_two, by simp⟩

open scoped Classical in
/-- The finite idele `(-1)_2`: `-1` at `2`, `1` elsewhere. -/
def epsA : 𝔸f :=
  ⟨fun v => if v = v₂ then -1 else 1, Filter.Eventually.of_forall fun v => by
    show (if v = v₂ then (-1 : v.adicCompletion ℚ) else 1) ∈ v.adicCompletionIntegers ℚ
    split_ifs
    · exact neg_mem (one_mem _)
    · exact one_mem _⟩

theorem epsA_mul : epsA * epsA = 1 := by
  classical
  refine FiniteAdeleRing.ext ℚ fun v => ?_
  change (if v = v₂ then (-1 : v.adicCompletion ℚ) else 1) * (if v = v₂ then -1 else 1) = 1
  split_ifs <;> simp

/-- `(-1)_2 ∈ 𝔸_f^×`. -/
def epsU : 𝔸fˣ := ⟨epsA, epsA, epsA_mul, epsA_mul⟩

/-- The order-two idele `ε = (-1)_2 ∈ GL₁(𝔸_f)`. -/
def ε : (glGroup ℚ).points 𝔸f := ⟨scal 𝔸f epsU, mem_glGroup 𝔸f _⟩

theorem eps_mul : ε * ε = 1 := by
  refine Subtype.ext ?_
  change scal 𝔸f epsU * scal 𝔸f epsU = 1
  rw [← map_mul, show epsU * epsU = 1 from Units.ext epsA_mul, map_one]

theorem comm_eps (g : (glGroup ℚ).points 𝔸f) : g * ε = ε * g :=
  Subtype.ext (gl_comm 𝔸f _ _)

theorem rt_eps_eps (L : Subgroup GA) (q : ShimuraPoints (glGroup ℚ) hGm L) :
    rt L ε (rt L ε q) = q := by
  rw [← rt_mul, eps_mul, rt_one]

theorem hecke_eps_eps (x : S₀) : (x.hecke ε).hecke ε = x := by
  rw [← hecke_mul, eps_mul, hecke_one]

end Eps

section Rings

/-- The twist `ψ ↦ conj ∘ ψ ∘ (· ε)` on `Sh_K(ℂ) → F`. -/
def tauK (K : levels (glGroup ℚ)) : (Sh K → F) →+* (Sh K → F) :=
  RingHom.pi fun q => conjF.comp (Pi.evalRingHom (fun _ => F) (rt K.1 ε q))

theorem tauK_apply (K : levels (glGroup ℚ)) (ψ : Sh K → F) (q : Sh K) :
    tauK K ψ q = conjF (ψ (rt K.1 ε q)) := rfl

/-- The level ring `A_K = {ψ : Sh_K(ℂ) → F | ψ(q ε) = conj ψ(q)}`. -/
def AK (K : levels (glGroup ℚ)) : Subring (Sh K → F) := (tauK K).eqLocus (RingHom.id _)

theorem AK_apply {K : levels (glGroup ℚ)} (ψ : AK K) (q : Sh K) :
    conjF (ψ.1 (rt K.1 ε q)) = ψ.1 q :=
  congrFun ψ.2 q

theorem AK_apply' {K : levels (glGroup ℚ)} (ψ : AK K) (q : Sh K) :
    ψ.1 (rt K.1 ε q) = conjF (ψ.1 q) := by
  rw [← AK_apply ψ q, conjF_conjF]

/-- Conjugation of `F`-valued functions. -/
def conjPi (X : Type) : (X → F) →+* (X → F) :=
  RingHom.pi fun x => conjF.comp (Pi.evalRingHom (fun _ => F) x)

theorem incl_inj (K : levels (glGroup ℚ)) {ψ ψ' : Sh K → F} (h : incl F K ψ = incl F K ψ') :
    ψ = ψ' := funext fun q => by
  have := congrArg (fun φ : Ainf F => φ.1 (secPt K q)) h
  change ψ ((secPt K q).1 K) = ψ' ((secPt K q).1 K) at this
  rwa [secPt_spec] at this

/-- The twist `φ ↦ conj ∘ φ ∘ (· ε)` on `A_∞(F)`. -/
def tauA : Ainf F →+* Ainf F :=
  ((conjPi S₀).comp ((Ainf F).subtype.comp (sig F ε))).codRestrict _ fun φ => by
    obtain ⟨K, ψ, rfl⟩ := exists_incl F φ
    refine (mem_Ainf F).2 ⟨K, tauK K ψ, funext fun x => ?_⟩
    change conjF (ψ (rt K.1 ε (x.1 K))) = conjF (ψ ((x.hecke ε).1 K))
    rw [hecke_val]

theorem tauA_val (φ : Ainf F) (x : S₀) : (tauA φ).1 x = conjF (φ.1 (x.hecke ε)) := rfl

theorem tauA_incl (K : levels (glGroup ℚ)) (ψ : Sh K → F) :
    tauA (incl F K ψ) = incl F K (tauK K ψ) :=
  Subtype.ext (funext fun x => by
    change conjF (ψ ((x.hecke ε).1 K)) = conjF (ψ (rt K.1 ε (x.1 K)))
    rw [hecke_val])

/-- `A_∞`: the `ε`-twisted functions `M(G,h)(ℂ) → F` factoring through some level. -/
def B : Subring (Ainf F) := tauA.eqLocus (RingHom.id _)

theorem B_apply (φ : B) (x : S₀) : conjF (φ.1.1 (x.hecke ε)) = φ.1.1 x :=
  congrArg (fun a : Ainf F => a.1 x) φ.2

theorem B_apply' (φ : B) (x : S₀) : φ.1.1 (x.hecke ε) = conjF (φ.1.1 x) := by
  rw [← B_apply φ x, conjF_conjF]

/-- `A_K → A_∞`. -/
def inclT (K : levels (glGroup ℚ)) : AK K →+* B :=
  ((incl F K).comp (AK K).subtype).codRestrict B fun ψ => by
    change tauA (incl F K ψ.1) = incl F K ψ.1
    rw [tauA_incl]
    exact congrArg (incl F K) ψ.2

theorem inclT_val (K : levels (glGroup ℚ)) (ψ : AK K) (x : S₀) :
    (inclT K ψ).1.1 x = ψ.1 (x.1 K) := rfl

theorem exists_inclT (b : B) : ∃ K ψ, inclT K ψ = b := by
  obtain ⟨K, ψ, h⟩ := exists_incl F b.1
  have hψ : tauK K ψ = ψ := incl_inj K (by rw [← tauA_incl, h]; exact b.2)
  exact ⟨K, ⟨ψ, hψ⟩, Subtype.ext h⟩

/-- `A_L → A_K`, `K ⊆ L`. -/
def pullMapT {K L : levels (glGroup ℚ)} (h : K ≤ L) : AK L →+* AK K :=
  ((pullMap F h).comp (AK L).subtype).codRestrict (AK K) fun ψ => funext fun q => by
    change conjF (ψ.1 (ShimuraPoints.map h (rt K.1 ε q))) = ψ.1 (ShimuraPoints.map h q)
    rw [rt_map]
    exact AK_apply ψ _

theorem inclT_pullMapT {K L : levels (glGroup ℚ)} (h : K ≤ L) (ψ : AK L) :
    inclT K (pullMapT h ψ) = inclT L ψ :=
  Subtype.ext (Subtype.ext (pull_pullMap F h ψ.1))

theorem inclT_eq {K L : levels (glGroup ℚ)} {ψ : AK K} {ψ' : AK L}
    (h : inclT K ψ = inclT L ψ') :
    pullMapT (K := meet K L) (inf_le_left : K.1 ⊓ L.1 ≤ K.1) ψ =
      pullMapT (K := meet K L) (inf_le_right : K.1 ⊓ L.1 ≤ L.1) ψ' :=
  Subtype.ext (incl_eq F (congrArg Subtype.val h))

/-- The diagram `K ↦ A_K`. -/
def diagramT : (levels (glGroup ℚ))ᵒᵖ ⥤ CommRingCat.{0} where
  obj K := CommRingCat.of (AK K.unop)
  map f := CommRingCat.ofHom (pullMapT f.unop.le)
  map_id K := CommRingCat.hom_ext (RingHom.ext fun ψ => Subtype.ext (funext fun q =>
    congrArg ψ.1 (map_refl _ q)))
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun ψ => Subtype.ext (funext fun q =>
    congrArg ψ.1 (map_map _ _ q).symm))

/-- The cocone `A_K → A_∞`. -/
def coconeT : Cocone diagramT where
  pt := CommRingCat.of B
  ι :=
    { app K := CommRingCat.ofHom (inclT K.unop)
      naturality _ _ f := CommRingCat.hom_ext (RingHom.ext fun ψ =>
        inclT_pullMapT f.unop.le ψ) }

theorem s_wT (s : Cocone diagramT) {N K : levels (glGroup ℚ)} (h : N ≤ K) (ψ : AK K) :
    (s.ι.app (Opposite.op N)).hom (pullMapT h ψ) = (s.ι.app (Opposite.op K)).hom ψ :=
  congrArg (fun g => g.hom ψ) (s.w (homOfLE h).op)

/-- The map `A_∞ → s` of a cocone. -/
def descFunT (s : Cocone diagramT) (φ : B) : s.pt :=
  (s.ι.app (Opposite.op (exists_inclT φ).choose)).hom (exists_inclT φ).choose_spec.choose

theorem descFunT_eq (s : Cocone diagramT) {K : levels (glGroup ℚ)} (ψ : AK K) :
    descFunT s (inclT K ψ) = (s.ι.app (Opposite.op K)).hom ψ := by
  have h := (exists_inclT (inclT K ψ)).choose_spec.choose_spec
  rw [descFunT, ← s_wT s (N := meet _ K) (inf_le_left : _ ⊓ K.1 ≤ _), inclT_eq h, s_wT]

theorem exists_inclT₂ (φ φ' : B) :
    ∃ N ψ ψ', inclT N ψ = φ ∧ inclT N ψ' = φ' := by
  obtain ⟨K, ψ, rfl⟩ := exists_inclT φ
  obtain ⟨L, ψ', rfl⟩ := exists_inclT φ'
  exact ⟨meet K L, pullMapT (inf_le_left : K.1 ⊓ L.1 ≤ K.1) ψ,
    pullMapT (inf_le_right : K.1 ⊓ L.1 ≤ L.1) ψ', inclT_pullMapT _ ψ, inclT_pullMapT _ ψ'⟩

/-- The ring map `A_∞ → s` of a cocone. -/
def descHomT (s : Cocone diagramT) : B →+* s.pt where
  toFun := descFunT s
  map_one' := by
    rw [← map_one (inclT K₀), descFunT_eq]
    exact map_one _
  map_mul' φ φ' := by
    obtain ⟨N, ψ, ψ', rfl, rfl⟩ := exists_inclT₂ φ φ'
    rw [← map_mul, descFunT_eq, descFunT_eq, descFunT_eq]
    exact map_mul _ _ _
  map_zero' := by
    rw [← map_zero (inclT K₀), descFunT_eq]
    exact map_zero _
  map_add' φ φ' := by
    obtain ⟨N, ψ, ψ', rfl, rfl⟩ := exists_inclT₂ φ φ'
    rw [← map_add, descFunT_eq, descFunT_eq, descFunT_eq]
    exact map_add _ _ _

/-- `A_∞ = colim_K A_K`. -/
def isColimitT : IsColimit coconeT where
  desc s := CommRingCat.ofHom (descHomT s)
  fac s K := CommRingCat.hom_ext (RingHom.ext fun ψ => descFunT_eq s ψ)
  uniq s m hm := CommRingCat.hom_ext (RingHom.ext fun φ => by
    obtain ⟨K, ψ, rfl⟩ := exists_inclT φ
    change m.hom (inclT K ψ) = descFunT s (inclT K ψ)
    rw [descFunT_eq, ← hm (Opposite.op K)]
    rfl)

end Rings

section Scheme

variable (K : levels (glGroup ℚ))

/-- The constants `ℚ → A_K`. -/
def constK : (⊥ : Subfield ℂ) →+* AK K :=
  ((Pi.constRingHom (Sh K) F).comp botF).codRestrict (AK K) fun c =>
    funext fun _ => conjF_botF c

instance : Algebra (⊥ : Subfield ℂ) (AK K) := (constK K).toAlgebra

/-- The constants `ℚ → A_∞`. -/
def constB : (⊥ : Subfield ℂ) →+* B :=
  ((constHom F).comp botF).codRestrict B fun c => Subtype.ext (funext fun _ => conjF_botF c)

instance : Algebra (⊥ : Subfield ℂ) B := constB.toAlgebra

instance : IsReduced B := isReduced_of_injective B.subtype Subtype.val_injective

/-- The action of `g ∈ G(𝔸_f)` on `A_∞`. -/
def sigT (g : (glGroup ℚ).points 𝔸f) : B →+* B :=
  ((sig F g).comp B.subtype).codRestrict B fun φ => Subtype.ext (funext fun x => by
    change conjF (φ.1.1 ((x.hecke ε).hecke g)) = φ.1.1 (x.hecke g)
    rw [← hecke_mul, ← comm_eps, hecke_mul]
    exact B_apply φ _)

theorem sigT_mul (g g' : (glGroup ℚ).points 𝔸f) : sigT (g * g') = (sigT g).comp (sigT g') :=
  RingHom.ext fun φ => Subtype.ext (Subtype.ext (funext fun x =>
    congrArg φ.1.1 (hecke_mul g g' x)))

theorem sigT_one : sigT 1 = RingHom.id _ :=
  RingHom.ext fun φ => Subtype.ext (Subtype.ext (funext fun x => congrArg φ.1.1 (hecke_one x)))

/-- `sigT g` as an isomorphism. -/
def sigIsoT (g : (glGroup ℚ).points 𝔸f) : CommRingCat.of B ≅ CommRingCat.of B where
  hom := CommRingCat.ofHom (sigT g)
  inv := CommRingCat.ofHom (sigT g⁻¹)
  hom_inv_id := CommRingCat.hom_ext (by
    change (sigT g⁻¹).comp (sigT g) = _
    rw [← sigT_mul, inv_mul_cancel, sigT_one]
    rfl)
  inv_hom_id := CommRingCat.hom_ext (by
    change (sigT g).comp (sigT g⁻¹) = _
    rw [← sigT_mul, mul_inv_cancel, sigT_one]
    rfl)

/-- The scheme `M = Spec A_∞`. -/
abbrev MschT : Scheme.{0} := Spec (CommRingCat.of B)

/-- The right action of `G(𝔸_f)` on `M`. -/
def actT : ((glGroup ℚ).points 𝔸f)ᵐᵒᵖ →* Aut MschT where
  toFun g := Scheme.Spec.mapIso (sigIsoT g.unop).op
  map_one' := Iso.ext (by
    change Spec.map (CommRingCat.ofHom (sigT 1)) = 𝟙 _
    rw [sigT_one]
    exact Spec.map_id _)
  map_mul' a b := Iso.ext (by
    change Spec.map (CommRingCat.ofHom (sigT (b.unop * a.unop))) =
      Spec.map (CommRingCat.ofHom (sigT b.unop)) ≫ Spec.map (CommRingCat.ofHom (sigT a.unop))
    rw [← Spec.map_comp, sigT_mul]
    rfl)

theorem actT_hom (g : (glGroup ℚ).points 𝔸f) :
    (actT (.op g)).hom = Spec.map (CommRingCat.ofHom (sigT g)) := rfl

/-- `M → Spec ℚ`. -/
abbrev MoverT : MschT ⟶ Spec (.of (⊥ : Subfield ℂ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (⊥ : Subfield ℂ) B))

/-- `K\M → Spec ℚ`. -/
abbrev levelOverT : Spec (CommRingCat.of (AK K)) ⟶ Spec (.of (⊥ : Subfield ℂ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (⊥ : Subfield ℂ) (AK K)))

/-- `M → K\M`. -/
abbrev projT : MschT ⟶ Spec (CommRingCat.of (AK K)) := Spec.map (CommRingCat.ofHom (inclT K))

theorem projT_over : projT K ≫ levelOverT K = MoverT := by
  rw [← Spec.map_comp]
  rfl

theorem actT_over (g : (glGroup ℚ).points 𝔸f) : (actT (.op g)).hom ≫ MoverT = MoverT := by
  rw [actT_hom, ← Spec.map_comp]
  rfl

theorem act_projT (k : (glGroup ℚ).points 𝔸f) (hk : (k : GA) ∈ K.1) :
    (actT (.op k)).hom ≫ projT K = projT K := by
  rw [actT_hom, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun ψ => ?_)
  change sigT k (inclT K ψ) = inclT K ψ
  exact Subtype.ext (Subtype.ext (funext fun x => by
    change ψ.1 ((x.hecke k).1 K) = ψ.1 (x.1 K)
    rw [hecke_val, rt_of_mem K.1 k hk]))

end Scheme

section Quotient

/-- `i ∈ F`. -/
def iF : F := ⟨I, I_mem_F⟩

/-- `1/2 ∈ F`. -/
def halfF : F := ⟨1 / 2, ⟨1 / 2, 0, by push_cast; ring⟩⟩

theorem conjF_iF : conjF iF = -iF := Subtype.ext (by rw [coe_conjF]; exact Complex.conj_I)

theorem iF_mul : iF * iF = -1 := Subtype.ext (by change I * I = -1; exact Complex.I_mul_I)

theorem halfF_add : halfF + halfF = 1 := Subtype.ext (by change (1 / 2 : ℂ) + 1 / 2 = 1; norm_num)

theorem conjF_halfF : conjF halfF = halfF :=
  Subtype.ext (by rw [coe_conjF]; change starRingEnd ℂ (1 / 2) = 1 / 2; simp [Complex.ext_iff])

instance : Nonempty S₀ := ⟨basePoint⟩

instance (K : levels (glGroup ℚ)) : Nonempty (Sh K) := ⟨ShimuraPoints.mkConj 1 1⟩

variable (K : levels (glGroup ℚ))

theorem tauK_tauK (ψ : Sh K → F) : tauK K (tauK K ψ) = ψ :=
  funext fun q => by rw [tauK_apply, tauK_apply, rt_eps_eps, conjF_conjF]

theorem iK_mul : (fun _ => iF : Sh K → F) * (fun _ => iF) = -1 := funext fun _ => iF_mul

theorem tauK_iK : tauK K (fun _ => iF) = -(fun _ => iF) := funext fun _ => conjF_iF

theorem halfK_add : (fun _ => halfF : Sh K → F) + (fun _ => halfF) = 1 := funext fun _ => halfF_add

theorem tauK_halfK : tauK K (fun _ => halfF) = fun _ => halfF := funext fun _ => conjF_halfF

theorem tauA_tauA (φ : Ainf F) : tauA (tauA φ) = φ :=
  Subtype.ext (funext fun x => by rw [tauA_val, tauA_val, hecke_eps_eps, conjF_conjF])

theorem iA_mul : constHom F iF * constHom F iF = -1 := by rw [← map_mul, iF_mul, map_neg, map_one]

theorem tauA_iA : tauA (constHom F iF) = -constHom F iF := Subtype.ext (funext fun _ => conjF_iF)

theorem halfA_add : constHom F halfF + constHom F halfF = 1 := by
  rw [← map_add, halfF_add, map_one]

theorem tauA_halfA : tauA (constHom F halfF) = constHom F halfF :=
  Subtype.ext (funext fun _ => conjF_halfF)

/-- Evaluation `A_∞ → F` at `x ∈ M(G,h)(ℂ)`. -/
def evT (x : S₀) : B →+* F := (Pi.evalRingHom (fun _ => F) x).comp ((Ainf F).subtype.comp B.subtype)

/-- The `F`-point of `M` at `x`. -/
abbrev ptT (x : S₀) : Spec (.of F) ⟶ MschT := Spec.map (CommRingCat.ofHom (evT x))

/-- `A_∞ → (Sh_K(ℂ) → F)` through the points `secPt`. -/
def secT : B →+* (Sh K → F) := RingHom.pi fun q => evT (secPt K q)

/-- The morphism `Spec (Sh_K(ℂ) → F) → M`. -/
abbrev sF : Spec (.of (Sh K → F)) ⟶ MschT := Spec.map (CommRingCat.ofHom (secT K))

/-- The `F`-point of `Spec (Sh_K(ℂ) → F)` at `q`. -/
abbrev evq (q : Sh K) : Spec (.of F) ⟶ Spec (.of (Sh K → F)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ => F) q))

/-- `Spec A_∞(F) → M`. -/
abbrev rhoT : Msch F ⟶ MschT := Spec.map (CommRingCat.ofHom B.subtype)

/-- `Spec (Sh_K(ℂ) → F) → K\M`. -/
abbrev piK : Spec (.of (Sh K → F)) ⟶ Spec (CommRingCat.of (AK K)) :=
  Spec.map (CommRingCat.ofHom (AK K).subtype)

/-- `conj` on `Spec F`. -/
abbrev cSpec : Spec (.of F) ⟶ Spec (.of F) := Spec.map (CommRingCat.ofHom conjF)

theorem evq_sF (q : Sh K) : evq K q ≫ sF K = ptT (secPt K q) := by
  rw [← Spec.map_comp]; rfl

theorem ptT_act (x : S₀) (k : (glGroup ℚ).points 𝔸f) :
    ptT x ≫ (actT (.op k)).hom = ptT (x.hecke k) := by
  rw [actT_hom, ← Spec.map_comp]; rfl

theorem ptT_eps (x : S₀) : ptT (x.hecke ε) = cSpec ≫ ptT x := by
  show Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun φ => by
    change φ.1.1 (x.hecke ε) = conjF (φ.1.1 x); exact B_apply' φ x)

theorem evq_tau (q : Sh K) :
    evq K q ≫ Spec.map (CommRingCat.ofHom (tauK K)) = cSpec ≫ evq K (rt K.1 ε q) := by
  rw [← Spec.map_comp, ← Spec.map_comp]; rfl

theorem cSpec_cSpec : cSpec ≫ cSpec = 𝟙 _ := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun z => conjF_conjF z)

theorem pt_proj_F (x : S₀) : pt F x ≫ proj F K = evq K (x.1 K) := by
  rw [← Spec.map_comp]; rfl

theorem pt_rho (x : S₀) : pt F x ≫ rhoT = ptT x := by
  show Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]; rfl

theorem rho_projT : rhoT ≫ projT K = proj F K ≫ piK K := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]; rfl

theorem sF_projT : sF K ≫ projT K = piK K := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun ψ => funext fun q =>
    congrArg ψ.1 (secPt_spec K q))

theorem extC {Y : Scheme.{0}} (a b : Spec (.of (Sh K → F)) ⟶ Y)
    (h : ∀ q, evq K q ≫ a = evq K q ≫ b) : a = b := by
  have hs := sec_proj F K
  have : proj F K ≫ a = proj F K ≫ b :=
    ext_of_points (fun _ : S₀ => Spec (.of F)) (pt F) (fun y => pt_surjective F y) _ _
      fun x => by rw [← Category.assoc, ← Category.assoc, pt_proj_F, h]
  rw [← Category.id_comp a, ← Category.id_comp b, ← hs, Category.assoc, Category.assoc, this]

theorem isQuotientT (Y : Scheme.{0}) (f : MschT ⟶ Y)
    (hf : ∀ k : (glGroup ℚ).points 𝔸f, (k : GA) ∈ K.1 → (actT (.op k)).hom ≫ f = f) :
    ∃! f' : Spec (CommRingCat.of (AK K)) ⟶ Y, projT K ≫ f' = f := by
  have hu : Spec.map (CommRingCat.ofHom (tauK K)) ≫ sF K ≫ f = sF K ≫ f := extC K _ _ fun q => by
    obtain ⟨k, hk, hx⟩ := exists_hecke_of_eq K ((secPt K q).hecke ε) (secPt K (rt K.1 ε q))
      (by rw [hecke_val, secPt_spec, secPt_spec])
    calc evq K q ≫ Spec.map (CommRingCat.ofHom (tauK K)) ≫ sF K ≫ f
        = cSpec ≫ evq K (rt K.1 ε q) ≫ sF K ≫ f := by
          rw [← Category.assoc, evq_tau, Category.assoc]
      _ = cSpec ≫ ptT (secPt K (rt K.1 ε q)) ≫ f := by rw [← Category.assoc (evq K _), evq_sF]
      _ = cSpec ≫ ptT ((secPt K q).hecke ε) ≫ f := by
          rw [hx, ← ptT_act, Category.assoc, hf k hk]
      _ = evq K q ≫ sF K ≫ f := by
          rw [ptT_eps, ← Category.assoc, ← Category.assoc, cSpec_cSpec, Category.id_comp,
            ← Category.assoc, evq_sF]
  obtain ⟨v, hv, hvu⟩ := descend (tauK_tauK K) (iK_mul K) (tauK_iK K) (halfK_add K)
    (tauK_halfK K) Y (sF K ≫ f) hu
  let v' : Spec (CommRingCat.of (AK K)) ⟶ Y := v
  have hv' : piK K ≫ v' = sF K ≫ f := hv
  refine ⟨v', ?_, fun f' hf' => hvu f' ?_⟩
  · have : Epi rhoT := piInv_epi tauA_tauA iA_mul tauA_iA halfA_add tauA_halfA
    show projT K ≫ v' = f
    rw [← cancel_epi rhoT, ← Category.assoc, rho_projT, Category.assoc, hv']
    refine ext_of_points (fun _ : S₀ => Spec (.of F)) (pt F) (fun y => pt_surjective F y) _ _
      fun x => ?_
    obtain ⟨k, hk, hx⟩ := exists_hecke_of_eq K x (secPt K (x.1 K)) (secPt_spec K _).symm
    rw [← Category.assoc, pt_proj_F, ← Category.assoc, evq_sF, hx, ← ptT_act, Category.assoc,
      hf k hk, ← Category.assoc, pt_rho]
  · have hf'' : projT K ≫ f' = f := hf'
    show piK K ≫ f' = sF K ≫ f
    rw [← hf'', ← Category.assoc, sF_projT]

end Quotient

section Points

open Classical in
/-- `p ∈ ℚ` in `⊥ ⊆ ℂ`. -/
def ratF (p : ℚ) : (⊥ : Subfield ℂ) := algebraMap ℚ _ p

theorem coe_ratF (p : ℚ) : ((ratF p : (⊥ : Subfield ℂ)) : ℂ) = p := by simp [ratF]

variable (K : levels (glGroup ℚ))

/-- A `ℂ`-point of `K\M` as a ring map `A_K → ℂ`, extended to `Sh_K(ℂ) → F`. -/
def extK (x : Scheme.PointsOver ⊥ (levelOverT K)) : (Sh K → F) →+* ℂ :=
  extHom (tauK_tauK K) (iK_mul K) (tauK_iK K) (halfK_add K) (tauK_halfK K)
    (Spec.preimage x.1).hom I I_mul_I

theorem extK_const (x : Scheme.PointsOver ⊥ (levelOverT K)) (e : F) :
    extK K x (algebraMap F (Sh K → F) e) = e := by
  obtain ⟨p, r, he⟩ := e.2
  have hdec : algebraMap F (Sh K → F) e = ((algebraMap (⊥ : Subfield ℂ) (AK K) (ratF p) : AK K) :
      Sh K → F) + ((algebraMap (⊥ : Subfield ℂ) (AK K) (ratF r) : AK K) : Sh K → F) *
      (fun _ => iF) := funext fun _ => Subtype.ext (by
    change (e : ℂ) = (ratF p : ℂ) + (ratF r : ℂ) * I
    rw [coe_ratF, coe_ratF, he])
  rw [hdec, extK]
  refine (extHom_mk (tauK_tauK K) (iK_mul K) (tauK_iK K) (halfK_add K) (tauK_halfK K) _ I I_mul_I
    (algebraMap (⊥ : Subfield ℂ) (AK K) (ratF p))
    (algebraMap (⊥ : Subfield ℂ) (AK K) (ratF r))).trans ?_
  erw [preimage_over, preimage_over]
  rw [coe_ratF, coe_ratF, he]

theorem exists_selT (x : Scheme.PointsOver ⊥ (levelOverT K)) :
    ∃ q : Sh K, ∀ ψ : AK K, (Spec.preimage x.1).hom ψ = ((ψ.1 q : F) : ℂ) := by
  obtain ⟨q, hq⟩ := exists_eval F (extK K x) (extK_const K x)
  refine ⟨q, fun ψ => ?_⟩
  exact (extHom_inv (tauK_tauK K) (iK_mul K) (tauK_iK K) (halfK_add K) (tauK_halfK K) _ I
    I_mul_I ψ).symm.trans (hq ψ.1)

/-- The point `q ∈ Sh_K(ℂ)` of a `ℂ`-point of `K\M`. -/
def selT (x : Scheme.PointsOver ⊥ (levelOverT K)) : Sh K := (exists_selT K x).choose

theorem selT_spec (x : Scheme.PointsOver ⊥ (levelOverT K)) (ψ : AK K) :
    (Spec.preimage x.1).hom ψ = ((ψ.1 (selT K x) : F) : ℂ) :=
  (exists_selT K x).choose_spec ψ

theorem evalT_inj {q q' : Sh K} (h : ∀ ψ : AK K, ψ.1 q = ψ.1 q') : q = q' :=
  eval_inj F fun φ => by
    obtain ⟨a, b, hx, -, -⟩ :=
      exists_coords (tauK_tauK K) (iK_mul K) (tauK_iK K) (halfK_add K) (tauK_halfK K) φ
    rw [hx]
    change a.1 q + b.1 q * iF = a.1 q' + b.1 q' * iF
    rw [h a, h b]

theorem selT_eq (x : Scheme.PointsOver ⊥ (levelOverT K)) (q : Sh K)
    (h : ∀ ψ : AK K, (Spec.preimage x.1).hom ψ = ((ψ.1 q : F) : ℂ)) : selT K x = q :=
  evalT_inj K fun ψ => Subtype.ext ((selT_spec K x ψ).symm.trans (h ψ))

/-- The `ℂ`-point of `K\M` at `q`. -/
def ptOfT (q : Sh K) : Scheme.PointsOver ⊥ (levelOverT K) :=
  ⟨Spec.map (CommRingCat.ofHom (F.subtype.comp ((Pi.evalRingHom (fun _ => F) q).comp
    (AK K).subtype))), by rw [← Spec.map_comp]; rfl⟩

/-- `m_K`: the `ℂ`-points of `K\M = Spec A_K` are `Sh_K(ℂ)`. -/
def pointsEquivT : Scheme.PointsOver ⊥ (levelOverT K) ≃ Sh K where
  toFun := selT K
  invFun := ptOfT K
  left_inv x := Subtype.ext (by
    change Spec.map (CommRingCat.ofHom (F.subtype.comp ((Pi.evalRingHom (fun _ => F)
      (selT K x)).comp (AK K).subtype))) = x.1
    conv_rhs => rw [← Spec.map_preimage x.1]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun ψ => (selT_spec K x ψ).symm))
  right_inv q := selT_eq K _ q fun ψ => by
    rw [ptOfT, Spec.preimage_map]
    rfl

theorem finite_F : letI := botF.toAlgebra; Module.Finite (⊥ : Subfield ℂ) F := by
  letI := botF.toAlgebra
  classical
  refine ⟨⟨{1, iF}, ?_⟩⟩
  rw [eq_top_iff]
  rintro z -
  obtain ⟨p, r, hz⟩ := z.2
  have : z = ratF p • (1 : F) + ratF r • iF := Subtype.ext (by
    change (z : ℂ) = (ratF p : ℂ) * 1 + (ratF r : ℂ) * I
    rw [coe_ratF, coe_ratF, hz, mul_one])
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem levelLFTT : LocallyOfFiniteType (levelOverT K) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap (⊥ : Subfield ℂ) (AK K)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  letI := botF.toAlgebra
  have := finite_F
  let L : AK K →ₗ[(⊥ : Subfield ℂ)] (Sh K → F) :=
    { toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have : Module.Finite (⊥ : Subfield ℂ) (AK K) := Module.Finite.of_injective L Subtype.val_injective
  infer_instance

end Points

section Assemble

theorem preimageT_proj (x : Spec (.of ℂ) ⟶ MschT) (K : levels (glGroup ℚ)) (ψ : AK K) :
    (Spec.preimage (x ≫ projT K)).hom ψ = (Spec.preimage x).hom (inclT K ψ) := by
  rw [preimage_comp]
  rfl

theorem selT_proj (x : Scheme.PointsOver ⊥ MoverT) (K : levels (glGroup ℚ)) (ψ : AK K) :
    (Spec.preimage (x.1 ≫ projT K)).hom ψ =
      ((ψ.1 (selT K ⟨x.1 ≫ projT K, by rw [Category.assoc, projT_over, x.2]⟩) : F) : ℂ) :=
  selT_spec K ⟨x.1 ≫ projT K, by rw [Category.assoc, projT_over, x.2]⟩ ψ

/-- `m` on `ℂ`-points of the twisted model. -/
def unifFunT (x : Scheme.PointsOver ⊥ MoverT) : S₀ :=
  ⟨fun K => selT K ⟨x.1 ≫ projT K, by rw [Category.assoc, projT_over, x.2]⟩,
    fun K K' hK => (selT_eq K _ _ fun ψ => by
      rw [preimageT_proj, ← congrArg (fun φ => (Spec.preimage x.1).hom φ)
        (inclT_pullMapT hK ψ), ← preimageT_proj, selT_proj]
      rfl).symm⟩

/-- The `ℂ`-point of the twisted `M` at `t`. -/
def unifInvT (t : S₀) : Scheme.PointsOver ⊥ MoverT :=
  ⟨Spec.map (CommRingCat.ofHom (F.subtype.comp (evT t))), by rw [← Spec.map_comp]; rfl⟩

/-- `m : M(ℂ) ≅ M(G,h)(ℂ)` for the twisted model. -/
def unifT : Scheme.PointsOver ⊥ MoverT ≃ S₀ where
  toFun := unifFunT
  invFun := unifInvT
  left_inv x := Subtype.ext (by
    change Spec.map (CommRingCat.ofHom (F.subtype.comp (evT (unifFunT x)))) = x.1
    conv_rhs => rw [← Spec.map_preimage x.1]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun φ => ?_)
    obtain ⟨K, ψ, rfl⟩ := exists_inclT φ
    rw [← preimageT_proj, selT_proj]
    rfl)
  right_inv t := Subtype.ext (funext fun K => selT_eq K _ _ fun ψ => by
    rw [preimageT_proj]
    simp only [unifInvT, Spec.preimage_map]
    rfl)

theorem rt_comm_eps (L : Subgroup GA) (g : (glGroup ℚ).points 𝔸f)
    (q : ShimuraPoints (glGroup ℚ) hGm L) : rt L g (rt L ε q) = rt L ε (rt L g q) := by
  rw [← rt_mul, ← rt_mul, comm_eps]

/-- `ψ ↦ ψ(· g)` on `A_K`. -/
def rtK (K : levels (glGroup ℚ)) (g : (glGroup ℚ).points 𝔸f) (ψ : AK K) : AK K :=
  ⟨fun q => ψ.1 (rt K.1 g q), funext fun q => by
    change conjF (ψ.1 (rt K.1 g (rt K.1 ε q))) = ψ.1 (rt K.1 g q)
    rw [rt_comm_eps]
    exact AK_apply ψ _⟩

theorem sigT_inclT (g : (glGroup ℚ).points 𝔸f) (K : levels (glGroup ℚ)) (ψ : AK K) :
    sigT g (inclT K ψ) = inclT K (rtK K g ψ) :=
  Subtype.ext (Subtype.ext (funext fun x => congrArg ψ.1 (hecke_val g x K)))

end Assemble

section Character

/-- `π(G)/π₀(K_∞)`. -/
abbrev Qbot : Type := ComponentGroup (glGroup ℚ) trivSub trivSub_derived ⧸
  levelComponentSubgroup hGm trivSub trivSub_derived ⊥

/-- The class `[ε]` of `ε = (-1)_2` in `π(G)/π₀(K_∞)`. -/
def epsQ : Qbot := (ComponentGroup.ofFinite trivSub trivSub_derived ε : Qbot)

theorem epsQ_sq : epsQ * epsQ = 1 := by
  rw [epsQ, ← QuotientGroup.mk_mul, ← map_mul, eps_mul, map_one, QuotientGroup.mk_one]

theorem aut_I (σ : ℂ ≃ₐ[(⊥ : Subfield ℂ)] ℂ) : σ I = I ∨ σ I = -I := by
  have h : σ I * σ I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  have h' : (σ I - I) * (σ I + I) = 0 := by linear_combination h - I_mul_I
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact Or.inl (by linear_combination h'')
  · exact Or.inr (by linear_combination h'')

theorem neg_I_ne : (-I : ℂ) ≠ I := fun h => by
  have : (2 : ℂ) * I = 0 := by linear_combination -h
  simp at this

/-- `σ ↦ [ε]` if `σ(i) = -i`, `1` if `σ(i) = i`. -/
def sgnHom : (ℂ ≃ₐ[(⊥ : Subfield ℂ)] ℂ) →* Qbot where
  toFun σ := if σ I = I then 1 else epsQ
  map_one' := if_pos rfl
  map_mul' σ τ := by
    change (if σ (τ I) = I then (1 : Qbot) else epsQ) = (if σ I = I then 1 else epsQ) *
      (if τ I = I then 1 else epsQ)
    rcases aut_I τ with h | h <;> rcases aut_I σ with h' | h'
    · simp [h, h']
    · simp [h, h', neg_I_ne]
    · simp [h, h', neg_I_ne]
    · simp [h, h', neg_I_ne, epsQ_sq]

theorem selT_galois (K : levels (glGroup ℚ)) (x : Scheme.PointsOver ⊥ (levelOverT K))
    (σ : ℂ ≃ₐ[(⊥ : Subfield ℂ)] ℂ) :
    selT K (x.galois σ) = if σ I = I then selT K x else rt K.1 ε (selT K x) := by
  refine selT_eq K _ _ fun ψ => ?_
  change (Spec.preimage (Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ x.1)).hom ψ = _
  rw [preimage_galois, CommRingCat.hom_comp, RingHom.comp_apply, selT_spec]
  obtain ⟨p, r, hz⟩ := (ψ.1 (selT K x)).2
  split_ifs with hσ
  · change σ ((ψ.1 (selT K x) : F) : ℂ) = _
    rw [hz]
    simp [map_ratCast, hσ]
  · have h' : σ I = -I := (aut_I σ).resolve_left hσ
    change σ ((ψ.1 (selT K x) : F) : ℂ) = _
    rw [AK_apply' ψ, coe_conjF, hz]
    simp only [map_add, map_mul, map_ratCast, h', Complex.conj_I]

theorem compClass_rt (L : Subgroup GA) (m : (glGroup ℚ).points 𝔸f)
    (q : ShimuraPoints (glGroup ℚ) hGm L) :
    compClass L (rt L m q) = compClass L q *
      (ComponentGroup.ofFinite trivSub trivSub_derived m : _ ⧸ _) := by
  induction q using Quot.ind with
  | mk p =>
    exact congrArg (fun z : ComponentGroup (glGroup ℚ) trivSub trivSub_derived =>
      (z : _ ⧸ levelComponentSubgroup hGm trivSub trivSub_derived L))
      (map_mul (ComponentGroup.ofFinite trivSub trivSub_derived) p.2 m)

theorem pi_comm (a b : ComponentGroup (glGroup ℚ) trivSub trivSub_derived) : a * b = b * a := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (componentKernel (glGroup ℚ) trivSub) a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (componentKernel (glGroup ℚ) trivSub) b
  change QuotientGroup.mk' _ (a * b) = QuotientGroup.mk' _ (b * a)
  congr 1
  exact Subtype.ext (Prod.ext (gl_comm ℂ _ _) (gl_comm 𝔸f _ _))

end Character

section Reciprocity

/-- `E^ab` for `E = ⊥ ⊆ ℂ` (that is, `ℚ`), inside `AlgebraicClosure E`. -/
abbrev Eab : IntermediateField (⊥ : Subfield ℂ) (AlgebraicClosure (⊥ : Subfield ℂ)) :=
  maximalAbelianExtension (⊥ : Subfield ℂ) (AlgebraicClosure (⊥ : Subfield ℂ))

theorem exists_i : ∃ j : AlgebraicClosure (⊥ : Subfield ℂ), IsPrimitiveRoot j 4 :=
  HasEnoughRootsOfUnity.exists_primitiveRoot _ 4

/-- A primitive fourth root of unity `i` of `AlgebraicClosure ℚ`. -/
def iA : AlgebraicClosure (⊥ : Subfield ℂ) := exists_i.choose

theorem iA_prim : IsPrimitiveRoot iA 4 := exists_i.choose_spec

theorem iA_sq : iA * iA = -1 := by
  have h := iA_prim.pow_eq_one
  have h2 : iA ^ 2 ≠ 1 := iA_prim.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num)
  have h' : (iA ^ 2 - 1) * (iA ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact absurd (by linear_combination h'') h2
  · linear_combination h''

/-- `ℚ(i) ⊆ ℚ^ab`: `ℚ(i)` is the cyclotomic field of the fourth roots of unity. -/
theorem iA_mem : iA ∈ Eab := by
  have hcyc := iA_prim.intermediateField_adjoin_isCyclotomicExtension (⊥ : Subfield ℂ)
  have hab := IsCyclotomicExtension.isAbelianGalois {4} (⊥ : Subfield ℂ)
    (IntermediateField.adjoin (⊥ : Subfield ℂ) {iA})
  have hfd := IsCyclotomicExtension.finiteDimensional {4} (⊥ : Subfield ℂ)
    (IntermediateField.adjoin (⊥ : Subfield ℂ) {iA})
  have hle : IntermediateField.adjoin (⊥ : Subfield ℂ) {iA} ≤ Eab :=
    le_iSup_of_le (IntermediateField.adjoin (⊥ : Subfield ℂ) {iA})
      (le_iSup_of_le hfd (le_iSup_of_le hab le_rfl))
  exact hle (IntermediateField.mem_adjoin_simple_self _ _)

/-- `i` as an element of `ℚ^ab`. -/
def iAb : Eab := ⟨iA, iA_mem⟩

theorem iAb_sq : iAb * iAb = -1 := Subtype.ext iA_sq

theorem sq_cases {R : Type*} [CommRing R] [NoZeroDivisors R] {x y : R} (hx : x * x = -1)
    (hy : y * y = -1) : y = x ∨ y = -x := by
  have h' : (y - x) * (y + x) = 0 := by linear_combination hy - hx
  rcases mul_eq_zero.1 h' with h'' | h''
  · exact Or.inl (by linear_combination h'')
  · exact Or.inr (by linear_combination h'')

theorem gal_iAb (g : Gal(Eab/(⊥ : Subfield ℂ))) : g iAb = iAb ∨ g iAb = -iAb :=
  sq_cases iAb_sq (by rw [← map_mul, iAb_sq, map_neg, map_one])

theorem neg_iAb_ne : -iAb ≠ iAb := fun h => by
  have h2 : (2 : Eab) * iAb = 0 := by linear_combination -h
  rcases mul_eq_zero.1 h2 with h' | h'
  · exact two_ne_zero h'
  · have := iAb_sq
    rw [h', zero_mul] at this
    exact zero_ne_one (neg_eq_zero.1 this.symm).symm

open Classical in
/-- `g ↦ [ε]` if `g(i) = -i`, `1` if `g(i) = i`, on `Gal(ℚ^ab/ℚ)`. -/
def galSgn : Gal(Eab/(⊥ : Subfield ℂ)) →* Qbot where
  toFun g := if g iAb = iAb then 1 else epsQ
  map_one' := if_pos rfl
  map_mul' g g' := by
    change (if g (g' iAb) = iAb then (1 : Qbot) else epsQ) = (if g iAb = iAb then 1 else epsQ) *
      (if g' iAb = iAb then 1 else epsQ)
    rcases gal_iAb g' with h | h <;> rcases gal_iAb g with h' | h'
    · simp [h, h']
    · simp [h, h', neg_iAb_ne]
    · simp [h, h', map_neg, neg_iAb_ne]
    · simp [h, h', map_neg, neg_iAb_ne, epsQ_sq]

theorem galSgn_fix {g : Gal(Eab/(⊥ : Subfield ℂ))} (h : g iAb = iAb) : galSgn g = 1 := by
  classical
  exact if_pos h

theorem galSgn_move {g : Gal(Eab/(⊥ : Subfield ℂ))} (h : g iAb = -iAb) : galSgn g = epsQ := by
  classical
  exact if_neg (h ▸ neg_iAb_ne)

end Reciprocity

end NT.Witnesses.AlgebraicGeometry.Shimura.CanonicalModel
