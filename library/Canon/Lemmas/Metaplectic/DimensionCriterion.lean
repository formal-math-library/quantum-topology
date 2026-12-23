/-
Property F from the dimensions and the parity of the simple objects of `SO(N)₂`.
-/
import Canon.Lemmas.Metaplectic.Objects
import Canon.Lemmas.TensorCat.BosonOfFixed
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.HomSymm
import Canon.Lemmas.PropertyF.HatFinite
import Canon.Lemmas.PropertyF.HatScalar
import Canon.Lemmas.PropertyF.Generator
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Property F from the dimensions of the simple objects of `SO(N)₂`

Let `N > 1` be odd and let a braided fusion category over `ℂ` have simple objects
`1, Z, Y i, X 0, X 1`, all self-dual, of Frobenius–Perron dimensions `1, 1, 2, √N, √N`, graded
by a parity for which the two objects `X a` are the odd ones. This much already determines
the fusion rules that the study of the braid group images on the powers of `X` needs:
`Z ⊗ Y i = Y i`, `Z ⊗ X 0 = X 1`, `X 0 ⊗ X 0 = 1 + ∑ Y i`, and `Y i ⊗ Y i` has three distinct
summands. Hence the category has property F.

## Main results

* `Metaplectic.hasPropertyF_of_dimensions`: property F under these hypotheses.
-/

namespace Metaplectic

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Label

universe v u

/-- Whether a label is one of the two labels `X a`. -/
abbrev IsSpinorial {N : ℕ} {hN : Odd N} : Label N hN → Prop
  | .X _ => True
  | _ => False

/-- The dimensions `1, 1, 2, √N` of the simple objects of `SO(N)₂`. -/
noncomputable def labelDim {N : ℕ} {hN : Odd N} : Label N hN → ℝ
  | .one => 1
  | .Z => 1
  | .Y _ _ => 2
  | .X _ => Real.sqrt N

/-- The labels are `one`, `Z`, the two `X a` and the `Y i`. -/
theorem sum_label_eq_sum_fin {N : ℕ} {hN : Odd N} {M : Type*} [AddCommMonoid M] (f : Label N hN → M) :
    ∑ l, f l = f one + (f Z + (f (X 0) + (f (X 1) +
      ∑ i : Fin ((N - 1) / 2), f (Y (i + 1) ⟨by omega, by omega⟩)))) := by
  classical
  let e : Option (Option (Option (Option (Fin ((N - 1) / 2))))) ≃ Label N hN :=
    { toFun := fun x => match x with
        | none => one
        | some none => Z
        | some (some none) => X 0
        | some (some (some none)) => X 1
        | some (some (some (some i))) => Y (i + 1) ⟨by omega, by omega⟩
      invFun := fun l => match l with
        | .one => none
        | .Z => some none
        | .X a => if a = 0 then some (some none) else some (some (some none))
        | .Y i hi => some (some (some (some ⟨i - 1, by have := hi.1; have := hi.2; omega⟩)))
      left_inv := by
        rintro (_ | _ | _ | _ | i) <;> simp
      right_inv := by
        intro l
        cases l with
        | one => rfl
        | Z => rfl
        | Y i hi =>
          have := hi.1
          simp only [Label.Y.injEq]
          omega
        | X a =>
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp }
  rw [← e.sum_comp]
  simp only [Fintype.sum_option]
  rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

/-- Objects with the dimensions, the parity and the self-duality of the simple objects of
`SO(N)₂` have the fusion properties on which property F rests: `Z` is invertible of order two and
fixes every `Y i`, it exchanges the two objects `X a`, the square of `X 0` is the sum of the
unit and all the `Y i`, `X 1` is in `X 0 ⊗ Y i`, `Z` is in `X 0 ⊗ X 1`, and every `Y i ⊗ Y i` has
endomorphisms of dimension three. -/
theorem fusion_of_dimensions {N : ℕ} {hN : Odd N} (L : Label N hN → C)
    (hL : RealisesFusionRules ℂ (fun a b c => TensorCat.fusionCoeff ℂ (L a) (L b) (L c)) L)
    (hdual : ∀ a, Nonempty (ExactPairing (L a) (L a)))
    (hdim : ∀ a, FPdim (L a) = labelDim a)
    (hpar : ∀ a b c, TensorCat.fusionCoeff ℂ (L a) (L b) (L c) ≠ 0 → (IsSpinorial c ↔ ¬ (IsSpinorial a ↔ IsSpinorial b))) :
    Nonempty (L Z ⊗ L Z ≅ L one) ∧
    Nonempty (L Z ⊗ L (X 0) ≅ L (X 1)) ∧
    (∀ i hi, Nonempty (L Z ⊗ L (Y i hi) ≅ L (Y i hi))) ∧
    TensorCat.fusionCoeff ℂ (L (X 0)) (L (X 0)) (L one) = 1 ∧
    TensorCat.fusionCoeff ℂ (L (X 0)) (L (X 0)) (L Z) = 0 ∧
    TensorCat.fusionCoeff ℂ (L (X 0)) (L (X 1)) (L Z) = 1 ∧
    (∀ i hi, TensorCat.fusionCoeff ℂ (L (X 0)) (L (X 0)) (L (Y i hi)) = 1) ∧
    (∀ i hi, TensorCat.fusionCoeff ℂ (L (X 0)) (L (Y i hi)) (L (X 1)) = 1) ∧
    (∀ i hi, TensorCat.fusionCoeff ℂ (L (Y i hi)) (L (Y i hi)) (L one) = 1) ∧
    ∀ i hi, ∑ l, TensorCat.fusionCoeff ℂ (L (Y i hi)) (L (Y i hi)) (L l) ^ 2 = 3 := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun A B : C => IsLocallyFinite.finite_hom (k := ℂ) A B
  have hs : ∀ a, Simple (L a) := hL.simple
  set n : Label N hN → Label N hN → Label N hN → ℕ :=
    fun a b c => TensorCat.fusionCoeff ℂ (L a) (L b) (L c) with hn
  have hcomm : ∀ a b c, n a b c = n b a c := fun a b c => hL.comm a b c
  have hswap : ∀ a b c, n a b c = n c b a := fun a b c => by
    obtain ⟨p⟩ := hdual b
    exact finrank_hom_tensor_eq_finrank_hom_tensor_rightDual ℂ (L a) (L b) (L b) (L c)
  obtain ⟨u⟩ := hL.unit_iso
  have hone : ∀ a, n a a one = 1 := fun a => by
    obtain ⟨p⟩ := hdual a
    refine Eq.trans ?_ (finrank_unit_hom_tensor_dual ℂ (L a) (L a))
    exact (Linear.homCongr ℂ u (Iso.refl (L a ⊗ L a))).finrank_eq
  -- dimensions: the equation of a product
  have hmul : ∀ a b, labelDim a * labelDim b = ∑ l, (n a b l : ℝ) * labelDim l := fun a b => by
    have h := hL.FPdim_mul a b
    simp only [hdim] at h
    exact h
  have hzero : ∀ {a b c}, ¬ (IsSpinorial c ↔ ¬ (IsSpinorial a ↔ IsSpinorial b)) → n a b c = 0 :=
    fun {a b c} h => not_not.1 fun h0 => h (hpar a b c h0)
  have hZinv : IsInvertible (L Z) :=
    (FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ (L Z)).2 (hdim Z)
  have hsZ : ∀ a, Simple (L Z ⊗ L a) := fun a => hZinv.simple_tensor_left ℂ (L a)
  -- a product with `Z` is a single labelled object
  have hZ : ∀ a, ∃ b, ∀ l, n Z a l = if l = b then 1 else 0 := fun a => by
    have := hsZ a
    obtain ⟨b, ⟨e⟩⟩ := hL.exists_iso (L Z ⊗ L a)
    refine ⟨b, fun l => ?_⟩
    refine ((Linear.homCongr ℂ (Iso.refl (L l)) e).finrank_eq).trans ?_
    by_cases hlb : l = b
    · subst hlb
      rw [if_pos rfl]
      exact finrank_endomorphism_simple_eq_one ℂ (L l)
    · rw [if_neg hlb]
      exact finrank_hom_simple_simple_eq_zero_of_not_iso ℂ fun f => hlb (hL.eq_of_iso f)
  have hY0 : ∀ i hi a b, IsSpinorial a → ¬ IsSpinorial b → n a b (Y i hi) = 0 := fun i hi a b ha hb =>
    hzero (by simp [ha, hb])
  -- `Z ⊗ Z`
  have hZZ : ∀ l, n Z Z l = if l = one then 1 else 0 := by
    obtain ⟨b, hb⟩ := hZ Z
    have h := hone Z
    rw [hb] at h
    by_cases hbo : one = b
    · subst hbo
      exact hb
    · rw [if_neg hbo] at h
      exact absurd h (by omega)
  -- the square of `X 0` is even: four kinds of summands
  have hXX : ∀ a : Fin 2, n (X 0) (X 0) (X a) = 0 := fun a => hzero (by simp)
  have hX0 : 1 + (n (X 0) (X 0) Z + 2 *
      ∑ i : Fin ((N - 1) / 2), n (X 0) (X 0) (Y (i + 1) ⟨by omega, by omega⟩)) = N := by
    have h := hmul (X 0) (X 0)
    rw [sum_label_eq_sum_fin, hone, hXX, hXX] at h
    simp only [labelDim, Real.mul_self_sqrt (Nat.cast_nonneg N), Nat.cast_zero, zero_mul,
      zero_add, mul_one, Nat.cast_one, ← Finset.sum_mul] at h
    have h' : ((1 + (n (X 0) (X 0) Z + 2 *
        ∑ i : Fin ((N - 1) / 2), n (X 0) (X 0) (Y (i + 1) ⟨by omega, by omega⟩)) : ℕ) : ℝ) =
        (N : ℝ) := by
      push_cast
      rw [h]
      ring
    exact_mod_cast h'
  have hZX : ∀ l, n Z (X 0) l = if l = X 1 then 1 else 0 := by
    obtain ⟨b, hb⟩ := hZ (X 0)
    have hodd : IsSpinorial b := by
      by_contra hb'
      have h0 : n Z (X 0) b = 0 := hzero (by simp [hb'])
      rw [hb, if_pos rfl] at h0
      omega
    cases b with
    | one => exact absurd hodd (by simp)
    | Z => exact absurd hodd (by simp)
    | Y i hi => exact absurd hodd (by simp)
    | X a =>
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · have h1 : n (X 0) (X 0) Z = 1 := by
          rw [hswap, hb, if_pos rfl]
        obtain ⟨r, hr⟩ := hN
        rw [h1] at hX0
        omega
      · exact hb
  have hXXZ : n (X 0) (X 0) Z = 0 := by
    rw [hswap, hZX, if_neg (by simp)]
  have hX01Z : n (X 0) (X 1) Z = 1 := by
    rw [hcomm, hswap, hZX, if_pos rfl]
  -- the squares of the `Y i`
  have hYY : ∀ i hi, n (Y i hi) (Y i hi) Z = 1 ∧
      ∑ j : Fin ((N - 1) / 2), n (Y i hi) (Y i hi) (Y (j + 1) ⟨by omega, by omega⟩) = 1 := by
    intro i hi
    have hX : ∀ a : Fin 2, n (Y i hi) (Y i hi) (X a) = 0 := fun a => hzero (by simp)
    have h := hmul (Y i hi) (Y i hi)
    rw [sum_label_eq_sum_fin, hone, hX, hX] at h
    simp only [labelDim, Nat.cast_zero, zero_mul, zero_add, mul_one, Nat.cast_one,
      ← Finset.sum_mul] at h
    have h' : ((1 + (n (Y i hi) (Y i hi) Z + 2 * ∑ j : Fin ((N - 1) / 2),
        n (Y i hi) (Y i hi) (Y (j + 1) ⟨by omega, by omega⟩)) : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h4 := Nat.cast_injective h'
    have hle : n (Y i hi) (Y i hi) Z ≤ 1 := by
      obtain ⟨b, hb⟩ := hZ (Y i hi)
      rw [hswap, hb]
      split <;> omega
    omega
  have hZY : ∀ i hi l, n Z (Y i hi) l = if l = Y i hi then 1 else 0 := fun i hi => by
    obtain ⟨b, hb⟩ := hZ (Y i hi)
    have h := (hYY i hi).1
    rw [hswap, hb] at h
    by_cases hby : Y i hi = b
    · subst hby
      exact hb
    · rw [if_neg hby] at h
      exact absurd h (by omega)
  obtain ⟨eZX⟩ := hL.nonempty_tensor_iso Z (X 0) (X 1) hZX
  have hXY : ∀ i hi, n (X 0) (Y i hi) (X 0) = 1 ∧ n (X 0) (Y i hi) (X 1) = 1 := by
    intro i hi
    obtain ⟨eY⟩ := hL.nonempty_tensor_iso Z (Y i hi) (Y i hi) (hZY i hi)
    let f : L Z ⊗ (L (X 0) ⊗ L (Y i hi)) ≅ L (X 0) ⊗ L (Y i hi) :=
      (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ (L Z) (L (X 0))) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ eY
    have heq : n (X 0) (Y i hi) (X 0) = n (X 0) (Y i hi) (X 1) := by
      obtain ⟨Z', p, hε, hη⟩ := hZinv
      exact (finrank_tensorLeft_hom ℂ (L Z) Z' (L (X 0)) (L (X 0) ⊗ L (Y i hi))).symm.trans
        (Linear.homCongr ℂ eZX f).finrank_eq
    have hev : ∀ j hj, n (X 0) (Y i hi) (Y j hj) = 0 := fun j hj =>
      hY0 j hj _ _ trivial not_false
    have h1 : n (X 0) (Y i hi) one = 0 := hzero (by simp)
    have h2 : n (X 0) (Y i hi) Z = 0 := hzero (by simp)
    have h := hmul (X 0) (Y i hi)
    rw [sum_label_eq_sum_fin, h1, h2] at h
    simp only [hev, labelDim, Nat.cast_zero, zero_mul, zero_add, Finset.sum_const_zero,
      add_zero] at h
    have hN0 : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by
      have := hN.pos
      exact_mod_cast this)
    have h' : ((n (X 0) (Y i hi) (X 0) + n (X 0) (Y i hi) (X 1) : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have h2' := Nat.cast_injective h'
    omega
  refine ⟨hL.nonempty_tensor_iso Z Z one hZZ, ⟨eZX⟩,
    fun i hi => hL.nonempty_tensor_iso Z (Y i hi) (Y i hi) (hZY i hi), hone _, hXXZ, hX01Z,
    fun i hi => ?_, fun i hi => (hXY i hi).2, fun i hi => hone _, fun i hi => ?_⟩
  · have h := (hXY i hi).1
    rw [hcomm, hswap, hcomm] at h
    exact h
  · have hX : ∀ a : Fin 2, n (Y i hi) (Y i hi) (X a) = 0 := fun a => hzero (by simp)
    change ∑ l, n (Y i hi) (Y i hi) l ^ 2 = 3
    rw [sum_label_eq_sum_fin, hone, (hYY i hi).1, hX, hX]
    have hsq : ∀ j : Fin ((N - 1) / 2),
        n (Y i hi) (Y i hi) (Y (j + 1) ⟨by omega, by omega⟩) ^ 2 =
          n (Y i hi) (Y i hi) (Y (j + 1) ⟨by omega, by omega⟩) := fun j => by
      have hle := Finset.single_le_sum (fun l _ => Nat.zero_le
        (n (Y i hi) (Y i hi) (Y (l.val + 1) ⟨by omega, by omega⟩))) (Finset.mem_univ j)
      rw [(hYY i hi).2] at hle
      interval_cases n (Y i hi) (Y i hi) (Y (j + 1) ⟨by omega, by omega⟩) <;> simp
    simp only [hsq, (hYY i hi).2]
    norm_num

/-- A braided fusion category over `ℂ` whose simple objects have the dimensions, the parity and
the self-duality of those of `SO(N)₂`, `N > 1` odd, has property F. -/
theorem hasPropertyF_of_dimensions (N : ℕ) (hN1 : 1 < N) (hN : Odd N) (L : Label N hN → C)
    (hunit : Nonempty (L one ≅ 𝟙_ C)) (hsimple : ∀ a, Simple (L a))
    (hinj : ∀ a b, Nonempty (L a ≅ L b) → a = b)
    (hall : ∀ S : C, Simple S → ∃ a, Nonempty (S ≅ L a))
    (hdual : ∀ a, Nonempty (ExactPairing (L a) (L a)))
    (hdim : ∀ a, FPdim (L a) = labelDim a)
    (hpar : ∀ a b c, TensorCat.fusionCoeff ℂ (L a) (L b) (L c) ≠ 0 → (IsSpinorial c ↔ ¬ (IsSpinorial a ↔ IsSpinorial b))) :
    PropertyF.HasPropertyF ℂ C := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun A B : C => IsLocallyFinite.finite_hom (k := ℂ) A B
  have hL : RealisesFusionRules ℂ (fun a b c => TensorCat.fusionCoeff ℂ (L a) (L b) (L c)) L :=
    ⟨hunit, hsimple, hinj, hall, fun _ _ _ => rfl⟩
  obtain ⟨⟨ι₀⟩, ⟨eZX⟩, hZY, hXX1, hXXZ, hX01Z, hXXY, hXY1, hYY1, hYY3⟩ :=
    fusion_of_dimensions L hL hdual hdim hpar
  obtain ⟨u⟩ := hunit
  have hr : 0 < (N - 1) / 2 := by
    obtain ⟨r, rfl⟩ := hN
    omega
  have h1 : IsIndex N 1 := ⟨le_rfl, hr⟩
  have hsZ := hsimple Z
  have hsX := hsimple (X 0)
  have hsY := hsimple (Y 1 h1)
  have hz : ∀ a, Simple (L Z ⊗ L a) := fun a =>
    ((FrobeniusPerron.isInvertible_iff_FPdim_eq_one ℂ (L Z)).2 (hdim Z)).simple_tensor_left ℂ (L a)
  obtain ⟨μ, hμ, hμ1, hmul⟩ := hL.exists_doubleBraiding_eq_smul Z hz
  have hμX : μ (X 0) * μ (X 0) = 1 := by
    rw [← hmul (X 0) (X 0) one (by rw [hXX1]; exact one_ne_zero)]
    exact hμ1
  have hμY : ∀ i hi, μ (Y i hi) = 1 := fun i hi => by
    rw [hmul (X 0) (X 0) (Y i hi) (by rw [hXXY]; exact one_ne_zero), hμX]
  have hμZ : μ Z = 1 := by
    obtain ⟨e⟩ := hZY 1 h1
    have h := hmul Z (Y 1 h1) (Y 1 h1) (fun h0 => by
      have h2 := (Linear.homCongr ℂ (Iso.refl (L (Y 1 h1))) e).finrank_eq
      rw [finrank_endomorphism_simple_eq_one ℂ (L (Y 1 h1))] at h2
      exact one_ne_zero (h2.symm.trans h0))
    rw [hμY, mul_one] at h
    exact h.symm
  have hZZ : (β_ (L Z) (L Z)).hom ≫ (β_ (L Z) (L Z)).hom = 𝟙 (L Z ⊗ L Z) := by
    rw [hμ, hμZ, one_smul]
  have hZY1 : (β_ (L Z) (L (Y 1 h1))).hom ≫ (β_ (L (Y 1 h1)) (L Z)).hom =
      𝟙 (L Z ⊗ L (Y 1 h1)) := by
    rw [hμ, hμY, one_smul]
  obtain ⟨hb1, hb2⟩ := braiding_self_eq_id_of_fixed ℂ (L Z) (L (Y 1 h1)) (ι₀ ≪≫ u)
    (hZY 1 h1).some hZZ hZY1
  let b : Boson C := ⟨L Z, ι₀ ≪≫ u, hb1, hb2⟩
  have hb : ∀ f : 𝟙_ C ⟶ b.Z, f = 0 := fun f => by
    have h0 := hL.finrank_hom one Z
    rw [if_neg (by simp)] at h0
    have := (Module.finrank_zero_iff (R := ℂ)).1 h0
    rw [← cancel_epi u.hom, Subsingleton.elim (u.hom ≫ f) 0, comp_zero]
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤˣ →* ℂ, χ (-1) = μ (X 0) := by
    rcases mul_self_eq_one_iff.1 hμX with h | h
    · exact ⟨1, by rw [MonoidHom.one_apply, h]⟩
    · exact ⟨(Int.castRingHom ℂ).toMonoidHom.comp (Units.coeHom ℤ), by simp [h]⟩
  have hmon : (β_ b.Z (L (X 0))).hom ≫ (β_ (L (X 0)) b.Z).hom =
      χ (-1) • 𝟙 (b.Z ⊗ L (X 0)) := by rw [hχ]; exact hμ (X 0)
  -- the decomposition of the square of `X`
  let lab : Option (Fin ((N - 1) / 2)) → Label N hN :=
    fun x => x.elim one fun i => Y (i + 1) ⟨by omega, by omega⟩
  have hlab : Function.Injective lab := by
    rintro (_ | x) (_ | y) hxy
    · rfl
    · simp [lab] at hxy
    · simp [lab] at hxy
    · simp only [lab, Option.elim_some, Label.Y.injEq, add_left_inj, Fin.val_inj] at hxy
      rw [hxy]
  obtain ⟨B, ⟨hB⟩, ⟨e⟩⟩ := hL.exists_bicone_of_injective (X 0) (X 0) lab hlab
    (by rintro (_ | x) <;> first | exact hXX1 | exact hXXY _ _)
    (fun l hl => by
      cases l with
      | one => exact ⟨none, rfl⟩
      | Z => exact absurd hXXZ hl
      | X a => exact absurd (hpar _ _ _ hl) (by simp)
      | Y i hi =>
        refine ⟨some ⟨i - 1, by have := hi.1; have := hi.2; omega⟩, ?_⟩
        have := hi.1
        simp only [lab, Option.elim_some, Label.Y.injEq]
        omega)
  obtain ⟨u'⟩ : Nonempty (L (lab none) ≅ 𝟙_ C) := ⟨u⟩
  have hsum : (e.hom ≫ B.π none ≫ u'.hom) ≫ (u'.inv ≫ B.ι none ≫ e.inv) +
      ∑ i, (e.hom ≫ B.π (some i)) ≫ (B.ι (some i) ≫ e.inv) = 𝟙 (L (X 0) ⊗ L (X 0)) := by
    calc _ = e.hom ≫ (∑ x, B.π x ≫ B.ι x) ≫ e.inv := by
          simp [Fintype.sum_option, Preadditive.comp_sum, Preadditive.sum_comp,
            Preadditive.comp_add, Preadditive.add_comp]
      _ = _ := by rw [IsBilimit.total hB, Category.id_comp, e.hom_inv_id]
  have hq₀ : u'.inv ≫ B.ι none ≫ e.inv ≠ 0 := fun h0 => by
    have := hL.simple_unit
    have h2 : (u'.inv ≫ B.ι none ≫ e.inv) ≫ e.hom ≫ B.π none ≫ u'.hom = 𝟙 (𝟙_ C) := by simp
    rw [h0, zero_comp] at h2
    exact id_nonzero (𝟙_ C) h2.symm
  have hfin : ∀ n, (Set.range (BraidRep.rep (hat χ (L (X 0))) n)).Finite := fun n =>
    finite_range_rep_hat two_ne_zero b hb χ (L (X 0)) hmon (fun i => L (lab (some i)))
      (fun i => hsimple _) (fun i => ⟨β_ _ _ ≪≫ (hZY _ _).some⟩)
      (fun i => ((Linear.homCongr ℂ u (Iso.refl _)).finrank_eq.symm).trans (hYY1 _ _))
      (fun i => ((hL.finrank_end_tensor _ _).trans (hYY3 _ _)).le) _ _ _ _ hsum n
  have hscal := fun n => exists_finiteIndex_smul_of_finite_range_hat χ (L (X 0))
    (Simple.not_isZero _) n (hfin n)
  refine hasPropertyF_of_generator (L (X 0))
    (finite_range_rep_of_scalar (L (X 0)) hscal _ hq₀) fun S hS => ?_
  -- the powers of `X` contain every simple object
  have hstep : ∀ b' c, TensorCat.fusionCoeff ℂ (L (X 0)) (L b') (L c) ≠ 0 →
      (∃ a : ℕ, Nonempty (Retract (L b') (BraidRep.tensorPow (L (X 0)) a))) →
      ∃ a : ℕ, Nonempty (Retract (L c) (BraidRep.tensorPow (L (X 0)) a)) := by
    rintro b' c hc ⟨a, ⟨r⟩⟩
    obtain ⟨s⟩ := hL.nonempty_retract_tensor (i := X 0) (j := b') (l := c) hc
    exact ⟨a + 1, ⟨s.trans (r.map (tensorLeft (L (X 0))))⟩⟩
  have h0 : ∃ a : ℕ, Nonempty (Retract (L one) (BraidRep.tensorPow (L (X 0)) a)) :=
    ⟨0, ⟨Retract.ofIso u⟩⟩
  have hX0 := hstep one (X 0) (fun h => by
    have h2 := (Linear.homCongr ℂ (Iso.refl (L (X 0)))
      (whiskerLeftIso (L (X 0)) u ≪≫ ρ_ (L (X 0)))).finrank_eq
    rw [finrank_endomorphism_simple_eq_one ℂ (L (X 0))] at h2
    exact one_ne_zero (h2.symm.trans h)) h0
  have hY : ∀ i hi, ∃ a : ℕ, Nonempty (Retract (L (Y i hi)) (BraidRep.tensorPow (L (X 0)) a)) :=
    fun i hi => hstep (X 0) (Y i hi) (by rw [hXXY]; exact one_ne_zero) hX0
  have hX1 := hstep (Y 1 h1) (X 1) (by rw [hXY1]; exact one_ne_zero) (hY 1 h1)
  have hZr := hstep (X 1) Z (by rw [hX01Z]; exact one_ne_zero) hX1
  obtain ⟨l, ⟨f⟩⟩ := hall S hS
  have hl : ∃ a : ℕ, Nonempty (Retract (L l) (BraidRep.tensorPow (L (X 0)) a)) := by
    cases l with
    | one => exact h0
    | Z => exact hZr
    | Y i hi => exact hY i hi
    | X a => rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> assumption
  obtain ⟨a, ⟨r⟩⟩ := hl
  exact ⟨a, ⟨(Retract.ofIso f).trans r⟩⟩

end Metaplectic
