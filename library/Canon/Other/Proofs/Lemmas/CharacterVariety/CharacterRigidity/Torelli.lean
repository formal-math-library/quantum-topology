import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.Hyperelliptic
import Canon.Other.Proofs.Lemmas.CharacterVariety.HandlebodyDensity.Density
import Canon.Other.Proofs.Lemmas.GroupTheory.OddPGroupOuter
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.NumberTheory.Basic

/-!
# Finite order and the first homology

An endomorphism of a closed surface group with inner square that is trivial on first homology
modulo three fixes every character: at a representation in the congruence subgroup of level three
of `SL(2, ℤ)` the traces agree modulo every power of three, and these representations are dense.
So an endomorphism of genus two with inner square that is minus one on first homology fixes every
character as well, as does the hyperelliptic one.

## Main results

* `Canon.CharacterVariety.CharacterRigidity.fixesCharacters_of_sq`
* `Canon.CharacterVariety.CharacterRigidity.fixesCharacters_of_negates`
-/

open Matrix Canon.SurfaceWord Canon.CharacterVariety.HandlebodyDensity
open scoped MatrixGroups

namespace Canon.CharacterVariety.CharacterRigidity

variable {g : ℕ}

/-- Reduction modulo three on `SL₂`. -/
abbrev modThree : SL(2, ℤ) →* SL(2, ZMod 3) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))

/-- The upper elementary matrix. -/
def upperShear {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

/-- The lower elementary matrix. -/
def lowerShear {R : Type*} [CommRing R] (a : R) : SL(2, R) :=
  ⟨!![1, 0; a, 1], by simp [det_fin_two]⟩

lemma coe_upperShear {R : Type*} [CommRing R] (a : R) : (upperShear a).1 = !![1, a; 0, 1] := rfl

lemma coe_lowerShear {R : Type*} [CommRing R] (a : R) : (lowerShear a).1 = !![1, 0; a, 1] := rfl

/-- The product of four elementary matrices. -/
def elementaryProduct {R : Type*} [CommRing R] (a : Fin 4 → R) : SL(2, R) :=
  upperShear (a 0) * lowerShear (a 1) * upperShear (a 2) * lowerShear (a 3)

lemma map_elementaryProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin 4 → R) :
    Matrix.SpecialLinearGroup.map f (elementaryProduct a) = elementaryProduct (f ∘ a) := by
  have hu : ∀ x, Matrix.SpecialLinearGroup.map f (upperShear x) = upperShear (f x) := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.map_apply_coe, coe_upperShear]
  have hl : ∀ x, Matrix.SpecialLinearGroup.map f (lowerShear x) = lowerShear (f x) := fun x => by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.map_apply_coe, coe_lowerShear]
  simp only [elementaryProduct, map_mul, hu, hl, Function.comp_apply]

lemma elementaryProduct_zero {R : Type*} [CommRing R] :
    elementaryProduct (0 : Fin 4 → R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [elementaryProduct, mul_entry, coe_upperShear, coe_lowerShear]

/-- Every element of `SL(2, ℂ)` is a product of four elementary matrices. -/
lemma exists_elementaryProduct_eq (A : SL(2, ℂ)) : ∃ a, elementaryProduct a = A := by
  have hfst : ∀ B : SL(2, ℂ), B.1 1 0 ≠ 0 → upperShear ((B.1 0 0 - 1) / B.1 1 0) *
      lowerShear (B.1 1 0) * upperShear ((B.1 1 1 - 1) / B.1 1 0) = B := fun B hB => by
    have := det_eq B
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_entry, coe_upperShear, coe_lowerShear] <;>
      field_simp <;> grind
  obtain ⟨B, d, hB, rfl⟩ : ∃ (B : SL(2, ℂ)) (d : ℂ), B.1 1 0 ≠ 0 ∧ B * lowerShear d = A := by
    by_cases h : A.1 1 0 = 0
    · refine ⟨A * lowerShear 1, -1, ?_, ?_⟩
      · have := det_eq A
        rw [h, mul_zero, sub_zero] at this
        simp [mul_entry, coe_lowerShear, h, right_ne_zero_of_mul_eq_one this]
      · rw [mul_assoc, mul_eq_left]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mul_entry, coe_lowerShear]
    · refine ⟨A, 0, h, mul_eq_left.2 ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coe_lowerShear]
  exact ⟨![(B.1 0 0 - 1) / B.1 1 0, B.1 1 0, (B.1 1 1 - 1) / B.1 1 0, d],
    congrArg (· * lowerShear d) (hfst B hB)⟩

/-- The twisted handlebody representation whose loops are products of four elementary
matrices. -/
noncomputable def shearRepresentation {R : Type*} [CommRing R] {L : List Twist}
    (hL : ∀ τ ∈ L, τ.Valid g) (u : Fin g × Fin 4 → R) : SurfaceGroup g →* SL(2, R) :=
  representationOfTuple
    (Twist.seq g L (Tuple.handlebody fun n =>
      if hn : n < g then elementaryProduct fun i => u (⟨n, hn⟩, i) else 1))
    (relation_seq hL (Tuple.relation_handlebody g _))

lemma map_shearRepresentation {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    {L : List Twist} (hL : ∀ τ ∈ L, τ.Valid g) (u : Fin g × Fin 4 → R) :
    (Matrix.SpecialLinearGroup.map e).comp (shearRepresentation hL u) =
      shearRepresentation hL (e ∘ u) := by
  refine PresentedGroup.ext fun x => ?_
  simp only [shearRepresentation, representationOfTuple, MonoidHom.comp_apply,
    PresentedGroup.toGroup.of]
  rw [show Tuple.handlebody (fun n =>
      if hn : n < g then elementaryProduct fun i => (e ∘ u) (⟨n, hn⟩, i) else 1) =
    (Tuple.handlebody fun n => if hn : n < g then elementaryProduct fun i => u (⟨n, hn⟩, i)
      else 1).map (Matrix.SpecialLinearGroup.map e) from ?_, Twist.seq_map, Tuple.standard_map]
  · rfl
  · simp only [Tuple.handlebody, Tuple.map]
    congr 1
    · funext n
      simp only [Function.comp_apply]
      split_ifs
      · exact (map_elementaryProduct e _).symm
      · exact (map_one _).symm
    · funext n; exact (map_one _).symm

lemma shearRepresentation_zero {R : Type*} [CommRing R] {L : List Twist}
    (hL : ∀ τ ∈ L, τ.Valid g) :
    shearRepresentation hL (0 : Fin g × Fin 4 → R) = 1 := by
  refine PresentedGroup.ext fun x => ?_
  simp only [shearRepresentation, representationOfTuple, PresentedGroup.toGroup.of,
    MonoidHom.one_apply]
  rw [show Tuple.handlebody (fun n =>
      if hn : n < g then elementaryProduct fun i => (0 : Fin g × Fin 4 → R) (⟨n, hn⟩, i)
      else 1) =
    (Tuple.handlebody fun _ : ℕ => (1 : SL(2, R))).map (1 : SL(2, R) →* SL(2, R)) from ?_,
    Twist.seq_map, Tuple.standard_map]
  · rfl
  · simp only [Tuple.handlebody, Tuple.map]
    congr 1
    funext n
    simp only [Function.comp_apply, MonoidHom.one_apply]
    split_ifs
    · exact elementaryProduct_zero
    · rfl

/-- A function on the representations of a surface group of genus at least two that vanishes at
the representations in the congruence subgroup of level three of `SL(2, ℤ)` is zero. -/
theorem eq_zero_of_forall_modThree (hg : 2 ≤ g) (f : SurfaceRing g)
    (h : ∀ σ : SurfaceGroup g →* SL(2, ℤ), (∀ x, modThree (σ x) = 1) →
      evalRepresentation ((Matrix.SpecialLinearGroup.map (algebraMap ℤ ℂ)).comp σ) f = 0) :
    f = 0 := by
  refine eq_zero_of_forall_twisted_handlebody hg f fun X L hL ρ hρ => ?_
  let F : MvPolynomial (Fin g × Fin 4) ℂ :=
    evalRepresentation (shearRepresentation hL MvPolynomial.X) f
  have hF : ∀ a : Fin g × Fin 4 → ℂ,
      MvPolynomial.eval a F = evalRepresentation (shearRepresentation hL a) f := by
    intro a
    rw [← MvPolynomial.aeval_eq_eval]
    refine DFunLike.congr_fun (?_ : (MvPolynomial.aeval a).comp
      (evalRepresentation (shearRepresentation hL MvPolynomial.X)) = _) f
    refine map_universalRepresentation_injective fun w => ?_
    rw [map_comp_apply, map_evalRepresentation, map_evalRepresentation, ← MonoidHom.comp_apply,
      map_shearRepresentation]
    congr 2
    funext x
    simp
  have hF0 : F = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun n : ℤ => (3 * n : ℂ))
      (fun _ => Set.infinite_range_of_injective fun m n hmn => by simpa using hmn) fun a ha => ?_
    choose n hn using fun x => ha x (Set.mem_univ x)
    rw [map_zero, hF]
    have ha' : a = algebraMap ℤ ℂ ∘ fun x => 3 * n x := funext fun x => by simp [← hn x]
    rw [ha', ← map_shearRepresentation]
    refine h _ fun x => ?_
    have h0 : (Int.castRingHom (ZMod 3)) ∘ (fun x => 3 * n x) = 0 := funext fun x => by
      simp only [Function.comp_apply, map_mul, Pi.zero_apply]
      exact mul_eq_zero_of_left (show ((3 : ℤ) : ZMod 3) = 0 from rfl) _
    show (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))).comp
      (shearRepresentation hL _) x = 1
    rw [map_shearRepresentation, h0, shearRepresentation_zero, MonoidHom.one_apply]
  choose a ha using fun n => exists_elementaryProduct_eq (X n)
  have hX : ρ = shearRepresentation hL fun x : Fin g × Fin 4 => a x.1 x.2 := by
    refine PresentedGroup.ext fun x => ?_
    rw [hρ]
    simp only [shearRepresentation, representationOfTuple, PresentedGroup.toGroup.of]
    have e := Twist.seq_congr hL (P := Tuple.handlebody X) (P' := Tuple.handlebody fun n =>
        if hn : n < g then elementaryProduct fun i => a (⟨n, hn⟩ : Fin g) i else 1)
      (fun i hi => by simp [Tuple.handlebody, hi, ha]) fun i _ => rfl
    exact congrFun (Tuple.standard_congr e.1 e.2) x
  rw [hX, ← hF, hF0, map_zero]

/-- The kernel of reduction modulo three on `SL(2, ℤ/3ⁿ⁺¹)` is a three-group. -/
lemma isPGroup_ker_castHom (n : ℕ) :
    IsPGroup 3 (Matrix.SpecialLinearGroup.map (n := Fin 2)
      (ZMod.castHom (dvd_pow_self 3 n.succ_ne_zero) (ZMod 3))).ker := by
  intro M
  refine ⟨n, Subtype.ext (Subtype.ext ?_)⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (n + 1))), M.1.1 = 1 + 3 • Y := by
    have hk : ∀ i j, ∃ y : ZMod (3 ^ (n + 1)),
        M.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) _) i j = 3 * y := fun i j => by
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective
        (M.1.1 i j - (1 : Matrix (Fin 2) (Fin 2) _) i j)
      have h0 : ((z : ℤ) : ZMod 3) = 0 := by
        rw [← map_intCast (ZMod.castHom (dvd_pow_self 3 n.succ_ne_zero) (ZMod 3)), hz, map_sub,
          sub_eq_zero]
        have e := congrArg (fun A : SL(2, ZMod 3) => A.1 i j) (MonoidHom.mem_ker.1 M.2)
        simp [Matrix.one_apply] at e ⊢
        rw [e]
      obtain ⟨w, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z 3).1 h0
      exact ⟨w, by rw [← hz]; push_cast; rfl⟩
    choose y hy using hk
    refine ⟨Matrix.of y, ?_⟩
    ext i j
    have := hy i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]
    rw [nsmul_eq_mul]
    push_cast
    linear_combination this
  obtain ⟨q, hq⟩ := dvd_sub_pow_of_dvd_sub (R := Polynomial ℤ) (p := 3)
    (a := 1 + 3 * Polynomial.X) (b := 1) ⟨Polynomial.X, by ring⟩ n
  have hq' := congrArg (Polynomial.aeval Y) hq
  have h3 : (((3 : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (3 ^ (n + 1)))) ^ (n + 1)) = 0 := by
    rw [← Nat.cast_pow, ← map_natCast (Matrix.scalar (Fin 2)), ZMod.natCast_self, map_zero]
  rw [Nat.cast_ofNat] at h3
  simp only [map_sub, map_pow, map_add, map_one, map_mul, one_pow, Polynomial.aeval_X,
    map_ofNat, Nat.cast_ofNat, h3, zero_mul, sub_eq_zero] at hq'
  rw [SubgroupClass.coe_pow, Matrix.SpecialLinearGroup.coe_pow, hY, nsmul_eq_mul, Nat.cast_ofNat,
    hq']
  rfl

/-- An endomorphism of a closed surface group of genus at least two with inner square that is
trivial on first homology modulo three fixes every character. -/
theorem fixesCharacters_of_sq (hg : 2 ≤ g) {α : SurfaceGroup g →* SurfaceGroup g}
    {v : SurfaceGroup g} (hv : ∀ x, α (α x) = v * x * v⁻¹)
    (hα : ∀ f : SurfaceGroup g →* Multiplicative (ZMod 3), f.comp α = f) :
    FixesCharacters α := by
  have hint : ∀ σ : SurfaceGroup g →* SL(2, ℤ), (∀ x, modThree (σ x) = 1) →
      ∀ w, sTr (σ (α w)) = sTr (σ w) := by
    intro σ hσ w
    suffices ∀ n : ℕ, (3 : ℤ) ^ (n + 1) ∣ sTr (σ (α w)) - sTr (σ w) by
      rw [← sub_eq_zero]
      refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (this (sTr (σ (α w)) - sTr (σ w)).natAbs) ?_
      rw [Int.natAbs_pow]
      exact (Nat.lt_pow_self (by norm_num)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
    intro n
    let r : SL(2, ℤ) →* SL(2, ZMod (3 ^ (n + 1))) :=
      Matrix.SpecialLinearGroup.map (Int.castRingHom _)
    let q := (r.comp σ).codRestrict (Matrix.SpecialLinearGroup.map (n := Fin 2)
      (ZMod.castHom (dvd_pow_self 3 n.succ_ne_zero) (ZMod 3))).ker fun x => by
        rw [MonoidHom.mem_ker, ← hσ x]
        ext i j
        simp [r]
    have : Finite (SurfaceGroup g →* (Matrix.SpecialLinearGroup.map (n := Fin 2)
        (ZMod.castHom (dvd_pow_self 3 n.succ_ne_zero) (ZMod 3))).ker) :=
      Finite.of_injective (fun f x => f (PresentedGroup.of x)) fun f f' h =>
        PresentedGroup.ext (congrFun h)
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨c, hc⟩ := OddPGroup.exists_conj_comp_of_sq (isPGroup_ker_castHom n) (by norm_num)
      hv hα q
    have := congrArg (fun A => sTr A.1) (hc w)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, sTr_conj] at this
    simp only [q, MonoidHom.codRestrict_apply, MonoidHom.comp_apply, r, sTr_map] at this
    have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
    exact_mod_cast h'
  intro σ w
  let f : SurfaceRing g :=
    sTr (universalRepresentation _ (α w)) - sTr (universalRepresentation _ w)
  have he : ∀ τ : SurfaceGroup g →* SL(2, ℂ),
      evalRepresentation τ f = sTr (τ (α w)) - sTr (τ w) := fun τ => by
    conv_rhs => rw [← map_evalRepresentation τ, ← map_evalRepresentation τ, sTr_map, sTr_map]
    exact map_sub _ _ _
  have hf : f = 0 := eq_zero_of_forall_modThree hg f fun τ hτ => by
    rw [he, MonoidHom.comp_apply, MonoidHom.comp_apply, sTr_map, sTr_map, hint τ hτ, sub_self]
  have := he σ
  rwa [hf, map_zero, eq_comm, sub_eq_zero] at this

/-- The hyperelliptic endomorphism is minus one on first homology. -/
lemma comp_hyperelliptic {A : Type*} [CommGroup A] (f : SurfaceGroup 2 →* A) (x : SurfaceGroup 2) :
    f (hyperelliptic x) = (f x)⁻¹ :=
  DFunLike.congr_fun (PresentedGroup.ext fun p => by
    rw [MonoidHom.comp_apply, hyperelliptic_of, hyperellipticImage, map_mul, map_mul, map_inv,
      map_inv, mul_inv_cancel_comm]
    rfl : f.comp hyperelliptic = f⁻¹) x

/-- An endomorphism of the group of genus two with inner square that is minus one on first
homology modulo three fixes every character, and it is not inner. -/
theorem fixesCharacters_of_negates {θ : SurfaceGroup 2 →* SurfaceGroup 2}
    {v : SurfaceGroup 2} (hv : ∀ x, θ (θ x) = v * x * v⁻¹)
    (hθ : ∀ (f : SurfaceGroup 2 →* Multiplicative (ZMod 3)) (x), f (θ x) = (f x)⁻¹) :
    FixesCharacters θ ∧ ¬ ∃ u, ∀ x, θ x = u * x * u⁻¹ := by
  obtain ⟨f, x₀, hx₀⟩ : ∃ (f : SurfaceGroup 2 →* Multiplicative (ZMod 3)) (x : SurfaceGroup 2),
      f x ≠ (f x)⁻¹ := by
    refine ⟨PresentedGroup.toGroup (f := fun p : Fin 2 × Fin 2 =>
      Multiplicative.ofAdd (if p = (0, 0) then 1 else 0 : ZMod 3)) fun r hr => ?_,
      .of (0, 0), ?_⟩
    · rw [Set.mem_singleton_iff.1 hr, orientableWord_two]
      simp [map_commutatorElement]
    · rw [PresentedGroup.toGroup.of]
      decide
  set h := hyperelliptic
  have hh := fixesCharacters_hyperelliptic
  have h₁ : FixesCharacters ((θ.comp h).comp θ) := fun σ w => by
    have := hh (σ.comp θ) (θ w)
    simp only [MonoidHom.comp_apply] at this ⊢
    rw [this, hv, map_mul, map_mul, map_inv, sTr_conj]
  have h₂ : FixesCharacters (h.comp h) := fun σ w => (hh σ (h w)).trans (hh σ w)
  obtain ⟨a, ha⟩ : ∃ a, ∀ x, θ (h (θ x)) = a * h x * a⁻¹ := by
    rcases exists_conj_of_fixesCharacters le_rfl h₁ with ⟨a, ha⟩ | ⟨-, a, ha⟩
    · refine absurd ?_ hx₀
      have := congrArg f (ha x₀)
      simpa [h, hθ, comp_hyperelliptic] using this.symm
    · exact ⟨a, DFunLike.congr_fun (PresentedGroup.ext fun p => by simpa [h] using ha p :
        (θ.comp h).comp θ = (MulAut.conj a).toMonoidHom.comp h)⟩
  obtain ⟨b, hb⟩ : ∃ b, ∀ x, h (h x) = b * x * b⁻¹ := by
    rcases exists_conj_of_fixesCharacters le_rfl h₂ with hb | ⟨-, b, hb⟩
    · exact hb
    · refine absurd ?_ hx₀
      have e : h.comp h = (MulAut.conj b).toMonoidHom.comp h :=
        PresentedGroup.ext fun p => by simpa [h] using hb p
      have := congrArg f (DFunLike.congr_fun e x₀)
      simpa [h, comp_hyperelliptic] using this
  have ht : FixesCharacters (θ.comp h) := fixesCharacters_of_sq le_rfl
    (v := a * b) (fun x => by simp [MonoidHom.comp_apply, ha, hb, mul_assoc])
    fun f => MonoidHom.ext fun x => by simp [h, hθ, comp_hyperelliptic]
  refine ⟨fun σ w => ?_, fun ⟨u, hu⟩ => hx₀ ?_⟩
  · have e : θ w = θ b⁻¹ * θ.comp h (h w) * θ b := by
      rw [MonoidHom.comp_apply, hb, map_mul, map_mul, map_inv]
      group
    rw [e, map_mul, map_mul, map_inv, map_inv]
    have e2 := sTr_conj (σ (θ b))⁻¹ (σ (θ.comp h (h w)))
    rw [inv_inv] at e2
    rw [e2, ht σ, hh σ]
  · have := congrArg f (hu x₀)
    simpa [hθ] using this.symm

end Canon.CharacterVariety.CharacterRigidity
