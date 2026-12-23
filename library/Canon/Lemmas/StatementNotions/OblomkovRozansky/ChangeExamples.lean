/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorExistence
import Canon.MatrixFactorization.Equivariant.Square

/-!
# Factorizations of zero on a point with changes of generators

On a point with one copy of the Borel subgroup acting trivially, `keepingObject` is a
factorization of zero on three generators with one correction, of top form degree, that keeps the
exterior degree: it sends `θ₀θ₂` to `θ₁θ₂` and `θ₀` to `ε θ₁`.  For one root and `ε = 1` this is
the derivation of `θ₀ ↦ θ₁`, for `ε = 0` no derivation.  `shearingObject` has no correction and
the transvections of `GL₂` move its first generator to the second.

## Main definitions

* `OblomkovRozansky.ChangeExamples.keepingObject`, `OblomkovRozansky.ChangeExamples.shearingObject`.

## Main results

* `OblomkovRozansky.ChangeExamples.exists_scalar_single`: a basis of eigenvectors with these
  characters consists of multiples of the monomials.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky.ChangeExamples

variable {n : ℕ}

/-- A point with one copy of the Borel subgroup of `GL n`, acting trivially. -/
def pointSpace (n : ℕ) : BorelSpace Unit (⊤ : Subalgebra ℂ (Unit → ℂ)) n 1 where
  Point := Unit
  action :=
    { smul := fun _ z => z
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  ring := ⊤
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ ha := snd_mem_prodRing ha

section TopForm

variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem act_top (σ : W →ₗ[ℂ] W) (L : (pointSpace n).Point → W →ₗ[ℂ] W)
    (m : Finset (Root n 1) → (pointSpace n).Point → W) (T : Finset (Root n 1))
    (z : (pointSpace n).Point) :
    (pointSpace n).act σ σ (Forms.single Finset.univ L) m T z =
      if T = Finset.univ then L z (m ∅ z) else 0 := by
  simp only [BorelSpace.act, Forms.mul]
  by_cases hT : T = Finset.univ
  · subst hT
    rw [if_pos rfl, Finset.sum_eq_single Finset.univ (fun U _ hU => by
      simp [Forms.single_apply_ne hU]) fun h => by simp at h]
    simp [Forms.single_apply_self, Forms.shuffle_empty_right]
  · rw [if_neg hT]
    refine Finset.sum_eq_zero fun U hU => ?_
    have h : U ≠ Finset.univ := fun e =>
      hT (Finset.univ_subset_iff.1 (e ▸ Finset.mem_powerset.1 hU))
    simp [Forms.single_apply_ne h]

theorem ce_empty (ρ : Representation ℂ (EquivGroup Unit n 1) W)
    (m : Finset (Root n 1) → (pointSpace n).Point → W) (z : (pointSpace n).Point) :
    (pointSpace n).ce ρ m ∅ z = 0 := by
  simp [BorelSpace.ce, BorelSpace.ceOn, BorelSpace.bracketForm, Forms.ext_apply,
    Finset.sum_apply]

/-- The differential of forms vanishes on top forms. -/
theorem ce_top (ρ : Representation ℂ (EquivGroup Unit n 1) W)
    {m : Finset (Root n 1) → (pointSpace n).Point → W} (hm : ∀ T, T ≠ Finset.univ → m T = 0) :
    (pointSpace n).ce ρ m = 0 := by
  funext T z
  simp only [BorelSpace.ce, BorelSpace.ceOn, Finset.sum_apply, Pi.sub_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h1 : Forms.ext a ((pointSpace n).lieForm ρ a m) T z = 0 := by
    rw [Forms.ext_apply]
    split_ifs with ha
    · have : T.erase a ≠ Finset.univ := fun e =>
        Finset.notMem_erase a T (e ▸ Finset.mem_univ a)
      have h0 : (pointSpace n).lie ρ a (0 : (pointSpace n).Point → W) = 0 := by
        rw [BorelSpace.lie]
        simp only [BorelSpace.mapRep_const_zero]
        exact curveDeriv_const _
      simp [BorelSpace.lieForm, hm _ this, h0]
    · rfl
  have h2 : (pointSpace n).bracketForm a m T z = 0 := by
    simp only [BorelSpace.bracketForm, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Forms.ext_apply, Forms.int]
    split_ifs with h1 h2 h3
    · simp
    · have : insert a ((T.erase _).erase _) ≠ Finset.univ := fun e => by
        have hc := Finset.card_insert_le a ((T.erase (Root.mk a.copy a.row j.1 j.2.1)).erase
          (Root.mk a.copy j.1 a.col j.2.2))
        rw [e, Finset.card_univ, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1] at hc
        have := T.card_le_univ
        have hp := Finset.card_pos.2 ⟨_, h2⟩
        rw [Finset.card_erase_of_mem h1] at hp
        have := Fintype.card_pos_iff.2 ⟨a⟩
        omega
      simp [hm _ this]
    · simp
    · rfl
  rw [h1, h2, sub_zero]

/-- A field of top form degree squares to zero with the differential of forms. -/
theorem total_total_top {ρ : Representation ℂ (EquivGroup Unit n 1) W}
    (hρ : IsRationalRep ⊤ ρ) (σ : W →ₗ[ℂ] W) (L : (pointSpace n).Point → W →ₗ[ℂ] W)
    (hn : Nonempty (Root n 1)) {m : Finset (Root n 1) → (pointSpace n).Point → W}
    (hm : m ∈ (pointSpace n).cochains W) :
    (pointSpace n).totalOp ρ σ (Forms.single Finset.univ L)
      ((pointSpace n).totalOp ρ σ (Forms.single Finset.univ L) m) = 0 := by
  set f := (pointSpace n).act σ σ (Forms.single Finset.univ L)
  have hne : (∅ : Finset (Root n 1)) ≠ Finset.univ := Finset.univ_nonempty.ne_empty.symm
  have hfs : ∀ m T, T ≠ Finset.univ → f m T = 0 := fun m T hT => funext fun z => by
    simp [f, act_top, hT]
  have hff : ∀ m, f (f m) = 0 := fun m => funext fun T => funext fun z => by
    simp [f, act_top, hne]
  have hfc : ∀ m, f ((pointSpace n).ce ρ m) = 0 := fun m => funext fun T => funext fun z => by
    simp [f, act_top, ce_empty]
  have hce : (pointSpace n).ce ρ ((pointSpace n).ce ρ m) = 0 := BorelSpace.ceOn_ceOn hρ hm
  have hfm : f m ∈ (pointSpace n).cochains W := fun T => const_mem_regularMaps (f m T ())
  simp only [BorelSpace.totalOp]
  rw [show (pointSpace n).ce ρ ((pointSpace n).ce ρ m + f m) =
      (pointSpace n).ce ρ ((pointSpace n).ce ρ m) + (pointSpace n).ce ρ (f m) from
    BorelSpace.ceOn_add hρ (BorelSpace.ceOn_mem_cochains hρ hm) hfm, hce,
    ce_top ρ (hfs m), BorelSpace.act_add]
  show 0 + 0 + (f _ + f _) = 0
  rw [hff, hfc]
  simp

end TopForm

section Keeping

/-- Three characters, the second the first moved by the weight of the top form. -/
def keepingChar (n : ℕ) (k : Fin 3) : StrongGroup Unit n 1 →* ℂˣ :=
  if k = 0 then scaleCharacter Unit n 1
  else if k = 1 then scaleCharacter Unit n 1 *
    (monomialWeight Unit (Finset.univ : Finset (Root n 1)) * muCharacter Unit n 1)⁻¹
  else scaleCharacter Unit n 1 ^ 3

theorem keepingChar_mem (k : Fin 3) :
    keepingChar n k ∈ regularCharacters (⊤ : Subalgebra ℂ (Unit → ℂ)) n 1 := by
  have hw : monomialWeight Unit (Finset.univ : Finset (Root n 1)) ∈
      regularCharacters (⊤ : Subalgebra ℂ (Unit → ℂ)) n 1 := prod_mem fun a _ => by
    have e : rootWeight Unit a = torusEntry Unit a.copy a.col * (torusEntry Unit a.copy a.row)⁻¹ *
        (muCharacter Unit n 1)⁻¹ := MonoidHom.ext fun s => by simp [rootWeight]
    rw [e]
    exact mul_mem (mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _)))
      (inv_mem muCharacter_mem)
  unfold keepingChar
  split_ifs
  exacts [scaleCharacter_mem, mul_mem scaleCharacter_mem (inv_mem (mul_mem hw muCharacter_mem)),
    pow_mem scaleCharacter_mem 3]

/-- The action on the monomials of three generators with these characters. -/
def keepingRep (n : ℕ) : Representation ℂ (EquivGroup Unit n 1) (Finset (Fin 3) → ℂ) :=
  diagRep fun A => ∏ k ∈ A, keepingChar n k

theorem keepingRep_rational : IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) (keepingRep n) :=
  isRationalRep_diagRep fun A => (prod_mem fun k _ => keepingChar_mem k :
    (∏ k ∈ A, keepingChar n k) ∈ regularCharacters (⊤ : Subalgebra ℂ (Unit → ℂ)) n 1).2.1

/-- `θ₀θ₂ ↦ θ₁θ₂` and `θ₀ ↦ ε θ₁`. -/
def keepingMap (ε : ℂ) : (Finset (Fin 3) → ℂ) →ₗ[ℂ] Finset (Fin 3) → ℂ :=
  LinearMap.pi fun B => if B = {1, 2} then LinearMap.proj {0, 2}
    else if B = {1} then ε • LinearMap.proj {0} else 0

theorem keepingMap_apply (ε : ℂ) (v : Finset (Fin 3) → ℂ) (B : Finset (Fin 3)) :
    keepingMap ε v B = if B = {1, 2} then v {0, 2} else if B = {1} then ε * v {0} else 0 := by
  simp only [keepingMap, LinearMap.pi_apply]
  split_ifs <;> simp

/-- The correction of top form degree. -/
def keepingField (n : ℕ) (ε : ℂ) :
    (pointSpace n).Field (Finset (Fin 3) → ℂ) (Finset (Fin 3) → ℂ) :=
  Forms.single Finset.univ fun _ => keepingMap ε

theorem keepingField_homogeneous (hn : Odd (Fintype.card (Root n 1))) (ε : ℂ) :
    (pointSpace n).IsHomogeneous (keepingRep n) (diagSign Finset.card) (keepingRep n)
      (diagSign Finset.card) 1 (keepingField n ε) where
  regular T v := const_mem_regularMaps (keepingField n ε T () v)
  parity T z v := by
    by_cases hT : T = Finset.univ
    · subst hT
      funext B
      obtain ⟨r, hr⟩ := hn
      have h : ((-1 : ℂ) ^ ((1 : ℤ) + ((Finset.univ : Finset (Root n 1)).card : ℤ))) = 1 := by
        rw [Finset.card_univ, hr]
        exact Even.neg_one_zpow ⟨r + 1, by push_cast; ring⟩
      simp only [keepingField, Forms.single_apply_self, diagSign_apply, keepingMap_apply, h,
        one_smul]
      split_ifs with h1 h2
      · subst h1
        simp +decide
      · subst h2
        simp +decide
      · simp
    · simp [keepingField, Forms.single_apply_ne hT]
  equivariant s T z v := by
    by_cases hT : T = Finset.univ
    · subst hT
      funext B
      simp only [keepingField, Forms.single_apply_self, keepingMap_apply, Pi.smul_apply,
        keepingRep, diagRep_apply, strongProj_strongIncl, smul_eq_mul, zpow_one]
      split_ifs with h1 h2
      · subst h1
        simp +decide [keepingChar]
        field_simp
      · subst h2
        simp +decide [keepingChar]
        field_simp
      · simp
    · simp [keepingField, Forms.single_apply_ne hT]

/-- The factorization of zero with this correction and no differential. -/
def keepingObject (n : ℕ) (hn : Odd (Fintype.card (Root n 1))) (ε : ℂ) :
    MixedFactorization (pointSpace n) 0 where
  carrier := Finset (Fin 3) → ℂ
  rep := keepingRep n
  rational := keepingRep_rational
  sign := diagSign Finset.card
  sign_sign := diagSign_diagSign
  sign_rep := diagSign_diagRep
  diff := keepingField n ε
  homogeneous := keepingField_homogeneous hn ε
  filtered := ⟨2, fun k => if k = 0 then ⊤ else if k = 1 then
      ⨅ B ∈ ({{0}, {0, 2}} : Finset (Finset (Fin 3))),
        LinearMap.ker (LinearMap.proj B : (Finset (Fin 3) → ℂ) →ₗ[ℂ] ℂ) else ⊥, rfl, rfl,
    fun i j hij => by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all,
    fun k h v hv => by rcases k with _ | _ | k <;> simp_all [keepingRep],
    fun k v hv => by rcases k with _ | _ | k <;> simp_all,
    fun T hT z k v hv => by
      by_cases h : T = Finset.univ
      · subst h
        rcases k with _ | _ | k <;>
          simp_all +decide [keepingField, Forms.single_apply_self, keepingMap_apply]
        funext B
        simp [keepingMap_apply, hv]
      · simp [keepingField, Forms.single_apply_ne h]⟩
  total_total m hm := by
    have h : 0 < Fintype.card (Root n 1) := hn.pos
    rw [show keepingField n ε = Forms.single Finset.univ fun _ => keepingMap ε from rfl,
      total_total_top keepingRep_rational _ _ (Fintype.card_pos_iff.1 h) hm]
    funext T z
    simp [BorelSpace.potentialMul]

/-- One root has an odd number. -/
theorem odd_two : Odd (Fintype.card (Root 2 1)) := by decide

/-- Three roots are an odd number. -/
theorem odd_three : Odd (Fintype.card (Root 3 1)) := by decide

/-- An element at which the characters of the monomials differ. -/
def keepingPoint (n : ℕ) [NeZero n] : StrongGroup Unit n 1 :=
  (1, fun _ j => if j = 0 then Units.mk0 3 three_ne_zero else 1, Units.mk0 2 two_ne_zero, 1)

end Keeping

section Eigenvectors

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A basis of eigenvectors of a diagonal operator with distinct eigenvalues consists of
multiples of the coordinate vectors. -/
theorem exists_scalar_single {c : κ → ℂ} (hc : Function.Injective c)
    (e : Module.Basis κ ℂ (κ → ℂ)) (he : ∀ A B, c B * e A B = c A * e A B) :
    ∀ A, e A = e A A • (Pi.single A 1 : κ → ℂ) ∧ e A A ≠ 0 ∧
      ∀ v, e.repr v A = v A / e A A := by
  have h0 : ∀ A B, B ≠ A → e A B = 0 := fun A B hB => by
    by_contra h
    exact hB (hc (mul_right_cancel₀ h (he A B)))
  have h1 : ∀ A, e A = e A A • (Pi.single A 1 : κ → ℂ) := fun A => funext fun B => by
    rcases eq_or_ne B A with rfl | hB
    · simp
    · simp [h0 A B hB, hB]
  have h2 : ∀ A, e A A ≠ 0 := fun A h => e.ne_zero A (by rw [h1 A, h, zero_smul])
  refine fun A => ⟨h1 A, h2 A, fun v => ?_⟩
  have h3 := congrFun (e.sum_repr v) A
  rw [Finset.sum_apply, Finset.sum_eq_single A (fun B _ hB => by simp [h0 B A hB.symm])
    (fun h => absurd (Finset.mem_univ A) h)] at h3
  rw [← h3, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self (h2 A), mul_one]

end Eigenvectors

section Shearing

/-- The characters `λ t₁` and `λ t₀`. -/
def shearingChar (k : Fin 2) : StrongGroup Unit 2 1 →* ℂˣ :=
  scaleCharacter Unit 2 1 * torusEntry Unit 0 (if k = 0 then 1 else 0)

/-- The entry of the transvection, times `λ`. -/
def shearingEntry (h : EquivGroup Unit 2 1) : ℂ :=
  (h.2.2.1 : ℂ) * (h.2.1 0 : GL (Fin 2) ℂ).val 0 1

theorem shearingEntry_mul (g h : EquivGroup Unit 2 1) :
    shearingEntry (g * h) = (shearingChar 1 (strongProj Unit 2 1 g) : ℂ) * shearingEntry h +
      shearingEntry g * (shearingChar 0 (strongProj Unit 2 1 h) : ℂ) := by
  simp [shearingEntry, shearingChar, scaleCharacter, strongProj_apply, copyEntry,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The monomials of two generators, the transvections moving the first to the second. -/
def shearingRep : Representation ℂ (EquivGroup Unit 2 1) (Finset (Fin 2) → ℂ) where
  toFun h := diagRep (fun A => ∏ k ∈ A, shearingChar k) h +
    (LinearMap.single ℂ (fun _ : Finset (Fin 2) => ℂ) {1}).comp
      (shearingEntry h • LinearMap.proj {0})
  map_one' := by
    refine LinearMap.ext fun v => funext fun B => ?_
    simp [shearingEntry]
  map_mul' g h := by
    refine LinearMap.ext fun v => funext fun B => ?_
    simp only [Module.End.mul_apply, LinearMap.add_apply, Pi.add_apply, diagRep_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      LinearMap.single_apply, smul_eq_mul, map_mul]
    by_cases hB : B = {1}
    · subst hB
      simp [shearingEntry_mul]
      ring
    · simp [Pi.single_eq_of_ne hB]

theorem shearingRep_rational : IsRationalRep (⊤ : Subalgebra ℂ (Unit → ℂ)) shearingRep := by
  intro v
  have hd := isRationalRep_diagRep (R₀ := (⊤ : Subalgebra ℂ (Unit → ℂ)))
    (ψ := fun A : Finset (Fin 2) => ∏ k ∈ A, shearingChar k)
    (fun A => (prod_mem fun k _ => mul_mem scaleCharacter_mem (torusEntry_mem _ _) :
      (∏ k ∈ A, shearingChar k) ∈ regularCharacters (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1).2.1) v
  have hf : shearingEntry ∈ equivGroupRing (⊤ : Subalgebra ℂ (Unit → ℂ)) 2 1 :=
    mul_mem (Algebra.subset_adjoin (Or.inr (by simp)))
      (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, 0, 1), rfl⟩))))
  convert add_mem hd (smul_vec_mem_regularMaps hf
    ((Pi.single {1} (v {0}) : Finset (Fin 2) → ℂ))) using 1
  funext h B
  by_cases hB : B = {1}
  · subst hB
    simp [shearingRep]
  · simp [shearingRep, Pi.single_eq_of_ne hB]

/-- The factorization of zero with this representation and no differential. -/
def shearingObject : MixedFactorization (pointSpace 2) 0 where
  carrier := Finset (Fin 2) → ℂ
  rep := shearingRep
  rational := shearingRep_rational
  sign := diagSign Finset.card
  sign_sign := diagSign_diagSign
  sign_rep h v := by
    funext B
    by_cases hB : B = {1}
    · subst hB
      simp [shearingRep]
      ring
    · simp [shearingRep, Pi.single_eq_of_ne hB]
      ring
  diff := 0
  homogeneous := BorelSpace.isHomogeneous_zero _
  filtered := ⟨1, fun k => if k = 0 then ⊤ else ⊥, rfl, rfl,
    fun i j hij => by rcases i with _ | i <;> rcases j with _ | j <;> simp_all,
    fun k h v hv => by rcases k with _ | k <;> simp_all,
    fun k v hv => by rcases k with _ | k <;> simp_all,
    fun T hT z k v hv => by simp⟩
  total_total m hm := by
    simp only [BorelSpace.totalOp, BorelSpace.zero_act, add_zero]
    rw [show (pointSpace 2).ce shearingRep ((pointSpace 2).ce shearingRep m) = 0 from
      BorelSpace.ceOn_ceOn shearingRep_rational hm]
    funext T z
    simp [BorelSpace.potentialMul]

end Shearing

end OblomkovRozansky.ChangeExamples
