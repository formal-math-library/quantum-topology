import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.LocalRing.Basic
import Canon.Other.Proofs.Category.SplitGrothendieckGroup

/-!
# Decomposition into objects with local endomorphism rings

In an idempotent complete linear category over a field with finite dimensional endomorphism
algebras, every object is a finite direct sum of objects whose endomorphism algebras are local.

## Main statements

* `Canon.isUnit_or_isNilpotent`: in a finite dimensional algebra without idempotents other than
  `0` and `1` every element is a unit or nilpotent.
* `Canon.exists_local_decomposition`: the decomposition.
* `Canon.exists_isUnit_of_sum_eq_id`: an object with local endomorphism ring that is a retract of a
  sum is a retract of a summand.
-/

noncomputable section

namespace Canon

open CategoryTheory Limits

open Polynomial in
/-- In a finite dimensional algebra with no idempotents other than `0` and `1`, every element is a
unit or nilpotent. -/
lemma isUnit_or_isNilpotent {k A : Type*} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) (a : A) : IsUnit a ∨ IsNilpotent a := by
  have hp : minpoly k a ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite k a)
  obtain ⟨g, hg, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly k a)
    hp 0
  set m := Polynomial.rootMultiplicity 0 (minpoly k a)
  rw [C_0, sub_zero] at hg hndvd
  obtain ⟨u, v, huv⟩ : IsCoprime ((X : k[X]) ^ m) g :=
    ((Polynomial.prime_X.coprime_iff_not_dvd).2 hndvd).pow_left
  have h0 : a ^ m * aeval a g = 0 := by
    have := minpoly.aeval k a
    rwa [hg, map_mul, map_pow, aeval_X] at this
  have h1 : aeval a u * a ^ m + aeval a v * aeval a g = 1 := by
    simpa using congrArg (aeval a) huv
  have hc : ∀ p q : k[X], Commute (aeval a p) (aeval a q) := fun p q => by
    rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  have he : IsIdempotentElem (aeval a u * a ^ m) := by
    have h2 : aeval a u * a ^ m * (aeval a v * aeval a g) = 0 := by
      rw [(hc v g).eq, mul_assoc, ← mul_assoc (a ^ m), h0, zero_mul, mul_zero]
    calc aeval a u * a ^ m * (aeval a u * a ^ m)
        = aeval a u * a ^ m * (1 - aeval a v * aeval a g) := by
          rw [← eq_sub_of_add_eq h1]
      _ = aeval a u * a ^ m := by rw [mul_sub, mul_one, h2, sub_zero]
  rcases h _ he with he0 | he1
  · refine .inr ⟨m, ?_⟩
    rw [he0, zero_add, (hc v g).eq] at h1
    rw [← mul_one (a ^ m), ← h1, ← mul_assoc, h0, zero_mul]
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · refine .inl ?_
      rw [hm, pow_zero, one_mul] at h0
      rw [h0, mul_zero, add_zero, hm, pow_zero, mul_one] at h1
      rw [hm, pow_zero, mul_one] at he1
      obtain ⟨p, hp'⟩ : ∃ p : k[X], minpoly k a = X * p + C ((minpoly k a).coeff 0) :=
        ⟨(minpoly k a).divX, (X_mul_divX_add _).symm⟩
      have hc0 : (minpoly k a).coeff 0 ≠ 0 := by
        intro hz
        refine hndvd ?_
        rw [show g = minpoly k a by rw [hg, hm, pow_zero, one_mul], hp', hz]
        simp
      have e := minpoly.aeval k a
      rw [hp', map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at e
      refine ⟨⟨a, (-((minpoly k a).coeff 0))⁻¹ • aeval a p, ?_, ?_⟩, rfl⟩
      · rw [mul_smul_comm, e, ← map_neg, Algebra.smul_def, ← map_mul, inv_mul_cancel₀
          (neg_ne_zero.2 hc0), map_one]
      · rw [smul_mul_assoc, (by simpa using hc p X : Commute (aeval a p) a).eq, e, ← map_neg,
          Algebra.smul_def, ← map_mul, inv_mul_cancel₀ (neg_ne_zero.2 hc0), map_one]
    · refine .inl ⟨⟨a, aeval a u * a ^ (m - 1), ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, ← (by simpa using hc u X : Commute (aeval a u) a).eq, mul_assoc,
          ← pow_succ', Nat.sub_add_cancel hm, he1]
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm, he1]

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- An endomorphism ring without idempotents other than `0` and `1` is local. -/
lemma isLocalRing_end {X : C} [FiniteDimensional k (End X)] (h0 : 𝟙 X ≠ 0)
    (h : ∀ e : End X, IsIdempotentElem e → e = 0 ∨ e = 1) : IsLocalRing (End X) := by
  have : Nontrivial (End X) := ⟨⟨1, 0, h0⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  exact (isUnit_or_isNilpotent (k := k) h a).imp_right IsNilpotent.isUnit_one_sub

variable {k}

omit [Linear k C] in
/-- An isomorphism class with local endomorphism ring that is a retract of a sum is a retract of a
summand. -/
lemma exists_isUnit_of_sum_eq_id {P : C} [IsLocalRing (End P)] {ι : Type*} (s : Finset ι)
    {Y : ι → C} (f : ∀ t, P ⟶ Y t) (g : ∀ t, Y t ⟶ P) (h : ∑ t ∈ s, f t ≫ g t = 𝟙 P) :
    ∃ t ∈ s, IsIso (f t ≫ g t) := by
  classical
  by_contra hc
  simp only [not_exists, not_and] at hc
  have hn : ∀ u ⊆ s, ¬IsUnit (End.of (∑ t ∈ u, f t ≫ g t)) := fun u hu => by
    induction u using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact not_isUnit_zero (M₀ := End P)
    | insert t u ht ih =>
      rw [Finset.sum_insert ht]
      exact IsLocalRing.nonunits_add (fun hu' => hc t (hu (Finset.mem_insert_self t u))
        ((isUnit_iff_isIso _).1 hu')) (ih fun x hx => hu (Finset.mem_insert_of_mem hx))
  exact hn s subset_rfl (by rw [h]; exact isUnit_one)

omit [Linear k C] in
/-- A retract with local endomorphism ring of an object with local endomorphism ring is
isomorphic to it. -/
lemma nonempty_iso_of_retract {P Q : C} [IsLocalRing (End Q)] (f : P ⟶ Q) (g : Q ⟶ P)
    (h : f ≫ g = 𝟙 P) (hP : 𝟙 P ≠ 0) : Nonempty (P ≅ Q) := by
  have hi : IsIdempotentElem (End.of (g ≫ f)) := by
    show (g ≫ f) ≫ g ≫ f = g ≫ f
    rw [Category.assoc, reassoc_of% h]
  have h01 : End.of (g ≫ f) = 0 ∨ End.of (g ≫ f) = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (End.of (g ≫ f)) 1) with hu | hu
    · exact .inr (hu.mul_eq_left.1 hi)
    · exact .inl (hu.mul_right_eq_zero.1 (by rw [sub_mul, one_mul, hi.eq, sub_self]))
  rcases h01 with h0 | h1
  · refine absurd ?_ hP
    have e : f ≫ (g ≫ f) ≫ g = 𝟙 P := by rw [Category.assoc, reassoc_of% h, h]
    rw [← e, show g ≫ f = 0 from h0, zero_comp, comp_zero]
  · exact ⟨⟨f, g, h, h1⟩⟩

variable (k) [IsIdempotentComplete C] [∀ X : C, FiniteDimensional k (X ⟶ X)]

include k

/-- Every object is a finite direct sum of objects with local endomorphism rings. -/
theorem exists_local_decomposition (X : C) :
    ∃ (n : ℕ) (Y : Fin n → C) (s : ∀ t, Y t ⟶ X) (r : ∀ t, X ⟶ Y t),
      (∀ t, s t ≫ r t = 𝟙 (Y t)) ∧ (∀ t t', t ≠ t' → s t ≫ r t' = 0) ∧
      ∑ t, r t ≫ s t = 𝟙 X ∧ (∀ t, IsLocalRing (End (Y t))) ∧
      SplitK0.of X = ∑ t, SplitK0.of (Y t) := by
  induction hd : Module.finrank k (X ⟶ X) using Nat.strong_induction_on generalizing X with
  | _ d ih =>
  by_cases h0 : 𝟙 X = 0
  · let b : BinaryBicone X X := ⟨X, 0, 0, 0, 0, by simp [h0], by simp, by simp, by simp [h0]⟩
    have hb := SplitK0.of_bicone b (isBinaryBilimitOfTotal b (by simp [b, h0]))
    exact ⟨0, Fin.elim0, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0,
      fun t => t.elim0, by simp [h0], fun t => t.elim0, by simpa [b] using hb⟩
  by_cases hidem : ∀ e : End X, IsIdempotentElem e → e = 0 ∨ e = 1
  · have : FiniteDimensional k (End X) := inferInstanceAs (FiniteDimensional k (X ⟶ X))
    exact ⟨1, fun _ => X, fun _ => 𝟙 X, fun _ => 𝟙 X, fun _ => by simp,
      fun t t' h => absurd (Subsingleton.elim t t') h, by simp,
      fun _ => isLocalRing_end k h0 hidem, by simp⟩
  obtain ⟨e, he', hne0, hne1⟩ : ∃ e : X ⟶ X, e ≫ e = e ∧ e ≠ 0 ∧ e ≠ 𝟙 X := by
    simp only [not_forall, not_or] at hidem
    obtain ⟨e, he, hne0, hne1⟩ := hidem
    exact ⟨e, he, hne0, hne1⟩
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X e he'
  obtain ⟨Z, i', p', hip', hpi'⟩ := IsIdempotentComplete.idempotents_split X
    (𝟙 X - e) (by simp [Preadditive.sub_comp, Preadditive.comp_sub, he'])
  have hi0 : i ≫ p' = 0 := by
    have : i ≫ (p' ≫ i') ≫ p' = 0 := by
      rw [hpi', ← hpi, Preadditive.sub_comp, Category.id_comp, Category.assoc,
        Preadditive.comp_sub, reassoc_of% hip, sub_self]
    rwa [Category.assoc, hip', Category.comp_id] at this
  have hi0' : i' ≫ p = 0 := by
    have : i' ≫ (p ≫ i) ≫ p = 0 := by
      rw [hpi, ← sub_sub_cancel (𝟙 X) e, ← hpi', Preadditive.sub_comp, Category.id_comp,
        Category.assoc, Preadditive.comp_sub, reassoc_of% hip', sub_self]
    rwa [Category.assoc, hip, Category.comp_id] at this
  have htot : p ≫ i + p' ≫ i' = 𝟙 X := by rw [hpi, hpi']; abel
  have hlt : ∀ {W W' : C} (a : W ⟶ X) (b : X ⟶ W) (a' : W' ⟶ X) (b' : X ⟶ W'), a ≫ b = 𝟙 W →
      a' ≫ b = 0 → a' ≫ b' = 𝟙 W' → 𝟙 W' ≠ 0 →
        Module.finrank k (W ⟶ W) < Module.finrank k (X ⟶ X) := fun a b a' b' hab h'b ha'b' hW' => by
    let φ := (Linear.leftComp k _ b) ∘ₗ (Linear.rightComp k _ a)
    have hφ : Function.Injective φ := fun u u' h => by
      have := congrArg (fun z => a ≫ z ≫ b) h
      simpa [φ, reassoc_of% hab, hab] using this
    rw [← LinearMap.finrank_range_of_inj hφ]
    refine Submodule.finrank_lt fun htop => hW' ?_
    obtain ⟨u, hu⟩ := htop.ge (Submodule.mem_top (x := 𝟙 X))
    have h2 := congrArg (fun z => a' ≫ z ≫ b') hu
    simp only [φ, LinearMap.comp_apply, Linear.leftComp_apply, Linear.rightComp_apply,
      Category.assoc, Category.id_comp, ha'b', reassoc_of% h'b, zero_comp] at h2
    exact h2.symm
  have hY : 𝟙 Y ≠ 0 := fun h => hne0 (by
    rw [← hpi, ← Category.comp_id p, h, comp_zero, zero_comp])
  have hZ : 𝟙 Z ≠ 0 := fun h => hne1 (by
    have : 𝟙 X - e = 0 := by rw [← hpi', ← Category.comp_id p', h, comp_zero, zero_comp]
    exact (sub_eq_zero.1 this).symm)
  obtain ⟨n, A, s, r, hsr, horth, hsum, hloc, hK⟩ :=
    ih _ (hd ▸ hlt i p i' p' hip hi0' hip' hZ) Y rfl
  obtain ⟨n', A', s', r', hsr', horth', hsum', hloc', hK'⟩ :=
    ih _ (hd ▸ hlt i' p' i p hip' hi0 hip hY) Z rfl
  refine ⟨n + n', Fin.append A A',
    Fin.addCases (motive := fun t => Fin.append A A' t ⟶ X)
      (fun t => eqToHom (by simp) ≫ s t ≫ i) (fun t => eqToHom (by simp) ≫ s' t ≫ i'),
    Fin.addCases (motive := fun t => X ⟶ Fin.append A A' t)
      (fun t => p ≫ r t ≫ eqToHom (by simp)) (fun t => p' ≫ r' t ≫ eqToHom (by simp)),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    induction t using Fin.addCases with
    | left t => simp [reassoc_of% hip, reassoc_of% (hsr t)]
    | right t => simp [reassoc_of% hip', reassoc_of% (hsr' t)]
  · intro t t' h
    induction t using Fin.addCases with
    | left t =>
      induction t' using Fin.addCases with
      | left t' => simp [reassoc_of% hip, reassoc_of% (horth t t' fun e => h (by rw [e]))]
      | right t' => simp [reassoc_of% hi0]
    | right t =>
      induction t' using Fin.addCases with
      | left t' => simp [reassoc_of% hi0']
      | right t' => simp [reassoc_of% hip', reassoc_of% (horth' t t' fun e => h (by rw [e]))]
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, ← Preadditive.comp_sum]
    simp only [← Category.assoc (r _), ← Category.assoc (r' _)]
    rw [← Preadditive.sum_comp, hsum, ← Preadditive.sum_comp, hsum', Category.id_comp,
      Category.id_comp, htot]
  · intro t
    induction t using Fin.addCases with
    | left t => rw [Fin.append_left]; exact hloc t
    | right t => rw [Fin.append_right]; exact hloc' t
  · let b : BinaryBicone Y Z := ⟨X, p, p', i, i', hip, hi0, hi0', hip'⟩
    rw [show SplitK0.of X = SplitK0.of Y + SplitK0.of Z from
      SplitK0.of_bicone b (isBinaryBilimitOfTotal b htot), Fin.sum_univ_add, hK, hK']
    simp

end Canon

end
