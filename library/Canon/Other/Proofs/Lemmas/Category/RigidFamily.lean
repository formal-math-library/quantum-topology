import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Families of objects with scalar endomorphisms and directed morphisms

Let `Y p` be objects of an `R`-linear category, indexed with a degree `δ p`, such that every
endomorphism of `Y p` is a scalar, faithfully, and a non-zero morphism between two different
members lowers the degree strictly. This is what a positively graded category looks like in
degree zero. If `R` is a domain the members are indecomposable and pairwise non-isomorphic, and,
when `R` is a principal ideal domain and idempotents split, an indecomposable retract of a finite
sum of members is isomorphic to one of them. This replaces the Krull–Schmidt theorem: the
idempotent matrix between copies of one member fixes a unimodular vector.

## Main results

* `CategoryTheory.IsRigidFamily.indecomposable`
* `CategoryTheory.IsRigidFamily.eq_of_iso`
* `CategoryTheory.IsRigidFamily.exists_iso_of_retract`
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

universe v u w

variable {R : Type*} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {κ : Type w}

variable (R) in
/-- A family whose endomorphism rings are the scalars and in which non-zero morphisms between
different members lower the degree strictly. -/
structure IsRigidFamily (Y : κ → C) (δ : κ → ℤ) : Prop where
  end_eq_smul : ∀ p (f : Y p ⟶ Y p), ∃ c : R, f = c • 𝟙 (Y p)
  smul_id_eq_zero : ∀ p (c : R), c • 𝟙 (Y p) = 0 → c = 0
  eq_zero : ∀ p q, p ≠ q → δ p ≤ δ q → ∀ f : Y p ⟶ Y q, f = 0

/-- A retraction splits off a complement when idempotents split. -/
lemma exists_complement [IsIdempotentComplete C] {A M : C} (a : A ⟶ M) (b : M ⟶ A)
    (hab : a ≫ b = 𝟙 A) :
    ∃ (Z : C) (i : Z ⟶ M) (r : M ⟶ Z),
      i ≫ r = 𝟙 Z ∧ b ≫ a + r ≫ i = 𝟙 M ∧ a ≫ r = 0 ∧ i ≫ b = 0 := by
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split M (𝟙 M - b ≫ a)
    (by simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hab])
  refine ⟨Z, i, r, hir, by rw [hri, add_sub_cancel], ?_, ?_⟩
  · have : a ≫ r ≫ i = 0 := by rw [hri]; simp [Preadditive.comp_sub, reassoc_of% hab]
    simpa [hir] using this =≫ r
  · have : r ≫ i ≫ b = 0 := by
      rw [← Category.assoc, hri]; simp [Preadditive.sub_comp, hab]
    simpa [reassoc_of% hir] using i ≫= this

namespace IsRigidFamily

variable [IsDomain R] {Y : κ → C} {δ : κ → ℤ}

/-- A member of a rigid family is not zero. -/
lemma not_isZero (h : IsRigidFamily R Y δ) (p : κ) : ¬ IsZero (Y p) := fun hz =>
  one_ne_zero (h.smul_id_eq_zero p 1 (hz.eq_of_src _ _))

omit [IsDomain R] in
/-- A morphism that returns to a member through a different one vanishes. -/
lemma comp_eq_zero (h : IsRigidFamily R Y δ) {p q : κ} (hpq : p ≠ q) (f : Y p ⟶ Y q)
    (g : Y q ⟶ Y p) : f ≫ g = 0 := by
  rcases le_total (δ p) (δ q) with hle | hle
  · rw [h.eq_zero p q hpq hle f, zero_comp]
  · rw [h.eq_zero q p hpq.symm hle g, comp_zero]

/-- Two isomorphic members are equal. -/
theorem eq_of_iso (h : IsRigidFamily R Y δ) {p q : κ} (i : Y p ≅ Y q) : p = q := by
  by_contra hpq
  exact h.not_isZero p ((IsZero.iff_id_eq_zero _).2
    (i.hom_inv_id.symm.trans (h.comp_eq_zero hpq i.hom i.inv)))

/-- The only idempotents of a member are zero and the identity. -/
lemma idempotent_eq (h : IsRigidFamily R Y δ) (p : κ) {f : Y p ⟶ Y p} (hf : f ≫ f = f) :
    f = 0 ∨ f = 𝟙 (Y p) := by
  obtain ⟨c, rfl⟩ := h.end_eq_smul p f
  have h2 : (c * c - c) • 𝟙 (Y p) = 0 := by
    rw [sub_smul, sub_eq_zero, mul_smul]
    simpa [Linear.smul_comp, Linear.comp_smul] using hf
  rcases mul_eq_zero.1 ((show c * (c - 1) = c * c - c by ring).trans
    (h.smul_id_eq_zero p _ h2)) with hc | hc
  · exact Or.inl (by rw [hc, zero_smul])
  · exact Or.inr (by rw [sub_eq_zero.1 hc, one_smul])

/-- A member of a rigid family is indecomposable, and so is every object isomorphic to it. -/
theorem indecomposable [HasBinaryBiproducts C] (h : IsRigidFamily R Y δ) (p : κ) {Z : C}
    (e : Z ≅ Y p) : Indecomposable Z := by
  refine ⟨fun hz => h.not_isZero p (hz.of_iso e.symm), fun A B j => ?_⟩
  obtain ⟨i⟩ : Nonempty (Y p ≅ A ⊞ B) := ⟨e.symm ≪≫ j⟩
  have hidem : (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) ≫
      (i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv) = i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv := by
    simp
  rcases h.idempotent_eq p hidem with h0 | h1
  · refine Or.inl ((IsZero.iff_id_eq_zero _).2 ?_)
    have := congrArg (fun f => biprod.inl ≫ i.inv ≫ f ≫ i.hom ≫ biprod.fst) h0
    simpa using this
  · refine Or.inr ((IsZero.iff_id_eq_zero _).2 ?_)
    have := congrArg (fun f => biprod.inr ≫ i.inv ≫ f ≫ i.hom ≫ biprod.snd) h1
    simpa using this.symm

section Retract

variable [IsPrincipalIdealRing R] {M : C} {ι : Type*} [Fintype ι] {s : ι → κ} {u : ∀ i, M ⟶ Y (s i)}
  {v : ∀ i, Y (s i) ⟶ M}

/-- In a retract of a sum of members some member is a retract, unless the retract is zero. -/
lemma exists_retraction (h : IsRigidFamily R Y δ) (huv : ∑ i, u i ≫ v i = 𝟙 M)
    (hM : ¬ IsZero M) : ∃ p, ∃ (a : Y p ⟶ M) (b : M ⟶ Y p), a ≫ b = 𝟙 (Y p) := by
  classical
  let E : ∀ i j, Y (s i) ⟶ Y (s j) := fun i j => v i ≫ u j
  have hE : ∀ i j, E i j = ∑ l, E i l ≫ E l j := fun i j => by
    calc E i j = v i ≫ (∑ l, u l ≫ v l) ≫ u j := by simp [E, huv]
      _ = _ := by simp [E, Preadditive.sum_comp, Preadditive.comp_sum]
  by_cases hdiag : ∃ i j, s i = s j ∧ E i j ≠ 0
  · obtain ⟨i₀, j₀, hs, hne⟩ := hdiag
    let p := s i₀
    let J := {i : ι // s i = p}
    have hc : ∀ i j : J, ∃ c : R,
        eqToHom (congrArg Y i.2.symm) ≫ E i j ≫ eqToHom (congrArg Y j.2) = c • 𝟙 (Y p) :=
      fun i j => h.end_eq_smul p _
    choose P hP using hc
    have hP2 : ∀ i j, ∑ l, P i l * P l j = P i j := by
      intro i j
      refine sub_eq_zero.1 (h.smul_id_eq_zero p _ ?_)
      rw [sub_smul, sub_eq_zero, ← hP i j, hE i j, Preadditive.sum_comp,
        Preadditive.comp_sum, Finset.sum_smul, ← Fintype.sum_subtype_add_sum_subtype
          (fun l => s l = p) fun l => eqToHom (congrArg Y i.2.symm) ≫
            (E i l ≫ E l j) ≫ eqToHom (congrArg Y j.2)]
      rw [show (∑ l : {l // ¬ s l = p}, eqToHom (congrArg Y i.2.symm) ≫
          (E i l ≫ E l j) ≫ eqToHom (congrArg Y j.2)) = 0 from Finset.sum_eq_zero fun l _ => by
        simpa using h.comp_eq_zero (fun e => l.2 e.symm)
          (eqToHom (congrArg Y i.2.symm) ≫ E i l) (E l j ≫ eqToHom (congrArg Y j.2)), add_zero]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show (P i l * P l j) • 𝟙 (Y p) = (P i l • 𝟙 (Y p)) ≫ (P l j • 𝟙 (Y p)) by
        simp [Linear.comp_smul, ← mul_smul, mul_comm], ← hP i l, ← hP l j]
      simp
    -- a non-zero column of the idempotent matrix, divided by the generator of its entries
    let w : J → R := fun i => P i ⟨j₀, hs.symm⟩
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (Set.range w))).principal
    have hw : ∀ i, ∃ e, w i = e * g := fun i => by
      obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1
        (hg ▸ Ideal.subset_span ⟨i, rfl⟩ : w i ∈ Submodule.span R {g})
      exact ⟨e, he.symm⟩
    choose e he using hw
    obtain ⟨φ, hφ⟩ := (Ideal.mem_span_range_iff_exists_fun (R := R) (v := w)).1
      (hg ▸ Submodule.mem_span_singleton_self g : g ∈ Ideal.span (Set.range w))
    have hg0 : g ≠ 0 := fun hg0 => hne <| by
      have h0 : P ⟨i₀, rfl⟩ ⟨j₀, hs.symm⟩ = 0 := (he _).trans (by rw [hg0, mul_zero])
      have h1 := hP ⟨i₀, rfl⟩ ⟨j₀, hs.symm⟩
      rw [h0, zero_smul] at h1
      simpa using congrArg (fun f => eqToHom (congrArg Y (rfl : s i₀ = p)) ≫ f ≫
        eqToHom (congrArg Y hs)) h1
    have hPe : ∀ i, ∑ l, P i l * e l = e i := fun i => mul_right_cancel₀ hg0 <| by
      rw [Finset.sum_mul, ← he]
      refine Eq.trans ?_ (hP2 i ⟨j₀, hs.symm⟩)
      exact Finset.sum_congr rfl fun l _ => by rw [mul_assoc, ← he]
    have hφe : ∑ i, φ i * e i = 1 := mul_right_cancel₀ hg0 <| by
      rw [Finset.sum_mul, one_mul]
      conv_rhs => rw [← hφ]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, ← he]
    refine ⟨p, ∑ i : J, φ i • (eqToHom (congrArg Y i.2.symm) ≫ v i),
      ∑ j : J, e j • (u j ≫ eqToHom (congrArg Y j.2)), ?_⟩
    conv_rhs => rw [← one_smul R (𝟙 (Y p)), ← hφe, Finset.sum_smul]
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Linear.smul_comp, mul_smul]
    congr 1
    rw [Preadditive.comp_sum, ← hPe i, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Linear.comp_smul, mul_comm, mul_smul, ← hP i j]
    simp [E]
  · push Not at hdiag
    have hall : ∀ (d : ℕ) i j, (δ (s i) - δ (s j)).toNat ≤ d → E i j = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro i j hd
        by_cases hij : δ (s i) ≤ δ (s j)
        · by_cases hsij : s i = s j
          · exact hdiag i j hsij
          · exact h.eq_zero _ _ hsij hij _
        rw [hE i j]
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hil : δ (s i) ≤ δ (s l)
        · rw [show E i l = 0 from if hsl : s i = s l then hdiag i l hsl
            else h.eq_zero _ _ hsl hil _, zero_comp]
        · by_cases hlj : δ (s l) ≤ δ (s j)
          · rw [show E l j = 0 from if hsl : s l = s j then hdiag l j hsl
              else h.eq_zero _ _ hsl hlj _, comp_zero]
          · rw [ih (δ (s i) - δ (s l)).toNat (by omega) i l le_rfl, zero_comp]
    refine absurd ((IsZero.iff_id_eq_zero _).2 ?_) hM
    have hu : ∀ j, u j = 0 := fun j => by
      rw [← Category.id_comp (u j), ← huv, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Category.assoc, show v i ≫ u j = 0 from hall _ i j le_rfl, comp_zero]
    rw [← huv]
    exact Finset.sum_eq_zero fun i _ => by rw [hu i, zero_comp]

/-- An indecomposable retract of a finite sum of members is isomorphic to a member. -/
theorem exists_iso_of_retract [HasBinaryBiproducts C] [IsIdempotentComplete C]
    (h : IsRigidFamily R Y δ) (huv : ∑ i, u i ≫ v i = 𝟙 M) (hM : Indecomposable M) :
    ∃ p, Nonempty (M ≅ Y p) := by
  obtain ⟨p, a, b, hab⟩ := h.exists_retraction huv hM.1
  obtain ⟨Z, i, r, hir, htot, hai, hib⟩ := exists_complement a b hab
  let φ : M ≅ Y p ⊞ Z :=
    { hom := biprod.lift b r
      inv := biprod.desc a i
      hom_inv_id := by rw [biprod.lift_desc, htot]
      inv_hom_id := by ext <;> simp [hab, hai, hib, hir] }
  refine ⟨p, ⟨{ hom := b, inv := a, hom_inv_id := ?_, inv_hom_id := hab }⟩⟩
  have hZ : IsZero Z := (hM.2 _ _ φ).resolve_left (h.not_isZero p)
  rwa [hZ.eq_of_tgt r 0, zero_comp, add_zero] at htot

end Retract

end IsRigidFamily

end CategoryTheory

end
