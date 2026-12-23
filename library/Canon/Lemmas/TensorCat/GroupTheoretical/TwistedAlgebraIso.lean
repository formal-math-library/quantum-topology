/-
Isomorphisms of twisted group algebras inside Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.ConjugateEquivalence

/-!
# Isomorphisms of twisted group algebras

* `TensorCat.RightAction.IsTwistedGroupAlgebra.nonempty_iso_iff`: two twisted group algebras
  of one subgroup are isomorphic exactly when their functions differ by a coboundary.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology
open scoped MonObj

namespace TensorCat

namespace RightAction

open VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

namespace IsTwistedGroupAlgebra

variable {A A' : VecG k ω} [MonObj A] [MonObj A'] {L : Subgroup G} {ψ ψ' : L → L → kˣ}
  {e : L ≃ A.ι} {e' : L ≃ A'.ι}

/-- The diagonal isomorphism between twisted group algebras of one subgroup. -/
def diagIso (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L ψ' e')
    (c : L → kˣ) : A ≅ A' :=
  monoIso (X := A) (Y := A') (e.symm.trans e') (fun i => by
    obtain ⟨a, rfl⟩ := e.surjective i
    rw [Equiv.trans_apply, e.symm_apply_apply, hA'.deg_eq, hA.deg_eq]) fun i => c (e.symm i)

/-- On the diagonal the isomorphism has the given scalar as entry. -/
theorem mat_diagIso_self (hA : IsTwistedGroupAlgebra A L ψ e)
    (hA' : IsTwistedGroupAlgebra A' L ψ' e') (c : L → kˣ) (a : L) :
    mat (hA.diagIso hA' c).hom (e a) (e' a) = c a := by
  change (if e' (e.symm (e a)) = e' a then (c (e.symm (e a)) : k) else 0) = _
  rw [e.symm_apply_apply, if_pos rfl]

/-- Off the diagonal the isomorphism has zero entries. -/
theorem mat_diagIso_ne (hA : IsTwistedGroupAlgebra A L ψ e)
    (hA' : IsTwistedGroupAlgebra A' L ψ' e') (c : L → kˣ) {a b : L} (h : a ≠ b) :
    mat (hA.diagIso hA' c).hom (e a) (e' b) = 0 := by
  change (if e' (e.symm (e a)) = e' b then (c (e.symm (e a)) : k) else 0) = _
  rw [e.symm_apply_apply, if_neg (fun h' => h (e'.injective h'))]

omit [MonObj A'] in
/-- A degree-preserving map is a multiplication by scalars on the basis. -/
theorem mat_eq_zero_of_ne (hA : IsTwistedGroupAlgebra A L ψ e)
    (hdeg : ∀ a : L, A'.deg (e' a) = a) (f : A ⟶ A') {a b : L} (h : a ≠ b) :
    mat f (e a) (e' b) = 0 :=
  mat_eq_zero f fun hd => h (Subtype.ext (by rw [hA.deg_eq, hdeg] at hd; exact hd))

/-- The equation for a map of twisted group algebras to respect the products, on entries. -/
theorem mul_eq_of_mul_hom (hA : IsTwistedGroupAlgebra A L ψ e)
    (hA' : IsTwistedGroupAlgebra A' L ψ' e') (f : A ⟶ A') (hf : μ[A] ≫ f = (f ⊗ₘ f) ≫ μ[A'])
    (a b : L) :
    (ψ a b : k) * mat f (e (a * b)) (e' (a * b)) =
      mat f (e a) (e' a) * mat f (e b) (e' b) * (ψ' a b : k) := by
  have h := congrArg (fun t => mat t ((e a, e b) : A.ι × A.ι) (e' (a * b))) hf
  change mat (μ[A] ≫ f) ((e a, e b) : A.ι × A.ι) (e' (a * b)) =
    mat ((f ⊗ₘ f) ≫ μ[A']) ((e a, e b) : A.ι × A.ι) (e' (a * b)) at h
  rw [mat_comp_apply, mat_comp_apply] at h
  erw [Finset.sum_eq_single (e (a * b)), Finset.sum_eq_single ((e' a, e' b) : A'.ι × A'.ι)] at h
  · rw [hA.mat_mul, mat_tensorHom, hA'.mat_mul] at h
    exact h
  · rintro ⟨p, q⟩ - hp
    obtain ⟨p', rfl⟩ := e'.surjective p
    obtain ⟨q', rfl⟩ := e'.surjective q
    rw [mat_tensorHom]
    by_cases h1 : a = p'
    · rw [hA.mat_eq_zero_of_ne hA'.deg_eq f (a := b) (b := q')
        (fun h2 => hp (Prod.ext (congrArg e' h1.symm) (congrArg e' h2.symm))), mul_zero, zero_mul]
    · rw [hA.mat_eq_zero_of_ne hA'.deg_eq f h1, zero_mul, zero_mul]
  · exact fun h' => absurd (Finset.mem_univ _) h'
  · intro p _ hp
    rw [hA.mat_mul_apply, if_neg hp, zero_mul]
  · exact fun h' => absurd (Finset.mem_univ _) h'

/-- Twisted group algebras of one subgroup are isomorphic exactly when their functions differ
by a coboundary. -/
theorem nonempty_iso_iff (hω : IsNormalizedMulCocycle₃ ω.1)
    (hA : IsTwistedGroupAlgebra A L ψ e) (hA' : IsTwistedGroupAlgebra A' L ψ' e') :
    Nonempty (Mon.mk A ≅ Mon.mk A') ↔
      ∃ c : L → kˣ, ∀ a b : L, ψ a b * c (a * b) = c a * c b * ψ' a b := by
  constructor
  · rintro ⟨i⟩
    let f : A ⟶ A' := i.hom.hom
    have hne : ∀ a : L, mat f (e a) (e' a) ≠ 0 := fun a h0 => by
      have hid : f ≫ i.inv.hom = 𝟙 A := congrArg Mon.Hom.hom i.hom_inv_id
      have h := congrArg (fun t => mat t (e a) (e a)) hid
      change mat (f ≫ i.inv.hom) (e a) (e a) = mat (𝟙 A) (e a) (e a) at h
      rw [mat_comp_apply, mat_id_apply_self, Finset.sum_eq_zero] at h
      · exact zero_ne_one h
      · intro p _
        obtain ⟨b, rfl⟩ := e'.surjective p
        by_cases hb : a = b
        · subst hb
          rw [h0, zero_mul]
        · rw [hA.mat_eq_zero_of_ne hA'.deg_eq f hb, zero_mul]
    refine ⟨fun a => Units.mk0 _ (hne a), fun a b => Units.ext ?_⟩
    exact hA.mul_eq_of_mul_hom hA' f i.hom.isMonHom_hom.mul_hom a b
  · rintro ⟨c, hc⟩
    let D := hA.diagIso hA' c
    have : IsMonHom D.hom := by
      refine ⟨?_, ?_⟩
      · apply hom_ext
        intro i q
        cases i
        obtain ⟨b, rfl⟩ := e'.surjective q
        rw [mat_comp_apply]
        erw [Finset.sum_eq_single (e b)]
        · rw [mat_diagIso_self]
          by_cases hb : b = 1
          · subst hb
            have u := hA.mat_one_mul hω
            have u' := hA'.mat_one_mul hω
            have h1 := congrArg Units.val (hc 1 1)
            rw [mul_one, Units.val_mul, Units.val_mul, Units.val_mul] at h1
            have e2 : (ψ 1 1 : k) = c 1 * ψ' 1 1 := by
              apply mul_right_cancel₀ (Units.ne_zero (c 1))
              linear_combination h1
            apply mul_right_cancel₀ (Units.ne_zero (ψ' 1 1))
            rw [u', mul_assoc, ← e2, u]
          · rw [mat_eq_zero η[A] (fun hd => hb ?_), zero_mul,
              mat_eq_zero η[A'] (fun hd => hb ?_)]
            · change (1 : G) = A'.deg (e' b) at hd
              rw [hA'.deg_eq] at hd
              exact Subtype.ext hd.symm
            · change (1 : G) = A.deg (e b) at hd
              rw [hA.deg_eq] at hd
              exact Subtype.ext hd.symm
        · intro p _ hp
          obtain ⟨a, rfl⟩ := e.surjective p
          rw [hA.mat_diagIso_ne hA' c (fun h => hp (congrArg e h)), mul_zero]
        · exact fun h' => absurd (Finset.mem_univ _) h'
      · apply hom_ext
        rintro ⟨p, q⟩ r
        obtain ⟨a, rfl⟩ := e.surjective p
        obtain ⟨b, rfl⟩ := e.surjective q
        obtain ⟨d, rfl⟩ := e'.surjective r
        rw [mat_comp_apply, mat_comp_apply]
        erw [Finset.sum_eq_single (e (a * b)),
          Finset.sum_eq_single ((e' a, e' b) : A'.ι × A'.ι)]
        · rw [hA.mat_mul, mat_tensorHom, mat_diagIso_self, mat_diagIso_self, hA'.mat_mul_apply]
          by_cases hd : a * b = d
          · subst hd
            rw [mat_diagIso_self, if_pos rfl]
            exact congrArg Units.val (hc a b)
          · rw [hA.mat_diagIso_ne hA' c hd, if_neg (fun h => hd (e'.injective h).symm), mul_zero,
              mul_zero]
        · rintro ⟨p, q⟩ - hp
          obtain ⟨p', rfl⟩ := e'.surjective p
          obtain ⟨q', rfl⟩ := e'.surjective q
          rw [mat_tensorHom]
          by_cases h1 : a = p'
          · rw [hA.mat_diagIso_ne hA' c (a := b) (b := q') (fun h2 =>
              hp (Prod.ext (congrArg e' h1.symm) (congrArg e' h2.symm))), mul_zero, zero_mul]
          · rw [hA.mat_diagIso_ne hA' c h1, zero_mul, zero_mul]
        · exact fun h' => absurd (Finset.mem_univ _) h'
        · intro p _ hp
          rw [hA.mat_mul_apply, if_neg hp, zero_mul]
        · exact fun h' => absurd (Finset.mem_univ _) h'
    exact ⟨Mon.mkIso' D⟩

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
