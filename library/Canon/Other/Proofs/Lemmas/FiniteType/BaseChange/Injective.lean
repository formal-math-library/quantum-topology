import Canon.Other.Proofs.FiniteType.Jacobi.BaseChange
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Change of coefficients from a field loses nothing

A field has a linear retraction from every ring it maps to. Applied to the coefficients it carries
the relations between Jacobi diagrams back to relations, the relations having integer coefficients.

## Main results

* `Canon.FiniteType.JacobiModule.mapCoeff_injective`
-/

noncomputable section

namespace Canon.FiniteType

variable {K S : Type*} [Field K] [CommRing S] [Nontrivial S] {X : Skeleton} {C : Type*}
  {P : JacobiDiagram X C → Prop}

/-- Change of coefficients along a homomorphism from a field is injective. -/
theorem JacobiModule.mapCoeff_injective (f : K →+* S) :
    Function.Injective (mapCoeff (P := P) f) := by
  let _ : Algebra K S := f.toAlgebra
  obtain ⟨p, hp⟩ := (Algebra.linearMap K S).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (FaithfulSMul.algebraMap_injective K S))
  have hp' : ∀ q : K, p (f q) = q := fun q => LinearMap.congr_fun hp q
  let F : ({D // P D} →₀ S) →+ JacobiModule K P :=
    (ofCombination (R := K)).toAddMonoidHom.comp
      (Finsupp.mapRange.addMonoidHom p.toAddMonoidHom)
  have key : ∀ r ∈ jacobiRelationSubmodule S P, ∀ c : S, F (c • r) = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      intro c
      obtain ⟨r₀, rfl, h₀⟩ : ∃ r₀ : {D // P D} →₀ K,
          r₀.mapRange f (map_zero _) = r ∧ r₀.mapDomain Subtype.val ∈ jacobiRelations K := by
        have hinj := Finsupp.mapDomain_injective (M := S)
          (Subtype.val_injective (p := fun D => P D))
        have lift : ∀ s : JacobiDiagram X C →₀ K, s ∈ jacobiRelations K →
            s.mapRange f (map_zero _) = r.mapDomain Subtype.val →
            ∃ r₀ : {D // P D} →₀ K, r₀.mapRange f (map_zero _) = r ∧
              r₀.mapDomain Subtype.val ∈ jacobiRelations K := by
          intro s hs e
          refine ⟨r.mapRange p (map_zero p), hinj ?_, ?_⟩
          · rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add _),
              Finsupp.mapDomain_mapRange _ _ _ _ (map_add p), ← e]
            ext D
            simp only [Finsupp.mapRange_apply, hp']
          · rw [Finsupp.mapDomain_mapRange _ _ _ _ (map_add p), ← e]
            convert hs using 1
            ext D
            simp only [Finsupp.mapRange_apply, hp']
        rcases hr with ((⟨D, D', i, e⟩ | ⟨D, w, e⟩) | ⟨D, u, i, w, j, huw, he, e⟩) |
          ⟨U, x, q, hq, e⟩
        · exact lift _ (Or.inl <| Or.inl <| Or.inl ⟨D, D', i, rfl⟩) (by
            simp [e, Finsupp.mapRange_sub, Finsupp.mapRange_single])
        · exact lift _ (Or.inl <| Or.inl <| Or.inr ⟨D, w, rfl⟩) (by
            simp [e, Finsupp.mapRange_add, Finsupp.mapRange_single])
        · exact lift _ (Or.inl <| Or.inr ⟨D, u, i, w, j, huw, he, rfl⟩) (by
            simp [e, Finsupp.mapRange_add, Finsupp.mapRange_single])
        · exact lift _ (Or.inr ⟨U, x, q, hq, rfl⟩) (by
            simp [e, Finsupp.mapRange_add, Finsupp.mapRange_sub, Finsupp.mapRange_single])
      have e : Finsupp.mapRange.addMonoidHom p.toAddMonoidHom
          (c • r₀.mapRange f (map_zero _)) = p c • r₀ := by
        ext D
        change p (c * f (r₀ D)) = p c * r₀ D
        rw [mul_comm c, show f (r₀ D) * c = r₀ D • c from (Algebra.smul_def _ _).symm, map_smul,
          smul_eq_mul, mul_comm]
      change ofCombination (Finsupp.mapRange.addMonoidHom p.toAddMonoidHom _) = 0
      rw [e, map_smul, ofCombination_eq_zero h₀, smul_zero]
    | zero => intro c; rw [smul_zero, map_zero]
    | add a b _ _ ha hb => intro c; rw [smul_add, map_add, ha, hb, add_zero]
    | smul d a _ ha => intro c; rw [smul_smul, ha]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  obtain ⟨r, rfl⟩ : ∃ r, ofCombination r = u := Submodule.Quotient.mk_surjective _ u
  rw [mapCoeff_ofCombination] at hu
  have h := key _ ((Submodule.Quotient.mk_eq_zero _).1 hu) 1
  rw [one_smul] at h
  have e : Finsupp.mapRange.addMonoidHom p.toAddMonoidHom (r.mapRange f (map_zero _)) = r := by
    ext D
    exact hp' _
  change ofCombination (Finsupp.mapRange.addMonoidHom p.toAddMonoidHom _) = 0 at h
  rwa [e] at h

end Canon.FiniteType

end
