/-
Maps out of the character ring of a group with finitely many characters and no nilpotents.
-/
import Canon.Lemmas.CharacterVariety.CoordinateRings

/-!
# Character schemes that are finite and reduced

When the universal character ring of a finitely generated group is reduced and has finitely many
complex points, each point has an idempotent that takes the value one there and zero at the others.
An algebra map to a ring in which that idempotent can only become one is therefore constant. Such a
map is the restriction of the point; this is how the absence of infinitesimal deformations of
characters is used.

## Main results

* `FarTopology.SkeinFloer.exists_idempotent_apply`: the idempotent of a point.
* `FarTopology.SkeinFloer.algHom_eq_algebraMap_of_isReduced`: a map from the character ring to an
  algebra with a map to `ℂ` whose kernel consists of nilpotents is constant.
-/

open CharacterVariety

namespace FarTopology.SkeinFloer

/-- Two points of a commutative algebra that differ can be separated by an element taking the
values one and zero there. -/
theorem exists_apply_eq_one_apply_eq_zero {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {p q : A →ₐ[k] k} (hne : p ≠ q) : ∃ a : A, p a = 1 ∧ q a = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hne
  refine ⟨(p a - q a)⁻¹ • (a - algebraMap k A (q a)), ?_, ?_⟩
  · simp [sub_ne_zero.2 ha]
  · simp

/-- An algebra with finitely many points has, for each point, an element with value one there
and zero at all the others. -/
theorem exists_apply_eq_one_forall_ne {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    [Finite (A →ₐ[k] k)] (p : A →ₐ[k] k) :
    ∃ e : A, p e = 1 ∧ ∀ q : A →ₐ[k] k, q ≠ p → q e = 0 := by
  classical
  have := Fintype.ofFinite (A →ₐ[k] k)
  choose f hf₁ hf₂ using fun q : {q : A →ₐ[k] k // q ≠ p} =>
    exists_apply_eq_one_apply_eq_zero (Ne.symm q.2)
  refine ⟨∏ q, f q, ?_, fun q hq => ?_⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun q _ => hf₁ q
  · rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨q, hq⟩) (hf₂ ⟨q, hq⟩)

variable {Γ : Type*} [Group Γ] [Group.FG Γ]

/-- An element of a reduced character ring of a finitely generated group that vanishes at every
complex point is zero. -/
theorem eq_zero_of_forall_point [IsReduced (CharRing ℂ Γ)] {a : CharRing ℂ Γ}
    (h : ∀ p : CharRing ℂ Γ →ₐ[ℂ] ℂ, p a = 0) : a = 0 := by
  have hft : Algebra.FiniteType ℂ (RepRing ℂ Γ) := RepRing.finiteType ℂ
  obtain ⟨n, hn⟩ := Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := (a : RepRing ℂ Γ)) fun f => h (f.comp (CharRing ℂ Γ).val)
  have hnil : IsNilpotent a :=
    ⟨n, Subtype.ext (by rw [SubmonoidClass.coe_pow, hn, ZeroMemClass.coe_zero])⟩
  exact hnil.eq_zero

/-- **The idempotent of a point** of a character ring that is reduced and has finitely many
complex points. -/
theorem exists_idempotent_apply [IsReduced (CharRing ℂ Γ)] [Finite (CharRing ℂ Γ →ₐ[ℂ] ℂ)]
    (p : CharRing ℂ Γ →ₐ[ℂ] ℂ) :
    ∃ e : CharRing ℂ Γ, IsIdempotentElem e ∧ p e = 1 ∧ ∀ a, a * e = p a • e := by
  obtain ⟨e, he, he'⟩ := exists_apply_eq_one_forall_ne p
  have key : ∀ a, a * e = p a • e := fun a => sub_eq_zero.1 <| eq_zero_of_forall_point fun q => by
    by_cases hq : q = p
    · subst hq
      simp [he]
    · simp [he' q hq]
  refine ⟨e, ?_, he, key⟩
  unfold IsIdempotentElem
  rw [key, he, one_smul]

/-- **A reduced finite character scheme has no infinitesimal deformations.** An algebra map from
the character ring to an algebra `B` with a map to `ℂ` that has only nilpotents in its kernel is
constant. -/
theorem algHom_eq_algebraMap_of_isReduced [IsReduced (CharRing ℂ Γ)]
    [Finite (CharRing ℂ Γ →ₐ[ℂ] ℂ)] {B : Type*} [CommRing B] [Algebra ℂ B] (π : B →ₐ[ℂ] ℂ)
    (hπ : ∀ b, π b = 0 → IsNilpotent b) (φ : CharRing ℂ Γ →ₐ[ℂ] B) (a : CharRing ℂ Γ) :
    φ a = algebraMap ℂ B (π (φ a)) := by
  obtain ⟨e, hee, he, key⟩ := exists_idempotent_apply (π.comp φ)
  have hfe : φ e = 1 := by
    refine sub_eq_zero.1 (IsNilpotent.eq_zero_of_isIdempotentElem ?_ ?_) |>.symm
    · exact (hee.map φ).one_sub
    · refine hπ _ ?_
      rw [map_sub, map_one]
      exact sub_eq_zero.2 he.symm
  have h := congrArg φ (key a)
  rwa [map_mul, map_smul, hfe, mul_one, Algebra.smul_def, mul_one] at h

end FarTopology.SkeinFloer
