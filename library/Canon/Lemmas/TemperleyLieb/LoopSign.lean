/-
The change of sign of the loop value of the Temperley–Lieb algebra, and the left-right
reflection of the generators.
-/
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Lemmas.TemperleyLieb.Mirror

/-!
# The loop values `δ` and `-δ` give isomorphic Temperley–Lieb algebras

Changing the sign of every generator changes the sign of the loop value: the elements `-uᵢ` of
the Temperley–Lieb algebra with loop value `-δ` satisfy the relations of the generators of the
algebra with loop value `δ`.  As the algebra is presented by its generators and relations
(`TemperleyLiebB.TL.exists_algHom_of_relations`), this gives an isomorphism of algebras
`TL k δ n ≃ₐ[k] TL k (-δ) n` that sends each generator to its negative
(`TemperleyLiebB.TL.exists_algEquiv_neg_gen`) and every diagram to plus or minus itself
(`TemperleyLiebB.TL.algHom_basis_eq_or_eq_neg`).  In terms of the composition of combinations
of diagrams this is `TemperleyLiebB.exists_linearEquiv_compose_neg`.

The left-right reflection sends the generator at the strands `i`, `i + 1` to the generator at the
strands `n - 2 - i`, `n - 1 - i` (`TemperleyLiebB.Diagram.mirrorCast_cupCap`).
-/

namespace TemperleyLiebB

namespace TL

universe u

variable {k : Type u} [CommRing k] {δ : k} {n : ℕ}

/-- The negatives of the generators of the Temperley–Lieb algebra with loop value `-δ` satisfy
the relations of the generators for the loop value `δ`: there is a homomorphism of algebras from
the algebra with loop value `δ` to the algebra with loop value `-δ` that sends every generator to
the negative of the generator with the same index. -/
theorem exists_algHom_neg_gen (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    ∃ f : TL k δ n →ₐ[k] TL k (-δ) n,
      ∀ (i : ℕ) (hi : i + 1 < n), f (gen k δ i hi) = -gen k (-δ) i hi := by
  classical
  have hb : ∀ (i : ℕ) (hi : i + 1 < n),
      (if hi : i + 1 < n then -gen k (-δ) i hi else (0 : TL k (-δ) n)) = -gen k (-δ) i hi :=
    fun i hi => dif_pos hi
  obtain ⟨f, hf⟩ := exists_algHom_of_relations (k := k) (δ := δ) (n := n)
    (fun i => if hi : i + 1 < n then -gen k (-δ) i hi else (0 : TL k (-δ) n))
    (fun i hi => by
      simp only [hb i hi]
      rw [neg_mul_neg, gen_mul_self, neg_smul, smul_neg])
    (fun i j hi hj hij => by
      simp only [hb i hi, hb j hj]
      rw [neg_mul_neg, mul_neg, gen_mul_gen_mul_gen i j hi hj (by omega)])
    (fun i j hi hj hij => by
      simp only [hb i hi, hb j hj]
      rw [neg_mul_neg, neg_mul_neg]
      exact gen_mul_gen_comm i j hj hij)
  exact ⟨f, fun i hi => (hf i hi).trans (hb i hi)⟩

/-- Two homomorphisms of algebras out of a Temperley–Lieb algebra that agree on the generators
are equal. -/
theorem algHom_ext_gen {A : Type*} [Semiring A] [Algebra k A] {f g : TL k δ n →ₐ[k] A}
    (h : ∀ (i : ℕ) (hi : i + 1 < n), f (gen k δ i hi) = g (gen k δ i hi)) : f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_gen_eq_top (k := k) (δ := δ) (n := n)) ?_
  rintro x ⟨i, hi, rfl⟩
  exact h i hi

/-- **The Temperley–Lieb algebras with loop values `δ` and `-δ` are isomorphic**: there is an
isomorphism of algebras that sends every generator to the negative of the generator with the same
index. -/
theorem exists_algEquiv_neg_gen (k : Type u) [CommRing k] (δ : k) (n : ℕ) :
    ∃ e : TL k δ n ≃ₐ[k] TL k (-δ) n,
      ∀ (i : ℕ) (hi : i + 1 < n), e (gen k δ i hi) = -gen k (-δ) i hi := by
  obtain ⟨f, hf⟩ := exists_algHom_neg_gen k δ n
  obtain ⟨g', hg'⟩ := exists_algHom_neg_gen k (-δ) n
  -- the algebra with loop value `-(-δ)` is the algebra with loop value `δ`
  have key : ∀ ε : k, ε = δ → ∀ g : TL k (-δ) n →ₐ[k] TL k ε n,
      (∀ (i : ℕ) (hi : i + 1 < n), g (gen k (-δ) i hi) = -gen k ε i hi) →
      ∃ e : TL k δ n ≃ₐ[k] TL k (-δ) n,
        ∀ (i : ℕ) (hi : i + 1 < n), e (gen k δ i hi) = -gen k (-δ) i hi := by
    rintro ε rfl g hg
    refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, hf⟩
    · refine algHom_ext_gen fun i hi => ?_
      rw [AlgHom.comp_apply, hg i hi, map_neg, hf i hi, neg_neg, AlgHom.id_apply]
    · refine algHom_ext_gen fun i hi => ?_
      rw [AlgHom.comp_apply, hf i hi, map_neg, hg i hi, neg_neg, AlgHom.id_apply]
  exact key (- -δ) (neg_neg δ) g' hg'

/-- A homomorphism of algebras between Temperley–Lieb algebras on the same number of strands
that sends every generator to the negative of the generator with the same index sends every
diagram to itself or to its negative. -/
theorem algHom_basis_eq_or_eq_neg {ε : k} (f : TL k δ n →ₐ[k] TL k ε n)
    (hf : ∀ (i : ℕ) (hi : i + 1 < n), f (gen k δ i hi) = -gen k ε i hi) (D : Diagram n n) :
    f (basis k δ n D) = basis k ε n D ∨ f (basis k δ n D) = -basis k ε n D := by
  induction D using Diagram.induction_cupCap with
  | hid =>
    left
    rw [basis_id, basis_id, map_one]
  | hstep d i hi ih hloop =>
    have e : ∀ η : k, gen k η i hi * basis k η n d = basis k η n (d.comp (Diagram.cupCap i hi)) :=
      fun η => by rw [gen_eq, basis_mul_basis, hloop, pow_zero, one_smul]
    rw [← e δ, ← e ε, map_mul, hf i hi]
    rcases ih with h | h
    · right
      rw [h, neg_mul]
    · left
      rw [h, neg_mul_neg]

end TL

open Finsupp

variable {k : Type*} [CommRing k]

/-- **Changing the sign of the loop value.**  For every loop value `δ` and every number `n` of
strands there is a linear automorphism `φ` of the module of combinations of diagrams on `n`
strands which fixes the identity diagram, carries the composition with loop value `δ` to the
composition with loop value `-δ`, sends every generator to its negative and sends every diagram
to itself or to its negative.  So the diagram algebras with loop values `δ` and `-δ` are
isomorphic. -/
theorem exists_linearEquiv_compose_neg (δ : k) (n : ℕ) :
    ∃ φ : (Diagram n n →₀ k) ≃ₗ[k] (Diagram n n →₀ k),
      φ (single (Diagram.id n) 1) = single (Diagram.id n) 1 ∧
      (∀ x y, φ (compose δ x y) = compose (-δ) (φ x) (φ y)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        φ (single (Diagram.cupCap i hi) 1) = -single (Diagram.cupCap i hi) 1) ∧
      ∀ D : Diagram n n, φ (single D 1) = single D 1 ∨ φ (single D 1) = -single D 1 := by
  obtain ⟨e, he⟩ := TL.exists_algEquiv_neg_gen k δ n
  refine ⟨e.toLinearEquiv, ?_, fun x y => ?_, fun i hi => ?_, fun D => ?_⟩
  · exact map_one e
  · have h := map_mul e (show TL k δ n from y) (show TL k δ n from x)
    rw [TL.mul_def, TL.mul_def] at h
    exact h
  · exact he i hi
  · exact TL.algHom_basis_eq_or_eq_neg (e : TL k δ n →ₐ[k] TL k (-δ) n) he D

/-! ### The left-right reflection of the generators -/

/-- The left-right reflection of the pairing of the generator at the strands `i`, `i + 1` on `n`
strands is the pairing of the generator at the strands `n - 2 - i`, `n - 1 - i`. -/
theorem mirrorCast_cupCapPartner {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    mirrorCast rfl rfl (cupCapPartner i h) = cupCapPartner (n - 2 - i) (by omega) := by
  funext x
  rw [mirrorCast_rfl_apply]
  rcases x with j | j
  · have hj := j.isLt
    simp only [mirrorEquiv_inl, cupCapPartner, Fin.cast_refl, id_eq, Fin.val_rev]
    split_ifs <;>
      first
      | omega
      | (simp only [mirrorEquiv_inl, mirrorEquiv_inr, Fin.cast_refl, id_eq, Sum.inl.injEq,
          Fin.ext_iff, Fin.val_rev, Fin.rev_rev]; omega)
      | simp [mirrorEquiv_inr]
  · have hj := j.isLt
    simp only [mirrorEquiv_inr, cupCapPartner, Fin.cast_refl, id_eq, Fin.val_rev]
    split_ifs <;>
      first
      | omega
      | (simp only [mirrorEquiv_inl, mirrorEquiv_inr, Fin.cast_refl, id_eq, Sum.inr.injEq,
          Fin.ext_iff, Fin.val_rev, Fin.rev_rev]; omega)
      | simp [mirrorEquiv_inl]

/-- **The left-right reflection exchanges the generators `uᵢ` and `uₙ₋ᵢ`** (in the numbering of
the sources, from `1` to `n - 1`): the reflection of the diagram of the generator at the strands
`i`, `i + 1`, counted from `0`, is the diagram of the generator at the strands `n - 2 - i`,
`n - 1 - i`. -/
theorem Diagram.mirrorCast_cupCap {n : ℕ} (i : ℕ) (h : i + 1 < n) :
    (Diagram.cupCap i h).mirrorCast rfl rfl = Diagram.cupCap (n - 2 - i) (by omega) :=
  Subtype.ext (mirrorCast_cupCapPartner i h)

/-- The left-right reflection, on combinations of diagrams, sends the generator at the strands
`i`, `i + 1` to the generator at the strands `n - 2 - i`, `n - 1 - i`; with
`TemperleyLiebB.mirrorLin_compose` and `TemperleyLiebB.mirrorLin_mirrorLin` this makes the
reflection the automorphism `uᵢ ↦ uₙ₋ᵢ` of the diagram algebra. -/
theorem mirrorLin_single_cupCap {n : ℕ} (i : ℕ) (h : i + 1 < n) (r : k) :
    mirrorLin rfl rfl (single (Diagram.cupCap i h) r) =
      single (Diagram.cupCap (n - 2 - i) (by omega)) r := by
  rw [mirrorLin_single, Diagram.mirrorCast_cupCap]

end TemperleyLiebB
