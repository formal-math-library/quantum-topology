/-
The unicity theorem for affine almost Azumaya algebras with the bound on the exceptional fibres,
in terms of classical shadows.
-/
import Canon.Lemmas.MatrixRep.Assembly
import Canon.Lemmas.MatrixRep.ClassicalShadow
import Canon.Lemmas.Unicity.AlmostAzumaya

/-!
# Unicity with a bound on the exceptional fibres, in terms of classical shadows

Let `A` be an affine almost Azumaya algebra over an algebraically closed field `k`, with centre
`Z`, spanned over `Z` by `r` elements.  The classical shadow of a class of irreducible
representations is the point of the maximal spectrum of `Z` given by its central character.
There are a dense open set `U` of the maximal spectrum and a number `N`, whose square is the rank
of `A` over `Z`, such that every point of `U` is the classical shadow of exactly one class, of
dimension `N`, and every other point is the classical shadow of at most `r` classes, each of
dimension at most `N`.  This is the unicity theorem of Frohman, Kania-Bartoszynska and Lê
(`Unicity.exists_irrep_unicity`, `MatrixRep.Irrep.encard_centralCharacter_preimage_le`) read on
the maximal spectrum: the characters of `Z` are the points of its maximal spectrum
(`Unicity.surjective_kerMaximal`, `Unicity.injective_kerMaximal`).

## Main results

* `Unicity.exists_classicalShadow_unicity`: the theorem.
-/

namespace Unicity

universe u v

open MatrixRep

/-- **Unicity in terms of classical shadows, with the bound on the exceptional fibres.**  Let `A`
be an affine almost Azumaya algebra over an algebraically closed field `k`, with centre `Z`.
There are a dense open set `U` of maximal ideals of `Z` and numbers `r` and `N` such that every
point of `U` is the classical shadow of exactly one class of irreducible representations of `A`;
every class with classical shadow in `U` has dimension `N`, and `N ^ 2` is the rank of `A` over
`Z`; and every point outside `U` is the classical shadow of at most `r` classes, each of
dimension at most `N`. -/
theorem exists_classicalShadow_unicity (k : Type u) (A : Type v) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] (hA : IsAffineAlmostAzumaya k A) :
    ∃ (U : Set (MaximalSpectrum (Subalgebra.center k A))) (r N : ℕ),
      IsOpen U ∧ Dense U ∧
      (∀ y ∈ U, ∃! ρ : MatrixRep.Irrep k A, ρ.classicalShadow = y) ∧
      (∀ ρ : MatrixRep.Irrep k A, ρ.classicalShadow ∈ U → ρ.dim = N) ∧
      Ring.rankOverCenterB A = ((N ^ 2 : ℕ) : Cardinal) ∧
      ∀ y ∉ U, (MatrixRep.Irrep.classicalShadow (k := k) (R := A) ⁻¹' {y}).encard ≤ r ∧
        ∀ ρ : MatrixRep.Irrep k A, ρ.classicalShadow = y → ρ.dim ≤ N := by
  classical
  obtain ⟨hfg, ⟨hnt, hp⟩, hfin⟩ := hA
  have : IsDomain (Subalgebra.center k A) := center_isDomain_of_prime hp
  obtain ⟨s, hs⟩ := id hfin
  have : Algebra.FiniteType k (Subalgebra.center k A) := finiteType_center_of_span_eq_top k A s hs
  obtain ⟨N, c, -, hc, hrank, hsurj, hle, huniq, -⟩ := exists_irrep_unicity.{u, v, 0} k A hp
  -- the elements of `s`, numbered
  have hx : Submodule.span (Subalgebra.center k A)
      (Set.range fun j : Fin s.card => (s.equivFin.symm j : A)) = ⊤ := by
    rw [← hs]
    congr 1
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      exact (s.equivFin.symm j).2
    · intro ha
      refine ⟨s.equivFin ⟨a, ha⟩, ?_⟩
      change ((s.equivFin.symm (s.equivFin ⟨a, ha⟩) : s) : A) = a
      rw [Equiv.symm_apply_apply]
  -- the classical shadow is the kernel of the central character
  have hsh : ∀ ρ : MatrixRep.Irrep k A, ∀ τ : Subalgebra.center k A →ₐ[k] k,
      ρ.classicalShadow = AlgHom.kerMaximal k _ τ ↔ ρ.centralCharacter = τ := fun ρ τ => by
    rw [Irrep.classicalShadow_eq_kerMaximal]
    exact (injective_kerMaximal k _).eq_iff
  refine ⟨{m | c ∉ m.asIdeal}, s.card, N, isOpen_setOf_notMem_asIdeal _ c,
    dense_setOf_notMem_asIdeal k _ hc, fun y hy => ?_, fun ρ hρ => ?_, hrank, fun y _ => ?_⟩
  · obtain ⟨τ, rfl⟩ := surjective_kerMaximal k _ y
    obtain ⟨ρ, hρ⟩ := hsurj τ
    refine ⟨ρ, (hsh ρ τ).2 hρ, fun ρ' hρ' => ?_⟩
    have h1 : ρ'.centralCharacter = τ := (hsh ρ' τ).1 hρ'
    exact (huniq ρ' ρ (h1.trans hρ.symm) (by rw [h1]; exact hy)).1
  · rw [Irrep.classicalShadow_eq_kerMaximal] at hρ
    exact (huniq ρ ρ rfl hρ).2
  · obtain ⟨τ, rfl⟩ := surjective_kerMaximal k _ y
    have hpre : MatrixRep.Irrep.classicalShadow (k := k) (R := A) ⁻¹'
        {AlgHom.kerMaximal k _ τ} = MatrixRep.Irrep.centralCharacter ⁻¹' {τ} := by
      ext ρ
      exact hsh ρ τ
    rw [hpre]
    exact ⟨Irrep.encard_centralCharacter_preimage_le _ hx τ, fun ρ _ => hle ρ⟩

end Unicity
