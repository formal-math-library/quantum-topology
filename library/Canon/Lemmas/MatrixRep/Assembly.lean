import Canon.Lemmas.MatrixRep.Module
import Canon.Lemmas.Unicity.Existence
import Mathlib.Data.Set.Card

/-!
# From modules to classes of irreducible matrix representations

The lemmas on simple modules of `Canon/Lemmas/Unicity` (existence of a simple module over each
character of the centre, the bound on the number of simple modules over one character) are
restated here for `MatrixRep.Irrep` and its central character map, and facts about all simple
modules with a given central character are turned into facts about the fibres of that map.
`MatrixRep.Irrep.unicity_of_modules` collects them in the shape of the unicity theorem of
Frohman, Kania-Bartoszynska and Lê.
-/

namespace MatrixRep

universe u v

variable {k : Type u} {R : Type v} [Field k] [Ring R] [Algebra k R]

/-- Existence in matrix form: if finitely many elements span `R` over its centre, every character
of the centre is the central character of an irreducible matrix representation. -/
theorem exists_isIrreducible_hasCentralCharacter {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k),
      IsIrreducible ρ ∧ HasCentralCharacter ρ τ := by
  classical
  have hs : Submodule.span (Subalgebra.center k R)
      ((Finset.univ.image x : Finset R) : Set R) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hx
  obtain ⟨M, _, _, _, _, _, _, hchar⟩ :=
    Unicity.exists_isSimpleModule_character (Finset.univ.image x) hs τ
  obtain ⟨ρ, hρ, ⟨e⟩⟩ := exists_isIrreducible_linearEquiv (k := k) (R := R) M
  exact ⟨_, ρ, hρ, (hasCentralCharacter_iff_smul ρ τ).2 (smul_eq_of_linearEquiv e τ hchar)⟩

namespace Irrep

variable [IsAlgClosed k]

/-- If finitely many elements span `R` over its centre, the central character map is
surjective. -/
theorem centralCharacter_surjective {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) :
    Function.Surjective (centralCharacter (k := k) (R := R)) := by
  intro τ
  obtain ⟨n, ρ, hρ, hτ⟩ := exists_isIrreducible_hasCentralCharacter x hx τ
  exact ⟨mk ρ hρ, (centralCharacter_mk_eq_iff ρ hρ τ).2 hτ⟩

/-- If all simple modules of finite dimension with central character `τ` are isomorphic, at most
one class of irreducible representations has central character `τ`. -/
theorem eq_of_centralCharacter_eq (τ : Subalgebra.center k R →ₐ[k] k)
    (hiso : ∀ (M M' : Type u) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [IsSimpleModule R M] [FiniteDimensional k M] [AddCommGroup M'] [Module k M'] [Module R M']
      [IsScalarTower k R M'] [IsSimpleModule R M'] [FiniteDimensional k M'],
      (∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) →
      (∀ (z : Subalgebra.center k R) (m : M'), (z : R) • m = τ z • m) → Nonempty (M ≃ₗ[R] M'))
    (x₁ x₂ : Irrep k R) (h₁ : x₁.centralCharacter = τ) (h₂ : x₂.centralCharacter = τ) :
    x₁ = x₂ := by
  obtain ⟨n₁, ρ₁, hρ₁, rfl⟩ := exists_mk_eq x₁
  obtain ⟨n₂, ρ₂, hρ₂, rfl⟩ := exists_mk_eq x₂
  have : IsSimpleModule R (asModule ρ₁) := (isIrreducible_iff_isSimpleModule ρ₁).1 hρ₁
  have : IsSimpleModule R (asModule ρ₂) := (isIrreducible_iff_isSimpleModule ρ₂).1 hρ₂
  exact (mk_eq_mk_iff_nonempty_linearEquiv hρ₁ hρ₂).2 (hiso (asModule ρ₁) (asModule ρ₂)
    ((hasCentralCharacter_iff_smul ρ₁ τ).1 ((centralCharacter_mk_eq_iff ρ₁ hρ₁ τ).1 h₁))
    ((hasCentralCharacter_iff_smul ρ₂ τ).1 ((centralCharacter_mk_eq_iff ρ₂ hρ₂ τ).1 h₂)))

/-- A property of the dimensions of all simple modules of finite dimension with central
character `τ` holds for the dimension of every class of irreducible representations with central
character `τ`. -/
theorem dim_of_centralCharacter_eq (τ : Subalgebra.center k R →ₐ[k] k) (P : ℕ → Prop)
    (hP : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [IsSimpleModule R M] [FiniteDimensional k M],
      (∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) → P (Module.finrank k M))
    (x : Irrep k R) (h : x.centralCharacter = τ) : P x.dim := by
  obtain ⟨n, ρ, hρ, rfl⟩ := exists_mk_eq x
  have : IsSimpleModule R (asModule ρ) := (isIrreducible_iff_isSimpleModule ρ).1 hρ
  have := hP (asModule ρ)
    ((hasCentralCharacter_iff_smul ρ τ).1 ((centralCharacter_mk_eq_iff ρ hρ τ).1 h))
  rwa [asModule.finrank_eq] at this

/-- If `r` elements span `R` over its centre, at most `r` classes of irreducible representations
share a central character. -/
theorem encard_centralCharacter_preimage_le {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤)
    (τ : Subalgebra.center k R →ₐ[k] k) :
    (centralCharacter (k := k) (R := R) ⁻¹' {τ}).encard ≤ r := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨t, htS, htcard⟩ := Set.exists_subset_encard_eq (ENat.add_one_le_iff (by simp) |>.2 hlt)
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htcard
  have : Fintype t := htfin.fintype
  have hcard : Fintype.card t = r + 1 := by
    have h1 := Set.encard_eq_coe_toFinset_card t
    rw [htcard, Set.toFinset_card] at h1
    exact_mod_cast h1.symm
  have hrep : ∀ i : t, ∃ (n : ℕ) (ρ : R →ₐ[k] Matrix (Fin n) (Fin n) k) (h : IsIrreducible ρ),
      mk ρ h = i.1 := fun i => exists_mk_eq i.1
  choose n ρ hρ hmk using hrep
  have hsimple : ∀ i, IsSimpleModule R (asModule (ρ i)) :=
    fun i => (isIrreducible_iff_isSimpleModule (ρ i)).1 (hρ i)
  have hle := Unicity.card_le_of_span_range_center_eq_top (ι := t)
    (M := fun i => asModule (ρ i)) τ
    (fun i z m => by
      have hi : (mk (ρ i) (hρ i)).centralCharacter = τ := by
        rw [hmk i]
        exact htS i.2
      rw [(hasCentralCharacter_iff_smul (ρ i) τ).1
        ((centralCharacter_mk_eq_iff (ρ i) (hρ i) τ).1 hi) z m, algebraMap_smul])
    (fun i j hij => ⟨fun e => hij (Subtype.ext (by
      rw [← hmk i, ← hmk j]
      exact (mk_eq_mk_iff_nonempty_linearEquiv (hρ i) (hρ j)).2 ⟨e⟩))⟩)
    x hx
  omega

/-- The fibres of the central character map, from facts on modules. Let `x` span `R` over its
centre, and let `V` be a set of characters of the centre such that the simple modules of finite
dimension with central character in `V` have dimension `N` and are determined up to isomorphism
by their central character, while all simple modules of finite dimension have dimension at most
`N`. Then the central character map is surjective, its fibre over each point of `V` is a single
class of dimension `N`, and each other fibre has at most `r` classes, of dimension at most `N`. -/
theorem unicity_of_modules {r : ℕ} (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) (N : ℕ)
    (V : Set (Subalgebra.center k R →ₐ[k] k))
    (hgen : ∀ τ ∈ V, ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module R M]
      [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M],
      (∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) → Module.finrank k M = N)
    (hiso : ∀ τ ∈ V, ∀ (M M' : Type u) [AddCommGroup M] [Module k M] [Module R M]
      [IsScalarTower k R M] [IsSimpleModule R M] [FiniteDimensional k M] [AddCommGroup M']
      [Module k M'] [Module R M'] [IsScalarTower k R M'] [IsSimpleModule R M']
      [FiniteDimensional k M'],
      (∀ (z : Subalgebra.center k R) (m : M), (z : R) • m = τ z • m) →
      (∀ (z : Subalgebra.center k R) (m : M'), (z : R) • m = τ z • m) → Nonempty (M ≃ₗ[R] M'))
    (hdim : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [IsSimpleModule R M] [FiniteDimensional k M], Module.finrank k M ≤ N) :
    Function.Surjective (centralCharacter (k := k) (R := R)) ∧
      (∀ τ ∈ V, ∃! ρ : Irrep k R, ρ.centralCharacter = τ) ∧
      (∀ τ ∈ V, ∀ ρ : Irrep k R, ρ.centralCharacter = τ → ρ.dim = N) ∧
      (∀ τ ∉ V, (centralCharacter (k := k) (R := R) ⁻¹' {τ}).encard ≤ r ∧
        ∀ ρ : Irrep k R, ρ.centralCharacter = τ → ρ.dim ≤ N) := by
  refine ⟨centralCharacter_surjective x hx, fun τ hτ => ?_, fun τ hτ ρ hρ => ?_,
    fun τ _ => ⟨encard_centralCharacter_preimage_le x hx τ, fun ρ hρ => ?_⟩⟩
  · obtain ⟨ρ, hρ⟩ := centralCharacter_surjective x hx τ
    exact ⟨ρ, hρ, fun ρ' hρ' => eq_of_centralCharacter_eq τ (hiso τ hτ) ρ' ρ hρ' hρ⟩
  · exact dim_of_centralCharacter_eq τ (fun d => d = N) (fun M => hgen τ hτ M) ρ hρ
  · exact dim_of_centralCharacter_eq τ (fun d => d ≤ N) (fun M _ _ _ _ _ _ _ => hdim M) ρ hρ

end Irrep

end MatrixRep
