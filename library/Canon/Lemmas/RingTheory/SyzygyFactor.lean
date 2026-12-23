import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Beyond the global dimension an exact complex splits

Let a complex of projective modules `P q`, finite in degree `b`, be exact above `b`, over a ring
of which every finite module has projective dimension at most `d`.  Then the images of the
differential are projective from degree `b + d` on, and a linear form on `P q`, for
`b + d + 1 < q`, that vanishes on the image of `P (q + 1)` factors through the differential.

## Main results

* `LinearMap.projective_map_of_exact`: the images become projective.
* `LinearMap.exists_factor_of_exact`: the factorisation.
-/

universe u

open CategoryTheory

namespace LinearMap

variable {A V : Type u} [CommRing A] [AddCommGroup V] [Module A V] (δ : V →ₗ[A] V)
  (P : ℤ → Submodule A V) (hδ : ∀ x, δ (δ x) = 0) (hP : ∀ q, (P (q + 1)).map δ ≤ P q)
  {b : ℤ}
  (hexact : ∀ q, b < q → ∀ x ∈ P q, δ x = 0 → x ∈ (P (q + 1)).map δ)
  {d : ℕ} (hd : ∀ M : ModuleCat.{u} A, Module.Finite A M → HasProjectiveDimensionLE M d)

/-- The differential onto its image. -/
def toMap (q : ℤ) : P (q + 1) →ₗ[A] (P (q + 1)).map δ :=
  LinearMap.codRestrict _ (δ ∘ₗ (P (q + 1)).subtype) fun x => ⟨x.1, x.2, rfl⟩

theorem toMap_surjective (q : ℤ) : Function.Surjective (toMap δ P q) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

variable [∀ q, Module.Projective A (P q)]

include hδ hP hexact hd in
/-- The images of the differential are projective beyond the global dimension. -/
theorem projective_map_of_exact [Module.Finite A (P b)] {q : ℤ} (hq : b + d ≤ q) :
    Module.Projective A ((P (q + 1)).map δ) := by
  have hPproj : ∀ q, Projective (ModuleCat.of A (P q)) := fun q =>
    (IsProjective.iff_projective (R := A) (P q)).1 inferInstance
  have hsyz : ∀ j : ℕ,
      HasProjectiveDimensionLE (ModuleCat.of A ((P (b + j + 1)).map δ)) (d - j) := by
    intro j
    induction j with
    | zero =>
      let N := ((P (b + 1)).map δ).comap (P b).subtype
      have hZ : HasProjectiveDimensionLE (ModuleCat.of A (P b ⧸ N)) (d + 1) :=
        have := hd (ModuleCat.of A (P b ⧸ N)) (inferInstanceAs (Module.Finite A (P b ⧸ N)))
        hasProjectiveDimensionLT_of_ge _ (d + 1) _ (by omega)
      rw [Nat.cast_zero, add_zero, Nat.sub_zero]
      let α : (P (b + 1)).map δ →ₗ[A] P b := Submodule.inclusion (hP b)
      have hαπ : Function.Exact α N.mkQ := fun x => by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨fun h => ⟨⟨x.1, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩
      exact ((ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero α N.mkQ hαπ.linearMap_comp_eq_zero) hαπ
        (Submodule.inclusion_injective (hP b))
        N.mkQ_surjective).hasProjectiveDimensionLT_X₃_iff d (hPproj b)).1 hZ
    | succ j ih =>
      rw [show b + ((j + 1 : ℕ) : ℤ) + 1 = b + j + 1 + 1 by push_cast; ring]
      let α : (P (b + j + 1 + 1)).map δ →ₗ[A] P (b + j + 1) :=
        Submodule.inclusion (hP (b + j + 1))
      have hαβ : Function.Exact α (toMap δ P (b + j)) := fun x => by
        refine ⟨fun h => ⟨⟨x.1, hexact _ (by omega) x.1 x.2 (congrArg Subtype.val h)⟩, rfl⟩, ?_⟩
        rintro ⟨⟨_, u, -, rfl⟩, rfl⟩
        exact Subtype.ext (hδ u)
      exact ((ModuleCat.shortComplex_shortExact
        (ModuleCat.shortComplexOfCompEqZero α (toMap δ P (b + j)) hαβ.linearMap_comp_eq_zero) hαβ
        (Submodule.inclusion_injective (hP _))
        (toMap_surjective δ P _)).hasProjectiveDimensionLT_X₃_iff (d - (j + 1)) (hPproj _)).1
        (hasProjectiveDimensionLT_of_ge _ (d - j + 1) _ (by omega))
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = b + j := ⟨(q - b).toNat, by omega⟩
  have h := hsyz j
  rw [Nat.sub_eq_zero_of_le (by omega)] at h
  exact (IsProjective.iff_projective (R := A) ((P (b + j + 1)).map δ)).2
    ((projective_iff_hasProjectiveDimensionLE_zero _).2 h)

include hδ hP hexact hd in
/-- A form vanishing on the boundaries factors through the differential beyond the global
dimension. -/
theorem exists_factor_of_exact [Module.Finite A (P b)] {q : ℤ} (hq : b + d ≤ q) {N : Type*}
    [AddCommGroup N] [Module A N] (Φ : V →ₗ[A] N)
    (hΦ : ∀ x ∈ P (q + 1 + 1 + 1), Φ (δ x) = 0) :
    ∃ Ψ : P (q + 1) →ₗ[A] N, ∀ (x : V) (hx : x ∈ P (q + 1 + 1)),
      Φ x = Ψ ⟨δ x, hP (q + 1) ⟨x, hx, rfl⟩⟩ := by
  have := projective_map_of_exact δ P hδ hP hexact hd hq
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (toMap δ P q) LinearMap.id
    (toMap_surjective δ P q)
  have := projective_map_of_exact δ P hδ hP hexact hd (q := q + 1) (by omega)
  obtain ⟨τ, hτ⟩ := Module.projective_lifting_property (toMap δ P (q + 1)) LinearMap.id
    (toMap_surjective δ P (q + 1))
  let π : P (q + 1) →ₗ[A] (P (q + 1 + 1)).map δ :=
    LinearMap.codRestrict _ ((P (q + 1)).subtype ∘ₗ (LinearMap.id - σ ∘ₗ toMap δ P q))
      fun x => hexact _ (by omega) _ (x - σ (toMap δ P q x)).2 (by
        change δ (x.1 - (σ (toMap δ P q x)).1) = 0
        rw [map_sub, sub_eq_zero]
        exact (congrArg Subtype.val (LinearMap.congr_fun hσ (toMap δ P q x))).symm)
  refine ⟨Φ ∘ₗ (P (q + 1 + 1)).subtype ∘ₗ τ ∘ₗ π, fun x hx => ?_⟩
  let y : (P (q + 1 + 1)).map δ := ⟨δ x, x, hx, rfl⟩
  have hπy : π ⟨y.1, hP _ y.2⟩ = y := Subtype.ext (by
    change y.1 - (σ (toMap δ P q ⟨y.1, hP _ y.2⟩)).1 = y.1
    rw [show toMap δ P q ⟨y.1, hP _ y.2⟩ = 0 from Subtype.ext (hδ x), map_zero]
    exact sub_zero _)
  change Φ x = Φ (τ (π ⟨y.1, hP _ y.2⟩)).1
  rw [hπy, ← sub_eq_zero, ← map_sub]
  obtain ⟨u, hu, e⟩ := hexact (q + 1 + 1) (by omega) _ (sub_mem hx (τ y).2) (by
    rw [map_sub, sub_eq_zero]
    exact (congrArg Subtype.val (LinearMap.congr_fun hτ y)).symm)
  rw [← e]
  exact hΦ u hu

end LinearMap
