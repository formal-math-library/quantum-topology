/-
The degree of the determinant line of a complex.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Line
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Euler characteristic of a complex

The difference of the ranks of the cohomology groups of a complex in degrees `0` and `1` is the
difference of the ranks of every free resolution.

## Main statements

* `StatementNotions.OpenModuli.eulerChar_eq_of_isQuis`
* `StatementNotions.OpenModuli.eulerChar_eq_of_res`
-/

open DetCohomology Module LinearMap

universe u v

namespace StatementNotions.OpenModuli

variable {M₀ M₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] {d : M₀ →ₗ[ℤ] M₁}

/-- The Euler characteristic of the cohomology of a complex. -/
noncomputable def eulerChar (d : M₀ →ₗ[ℤ] M₁) : ℤ :=
  finrank ℤ (ker d) - finrank ℤ (M₁ ⧸ range d)

/-- Maps bijective on cohomology preserve the Euler characteristic. -/
theorem eulerChar_eq_of_maps {N₀ N₁ : Type v} [AddCommGroup N₀] [AddCommGroup N₁]
    {d' : N₀ →ₗ[ℤ] N₁} {f : M₀ →ₗ[ℤ] N₀} {g : M₁ →ₗ[ℤ] N₁} (comm : ∀ m, d' (f m) = g (d m))
    (inj₀ : ∀ m, d m = 0 → f m = 0 → m = 0) (surj₀ : ∀ n, d' n = 0 → ∃ m, d m = 0 ∧ f m = n)
    (inj₁ : ∀ y n, g y = d' n → ∃ m, d m = y) (surj₁ : ∀ n, ∃ y m, n = g y + d' m) :
    eulerChar d = eulerChar d' := by
  have h₀ : ∀ m ∈ ker d, f m ∈ ker d' := fun m hm => by
    rw [mem_ker, comm, mem_ker.1 hm, map_zero]
  have h₁ : range d ≤ (range d').comap g := by
    rintro _ ⟨m, rfl⟩
    exact ⟨f m, comm m⟩
  have b₀ : Function.Bijective (f.restrict h₀) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun m hm => Subtype.ext (inj₀ m.1 m.2
      (congrArg Subtype.val hm)), fun n => ?_⟩
    obtain ⟨m, hm, hmn⟩ := surj₀ n.1 n.2
    exact ⟨⟨m, hm⟩, Subtype.ext hmn⟩
  have b₁ : Function.Bijective ((range d).mapQ (range d') g h₁) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨y, rfl⟩ := (range d).mkQ_surjective q
      obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
      exact (Submodule.Quotient.mk_eq_zero _).2 (inj₁ y n hn.symm)
    · obtain ⟨n, rfl⟩ := (range d').mkQ_surjective q
      obtain ⟨y, m, rfl⟩ := surj₁ n
      refine ⟨(range d).mkQ y, ?_⟩
      refine (Submodule.Quotient.eq _).2 ⟨-m, ?_⟩
      rw [map_neg]
      abel
  rw [eulerChar, eulerChar, (LinearEquiv.ofBijective _ b₀).finrank_eq,
    (LinearEquiv.ofBijective _ b₁).finrank_eq]

theorem eulerChar_eq_of_isQuis {N₀ N₁ : Type u} [AddCommGroup N₀] [AddCommGroup N₁]
    {d' : N₀ →ₗ[ℤ] N₁} {φ : Square d d'} (h : φ.IsQuis) : eulerChar d = eulerChar d' :=
  eulerChar_eq_of_maps φ.comm h.inj₀ h.surj₀ h.inj₁ h.surj₁

/-- The Euler characteristic of the cohomology is that of every free resolution. -/
theorem eulerChar_eq_of_res (a : Res d) : eulerChar d = a.1.cx.rk₀ - a.1.cx.rk₁ := by
  rw [← eulerChar_eq_of_maps (d := a.1.cx.d.mulVecLin) a.1.comm a.2.inj₀ a.2.surj₀ a.2.inj₁
    a.2.surj₁, eulerChar]
  have h₀ := Submodule.finrank_quotient_add_finrank (ker a.1.cx.d.mulVecLin)
  have h₁ := Submodule.finrank_quotient_add_finrank (range a.1.cx.d.mulVecLin)
  rw [a.1.cx.d.mulVecLin.quotKerEquivRange.finrank_eq, finrank_fin_fun] at h₀
  rw [finrank_fin_fun] at h₁
  omega

end StatementNotions.OpenModuli
