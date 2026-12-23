import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.CategoryTheory.Abelian.Injective.Dimension

/-!
# Injective dimension over an Ore extension

Let a ring `B` be free over `A` on the powers of an element `t` whose commutators with `A` lie in
`A`, such as the Weyl algebra over the polynomials in the derivation.  A module over `B` that is
injective over `A` has injective dimension at most one.

## Main results

* `ModuleCat.hasInjectiveDimensionLT_two_of_restrictScalars`
-/

noncomputable section

universe u

open CategoryTheory

namespace ModuleCat

variable {A B : Type u} [Ring A] [Ring B] (f : A →+* B) (t : B) (M : ModuleCat.{u} B)

/-- The values of an element of a coextension, as an additive map. -/
def coextendValue : (coextendScalars f).obj ((restrictScalars f).obj M) →+ B →+ M where
  toFun φ := (CoextendScalars.equiv f _ φ).toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl

variable {M}

theorem coextendValue_injective : Function.Injective (coextendValue f M) := fun _ _ h =>
  CoextendScalars.ext (LinearMap.toAddMonoidHom_injective h)

theorem coextendValue_smul (s : B) (φ : (coextendScalars f).obj ((restrictScalars f).obj M))
    (b : B) : coextendValue f M (s • φ) b = coextendValue f M φ (b * s) :=
  rfl

theorem coextendValue_mul (φ : (coextendScalars f).obj ((restrictScalars f).obj M)) (a : A)
    (b : B) : coextendValue f M φ (f a * b) = f a • coextendValue f M φ b :=
  (CoextendScalars.equiv f _ φ).map_smul a b

/-- The element of a coextension with given values. -/
def coextendMk (ψ : B →+ M) (h : ∀ a b, ψ (f a * b) = f a • ψ b) :
    (coextendScalars f).obj ((restrictScalars f).obj M) :=
  (CoextendScalars.equiv f _).symm
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := h }

theorem coextendValue_mk (ψ : B →+ M) (h : ∀ a b, ψ (f a * b) = f a • ψ b) :
    coextendValue f M (coextendMk f ψ h) = ψ :=
  rfl

variable (M) in
/-- **Injective dimension over an Ore extension.** If `B` is free over `A` on the powers of `t` and
`t` commutes with `A` up to `A`, a module over `B` that is injective over `A` has injective
dimension at most one. -/
theorem hasInjectiveDimensionLT_two_of_restrictScalars
    (ht : Function.Bijective (Polynomial.eval₂ f t)) (hf : ∀ a, ∃ a', t * f a = f a * t + f a')
    [Injective ((restrictScalars f).obj M)] : HasInjectiveDimensionLT M 2 := by
  let F := (coextendScalars f).obj ((restrictScalars f).obj M)
  have : Injective F := Injective.injective_of_adjoint (restrictCoextendScalarsAdj f) _
  let ev : F →+ B →+ M := coextendValue f M
  have hext {φ ψ : F} (h : ∀ n, ev φ (t ^ n) = ev ψ (t ^ n)) : φ = ψ := by
    refine coextendValue_injective f (AddMonoidHom.ext fun b => ?_)
    obtain ⟨p, rfl⟩ := ht.surjective b
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.eval₂_add, map_add, map_add, hp, hq]
    | monomial n a => rw [Polynomial.eval₂_monomial, coextendValue_mul, coextendValue_mul, h]
  have hπ (φ : F) (a : A) (b : B) :
      t • ev φ (f a * b) - ev φ (t * (f a * b)) = f a • (t • ev φ b - ev φ (t * b)) := by
    obtain ⟨a', ha'⟩ := hf a
    rw [coextendValue_mul, ← mul_assoc, ha', add_mul, map_add, mul_assoc, coextendValue_mul,
      coextendValue_mul, smul_smul, ha', smul_sub, add_smul, smul_smul]
    abel
  let π : F ⟶ F := ofHom
    { toFun φ := coextendMk f
        ((DistribSMul.toAddMonoidHom M t).comp (ev φ) - (ev φ).comp (AddMonoidHom.mulLeft t)) (hπ φ)
      map_add' φ ψ := hext fun n => by
        change t • (ev φ (t ^ n) + ev ψ (t ^ n)) - (ev φ (t * t ^ n) + ev ψ (t * t ^ n)) =
          t • ev φ (t ^ n) - ev φ (t * t ^ n) + (t • ev ψ (t ^ n) - ev ψ (t * t ^ n))
        rw [smul_add]
        abel
      map_smul' s φ := hext fun n => by
        change t • ev φ (t ^ n * s) - ev φ (t * t ^ n * s) =
          t • ev φ (t ^ n * s) - ev φ (t * (t ^ n * s))
        rw [mul_assoc] }
  let ι : M ⟶ F := (restrictCoextendScalarsAdj f).unit.app M
  have hι (x : M) (b : B) : ev (ι x) b = b • x := rfl
  have hz : ι ≫ π = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => hext fun n => ?_)
    change t • t ^ n • x - (t * t ^ n) • x = 0
    rw [smul_smul, sub_self]
  have hS : (ShortComplex.mk ι π hz).ShortExact :=
    { exact := by
        refine (ShortComplex.moduleCat_exact_iff _).2 fun (φ : F) hφ => ⟨ev φ 1, hext fun n => ?_⟩
        have hφ (b : B) : t • ev φ b - ev φ (t * b) = 0 :=
          DFunLike.congr_fun (congrArg ev hφ) b
        change t ^ n • ev φ 1 = ev φ (t ^ n)
        induction n with
        | zero => rw [pow_zero, one_smul]
        | succ n ih => rw [pow_succ', mul_smul, ih, sub_eq_zero.1 (hφ _)]
      mono_f := (ModuleCat.mono_iff_injective _).2 fun x y hxy => by
        have h : (1 : B) • x = (1 : B) • y := DFunLike.congr_fun (congrArg ev hxy) 1
        rwa [one_smul, one_smul] at h
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun (ψ : F) => by
        let x : ℕ → M := Nat.rec 0 fun n y => t • y - ev ψ (t ^ n)
        let Φ : Polynomial A →ₗ[A] (restrictScalars f).obj M :=
          Polynomial.lsum fun n => LinearMap.toSpanSingleton A ((restrictScalars f).obj M) (x n)
        let E : Polynomial A ≃+ B := AddEquiv.ofBijective (Polynomial.eval₂AddMonoidHom f t) ht
        let φ : F := coextendMk f (Φ.toAddMonoidHom.comp E.symm.toAddMonoidHom) fun a b => by
          obtain ⟨p, rfl⟩ := E.surjective b
          have h : f a * E p = E (a • p) := (Polynomial.eval₂_smul f p t).symm
          change Φ (E.symm (f a * E p)) = a • Φ (E.symm (E p))
          rw [h, E.symm_apply_apply, E.symm_apply_apply, map_smul]
        have hφ (n : ℕ) : ev φ (t ^ n) = x n := by
          have h : E (Polynomial.monomial n 1) = t ^ n :=
            (Polynomial.eval₂_monomial f t).trans (by rw [map_one, one_mul])
          change Φ (E.symm (t ^ n)) = x n
          rw [← h, E.symm_apply_apply]
          exact (Polynomial.sum_monomial_index (1 : A)
            (fun n => LinearMap.toSpanSingleton A ((restrictScalars f).obj M) (x n))
            (map_zero _)).trans (one_smul A (show (restrictScalars f).obj M from x n))
        refine ⟨φ, hext fun n => ?_⟩
        change t • ev φ (t ^ n) - ev φ (t * t ^ n) = ev ψ (t ^ n)
        rw [← pow_succ', hφ, hφ]
        exact sub_sub_cancel _ _ }
  exact hS.hasInjectiveDimensionLT_X₁ 1 inferInstance inferInstance

end ModuleCat
