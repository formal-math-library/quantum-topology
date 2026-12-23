/-
The logarithms of the characters that come from a free group.
-/
import Canon.Lemmas.Walker.Marking.FormInvariance

/-!
# The logarithms of the characters of a handlebody

Let `q : F → G` be a homomorphism onto a free group, as from the group of the boundary of a
handlebody, without a disc, to that of the handlebody.  The homomorphisms from `F` to the real
numbers that come from `G` form a vector space, on which the intersection form vanishes.

## Main definition

* `ComparisonTheorems.Walker.basisLogarithm`

## Main results

* `ComparisonTheorems.Walker.mem_range_basisLogarithm`
* `ComparisonTheorems.Walker.intersectionForm_basisLogarithm`
-/

open Function Set
open Matrix (specialUnitaryGroup)
open scoped Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι F G : Type*} [Group F] [Group G]

/-- Homomorphisms from a free group to the real numbers are equal if they agree on a basis. -/
theorem addMonoidHom_ext (x : FreeGroupBasis ι G) {f f' : Additive G →+ ℝ}
    (h : ∀ i, f (Additive.ofMul (x i)) = f' (Additive.ofMul (x i))) : f = f' :=
  AddMonoidHom.toMultiplicativeRight.injective
    (x.ext_hom _ _ fun i => Multiplicative.toAdd.injective (h i))

/-- The homomorphism from `F` to the real numbers that comes from the free group `G` along `q` and
has the values `y i` on the basis `x` of `G`. -/
def basisLogarithm (x : FreeGroupBasis ι G) (q : F →* G) : (ι → ℝ) →ₗ[ℝ] Additive F →+ ℝ where
  toFun y := (x.lift fun i => Multiplicative.ofAdd (y i)).toAdditiveLeft.comp q.toAdditive
  map_add' y z := by
    have h : (x.lift fun i => Multiplicative.ofAdd ((y + z) i)).toAdditiveLeft =
        (x.lift fun i => Multiplicative.ofAdd (y i)).toAdditiveLeft +
          (x.lift fun i => Multiplicative.ofAdd (z i)).toAdditiveLeft :=
      addMonoidHom_ext x fun i => by simp
    rw [h]
    rfl
  map_smul' r y := by
    have h : (x.lift fun i => Multiplicative.ofAdd ((r • y) i)).toAdditiveLeft =
        r • (x.lift fun i => Multiplicative.ofAdd (y i)).toAdditiveLeft :=
      addMonoidHom_ext x fun i => by simp
    rw [h]
    rfl

/-- Every homomorphism that comes from `G` is of this form. -/
theorem basisLogarithm_eq_comp (x : FreeGroupBasis ι G) (q : F →* G) (f : Additive G →+ ℝ) :
    basisLogarithm x q (fun i => f (Additive.ofMul (x i))) = f.comp q.toAdditive := by
  have h : basisLogarithm x (MonoidHom.id G) (fun i => f (Additive.ofMul (x i))) = f :=
    addMonoidHom_ext x fun i => by simp [basisLogarithm]
  exact congrArg (·.comp q.toAdditive) h

/-- The values of the homomorphism depend continuously on those on the basis. -/
theorem continuous_basisLogarithm [Finite ι] (x : FreeGroupBasis ι G) (q : F →* G)
    (γ : Additive F) : Continuous fun y => basisLogarithm x q y γ :=
  LinearMap.continuous_of_finiteDimensional
    { toFun := fun y => basisLogarithm x q y γ
      map_add' := fun y z => DFunLike.congr_fun (map_add (basisLogarithm x q) y z) γ
      map_smul' := fun r y => DFunLike.congr_fun (map_smul (basisLogarithm x q) r y) γ }

/-- The character with the logarithm `basisLogarithm x q y`. -/
theorem character_basisLogarithm (x : FreeGroupBasis ι G) (q : F →* G) (y : ι → ℝ) :
    character (basisLogarithm x q y) = (x.lift fun i => Circle.exp (2 * π * y i)).comp q := by
  have h : character (basisLogarithm x (MonoidHom.id G) y) =
      x.lift fun i => Circle.exp (2 * π * y i) := x.ext_hom _ _ fun i => by
    simp [character, basisLogarithm]
  exact congrArg (·.comp q) h

/-- A homomorphism to the real numbers comes from `G` if the characters of its multiples do so. -/
theorem mem_range_basisLogarithm (x : FreeGroupBasis ι G) {q : F →* G} (hq : Surjective q)
    {v : Additive F →+ ℝ} (hv : ∀ r : ℝ, abelianRep (character (r • v)) ∈
      range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp q) :
    v ∈ LinearMap.range (basisLogarithm x q) := by
  have hker : q.toAdditive.ker ≤ v.ker := fun γ hγ => by
    by_contra h
    obtain ⟨σ, hσ⟩ := hv (1 / (2 * v γ))
    have h1 : abelianRep (character ((1 / (2 * v γ)) • v)) γ.toMul = 1 :=
      (DFunLike.congr_fun hσ γ.toMul).symm.trans ((congrArg σ hγ).trans (map_one _))
    have h2 : ((character ((1 / (2 * v γ)) • v) γ.toMul : Circle) : ℂ) = 1 := by
      simpa [abelianRep, Gauge.coe_torusSU2] using
        congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) h1
    have h3 : v γ ≠ 0 := h
    change ((Circle.exp (2 * π * (1 / (2 * v γ) * v γ)) : Circle) : ℂ) = 1 at h2
    rw [show 2 * π * (1 / (2 * v γ) * v γ) = π by field_simp, Circle.coe_exp,
      Complex.exp_pi_mul_I] at h2
    norm_num at h2
  refine ⟨_, (basisLogarithm_eq_comp x q
    (q.toAdditive.liftOfSurjective hq ⟨v, hker⟩)).trans ?_⟩
  exact AddMonoidHom.liftOfRightInverse_comp _ _ _ ⟨v, hker⟩

/-- The intersection form vanishes on the homomorphisms that come from a handlebody. -/
theorem intersectionForm_basisLogarithm {g : ℕ} (x : FreeGroupBasis ι G) {q : F →* G}
    {a b : Fin g → F} (h : q (SU2Rep.commutatorProd a b g) = 1) (y z : ι → ℝ) :
    intersectionForm a b (basisLogarithm x q y) (basisLogarithm x q z) = 0 := by
  have h1 := intersectionForm_eq_of_commutatorProd_eq x (a := fun i => q (a i))
    (b := fun i => q (b i)) (a' := fun _ => 1) (b' := fun _ => 1) (by
      rw [← SU2Rep.map_commutatorProd, h,
        SU2Rep.commutatorProd_eq_one_of_commute _ _ fun i => Commute.one_right _])
    (basisLogarithm x (MonoidHom.id G) y) (basisLogarithm x (MonoidHom.id G) z)
  exact h1.trans (by simp [intersectionForm])

end ComparisonTheorems.Walker
