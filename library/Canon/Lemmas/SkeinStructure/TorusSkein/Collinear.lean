/-
The elements along one line of the lattice commute in the skein algebra of the torus.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.EllipticHall.Lattice
import Canon.Lemmas.Homfly.FramedSkein.AnnulusCommute
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# The elements on one line commute

Decoration of a curve is a homomorphism from the commutative skein algebra of the annulus, and
decoration of the reversed curve is decoration after the half turn `(z, y) ↦ (z⁻¹, -y)` of the
annulus.

## Main results

* `SkeinStructure.decorateAlgHom`: decoration as a homomorphism of algebras.
* `SkeinStructure.decorate_neg`: decoration of the reversed curve.
* `SkeinStructure.commute_slopePowerSum`: `P_x` and `P_y` commute when `det x y = 0`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Matrix Skein Homfly Homfly.TorusAlgebra Homfly.TorusPlacement

variable {R : Type*} [CommRing R] (a z δ : R)

/-- Decoration of a curve respects stacking. -/
theorem decorate_stacking (γ : SpecialLinearGroup (Fin 2) ℤ)
    (x y : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ (x * y) = decorate a z δ γ x * decorate a z δ γ y := by
  have h : (LinearMap.llcomp R _ _ _ (decorate a z δ γ)).comp
        (FramedSkeinAlgebra.mul Skein.annulusOrientation a z δ) =
      ((FramedSkeinAlgebra.mul Surface.torusOrientation a z δ).compl₂ (decorate a z δ γ)).comp
        (decorate a z δ γ) := by
    refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
      FramedSkeinAlgebra.mul_mk, decorate_mk]
    refine FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
    funext q
    induction i using Fin.addCases <;> simp [slopeEmbedding, thickMatrix]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- Decoration of a curve takes the empty link to the empty link. -/
theorem decorate_empty (γ : SpecialLinearGroup (Fin 2) ℤ) :
    decorate a z δ γ (1 : FramedSkeinAlgebra Skein.annulusOrientation a z δ) = 1 :=
  (decorate_mk a z δ γ Fin.elim0 (Skein.IsBandFamily.of_fin_zero _)).trans
    (FramedSkein.mk_congr _ a z δ
      (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))

/-- Decoration of a curve, a homomorphism of algebras. -/
def decorateAlgHom (γ : SpecialLinearGroup (Fin 2) ℤ) :
    FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₐ[R]
      FramedSkeinAlgebra Surface.torusOrientation a z δ :=
  AlgHom.ofLinearMap (decorate a z δ γ) (decorate_empty a z δ γ) (decorate_stacking a z δ γ)

/-- The half turn of the annulus which runs the core backwards. -/
def annulusTurn : Circle × ℝ → Circle × ℝ :=
  Prod.map (fun w => w⁻¹) fun y => -y

/-- The half turn is smooth. -/
theorem contMDiff_annulusTurn :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ annulusTurn :=
  (contMDiff_inv (𝓡 1) ∞).prodMap contDiff_neg.contMDiff

/-- The half turn is injective. -/
theorem injective_annulusTurn : Function.Injective annulusTurn :=
  inv_injective.prodMap neg_injective

/-- The half turn, thickened, preserves the orientation: it reverses both factors. -/
theorem preserves_annulusTurn :
    (Skein.thickenedOrientation Skein.annulusOrientation).Preserves
      (Skein.thickenedOrientation Skein.annulusOrientation) (Prod.map annulusTurn id) := by
  have h : Skein.annulusOrientation.Preserves Skein.annulusOrientation annulusTurn := by
    have h' := Manifold.Orientation.Preserves.prodMap Surface.reverses_circleOrientation_inv
      (o₂ := Manifold3.realLine) (o₂' := -Manifold3.realLine) (g := fun y : ℝ => -y)
      (fun t => Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg
        (hasDerivAt_neg t) (by norm_num) _)
      ((contMDiff_inv (𝓡 1) 1).mdifferentiable one_ne_zero)
      (differentiable_neg.mdifferentiable)
    rw [Manifold.Orientation.neg_prod_neg] at h'
    exact h'
  exact Skein.preserves_prodMap_realLine h (contMDiff_annulusTurn.mdifferentiable (by simp))

/-- Decoration of the reversed curve is decoration after the half turn of the annulus. -/
theorem decorate_neg (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (h₀ : γ' 0 0 = -γ 0 0)
    (h₁ : γ' 1 0 = -γ 1 0) (x : FramedSkeinAlgebra Skein.annulusOrientation a z δ) :
    decorate a z δ γ' x = decorate a z δ γ
      (FramedSkein.map (o := Skein.thickenedOrientation Skein.annulusOrientation)
        (o' := Skein.thickenedOrientation Skein.annulusOrientation) a z δ
        (contMDiff_annulusTurn.prodMap contMDiff_id)
        (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn x) := by
  let ν : SpecialLinearGroup (Fin 2) ℤ := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two_of]⟩
  have hν : ∀ i j, (γ * ν) i j = -γ i j := fun i j => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [ν]
  rw [← decorate_eq_of_firstColumn a z δ (γ := γ * ν) (γ' := γ') (by rw [h₀, hν])
    (by rw [h₁, hν]) x]
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := (decorate a z δ γ).comp
    (FramedSkein.map (o := Skein.thickenedOrientation Skein.annulusOrientation)
      (o' := Skein.thickenedOrientation Skein.annulusOrientation) a z δ
      (contMDiff_annulusTurn.prodMap contMDiff_id)
      (injective_annulusTurn.prodMap Function.injective_id) preserves_annulusTurn))
    fun n b hb => ?_) x
  rw [LinearMap.comp_apply, decorate_mk, FramedSkein.map_mk, decorate_mk]
  refine FramedSkein.mk_congr _ a z δ
    (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
  funext p
  simp [slopeEmbedding, thickMatrix, axisAnnulus, annulusTurn, hν, Real.arctan_neg]

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The elements `P_x`, `P_y` with `x`, `y` on one line commute. -/
theorem commute_slopePowerSum {x y : ℤ × ℤ} {P Q : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s y Q)
    (h : x.1 * y.2 - x.2 * y.1 = 0) : P * Q = Q * P := by
  obtain ⟨γ, k, hk, rfl, rfl⟩ := exists_decorate_of_isSlopePowerSum hP
  obtain ⟨γ', j, hj, rfl, rfl⟩ := exists_decorate_of_isSlopePowerSum hQ
  have hdet : ∀ g : SpecialLinearGroup (Fin 2) ℤ, g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := fun g => by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hd : γ 0 0 * γ' 1 0 = γ 1 0 * γ' 0 0 := by
    have : ((k : ℤ) * j) * (γ 0 0 * γ' 1 0 - γ 1 0 * γ' 0 0) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (by positivity)
    · exact sub_eq_zero.1 h'
  set c := γ 1 1 * γ' 0 0 - γ 0 1 * γ' 1 0 with hc
  have e₀ : γ' 0 0 = c * γ 0 0 := by linear_combination -γ' 0 0 * hdet γ + γ 0 1 * hd
  have e₁ : γ' 1 0 = c * γ 1 0 := by linear_combination -γ' 1 0 * hdet γ + γ 1 1 * hd
  have hu : IsUnit c := IsUnit.of_mul_eq_one (γ 0 0 * γ' 1 1 - γ' 0 1 * γ 1 0) (by
    linear_combination hdet γ' - γ' 1 1 * e₀ + γ' 0 1 * e₁)
  have key : ∃ w, decorate _ _ _ γ' (FramedAnnulus.powerSum v s j) =
      decorateAlgHom _ _ _ γ w := by
    rcases Int.isUnit_iff.1 hu with h1 | h1 <;> rw [h1] at e₀ e₁
    · exact ⟨_, decorate_eq_of_firstColumn _ _ _ (by simpa using e₀.symm)
        (by simpa using e₁.symm) _⟩
    · exact ⟨_, decorate_neg _ _ _ γ γ' (by simpa using e₀) (by simpa using e₁) _⟩
  obtain ⟨w, hw⟩ := key
  rw [hw, show decorate _ _ _ γ (FramedAnnulus.powerSum v s k) =
    decorateAlgHom _ _ _ γ (FramedAnnulus.powerSum v s k) from rfl, ← map_mul, ← map_mul,
    FramedSkeinAlgebra.mul_comm_annulus]

end SkeinStructure
