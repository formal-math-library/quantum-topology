import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedSections
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Differential operators off the zeros of a function have finite poles

For a function `s` on an affine open `W₁` of a smooth scheme every differential operator on the
complement of the zeros of `s` is `P s⁻ᵃ` for an operator `P` on `W₁`. If this complement is the
overlap with an affine open `W₀`, and both opens cover the scheme, then the D-modules glued by the
powers of `s` exhaust the operators on `W₀`, extended to the scheme.

## Main results

* `SatakeTheory.CoarseFunctor.exists_mul_pow_eq`: Ore's condition for the powers of a function.
* `SatakeTheory.CoarseFunctor.exists_mul_resOperators_eq`: finite poles.
* `SatakeTheory.CoarseFunctor.epi_desc_gluedFst`: the union of the glued modules.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Ore's condition for the powers of a function**: a differential operator times a high power is
a multiple of a given power. -/
theorem exists_mul_pow_eq {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (s : A)
    (P : differentialOperators k A) (n : ℕ) :
    ∃ (a : ℕ) (Q : differentialOperators k A),
      P * mulOperator (s ^ a) = mulOperator (s ^ n) * Q := by
  obtain ⟨m, hm⟩ := P.2
  induction m generalizing P n with
  | zero => exact ⟨n, P, Subtype.ext (LinearMap.ext fun t => hm (s ^ n) t)⟩
  | succ m ih =>
    induction n with
    | zero => exact ⟨0, P, by simp⟩
    | succ n ihn =>
      let C : differentialOperators k A := P * mulOperator s - mulOperator s * P
      obtain ⟨a, Q, hQ⟩ := ihn
      obtain ⟨b, Q', hQ'⟩ := ih C (n + 1) (hm s)
      refine ⟨1 + (a + b), Q * mulOperator (s ^ b) + Q' * mulOperator (s ^ a), ?_⟩
      have h : P * mulOperator s = mulOperator s * P + C :=
        (add_sub_cancel (mulOperator s * P) (P * mulOperator s)).symm
      have e : P * mulOperator (s ^ (a + b)) = mulOperator (s ^ n) * Q * mulOperator (s ^ b) := by
        rw [← hQ, mul_assoc, ← map_mul, pow_add]
      have e' : C * mulOperator (s ^ (a + b)) =
          mulOperator (s ^ (n + 1)) * Q' * mulOperator (s ^ a) := by
        rw [← hQ', mul_assoc, ← map_mul, pow_add, mul_comm (s ^ b)]
      rw [pow_add, pow_one, map_mul, ← mul_assoc, h, add_mul, e', mul_assoc (mulOperator s), e,
        pow_succ', map_mul]
      simp only [mul_add, mul_assoc]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {W₀ W₁ : X.left.Opens}

attribute [local instance] sectionsAlgebra leftFunctionsModule leftBasicOpenModule in
/-- **Operators off the zeros of a function have finite poles.** -/
theorem exists_mul_resOperators_eq (h₁ : IsAffineOpen W₁) {s : Γ(X.left, W₁)} {V : X.left.Opens}
    (hs : X.left.basicOpen s = V) (h : V ≤ W₁) (Q : OperatorsOn V) :
    ∃ (a : ℕ) (P : OperatorsOn W₁),
      Q * resOperators h (mulOn X W₁ (s ^ a)) = resOperators h P := by
  subst hs
  let ρ := restrictOperators X h
  have := isLocalizedModule_restrictOperatorsLeft s h₁
  obtain ⟨⟨P, _, n, rfl⟩, hP⟩ := IsLocalizedModule.surj (Submonoid.powers s)
    (restrictOperatorsLeft s) Q
  have hn : ρ (mulOn X W₁ (s ^ n)) = mulOn X _ (restrictSections X h s ^ n) :=
    (restrictOperators_mulOn_res X h (s ^ n)).trans (congrArg _ (map_pow _ s n))
  have hu : IsUnit (ρ (mulOn X W₁ (s ^ n))) := by
    have hs : IsUnit (restrictSections X h s) := X.left.toRingedSpace.isUnit_res_basicOpen s
    exact hn ▸ (hs.pow n).map (mulOn X _)
  obtain ⟨a, P', hP'⟩ := exists_mul_pow_eq s (openOperatorsEquiv h₁ P) n
  let θ := openOperatorsEquiv h₁
  have e : P * mulOn X W₁ (s ^ a) = mulOn X W₁ (s ^ n) * θ.symm P' :=
    θ.injective <| (map_mul θ P _).trans <|
      (congrArg (θ P * ·) (openOperatorsEquiv_mulOn h₁ _)).trans <| hP'.trans <|
        (congrArg₂ (· * ·) (openOperatorsEquiv_mulOn h₁ _) (θ.apply_symm_apply P')).symm.trans
          (map_mul θ _ _).symm
  refine ⟨a, θ.symm P', hu.mul_left_cancel ?_⟩
  refine (mul_assoc _ _ _).symm.trans ((congrArg (· * ρ _) ?_).trans
    ((map_mul ρ P _).symm.trans ((congrArg ρ e).trans (map_mul ρ _ _))))
  exact (congrArg (· * Q) (restrictOperators_mulOn_res X h (s ^ n))).trans hP

variable [X.left.IsSeparated] (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)

/-- Compatible operators on the overlap and on the second open give sections of a glued module over
the second open. -/
theorem exists_gluedFst_eq {σ Q : OperatorsOn (W₀ ⊓ W₁)} {P : OperatorsOn W₁}
    (h : Q * σ = resOperators inf_le_right P) :
    ∃ x, (operatorSections W₁).map (gluedFst h₀ h₁ σ) x = Q := by
  have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₁).1
  have hp := ((isPullback_glued h₀ h₁ σ).map (operatorSections W₁)).map (forget _)
  have hW : W₀ ⊓ W₁ ⊓ W₁ ≤ W₀ ⊓ W₁ := inf_le_left
  have e : resOperators hW Q * resOperators hW σ = resOperators (inf_le_inf_right W₁ inf_le_right)
      (resOperators (inf_le_left : W₁ ⊓ W₁ ≤ W₁) P) * resOperators hW 1 := by
    rw [← map_mul, h, map_one, mul_one, ringRes_ringRes, ringRes_ringRes]
  obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback hp Q (resOperators inf_le_left P) e
  exact ⟨x, hx⟩

/-- **Operators on the complement of the zeros of `s` have finite poles**: the modules glued by the
powers of `s` exhaust them. -/
theorem epi_desc_gluedFst (hW : W₀ ⊔ W₁ = ⊤) {s : Γ(X.left, W₁)}
    (hs : X.left.basicOpen s = W₀ ⊓ W₁) :
    Epi (Sigma.desc fun n : ULift.{u} ℕ ↦
      gluedFst h₀ h₁ (resOperators inf_le_right (mulOn X W₁ (s ^ n.down)))) := by
  let φ (n : ULift.{u} ℕ) := gluedFst h₀ h₁ (resOperators inf_le_right (mulOn X W₁ (s ^ n.down)))
  have key {U : X.left.Opens} (y : (operatorSections U).obj (extendOperators h₀))
      (h : ∃ n x, (operatorSections U).map (φ n) x = y) :
      ∃ x, (operatorSections U).map (Sigma.desc φ) x = y := by
    obtain ⟨n, x, rfl⟩ := h
    exact ⟨(operatorSections U).map (Sigma.ι _ n) x,
      congr((operatorSections U).map $(Sigma.ι_desc φ n) x)⟩
  have : Epi ((isQuasicoherentDModule X).ι.map (Sigma.desc φ)) := by
    refine epi_of_forall_surjective _ (ObjectProperty.FullSubcategory.property _)
      (ObjectProperty.FullSubcategory.property _) (fun b : Bool => bif b then W₀ else W₁)
      (by simpa using ⟨h₁, h₀⟩) (by simpa [iSup_bool_eq] using hW) ?_
    rintro (_ | _) y
    · obtain ⟨a, P, hP⟩ := exists_mul_resOperators_eq h₁ hs inf_le_right y
      exact key (U := W₁) y ⟨⟨a⟩, exists_gluedFst_eq h₀ h₁ hP⟩
    · have := isIso_operatorSections_gluedFst h₀ h₁
        (resOperators inf_le_right (mulOn X W₁ (s ^ 0)))
      exact key (U := W₀) y ⟨⟨0⟩, ((ConcreteCategory.isIso_iff_bijective _).1 this).2 y⟩
  exact (isQuasicoherentDModule X).ι.epi_of_epi_map this

end SatakeTheory.CoarseFunctor

end
