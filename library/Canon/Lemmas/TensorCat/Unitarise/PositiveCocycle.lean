import Canon.Lemmas.Ocneanu.AveragingTwo
import Canon.Lemmas.TensorCat.Unitarise.EndCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Positive twist cocycles of a C*-fusion category are coboundaries

Let `t X Y` be a natural family of positive self-adjoint automorphisms of the objects `X ⊗ Y` of
a unitary fusion category in the sense of C*-categories, with the cocycle identity
`t X Y ▷ Z ≫ t (X ⊗ Y) Z ≫ α = α ≫ X ◁ t Y Z ≫ t X (Y ⊗ Z)`. Such a family arises from a dagger
tensor functor `F` with tensor structure `μ` as the preimage of `μ† ≫ μ`, and it measures the
failure of `μ` to be unitary. The theorem of this file is that `t` is the coboundary of a natural
family of positive self-adjoint automorphisms `u X` of the objects: `t X Y ≫ u (X ⊗ Y) =
u X ⊗ₘ u Y`. Twisting `μ` by `u` then makes it unitary.

The proof takes logarithms: `log (t X Y)` is a natural family with the additive 2-cocycle
identity of the identity functor, so it is the coboundary of a natural endomorphism of the
identity functor (`TensorCat.Ocneanu.exists_natEnd_of_twoCocycle`), whose self-adjoint part
`θ` is again a primitive; `u X` is the exponential of `θ X`.

## Main results

* `TensorCat.exists_positive_primitive_of_twoCocycle`: the theorem.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped ComplexOrder Pointwise

namespace TensorCat

open DaggerCategory

/-- The real logarithm, as a function on the complex numbers through the real part. -/
private noncomputable def lg (z : ℂ) : ℂ := (Real.log z.re : ℂ)

/-- The real exponential, as a function on the complex numbers through the real part. -/
private noncomputable def ex (z : ℂ) : ℂ := (Real.exp z.re : ℂ)

/-- The logarithm of a product of two positive real numbers is the sum of their logarithms. -/
private theorem lg_mul {x y : ℂ} (hx : x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0)
    (hy : y ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0) : lg (x * y) = lg x + lg y := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  have hr' : (0 : ℝ) < r := hr
  have hs' : (0 : ℝ) < s := hs
  simp only [lg, ← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_add]
  rw [Real.log_mul hr'.ne' hs'.ne']

/-- The exponential of a sum is the product of the exponentials. -/
private theorem ex_add (x y : ℂ) : ex (x + y) = ex x * ex y := by
  simp only [ex, Complex.add_re, Real.exp_add, Complex.ofReal_mul]

/-- The exponential of the logarithm of a positive real number is that number. -/
private theorem ex_lg {x : ℂ} (hx : x ∈ ((↑) : ℝ → ℂ) '' Set.Ioi 0) : ex (lg x) = x := by
  obtain ⟨r, hr, rfl⟩ := hx
  have hr' : (0 : ℝ) < r := hr
  simp only [ex, lg, Complex.ofReal_re]
  rw [Real.exp_log hr']

/-- The logarithm takes real values. -/
private theorem conj_lg (z : ℂ) : starRingEnd ℂ (lg z) = lg z :=
  Complex.conj_ofReal _

/-- The exponential takes real values. -/
private theorem conj_ex (z : ℂ) : starRingEnd ℂ (ex z) = ex z :=
  Complex.conj_ofReal _

/-- The exponential takes positive real values. -/
private theorem ex_pos (z : ℂ) : ∃ x : ℝ, 0 < x ∧ ex z = x :=
  ⟨Real.exp z.re, Real.exp_pos _, rfl⟩

/-- The exponential of zero is one. -/
private theorem ex_zero : ex 0 = 1 := by
  simp [ex]

/-- The sum of two real numbers is real. -/
private theorem range_add_range_subset :
    Set.range ((↑) : ℝ → ℂ) + Set.range ((↑) : ℝ → ℂ) ⊆ Set.range ((↑) : ℝ → ℂ) := by
  rintro _ ⟨_, ⟨r, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
  exact ⟨r + s, Complex.ofReal_add r s⟩

/-- The opposite of a real number is real. -/
private theorem neg_range_subset :
    -Set.range ((↑) : ℝ → ℂ) ⊆ Set.range ((↑) : ℝ → ℂ) := by
  intro z hz
  obtain ⟨r, hr⟩ := Set.neg_mem_neg.mp (by simpa using hz : - -z ∈ -Set.range ((↑) : ℝ → ℂ))
  exact ⟨-r, by rw [Complex.ofReal_neg, hr, neg_neg]⟩

section Cocycle

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The logarithms of a natural family of diagonalisable automorphisms with positive
eigenvalues that satisfies the multiplicative cocycle identity satisfy the additive one. -/
private theorem log_twoCocycle (t : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (hn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ t Y₁ Y₂ = t X₁ X₂ ≫ (f ⊗ₘ g))
    (htE : ∀ X Y : C,
      HasEigenvalues (A := End (X ⊗ Y)) (t X Y) (((↑) : ℝ → ℂ) '' Set.Ioi 0))
    (hc : ∀ X Y Z : C,
      t X Y ▷ Z ≫ t (X ⊗ Y) Z ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ t Y Z ≫ t X (Y ⊗ Z))
    (X Y Z : C) :
    (show X ⊗ Y ⟶ X ⊗ Y from fcalc (A := End (X ⊗ Y)) lg (t X Y)) ▷ Z ≫ (α_ X Y Z).hom +
        (show (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z from fcalc (A := End ((X ⊗ Y) ⊗ Z)) lg (t (X ⊗ Y) Z)) ≫
          (α_ X Y Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (show Y ⊗ Z ⟶ Y ⊗ Z from fcalc (A := End (Y ⊗ Z)) lg (t Y Z)) +
        (α_ X Y Z).hom ≫
          (show X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) from
            fcalc (A := End (X ⊗ (Y ⊗ Z))) lg (t X (Y ⊗ Z))) := by
  -- four endomorphisms of `(X ⊗ Y) ⊗ Z`
  let a₁ : End ((X ⊗ Y) ⊗ Z) := End.whiskerRightAlgHom (X ⊗ Y) Z (t X Y)
  let a₂ : End ((X ⊗ Y) ⊗ Z) := t (X ⊗ Y) Z
  let b₁ : End ((X ⊗ Y) ⊗ Z) :=
    End.conjAlgHom (α_ X Y Z).symm (End.whiskerLeftAlgHom X (Y ⊗ Z) (t Y Z))
  let b₂ : End ((X ⊗ Y) ⊗ Z) := End.conjAlgHom (α_ X Y Z).symm (t X (Y ⊗ Z))
  have ha₁ : HasEigenvalues a₁ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := (htE X Y).map _
  have ha₂ : HasEigenvalues a₂ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := htE (X ⊗ Y) Z
  have hb₁ : HasEigenvalues b₁ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := ((htE Y Z).map _).map _
  have hb₂ : HasEigenvalues b₂ (((↑) : ℝ → ℂ) '' Set.Ioi 0) := (htE X (Y ⊗ Z)).map _
  have hca : Commute a₂ a₁ := by
    change t X Y ▷ Z ≫ t (X ⊗ Y) Z = t (X ⊗ Y) Z ≫ t X Y ▷ Z
    have := hn (t X Y) (𝟙 Z)
    simpa only [tensorHom_id] using this
  have hcb : Commute b₂ b₁ := by
    change ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv) =
      ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv)
    have := hn (𝟙 X) (t Y Z)
    simp only [id_tensorHom] at this
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% this]
  have hab : a₂ * a₁ = b₂ * b₁ := by
    change t X Y ▷ Z ≫ t (X ⊗ Y) Z =
      ((α_ X Y Z).hom ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv) ≫
        ((α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ (α_ X Y Z).inv)
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← cancel_mono (α_ X Y Z).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact hc X Y Z
  have h1 := ha₂.fcalc_mul ha₁ hca (fun x hx y hy => lg_mul hx hy)
  have h2 := hb₂.fcalc_mul hb₁ hcb (fun x hx y hy => lg_mul hx hy)
  rw [hab, h2] at h1
  have e1 : fcalc lg a₁ = End.whiskerRightAlgHom (X ⊗ Y) Z (fcalc lg (t X Y : End (X ⊗ Y))) :=
    (htE X Y).fcalc_map _ lg
  have e2 : fcalc lg b₁ = End.conjAlgHom (α_ X Y Z).symm
      (End.whiskerLeftAlgHom X (Y ⊗ Z) (fcalc lg (t Y Z : End (Y ⊗ Z)))) := by
    rw [← (htE Y Z).fcalc_map, ← ((htE Y Z).map _).fcalc_map]
  have e3 : fcalc lg b₂ =
      End.conjAlgHom (α_ X Y Z).symm (fcalc lg (t X (Y ⊗ Z) : End (X ⊗ (Y ⊗ Z)))) :=
    (htE X (Y ⊗ Z)).fcalc_map _ lg
  rw [e1, e2, e3] at h1
  have h3 : (α_ X Y Z).hom ≫
        (show X ⊗ (Y ⊗ Z) ⟶ X ⊗ (Y ⊗ Z) from
          fcalc (A := End (X ⊗ (Y ⊗ Z))) lg (t X (Y ⊗ Z))) ≫ (α_ X Y Z).inv +
      (α_ X Y Z).hom ≫ X ◁ (show Y ⊗ Z ⟶ Y ⊗ Z from fcalc (A := End (Y ⊗ Z)) lg (t Y Z)) ≫
        (α_ X Y Z).inv =
      (show (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Y) ⊗ Z from fcalc (A := End ((X ⊗ Y) ⊗ Z)) lg (t (X ⊗ Y) Z)) +
        (show X ⊗ Y ⟶ X ⊗ Y from fcalc (A := End (X ⊗ Y)) lg (t X Y)) ▷ Z := h1
  have h4 := congrArg (· ≫ (α_ X Y Z).hom) h3
  simp only [Preadditive.add_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h4
  rw [add_comm, ← h4, add_comm]

end Cocycle

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- **Positive twist cocycles are coboundaries.** In a unitary fusion category in the sense of
C*-categories, a natural family `t X Y` of self-adjoint automorphisms of the objects `X ⊗ Y`
that are positive on the morphisms out of simple objects and satisfy the cocycle identity
`t X Y ▷ Z ≫ t (X ⊗ Y) Z ≫ α = α ≫ X ◁ t Y Z ≫ t X (Y ⊗ Z)` is of the form
`t X Y ≫ u (X ⊗ Y) = u X ⊗ₘ u Y` for a natural family `u X` of self-adjoint automorphisms of
the objects that are positive on the morphisms out of simple objects. -/
theorem exists_positive_primitive_of_twoCocycle (t : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y)
    (nat : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ t Y₁ Y₂ = t X₁ X₂ ≫ (f ⊗ₘ g))
    (sa : ∀ X Y : C, dagger (t X Y) = t X Y) (iso : ∀ X Y : C, IsIso (t X Y))
    (pos : ∀ (X Y S : C) [Simple S] (g : S ⟶ X ⊗ Y), g ≠ 0 →
      ∃ c : ℝ, 0 < c ∧ g ≫ t X Y ≫ dagger g = (c : ℂ) • 𝟙 S)
    (coc : ∀ X Y Z : C,
      t X Y ▷ Z ≫ t (X ⊗ Y) Z ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ t Y Z ≫ t X (Y ⊗ Z)) :
    ∃ u : ∀ X : C, X ⟶ X, (∀ {X Y : C} (f : X ⟶ Y), f ≫ u Y = u X ≫ f) ∧
      (∀ X : C, IsIso (u X)) ∧ (∀ X : C, dagger (u X) = u X) ∧
      (∀ (X S : C) [Simple S] (g : S ⟶ X),
        ∃ c : ℝ, 0 ≤ c ∧ g ≫ u X ≫ dagger g = (c : ℂ) • 𝟙 S) ∧
      ∀ X Y : C, t X Y ≫ u (X ⊗ Y) = u X ⊗ₘ u Y := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have htE : ∀ X Y : C,
      HasEigenvalues (A := End (X ⊗ Y)) (t X Y) (((↑) : ℝ → ℂ) '' Set.Ioi 0) := by
    intro X Y
    have := iso X Y
    refine hasEigenvalues_of_isIso_of_forall_simple (t X Y) (sa X Y) fun S _ w => ?_
    by_cases hw : w = 0
    · exact ⟨0, le_rfl, by rw [hw, Limits.zero_comp, Complex.ofReal_zero, zero_smul]⟩
    · obtain ⟨c, hc, hc'⟩ := pos X Y S w hw
      exact ⟨c, hc.le, hc'⟩
  -- the logarithm of `t` is an additive 2-cocycle of the identity functor
  let ℓ : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y := fun X Y => fcalc (A := End (X ⊗ Y)) lg (t X Y)
  have hℓn : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
      (f ⊗ₘ g) ≫ ℓ Y₁ Y₂ = ℓ X₁ X₂ ≫ (f ⊗ₘ g) :=
    fun f g => comp_fcalc_eq_fcalc_comp (f ⊗ₘ g) (htE _ _) (htE _ _) (nat f g) lg
  have hℓsa : ∀ X Y : C, dagger (ℓ X Y) = ℓ X Y :=
    fun X Y => dagger_fcalc (t X Y) (sa X Y) fun r => conj_lg _
  obtain ⟨η, hηn, hη⟩ :=
    Ocneanu.exists_natEnd_of_twoCocycle ℂ ℓ hℓn (log_twoCocycle t nat htE coc)
  -- the self-adjoint part of the primitive is a primitive
  let θ : ∀ X : C, X ⟶ X := fun X => (2⁻¹ : ℂ) • (η X + dagger (η X))
  have hθn : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f := by
    intro X Y f
    have h1 : f ≫ dagger (η Y) = dagger (η X) ≫ f := by
      have := congrArg dagger (hηn (dagger f))
      rw [dagger_comp, dagger_comp, dagger_dagger] at this
      exact this.symm
    change f ≫ ((2⁻¹ : ℂ) • (η Y + dagger (η Y))) = ((2⁻¹ : ℂ) • (η X + dagger (η X))) ≫ f
    rw [Linear.comp_smul, Linear.smul_comp, Preadditive.comp_add, Preadditive.add_comp, hηn f,
      h1]
  have hθsa : ∀ X : C, dagger (θ X) = θ X := by
    intro X
    change dagger ((2⁻¹ : ℂ) • (η X + dagger (η X))) = (2⁻¹ : ℂ) • (η X + dagger (η X))
    rw [dagger_smul, map_add, dagger_dagger, add_comm, map_inv₀, map_ofNat]
  have hθ : ∀ X Y : C, ℓ X Y = θ X ▷ Y + X ◁ θ Y - θ (X ⊗ Y) := by
    intro X Y
    have h1 := hη X Y
    have h2 : ℓ X Y = dagger (η X) ▷ Y + X ◁ dagger (η Y) - dagger (η (X ⊗ Y)) := by
      have := congrArg dagger h1
      rw [hℓsa, map_sub, map_add, IsUnitaryFusion.dagger_whiskerRight,
        IsUnitaryFusion.dagger_whiskerLeft] at this
      exact this
    change ℓ X Y = ((2⁻¹ : ℂ) • (η X + dagger (η X))) ▷ Y +
      X ◁ ((2⁻¹ : ℂ) • (η Y + dagger (η Y))) - (2⁻¹ : ℂ) • (η (X ⊗ Y) + dagger (η (X ⊗ Y)))
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add, ← smul_add,
      ← smul_sub]
    have h3 : ℓ X Y + ℓ X Y = η X ▷ Y + dagger (η X) ▷ Y + (X ◁ η Y + X ◁ dagger (η Y)) -
        (η (X ⊗ Y) + dagger (η (X ⊗ Y))) := by
      calc ℓ X Y + ℓ X Y = (η X ▷ Y + X ◁ η Y - η (X ⊗ Y)) +
            (dagger (η X) ▷ Y + X ◁ dagger (η Y) - dagger (η (X ⊗ Y))) :=
            congrArg₂ (· + ·) h1 h2
        _ = _ := by abel
    rw [← h3, ← two_smul ℂ (ℓ X Y), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  -- the exponential of the primitive
  have hθE : ∀ X : C, HasEigenvalues (A := End X) (θ X) (Set.range ((↑) : ℝ → ℂ)) :=
    fun X => hasEigenvalues_of_dagger_eq_self (θ X) (hθsa X)
  let u : ∀ X : C, X ⟶ X := fun X => fcalc (A := End X) ex (θ X)
  have hun : ∀ {X Y : C} (f : X ⟶ Y), f ≫ u Y = u X ≫ f :=
    fun f => comp_fcalc_eq_fcalc_comp f (hθE _) (hθE _) (hθn f) ex
  refine ⟨u, hun, fun X => isIso_fcalc (θ X) (hθsa X) fun r => ex_pos _,
    fun X => dagger_fcalc (θ X) (hθsa X) fun r => conj_ex _,
    fun X S _ w => exists_comp_fcalc_comp_dagger (θ X) (hθsa X) (fun r => ex_pos _) S w,
    fun X Y => ?_⟩
  let c₁ : End (X ⊗ Y) := End.whiskerRightAlgHom X Y (θ X)
  let c₂ : End (X ⊗ Y) := End.whiskerLeftAlgHom X Y (θ Y)
  let c₄ : End (X ⊗ Y) := θ (X ⊗ Y)
  have hc₁ : HasEigenvalues c₁ (Set.range ((↑) : ℝ → ℂ)) := (hθE X).map _
  have hc₂ : HasEigenvalues c₂ (Set.range ((↑) : ℝ → ℂ)) := (hθE Y).map _
  have hc₄ : HasEigenvalues c₄ (Set.range ((↑) : ℝ → ℂ)) := hθE (X ⊗ Y)
  have hc₃ : HasEigenvalues (-c₄) (Set.range ((↑) : ℝ → ℂ)) := hc₄.neg.mono neg_range_subset
  have h12 : Commute c₁ c₂ := by
    change X ◁ θ Y ≫ θ X ▷ Y = θ X ▷ Y ≫ X ◁ θ Y
    exact whisker_exchange _ _
  have h14 : Commute c₁ c₄ := by
    change θ (X ⊗ Y) ≫ θ X ▷ Y = θ X ▷ Y ≫ θ (X ⊗ Y)
    exact (hθn (θ X ▷ Y)).symm
  have h24 : Commute c₂ c₄ := by
    change θ (X ⊗ Y) ≫ X ◁ θ Y = X ◁ θ Y ≫ θ (X ⊗ Y)
    exact (hθn (X ◁ θ Y)).symm
  let T : End (X ⊗ Y) := t X Y
  have hsum : fcalc lg T = c₁ + c₂ + -c₄ := by
    rw [← sub_eq_add_neg]
    exact hθ X Y
  have ht : T = fcalc ex (fcalc lg T) := by
    rw [(htE X Y).fcalc_fcalc ex lg, (htE X Y).fcalc_congr (fun x hx => ex_lg hx),
      (htE X Y).fcalc_id]
  have h5 : fcalc ex (c₁ + c₂ + -c₄) = fcalc ex c₁ * fcalc ex c₂ * fcalc ex (-c₄) := by
    rw [((hc₁.add hc₂ h12).mono range_add_range_subset).fcalc_add hc₃
        ((h14.add_left h24).neg_right) (fun x _ y _ => ex_add x y),
      hc₁.fcalc_add hc₂ h12 (fun x _ y _ => ex_add x y)]
  have h6 : fcalc ex (-c₄) * fcalc ex c₄ = 1 := by
    rw [← hc₃.fcalc_add hc₄ (Commute.refl c₄).neg_left (fun x _ y _ => ex_add x y),
      neg_add_cancel, fcalc_zero, ex_zero, one_smul]
  have e1 : fcalc ex c₁ = End.whiskerRightAlgHom X Y (fcalc ex (θ X : End X)) :=
    (hθE X).fcalc_map _ ex
  have e2 : fcalc ex c₂ = End.whiskerLeftAlgHom X Y (fcalc ex (θ Y : End Y)) :=
    (hθE Y).fcalc_map _ ex
  have h7 : T * fcalc ex c₄ =
      End.whiskerRightAlgHom X Y (fcalc ex (θ X : End X)) *
        End.whiskerLeftAlgHom X Y (fcalc ex (θ Y : End Y)) := by
    rw [ht, hsum, h5, mul_assoc, h6, mul_one, e1, e2]
  have h8 : u (X ⊗ Y) ≫ t X Y = X ◁ u Y ≫ u X ▷ Y := h7
  rw [hun (t X Y), h8, tensorHom_def']

end TensorCat
