/-
Uniqueness of Lusztig's form on the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedForm

/-!
# Uniqueness of Lusztig's form on the idempotented quantum group

The conditions `Udot.IsLusztigForm` are the adjunction and normalisation conditions
`Udot.IsLusztigFormCore` together with the symmetry.  So they determine the form, by
`Udot.IsLusztigFormCore.eq`, and the symmetry of the form is a consequence of the other
conditions.

## Main results

* `QuantumGroup.Udot.IsLusztigForm.core`: a Lusztig form satisfies `IsLusztigFormCore`.
* `QuantumGroup.Udot.IsLusztigForm.eq`: two families of forms that satisfy `IsLusztigForm` are
  equal.
* `QuantumGroup.Udot.IsLusztigFormCore.isLusztigForm`: the symmetry follows from the other
  conditions.
* `QuantumGroup.Udot.IsLusztigForm.cartan`: a family of forms with the properties exists only
  when the simple coroots and the simple roots pair to the Cartan matrix.
* `QuantumGroup.Udot.isLusztigForm_form_of_exists`, `QuantumGroup.Udot.IsLusztigForm.eq_form`:
  as soon as some family has the properties, the form `form` has them, and every family with the
  properties is `form`.
* `QuantumGroup.Udot.form_eq_zero_of_not_exists`: `form` is zero when no family has the
  properties.
-/

namespace QuantumGroup

namespace Udot

open UdotOver

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ}

/-- `(E_{e i} x, y) = q_i ^ (-1 - e ⟨h_i, mu⟩) (x, E_{-e i} y)` for a sign `e` and `x` of left
weight `mu`. -/
theorem IsLusztigForm.adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) :=
  hB.1 e i lam mu mu' hs hs' x y

/-- `(E_w 1_lam, E_{w'} 1_lam) = (θ_w, θ_{w'})` for words `w`, `w'` in the indices. -/
theorem IsLusztigForm.restrict_pos {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (w w' : List I)
    (hw : lam + wt α (w.map fun i => ((1 : ℤˣ), i)) = mu)
    (hw' : lam + wt α (w'.map fun i => ((1 : ℤˣ), i)) = mu) :
    B lam mu (wordClass C α h lam mu (w.map fun i => ((1 : ℤˣ), i)) hw)
        (wordClass C α h lam mu (w'.map fun i => ((1 : ℤˣ), i)) hw') =
      LusztigFree.form C (LusztigFree.word w) (LusztigFree.word w') :=
  hB.2.1 lam mu w w' hw hw'

/-- `(x, y) = (y, x)`. -/
theorem IsLusztigForm.symm {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (x y : Hom C α h lam mu) :
    B lam mu x y = B lam mu y x :=
  hB.2.2 lam mu x y

/-- A Lusztig form satisfies the adjunction and normalisation conditions. -/
theorem IsLusztigForm.core {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : IsLusztigFormCore C α h B :=
  IsLusztigFormCore.of_adjoint hB.adjoint hB.restrict_pos

/-- The adjunction of a Lusztig form for `E_i`:
`(E_i x, y) = q_i ^ (-1 - ⟨h_i, mu⟩) (x, F_i y)` for `x` of left weight `mu`. -/
theorem IsLusztigForm.adjoint_E {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam mu mu' : X)
    (hE : mu + wt α [((1 : ℤˣ), i)] = mu') (hF : mu' + wt α [((-1 : ℤˣ), i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(1, i)] hE) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-1, i)] hF) y) :=
  hB.core.adjoint_E i lam mu mu' hE hF x y

/-- The adjunction of a Lusztig form for `F_i`:
`(F_i x, y) = q_i ^ (-1 + ⟨h_i, mu⟩) (x, E_i y)` for `x` of left weight `mu`. -/
theorem IsLusztigForm.adjoint_F {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (i : I) (lam mu mu' : X)
    (hF : mu + wt α [((-1 : ℤˣ), i)] = mu') (hE : mu' + wt α [((1 : ℤˣ), i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(-1, i)] hF) x) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i mu)) *
        B lam mu x (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(1, i)] hE) y) :=
  hB.core.adjoint_F i lam mu mu' hF hE x y

/-- A symmetric family of forms with the adjunction and normalisation conditions is a Lusztig
form. -/
theorem IsLusztigFormCore.isLusztigForm_of_symm {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B)
    (hsymm : ∀ (lam mu : X) (x y : Hom C α h lam mu), B lam mu x y = B lam mu y x) :
    IsLusztigForm C α h B :=
  ⟨hB.adjoint, hB.restrict_pos, hsymm⟩

/-- The symmetry condition of `IsLusztigForm` follows from the adjunction and normalisation
conditions, when every simple coroot pairs to `2` with its simple root. -/
theorem IsLusztigFormCore.isLusztigForm (hα : ∀ i, h i (α i) = 2) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigFormCore C α h B) : IsLusztigForm C α h B := by
  refine hB.isLusztigForm_of_symm ?_
  intro lam mu x y
  have h1 := (hB.flip hα).eq hB
  have h2 := congrFun (congrFun h1 lam) mu
  exact LinearMap.congr_fun (LinearMap.congr_fun h2 y) x

/-- Lusztig's form on `U̇` is unique: two families of bilinear forms on the weight spaces that
satisfy `IsLusztigForm` are equal. -/
theorem IsLusztigForm.eq {B B' : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (hB' : IsLusztigForm C α h B') : B = B' :=
  hB.core.eq hB'.core

/-- A family of forms with the properties of `IsLusztigForm` exists only when the simple coroots
and the simple roots pair to the Cartan matrix: otherwise `U̇` is zero, while the normalisation
asks for `(1_0, 1_0) = 1`. -/
theorem IsLusztigForm.cartan {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : ∀ i j, h i (α j) = C.cartan i j :=
  hB.core.cartan

/-- The form `form` of `U̇` has the properties of `IsLusztigForm` as soon as some family of forms
has them. -/
theorem isLusztigForm_form_of_exists (H : ∃ B, IsLusztigForm C α h B) :
    IsLusztigForm C α h (form C α h) := by
  obtain ⟨B, hB⟩ := H
  have e : form C α h = Classical.choose (exists_isLusztigForm C α h hB.cartan) := by
    funext lam mu
    exact dif_pos hB.cartan
  rw [e]
  exact Classical.choose_spec (exists_isLusztigForm C α h hB.cartan)

/-- A family of forms with the properties of `IsLusztigForm` is the form `form` of `U̇`. -/
theorem IsLusztigForm.eq_form {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) : B = form C α h :=
  hB.eq (isLusztigForm_form_of_exists ⟨B, hB⟩)

/-- The form `form` of `U̇` is the zero family when no family of forms has the properties of
`IsLusztigForm`. -/
theorem form_eq_zero_of_not_exists (H : ¬ ∃ B, IsLusztigForm C α h B) (lam mu : X) :
    form C α h lam mu = 0 :=
  dif_neg fun hα => H (exists_isLusztigForm C α h hα)

end Udot

end QuantumGroup
