import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Restricting algebra isomorphisms along embeddings

Let `i : A₀ →ₐ[R] A` and `j : B₀ →ₐ[R] B` be injective homomorphisms of algebras, to be thought of
as the inclusions of subalgebras. A homomorphism `Ψ : A →ₐ[R] B` that maps the image of `i` into
the image of `j` induces a unique homomorphism `A₀ →ₐ[R] B₀`, and an isomorphism that maps the
image of `i` onto the image of `j` induces an isomorphism.

* `AlgHom.restrictAlong`, `AlgEquiv.restrictAlong`: the induced maps.
-/

variable {R A₀ A B₀ B : Type*} [CommSemiring R] [Ring A₀] [Ring A] [Ring B₀] [Ring B]
  [Algebra R A₀] [Algebra R A] [Algebra R B₀] [Algebra R B]

/-- The homomorphism `A₀ →ₐ[R] B₀` induced by a homomorphism `Ψ : A →ₐ[R] B` that maps the image
of `i : A₀ →ₐ[R] A` into the image of the injective homomorphism `j : B₀ →ₐ[R] B`. -/
noncomputable def AlgHom.restrictAlong (i : A₀ →ₐ[R] A) (j : B₀ →ₐ[R] B)
    (hj : Function.Injective j) (Ψ : A →ₐ[R] B) (h : ∀ x, Ψ (i x) ∈ j.range) : A₀ →ₐ[R] B₀ :=
  ((AlgEquiv.ofInjective j hj).symm : j.range →ₐ[R] B₀).comp
    ((Ψ.comp i).codRestrict j.range h)

/-- The induced homomorphism is characterised by `j (θ x) = Ψ (i x)`. -/
theorem AlgHom.restrictAlong_spec (i : A₀ →ₐ[R] A) (j : B₀ →ₐ[R] B) (hj : Function.Injective j)
    (Ψ : A →ₐ[R] B) (h : ∀ x, Ψ (i x) ∈ j.range) (x : A₀) :
    j (AlgHom.restrictAlong i j hj Ψ h x) = Ψ (i x) := by
  have key := (AlgEquiv.ofInjective j hj).apply_symm_apply ((Ψ.comp i).codRestrict j.range h x)
  exact congrArg Subtype.val key

/-- The isomorphism `A₀ ≃ₐ[R] B₀` induced by an isomorphism `Φ : A ≃ₐ[R] B` that maps the image
of the injective homomorphism `i : A₀ →ₐ[R] A` onto the image of the injective homomorphism
`j : B₀ →ₐ[R] B`. -/
noncomputable def AlgEquiv.restrictAlong (i : A₀ →ₐ[R] A) (hi : Function.Injective i)
    (j : B₀ →ₐ[R] B) (hj : Function.Injective j) (Φ : A ≃ₐ[R] B)
    (h : ∀ x, Φ (i x) ∈ j.range) (h' : ∀ y, Φ.symm (j y) ∈ i.range) : A₀ ≃ₐ[R] B₀ :=
  AlgEquiv.ofAlgHom (AlgHom.restrictAlong i j hj (Φ : A →ₐ[R] B) h)
    (AlgHom.restrictAlong j i hi (Φ.symm : B →ₐ[R] A) h')
    (AlgHom.ext fun y => hj
      ((AlgHom.restrictAlong_spec i j hj (Φ : A →ₐ[R] B) h _).trans
        ((congrArg Φ (AlgHom.restrictAlong_spec j i hi (Φ.symm : B →ₐ[R] A) h' y)).trans
          (Φ.apply_symm_apply (j y)))))
    (AlgHom.ext fun x => hi
      ((AlgHom.restrictAlong_spec j i hi (Φ.symm : B →ₐ[R] A) h' _).trans
        ((congrArg Φ.symm (AlgHom.restrictAlong_spec i j hj (Φ : A →ₐ[R] B) h x)).trans
          (Φ.symm_apply_apply (i x)))))

/-- The induced isomorphism is characterised by `j (Θ x) = Φ (i x)`. -/
theorem AlgEquiv.restrictAlong_spec (i : A₀ →ₐ[R] A) (hi : Function.Injective i)
    (j : B₀ →ₐ[R] B) (hj : Function.Injective j) (Φ : A ≃ₐ[R] B)
    (h : ∀ x, Φ (i x) ∈ j.range) (h' : ∀ y, Φ.symm (j y) ∈ i.range) (x : A₀) :
    j (AlgEquiv.restrictAlong i hi j hj Φ h h' x) = Φ (i x) :=
  AlgHom.restrictAlong_spec i j hj (Φ : A →ₐ[R] B) h x
