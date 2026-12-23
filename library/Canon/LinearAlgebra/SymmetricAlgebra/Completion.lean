import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra

noncomputable section

universe u v w

/-- The completed symmetric algebra `Ŝ(V) = ∏ₙ Sⁿ(V)` of an `R`-module `V`: the adic completion
of the symmetric algebra `S(V)` at its augmentation ideal `ker(S(V) → R)` (the ideal
of elements with zero constant term). Its elements are formal power series in the coordinates
of `V`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, Example (p. 474).
Catalogue: qt-con-completed-symmetric-algebra. -/
abbrev CompletedSymmetricAlgebra (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] : Type (max u v) :=
  AdicCompletion (RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V)))
    (SymmetricAlgebra R V)

namespace CompletedSymmetricAlgebra

variable (R : Type u) [CommRing R] {V : Type v} {W : Type w} [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- The algebra map `Ŝ(f) : Ŝ(V) → Ŝ(W)` induced by a linear map `f : V → W`: the completion of
`S(f) : S(V) → S(W)`, `ι v ↦ ι (f v)`, which preserves the augmentation ideals.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, Example (p. 474).
Catalogue: qt-con-completed-symmetric-algebra. -/
def map (f : V →ₗ[R] W) : CompletedSymmetricAlgebra R V →ₐ[R] CompletedSymmetricAlgebra R W :=
  have hI : RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V)) ≤
      (RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := W))).comap
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f)) := by
    have e : SymmetricAlgebra.algebraMapInv.comp
        (SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f)) = SymmetricAlgebra.algebraMapInv :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
          SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.algebraMapInv_ι])
    rw [AlgHom.comap_ker, e]
  AdicCompletion.liftAlgHom _
    (fun n ↦ (Ideal.quotientMapₐ _ (SymmetricAlgebra.lift (SymmetricAlgebra.ι R W ∘ₗ f))
      ((Ideal.pow_right_mono hI n).trans (Ideal.le_comap_pow _ n))).comp
        ((AdicCompletion.evalₐ _ n).restrictScalars R))
    fun {m n} hle ↦ AlgHom.ext fun x ↦ by
      obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ n x)
      have hm : AdicCompletion.evalₐ _ m x = Ideal.Quotient.mk _ y := by
        rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right hle), hy,
          ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
          ← AdicCompletion.factor_eval_eq_evalₐ _ x (le_of_eq (Ideal.mul_top _)),
          AdicCompletion.eval_apply, AdicCompletion.eval_apply,
          ← AdicCompletion.transitionMap_comp_eval_apply _ _ hle x]
        induction x.1 n using Submodule.Quotient.induction_on with
        | H y => rfl
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← hy, hm,
        Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply,
        Ideal.Quotient.factor_mk]

/-- The completed coproduct `Δ : Ŝ(V) → Ŝ(V × V) = Ŝ(V) ⊗̂ Ŝ(V)`, the completion of the algebra
map `S(V) → S(V × V)` induced by the diagonal `v ↦ (v, 0) + (0, v)`; under
`S(V × V) ≅ S(V) ⊗ S(V)` that map is the coproduct `v ↦ v ⊗ 1 + 1 ⊗ v` of `S(V)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, Example (p. 474).
Catalogue: qt-con-completed-symmetric-algebra. -/
def comul : CompletedSymmetricAlgebra R V →ₐ[R] CompletedSymmetricAlgebra R (V × V) :=
  map R (LinearMap.inl R V V + LinearMap.inr R V V)

/-- The counit `ε : Ŝ(V) → R`, the constant term: evaluation at level one,
`Ŝ(V) → S(V) ⧸ I ≅ R`, extending the counit `S(V) → R` of `S(V)`.
See more: Chmutov–Duzhin–Mostovoy, *Introduction to Vassiliev knot invariants*, Example (p. 474).
Catalogue: qt-con-completed-symmetric-algebra. -/
def counit : CompletedSymmetricAlgebra R V →ₐ[R] R :=
  AdicCompletion.kerProj (f := SymmetricAlgebra.algebraMapInv)
    (SymmetricAlgebra.algebraMap_leftInverse (R := R) (M := V)).surjective

end CompletedSymmetricAlgebra
