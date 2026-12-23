/-
Tests for the functor from the representations of a torus to Galois representations.
-/
import Canon.NumberTheory.Motive.SemisimpleIsocrystal.LocalReciprocity

noncomputable section

namespace AlgebraicTorus

open CategoryTheory TensorProduct ValuativeRel IsNonarchimedeanLocalField
open Published2.GroupFunctor (Rep representationOfEnd)

/-- Deligne's law refutes the trivial map: where some inertia element moves `K^ab`, a map obeying
the law is not `1` (there are inertia elements `γ` with `rec γ ≠ 1`). -/
theorem isDeligneInertiaReciprocity_ne_one :
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      (Ks : Type) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] (φ : LocalArtinMap K Ks)
      (rec : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ),
      IsDeligneInertiaReciprocity K Ks φ rec →
      (∃ (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks)
        (x : maximalAbelianExtension K Ks), γ (x : Ks) ≠ x) → rec ≠ 1 := by
  rintro K _ _ _ _ Ks _ _ _ φ rec hR ⟨γ, x, hx⟩ h1
  apply hx
  have e : (1 : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ) γ = 1 := rfl
  rw [hR γ x, h1, e, map_one, map_one, inv_one, AlgEquiv.one_apply]

/-- Deligne's law refutes the arithmetic normalisation: where `γ²` moves some `x ∈ K^ab`, `γ` does
not act on `x` as `φ(rec γ)`. -/
theorem isDeligneInertiaReciprocity_apply_ne_artin :
    ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
      (Ks : Type) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks] (φ : LocalArtinMap K Ks)
      (rec : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ),
      IsDeligneInertiaReciprocity K Ks φ rec →
      ∀ (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks)
        (x : maximalAbelianExtension K Ks), γ (γ (x : Ks)) ≠ x →
        γ (x : Ks) ≠ (φ.toMonoidHom (Units.map 𝒪[K].subtype.toMonoidHom (rec γ)) x :
          maximalAbelianExtension K Ks) := by
  intro K _ _ _ _ Ks _ _ _ φ rec hR γ x hγ h
  apply hγ
  have h1 : (φ.toMonoidHom (Units.map 𝒪[K].subtype.toMonoidHom (rec γ)))⁻¹ x =
      φ.toMonoidHom (Units.map 𝒪[K].subtype.toMonoidHom (rec γ)) x :=
    Subtype.ext ((hR γ x).symm.trans h)
  rw [hR γ x, hR γ _, h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

section Multiplication

variable {F : Type} [Field F] (E : Type) [Field E] [Algebra F E]

/-- The field `E` as a representation of the restriction of scalars of `𝔾_m`, by multiplication. -/
def multiplicationRep : Rep (weilRestrictionGm (F := F) E ⋙ forget₂ CommGrpCat GrpCat) where
  carrier := E
  ρ := representationOfEnd (fun R => (Algebra.lmul R (R ⊗[F] E)).toMonoidHom.comp
    ((Algebra.TensorProduct.comm F E R).toMonoidHom.comp (Units.coeHom (E ⊗[F] R))))
    fun {R S} φ g v => by
      have h (z : E ⊗[F] R) : Algebra.TensorProduct.comm F E S
          (Algebra.TensorProduct.map (AlgHom.id F E) φ.hom z) * (1 ⊗ₜ v) =
            φ.hom.toLinearMap.rTensor E (Algebra.TensorProduct.comm F E R z * (1 ⊗ₜ v)) := by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul e r => simp
        | add x y hx hy => simp only [map_add, add_mul, hx, hy]
      exact h g.1

/-- The rational points, which are the units of `E`, act on it by multiplication. -/
theorem pointAction_multiplicationRep (t : (E ⊗[F] F)ˣ) (x : E) :
    pointAction (multiplicationRep (F := F) E) t x = Algebra.TensorProduct.rid F F E t * x := by
  have h (z : E ⊗[F] F) : TensorProduct.lid F E (Algebra.TensorProduct.comm F E F z * (1 ⊗ₜ x)) =
      Algebra.TensorProduct.rid F F E z * x := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul e r => simp
    | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  exact h t

end Multiplication

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {Ks : Type} [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]
  [Algebra ℚ_[p] K] {T : CommAlgCat.{0} ℚ_[p] ⥤ CommGrpCat.{0}} {φ : LocalArtinMap K Ks}
  (rec : {r : (Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) →ₜ* 𝒪[K]ˣ //
    IsDeligneInertiaReciprocity K Ks φ r}) (h : weilRestrictionGm K ⟶ T)

/-- `γ` acts on a representation of `T` as the point `h (rec γ)`, where the unit `rec γ` is read in
`K ⊗ ℚ_p`. -/
theorem crystallineFunctorOfReciprocity_ρ (V : (isFiniteDimensional T).FullSubcategory)
    (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) (v : V.obj) :
    (((crystallineFunctorOfReciprocity rec h).obj V).ρ γ).hom.hom v =
      pointAction V.obj ((h.app (.of ℚ_[p] ℚ_[p])).hom
        (Units.map (Algebra.TensorProduct.rid ℚ_[p] ℚ_[p] K).symm.toMonoidHom
          (Units.map 𝒪[K].subtype.toMonoidHom (rec.1 γ)))) v :=
  rfl

/-- **Example:** `K` itself, on which the restriction of scalars of `𝔾_m` acts by multiplication,
becomes the representation in which `γ` multiplies by the unit `rec γ`.  This is the representation
of a Lubin–Tate group. -/
theorem crystallineFunctorOfReciprocity_multiplicationRep (hK : FiniteDimensional ℚ_[p] K)
    (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) (x : K) :
    (((crystallineFunctorOfReciprocity rec (𝟙 (weilRestrictionGm K))).obj
      ⟨multiplicationRep K, hK⟩).ρ γ).hom.hom x = ((rec.1 γ : 𝒪[K]) : K) * x :=
  (pointAction_multiplicationRep K _ x).trans
    (congrArg (· * x) ((Algebra.TensorProduct.rid ℚ_[p] ℚ_[p] K).apply_symm_apply _))

/-- Additivity: the functor commutes with sums of morphisms. -/
theorem crystallineFunctorOfReciprocity_map_add {V W : (isFiniteDimensional T).FullSubcategory}
    (f g : V ⟶ W) : (crystallineFunctorOfReciprocity rec h).map (f + g) =
      (crystallineFunctorOfReciprocity rec h).map f +
        (crystallineFunctorOfReciprocity rec h).map g :=
  Functor.map_add _

/-- `ℚ_p`-linearity: the functor commutes with scalar multiplication of morphisms. -/
theorem crystallineFunctorOfReciprocity_map_smul {V W : (isFiniteDimensional T).FullSubcategory}
    (c : ℚ_[p]) (f : V ⟶ W) : (crystallineFunctorOfReciprocity rec h).map (c • f) =
      c • (crystallineFunctorOfReciprocity rec h).map f :=
  Functor.map_smul _ _ _

/-- Tensor functor: `γ` acts on the image of a tensor product through both factors. -/
theorem crystallineFunctorOfReciprocity_tensor (V W : (isFiniteDimensional T).FullSubcategory)
    (γ : Ks ≃ₐ[IntermediateField.maxUnramified 𝒪[K] K Ks] Ks) (v : V.obj) (w : W.obj) :
    (((crystallineFunctorOfReciprocity rec h).obj (MonoidalCategory.tensorObj V W)).ρ γ).hom.hom
        (v ⊗ₜ[ℚ_[p]] w : V.obj ⊗[ℚ_[p]] W.obj) =
      ((((crystallineFunctorOfReciprocity rec h).obj V).ρ γ).hom.hom v : V.obj) ⊗ₜ[ℚ_[p]]
        ((((crystallineFunctorOfReciprocity rec h).obj W).ρ γ).hom.hom w : W.obj) :=
  pointAction_tensor V.obj W.obj _ v w

end AlgebraicTorus
