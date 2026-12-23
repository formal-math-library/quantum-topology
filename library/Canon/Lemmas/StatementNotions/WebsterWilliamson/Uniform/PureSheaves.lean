import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.RationalFiltrations
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.ConjugateEigenvalues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StalkBounds

/-!
# Pointwise pure sheaves with coefficients in the algebraic closure

The Weil sheaves with coefficients in the algebraic closure of the `ℓ`-adic numbers form an abelian
category, and the stalks preserve monomorphisms. So the sheaves that are pointwise pure of a weight
are closed under subobjects.

## Main definitions

* `WebsterWilliamson.IsPureLarge u V`: the sheaf `V` is pointwise pure of weight `u`.
* `WebsterWilliamson.toLargeSheaf S F E`: the sheaf with coefficients in the algebraic closure of an
  `ℓ`-adic Weil sheaf.

## Main results

* `WebsterWilliamson.isPureLarge_of_isPointwisePure`: a pointwise pure `ℓ`-adic sheaf stays pure.
-/

open CategoryTheory Idempotents Limits TensorProduct DerivedCategory
open StatementNotions.WebsterWilliamson Polynomial ZeroObject

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

instance : Fact (IsField (AlgebraicClosure ℚ_[ℓ])) := ⟨Field.toIsField _⟩

/-- The Weil sheaves with coefficients in the algebraic closure form an abelian category. -/
instance : Abelian (LargeSheaf S F E) :=
  ScalarExtension.instAbelianKaroubi

/-- The Weil sheaf `V` with coefficients in the algebraic closure is pointwise pure of weight `u`:
at every point over the field with `q ^ n` elements, the eigenvalues of `F_(q ^ n)^*` on the stalk
are algebraic numbers whose complex conjugates have the absolute value `q ^ (n * u / 2)`. -/
def IsPureLarge (u : ℤ) : ObjectProperty (LargeSheaf S F E) := fun V ↦
  ∀ (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint), n ≠ 0 →
    HasEigenvaluesIn {α | IsWeilNumber (Nat.card k ^ n) u α} ((largeStalk E f).obj V)

variable (S F E) in
/-- The Weil sheaf with coefficients in the algebraic closure. -/
abbrev toLargeSheaf : WeilSystem S F (IntegerRing E) ⥤ LargeSheaf S F E :=
  ScalarExtension.ofKaroubi _ _ _

section Stalks

variable {O : Type} [CommRing O] {P : (lisseEtaleTopology S F).Point} {n : ℕ}
  (f : frobeniusPoint^[n] P ≅ P)

/-- The stalks of a kernel with coefficients in the algebraic closure form an exact sequence. -/
theorem exact_map_largeStalk {V W : WeilSystem S F (IntegerRing E)} (g : V ⟶ W) :
    ((ShortComplex.mk (kernel.ι g) g (kernel.condition g)).map
      (toLargeSheaf S F E ⋙ largeStalk E f)).Exact := by
  have := flat_algebraicClosure (E := E)
  let X := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have h₁ : (X.map (systemStalk f ⋙ productRep (IntegerRing E))).Exact :=
    exact_map_productRep f X (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g))
  have h₂ : ((X.map (systemStalk f ⋙ productRep (IntegerRing E))).map
      (extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _)).Exact := exact_map_extendRep _ h₁
  have i : X.map (toLargeSheaf S F E ⋙ largeStalk E f) ≅ X.map
    ((systemStalk f ⋙ productRep (IntegerRing E)) ⋙
      extendRep (IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) _) := X.mapNatIso (largeStalkIso E f)
  exact (ShortComplex.exact_iff_of_iso i).2 h₂

instance : HasFiniteBiproducts (WeilSystem S F O) := Abelian.hasFiniteBiproducts

/-- The stalk functor preserves monomorphisms. -/
theorem injective_largeStalk_map {V W : LargeSheaf S F E} (i : V ⟶ W) [Mono i] :
    Function.Injective ((largeStalk E f).map i).hom :=
  (Rep.mono_iff_injective _).1 (ScalarExtension.mono_map_of_exact _ (exact_map_largeStalk f) i)

instance : (systemStalk f ⋙ productRep O : WeilSystem S F O ⥤ _).PreservesMonomorphisms where
  preserves i _ := (ShortComplex.exact_iff_mono _ ((systemStalk f ⋙ productRep O).map_zero _ _)).1
    (exact_map_productRep f (.mk (0 : (0 : WeilSystem S F O) ⟶ _) i Limits.zero_comp)
      ((ShortComplex.exact_iff_mono _ rfl).2 inferInstance))

end Stalks

instance (u : ℤ) : (IsPureLarge u : ObjectProperty (LargeSheaf S F E)).IsClosedUnderSubobjects where
  prop_of_mono {V W} i _ hW P n f hn α v hv h₁ h₂ := by
    let θ := (largeStalk E f).map i
    have h₃ (g) (v : (largeStalk E f).obj V) : ((largeStalk E f).obj W).ρ g (θ.hom v) =
      θ.hom (((largeStalk E f).obj V).ρ g v) := congr($(θ.hom.isIntertwining' g) v).symm
    exact hW P n f hn α (θ.hom v) (fun h ↦ hv (injective_largeStalk_map f i
      (h.trans (map_zero _).symm))) ((h₃ _ v).trans (congrArg θ.hom h₁))
        ((h₃ _ v).trans ((congrArg θ.hom h₂).trans (map_smul θ.hom α v)))

/-- A pointwise pure sheaf stays pure with coefficients in the algebraic closure. -/
theorem isPureLarge_of_isPointwisePure {V : WeilSystem S F (IntegerRing E)} {u : ℤ}
    (hV : IsPointwisePure V u) : IsPureLarge u ((toLargeSheaf S F E).obj V) := fun P n f hn ↦ by
  have := flat_algebraicClosure (E := E)
  refine (HasEigenvaluesIn _).prop_of_iso ((largeStalkIso E f).symm.app V)
    (hasEigenvaluesIn_productRep fun α hα ↦ ?_)
  obtain ⟨_, rfl, h⟩ := (isPointwisePure_iff.1 hV).exists_isWeilNumber f hn hα
  exact h

end WebsterWilliamson
