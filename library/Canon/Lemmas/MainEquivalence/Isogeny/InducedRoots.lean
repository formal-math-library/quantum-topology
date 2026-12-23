import Canon.Lemmas.LanglandsTheory.Hecke.RootedPointOver
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains
import Canon.Lemmas.SatakeTheory.Existence.Signs.RootMaps

/-!
# Roots of induced chains

The relative determinants of a chain of modifications and of the chain induced along an isogeny are
the same.  So roots for the induced chain are roots for the chain.

## Main results

* `MainEquivalence.exists_rootedFunctor_obj_eq`, `MainEquivalence.exists_rootedFunctor_hom`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsTheory (RunMul.exists_bijective_runCompositeMap exists_runPushMap
  isRunComposite_of_isRunPushed)
open LanglandsTheory.Hecke (exists_rootedChainPoint_over)
open SatakeTheory (factorsUniquely_toChain)
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, w} φ) {X : Over (Spec (CommRingCat.of k))}

section

variable [IsSmoothProjectiveCurve X.hom]

namespace InducedBundles

variable {A : ChainPoint.{u, w} X (hopfGroup k H₁)} (T : InducedBundles φ A)

/-- A square of a line for the induced point, for the point. -/
def squareBack {D : RootSet A.operation} {M : ModuleCat.{u} A.algebra}
    (sq : T.chain.SquareMap D M) : A.SquareMap D M :=
  (hφ.runDet T D).symm.toLinearMap ∘ₗ sq

/-- The square of the induced point is the given one. -/
theorem square_squareBack {D : RootSet A.operation} {M : ModuleCat.{u} A.algebra}
    (sq : T.chain.SquareMap D M) : square hφ T (squareBack hφ T sq) = sq :=
  LinearMap.ext fun x => (hφ.runDet T D).apply_symm_apply (sq x)

/-- An identification of a square for the induced point is one for the point. -/
theorem isBijective_squareBack {D : RootSet A.operation} {M : ModuleCat.{u} A.algebra}
    {sq : T.chain.SquareMap D M} (h : ChainPoint.SquareMap.IsBijective sq) :
    ChainPoint.SquareMap.IsBijective (squareBack hφ T sq) :=
  ⟨fun _ _ hxy => h.1 ((hφ.runDet T D).symm.injective hxy), fun y => by
    obtain ⟨x, hx⟩ := h.2 (hφ.runDet T D y)
    exact ⟨x, (hφ.runDet T D).injective (((hφ.runDet T D).apply_symm_apply (sq x)).trans hx)⟩⟩

/-- A product of lines for the induced point is one for the point. -/
theorem isSquareMul_squareBack {D₁ D₂ D₃ : RootSet A.operation} {h : RootSet.IsSplit D₁ D₂ D₃}
    {M₁ M₂ M₃ : ModuleCat.{u} A.algebra} {s₁ : T.chain.SquareMap D₁ M₁}
    {s₂ : T.chain.SquareMap D₂ M₂} {s₃ : T.chain.SquareMap D₃ M₃}
    {μ : M₁ ⊗[A.algebra] M₂ →ₗ[A.algebra] M₃} (hμ : T.chain.IsSquareMul h s₁ s₂ s₃ μ) :
    A.IsSquareMul h (squareBack hφ T s₁) (squareBack hφ T s₂) (squareBack hφ T s₃) μ :=
  fun x₁ y₁ x₂ y₂ => (hφ.isRunComposite_iff T h).1 <| by
    have := hμ x₁ y₁ x₂ y₂
    rwa [← (hφ.runDet T D₁).apply_symm_apply (s₁ _), ← (hφ.runDet T D₂).apply_symm_apply (s₂ _),
      ← (hφ.runDet T D₃).apply_symm_apply (s₃ _)] at this

end InducedBundles

open InducedBundles in
/-- **Roots of an induced chain are those of a chain with roots.** -/
theorem exists_rootedFunctor_obj_eq {A : ChainPoint.{u, w} X (hopfGroup k H₁)}
    {B : RootedChainPoint.{u, w} k H₂ X} (h : B.chain = (induced φ A).chain) :
    ∃ C : RootedChainPoint.{u, w} k H₁ X, C.chain = A ∧ (rootedFunctor hφ X).obj C = B := by
  obtain ⟨c, M, hM, s, hs, m, hm, hsm, hmm, hms⟩ := B
  dsimp only at h
  subst h
  let C : RootedChainPoint.{u, w} k H₁ X :=
    { chain := A
      root := M
      invertible := hM
      square D := squareBack hφ (induced φ A) (s D)
      square_bijective D := isBijective_squareBack hφ (induced φ A) (hs D)
      mul h := m h
      mul_bijective h := hm h
      square_mul h := isSquareMul_squareBack hφ (induced φ A) (hsm h)
      mul_mul h₁₂ h h₂₃ h' := hmm h₁₂ h h₂₃ h'
      mul_swap h h' := hms h h' }
  refine ⟨C, rfl, ?_⟩
  change rootedChain (A := C) hφ (induced φ A) = _
  simp only [rootedChain, C, square_squareBack]

end

/-- **Roots of a chain isomorphic to an induced one** give roots of the chain. -/
theorem exists_rootedFunctor_hom [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)]
    (hH₂ : IsReductive k H₂) [IsSmoothProjectiveCurve X.hom]
    {A : ChainPoint.{u, w} X (hopfGroup k H₁)} {B : RootedChainPoint.{u, w} k H₂ X}
    (m : (chainFunctor φ X).obj A ⟶ B.chain) [IsIso m] :
    ∃ (C : RootedChainPoint.{u, w} k H₁ X) (e : C.chain = A) (g : (rootedFunctor hφ X).obj C ⟶ B),
      (RootedChainPoint.toChain k H₂ X).map g = (chainFunctor φ X).map (eqToHom e) ≫ m := by
  obtain ⟨B', l, e, hl⟩ := exists_rootedChainPoint_over (invertible_runDet_chainPoint hH₂)
    (fun {_ _} f {_ _} h => exists_runPushMap hH₂ f h)
    (fun P {_ _ _} h => (RunMul.exists_bijective_runCompositeMap hH₂ P h).imp fun _ h => h.2)
    (fun {_ _} f {_ _ _ _ _ _} h₁ h₂ h₃ h h' {_ _ _ _ _ _} =>
      isRunComposite_of_isRunPushed hH₂ f h₁ h₂ h₃ h h') B (inv m)
  obtain ⟨C, rfl, rfl⟩ := exists_rootedFunctor_obj_eq hφ e
  obtain ⟨g, ⟨hg, -⟩, -⟩ := factorsUniquely_toChain hH₂ l (𝟙 B) m
    ((congrArg (· ≫ m) ((Category.comp_id _).symm.trans hl)).trans (IsIso.inv_hom_id m))
  exact ⟨C, rfl, g, by simpa using hg⟩

end MainEquivalence
