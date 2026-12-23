import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.MainEquivalence.Kunneth.RootedCurveBundles

/-!
# Roots for chains on the curve from those of a second group

If a chain of modifications on the curve with roots maps to the bundles of the second group that
belong to a chain of the first group, then this chain gets these roots.

## Main result

* `MainEquivalence.CurveBundles.exists_rootedChain_over`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.Tori

namespace MainEquivalence.CurveBundles

variable {k : Type u} [Field k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (ℓ : LineExtension 𝓔 L₁ L₂)

/-- **A chain on the curve has roots** if a chain with roots maps to the chain of bundles of the
second group that belongs to it. -/
theorem exists_rootedChain_over {E : RootedGlobalChain.{u, w} L₂}
    {A : GlobalChain.{u, w} X (hopfGroup k H₁)} {a : R ⟶ A.algebra} (T : CurveBundles 𝓔 A a)
    (χ : E.chain ⟶ T.chain) :
    ∃ (N : GlobalCut A.operation → ModuleCat.{u} A.algebra)
      (hN : ∀ c, Module.Invertible A.algebra (N c))
      (sq : ∀ c, N c →ₗ[A.algebra] N c →ₗ[A.algebra] bunLine L₁ (A.cutBundle c.1 c.2))
      (hs : ∀ c, Function.Surjective (TensorProduct.lift (sq c)))
      (n : E ⟶ rootedChain ℓ (A := ⟨A, N, hN, sq, hs⟩) T),
        RootedGlobalChain.Hom.chain n = χ := by
  let o := GlobalChain.Hom.operation χ
  have key (c : GlobalCut A.operation) : ∃ (N : ModuleCat.{u} A.algebra)
      (hN : Module.Invertible A.algebra N)
      (sq : N →ₗ[A.algebra] N →ₗ[A.algebra] bunLine L₂ (T.chain.cutBundle c.1 c.2))
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ m : E.rootPoint (c.lift o) ⟶
        (⟨T.chain.cutBundle c.1 c.2, N, hN, sq, hs⟩ : SquareRootPoint L₂),
        m.point = GlobalChain.cutMap χ (le_refl (c.1.lift o)) :=
    exists_squareRootPoint_push (E.rootPoint (c.lift o))
      (GlobalChain.cutMap χ (le_refl (c.1.lift o)))
  choose N hN sq hs m hm using key
  let sq' (c : GlobalCut A.operation) :
      N c →ₗ[A.algebra] N c →ₗ[A.algebra] bunLine L₁ (A.cutBundle c.1 c.2) :=
    (sq c).compr₂ (ℓ.cutLine T c).symm.toLinearMap
  have hc (c) (x y : N c) : T.square ℓ (sq' c) x y = sq c x y :=
    (ℓ.cutLine T c).apply_symm_apply _
  have hs' (c) : Function.Surjective (TensorProduct.lift (sq' c)) := by
    rw [TensorProduct.lift_compr₂]
    exact (ℓ.cutLine T c).symm.surjective.comp (hs c)
  let B : RootedGlobalChain.{u, w} L₁ := ⟨A, N, hN, sq', hs'⟩
  let r (c : GlobalCut A.operation) :
      E.rootPoint (c.lift o) ⟶ (rootedChain ℓ (A := B) T).rootPoint c :=
    { point := (m c).point
      root := (m c).root
      root_smul := (m c).root_smul
      span_range_root := (m c).span_range_root
      map_square := fun x y => ((m c).map_square x y).trans (hc c _ _).symm }
  refine ⟨N, hN, sq', hs', ⟨χ, fun {D c} h => RootedGlobalChain.castPoint h ≫ r c, ?_⟩, rfl⟩
  rintro D c rfl
  exact (Category.id_comp _).trans (hm c)

end MainEquivalence.CurveBundles
