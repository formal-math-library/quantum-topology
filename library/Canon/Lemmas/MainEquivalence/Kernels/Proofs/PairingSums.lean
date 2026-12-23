import Canon.Lemmas.MainEquivalence.Kernels.PairingProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairedValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.FramedCouniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves

/-!
# Pairings of values of local systems as sums of products

Two families of local systems agree over `S`.  If a label is a summand of a sum of products of
powers of two labels, then its pairing is a sum of products of powers of their pairings.

## Main results

* `SatakeTheory.MainEquivalence.pairingFunction_mem_closure`: pairings are sums of products.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor Functor.LaxMonoidal
  Functor.OplaxMonoidal BraidRep _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {B S T : Prestack k} (x : point k ⟶ schemeDeRham X) {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱]

/-- The values at `x` of a family of local systems, along a map of parameters. -/
theorem exists_valueMap (V : 𝒱 ⥤ sheafColours B) [V.Monoidal] {τ : T ⟶ localSystems X B}
    {g : S ⟶ T} {σ : S ⟶ localSystems X B} (h : g ≫ τ = σ) :
    ∃ e : (V ⋙ colourPullback (τ ≫ evaluationAt x B)) ⋙ colourPullback g ⟶
      V ⋙ colourPullback (σ ≫ evaluationAt x B), NatTrans.IsMonoidal e ∧
        ∀ U, ∃ h, e.app U = eqToHom h := by
  have h₀ {s : S ⟶ B} (w : g ≫ τ ≫ evaluationAt x B = s) :
      ∃ e : colourPullback (τ ≫ evaluationAt x B) ⋙ colourPullback g ⟶ colourPullback s,
        NatTrans.IsMonoidal e ∧ ∀ A, ∃ h, e.app A = eqToHom h := by
    subst w
    obtain ⟨e, he⟩ := exists_colourPullback_comp g (τ ≫ evaluationAt x B)
    exact ⟨e.hom, he⟩
  obtain ⟨e, _, he⟩ := h₀ (show _ = σ ≫ evaluationAt x B by rw [← h, Category.assoc])
  exact ⟨(Functor.associator _ _ _).hom ≫ Functor.whiskerLeft V e, inferInstance, fun U =>
    ⟨(he _).choose, (Category.id_comp _).trans (he _).choose_spec⟩⟩

variable [SymmetricCategory 𝒱] [Preadditive 𝒱] (V : 𝒱 ⥤ sheafColours B) [V.Braided] [V.Additive]
  {τ τ' : T ⟶ localSystems X B} {g : S ⟶ T} {σ : S ⟶ localSystems X B} (h : g ≫ τ = σ)
  (h' : g ≫ τ' = σ)

/-- **Pairings are sums of products** of powers of the pairings of `D` and `W`, if the label is a
summand of a sum of products of powers of `D` and `W`. -/
theorem pairingFunction_mem_closure {U U' D D' W W' : 𝒱} [ExactPairing U' U] [ExactPairing D' D]
    [ExactPairing W' W] (hU : 𝟙 U ∈ AddSubgroup.closure {f | ∃ (j e : ℕ)
      (g : U ⟶ tensorPow D j ⊗ tensorPow W e) (h : tensorPow D j ⊗ tensorPow W e ⟶ U), f = g ≫ h}) :
    let F := valueLabels x V τ τ' ⋙ colourPullback g
    pairingFunction x V h h' (ε_ U' U) ∈ AddSubgroup.closure {f | ∃ (j e : ℕ)
      (κ : ((U, U') : 𝒱 × 𝒱) ⟶ tensorPow ((D, D') : 𝒱 × 𝒱) j ⊗ tensorPow ((W, W') : 𝒱 × 𝒱) e),
        f = F.map κ ≫ δ F _ _ ≫ (functionPower F (pairingFunction x V h h' (ε_ D' D)) j ⊗ₘ
          functionPower F (pairingFunction x V h h' (ε_ W' W)) e) ≫ (λ_ _).hom} := by
  intro F
  have := monoidalPreadditive_colours T
  have hadd {Y Z : Prestack k} (f : Y ⟶ Z) := additive_colourPullback f
  obtain ⟨e, _, he⟩ := exists_valueMap x V h
  obtain ⟨e', _, he'⟩ := exists_valueMap x V h'
  have key {U U' : 𝒱} (q : U ⊗ U' ⟶ 𝟙_ 𝒱) : pairingFunction x V h h' q =
      (pairComparison e e').app (U, U') ≫ (V ⋙ colourPullback (σ ≫ evaluationAt x B)).map q ≫
        η (V ⋙ colourPullback (σ ≫ evaluationAt x B)) := by
    obtain ⟨_, h₁⟩ := he U
    obtain ⟨_, h₂⟩ := he' U'
    simp only [pairComparison, h₁, h₂, Category.assoc]
    rfl
  rw [key, key, key]
  refine app_comp_mem_closure (pairComparison e e') (fun f f' => ?_) hU
  let A := V ⋙ colourPullback (τ ≫ evaluationAt x B)
  let A' := V ⋙ colourPullback (τ' ≫ evaluationAt x B)
  change (colourPullback g).map (A.map (f + f') ⊗ₘ A'.map (𝟙 _)) = (colourPullback g).map
    (A.map f ⊗ₘ A'.map (𝟙 _)) + (colourPullback g).map (A.map f' ⊗ₘ A'.map (𝟙 _))
  rw [A.map_add, MonoidalPreadditive.add_tensor, Functor.map_add]

end SatakeTheory.MainEquivalence

end
