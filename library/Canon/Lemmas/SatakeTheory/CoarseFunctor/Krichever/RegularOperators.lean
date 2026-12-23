import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.OperatorVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PowerVectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PuncturedChart

/-!
# Operators on the objects for the bounds for the poles

Functions and vector fields on the complement of a point of a projective curve, given by their
Laurent series at the point, act on the objects for the bounds for the poles.

## Main results

* `SatakeTheory.CoarseFunctor.IsPowerBasis.exists_hasOperator_function`: functions.
* `SatakeTheory.CoarseFunctor.IsPowerBasis.exists_hasOperator_field`: vector fields.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory ClassicalLanglands DerivedGeometry
  LaurentSeries

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A derivation restricts to a subalgebra that it preserves. -/
theorem exists_derivation_of_injective {k A L : Type*} [CommRing k] [CommRing A] [CommRing L]
    [Algebra k A] [Algebra k L] {ι : A →ₐ[k] L} (hι : Function.Injective ι) (D : Derivation k L L)
    (h : ∀ a, ∃ b, ι b = D (ι a)) : ∃ D₀ : Derivation k A A, ∀ a, ι (D₀ a) = D (ι a) := by
  choose d hd using h
  refine ⟨Derivation.mk' ⟨⟨d, fun a b => hι ?_⟩, fun c a => hι ?_⟩ fun a b => hι ?_, hd⟩
  · rw [map_add, hd, hd, hd, map_add, map_add]
  · change ι (d (c • a)) = ι (c • d a)
    rw [map_smul, hd, hd, map_smul, D.map_smul]
  · change ι (d (a * b)) = ι (a • d b + b • d a)
    simp only [map_add, smul_eq_mul, map_mul, hd, Derivation.leibniz]

attribute [local instance] DerivedGeometry.sectionsAlgebra
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  [X.left.IsSeparated] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))] {W₀ W₁ : X.left.Opens}
  (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁) {hx : ratPointImage x ∈ W₁} {s : Γ(X.left, W₁)}
  (hs : X.left.basicOpen s = W₀ ⊓ W₁) (hs' : IsUniformizerAt x (X.left.presheaf.germ W₁ _ hx s))
  {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] {Ψ : DModule X ⥤ C} {G : C ⥤ D} [G.LaxMonoidal]
  {δ : ℕ → (𝟙_ D ⟶ (Ψ ⋙ G).obj (extendOperators h₁))}
  (hδ : IsPowerBasis h₁ (Ψ ⋙ G) (seriesAt hs') s δ)
  [∀ n : ℤ, IsIso ((Ψ ⋙ G).map (gluedSnd h₀ h₁ (polePower hs.ge n)))]
  (hm : ∀ {n m e : ℤ} (_ : n + m = e), ∃ ν : Ψ.obj (glued h₀ h₁ (polePower hs.ge (-e))) ⟶
    Ψ.obj (glued h₀ h₁ (polePower hs.ge (-n))) ⊗ Ψ.obj (glued h₀ h₁ (polePower hs.ge (-m))),
    ∀ l, poleCoef h₀ h₁ hs.ge δ e l ≫ G.map ν = ∑ i ∈ Finset.Icc (-n) (l + m),
      vectorMul G (poleCoef h₀ h₁ hs.ge δ n i) (poleCoef h₀ h₁ hs.ge δ m (l - i)))
  [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] (hW₀ : (W₀ : Set X.left) = {ratPointImage x}ᶜ)

include hW₀

omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] hne in
/-- The functions on the complement of the point, as Laurent series. -/
theorem exists_laurentExpansion_eq [Nonempty W₀] {f : k⸨X⸩}
    (hf : f ∈ regularExpansions hs' {ratPointImage x}ᶜ) :
    ∃ a : Γ(X.left, W₀), hs'.laurentExpansion (X.left.germToFunctionField W₀ a) = f := by
  obtain ⟨g, hg, rfl⟩ := (mem_regularExpansions hs').1 hf
  obtain ⟨a, rfl⟩ := CurveBridge.exists_germToFunctionField_eq (U := W₀) g fun p hp =>
    hg p (hW₀ ▸ hp)
  exact ⟨a, rfl⟩

/-- **Functions on the complement of the point** act on the objects. -/
theorem IsPowerBasis.exists_hasOperator_function {f : k⸨X⸩}
    (hf : f ∈ regularExpansions hs' {ratPointImage x}ᶜ) : ∃ e : ℕ,
    (∀ i < (-e : ℤ), f.coeff i = 0) ∧ (hδ.poleVectors h₀ h₁ hs.ge hs'.expansion_self hm).HasOperator
      (fun i j => f.coeff (i - j)) e := by
  have : Nonempty W₀ := hne.map fun y => ⟨y.1, y.2.1⟩
  have : Nonempty W₁ := ⟨_, hx⟩
  obtain ⟨a, rfl⟩ := exists_laurentExpansion_eq hs' hW₀ hf
  exact hδ.hasOperator_function h₀ h₁ hs.ge hs'.expansion_self hm
    (laurentExpansion_germToFunctionField hs' hx) hs a

/-- **Vector fields on the complement of the point** act on the objects. -/
theorem IsPowerBasis.exists_hasOperator_field {θ : k⸨X⸩}
    (hθ : ∀ b ∈ regularExpansions hs' {ratPointImage x}ᶜ,
      θ * derivative k b ∈ regularExpansions hs' {ratPointImage x}ᶜ) : ∃ e : ℕ,
    (∀ i < (1 - e : ℤ), θ.coeff i = 0) ∧
      (hδ.poleVectors h₀ h₁ hs.ge hs'.expansion_self hm).HasOperator
        (fun i j => j * θ.coeff (i - j + 1)) e := by
  have : Nonempty W₀ := hne.map fun y => ⟨y.1, y.2.1⟩
  have : Nonempty W₁ := ⟨_, hx⟩
  let ι : Γ(X.left, W₀) →ₐ[k] k⸨X⸩ :=
    { hs'.laurentExpansion.comp (X.left.germToFunctionField W₀).hom with
      commutes' := fun c =>
        (congrArg _ (CurveBridge.germToFunctionField_constants X.hom W₀ c)).trans
          ((isExpansion_laurentExpansion hs').2.1 c) }
  obtain ⟨θ₀, hθ₀⟩ := exists_derivation_of_injective (ι := ι)
    (hs'.laurentExpansion.injective.comp (X.left.germToFunctionField_injective W₀)) (seriesField θ)
    fun a => exists_laurentExpansion_eq hs' hW₀ (hθ _ ((mem_regularExpansions hs').2
      ⟨_, fun p hp => germToFunctionField_mem_range (hW₀ ▸ hp : p ∈ (W₀ : Set X.left)) a, rfl⟩))
  exact hδ.hasOperator_field h₀ h₁ hs.ge hs'.expansion_self hm
    (laurentExpansion_germToFunctionField hs' hx) hs fun a => (hθ₀ a).symm

end SatakeTheory.CoarseFunctor

end
