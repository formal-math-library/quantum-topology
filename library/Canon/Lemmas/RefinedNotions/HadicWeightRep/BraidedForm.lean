/-
The braided category of the weight representations of the h-adic quantum group of a reductive group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicBraiding
import Canon.Lemmas.RefinedNotions.HadicWeightRep.SourceForm

/-!
# The braided category `Rep_ħ^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ` and `B` a Weyl-invariant form on `Λ`
with values in `(1/d)ℤ` and `B (α_i, α_i) = α_i · α_i`.  The weight representations of the h-adic
quantum group for `B`, with the braiding of the universal R-matrix, are the braided category
`Rep_ħ^fd(G)` of `q ^ B`.

* `RefinedNotions.HadicForm.exists_braided_equivalence`: the braided equivalence.
-/

open CategoryTheory MonoidalCategory PowerSeries TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Checks.QuantumGroupReps

namespace RefinedNotions.HadicForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- **The weight representations for an invariant form are the braided category `Rep_ħ^fd(G)`.**
The braiding of the universal R-matrix corresponds to the braiding of `q ^ B`, and the equivalence
keeps the modules and their weight spaces. -/
theorem exists_braided_equivalence [DecidableEq I] (G : ReductiveDatum I Λ) {d : ℤ} (hd : d ≠ 0)
    {b : Λ →+ Λ →+ ℤ} (hsymm : ∀ x y, b x y = b y x)
    (hroot : ∀ i x, b x (G.root i) = d * G.rootPairing i x)
    {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))}
    (hB : ∀ x y, d * B (weightForm x) (weightForm y) = b x y) :
    ∃ (_ : IsCartanForm B (simpleRoot G))
      (_ : BraidedCategory (HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G)))
      (_ : BraidedCategory (FormalLusztigRep G))
      (Φ : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) ⥤ FormalLusztigRep G),
      (∀ M N : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G),
        IsRMatrixBraiding (β_ M N).hom) ∧
      (∀ (V W : FormalLusztigRep G) (x y : Λ) (v : V.obj.V) (w : W.obj.V),
        v ∈ V.obj.weight x → w ∈ W.obj.weight y →
        (∀ (i : I) (n : ℕ), n ≠ 0 →
          V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ⟦X⟧ formalParameter i n) v = 0) →
        (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) =
          ((formalRoot d ^ b x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) • w ⊗ₜ[ℂ⟦X⟧] v) ∧
      Nonempty Φ.Braided ∧ Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ x : Λ,
        (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x := by
  have := isRootForm_of_root hd hsymm hB hroot
  obtain ⟨b₁, h₁, -⟩ := FurtherTheory.FockRosly.existsUnique_braidedCategory
    (weightForm (Λ := Λ)).range B (simpleRoot G)
  let D := FormalLusztigRep.ribbonDatum d hd b hsymm (fun x i => hroot i x) 0 fun _ => rfl
  obtain ⟨⟨b₂, θ⟩, h₂, -⟩ := (FormalLusztigRep.existsUnique_isRibbonPair D).exists
  have hD : ∀ x y, D.bicharacter x y = hadicPow (pairing B (weightForm x) (weightForm y)) :=
    fun x y => by
      have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
      have h0 : formalRoot d = hadicPow ((d : ℂ)⁻¹) := Units.ext rfl
      have h1 : pairing B (weightForm x) (weightForm y) = b x y * (d : ℂ)⁻¹ := by
        have h2 : B (weightForm y) (weightForm x) = B (weightForm x) (weightForm y) :=
          (IsRootForm.isSymm (G := G) (B := B)).eq _ _
        rw [pairing, h2, add_self_div_two, ← hB x y]
        field_simp
      rw [h1, hadicPow_int_mul, ← h0]
      rfl
  exact ⟨inferInstance, b₁, b₂, toFormal G B, h₁, h₂,
    ⟨{ braided := map_braiding_toFormal hD h₁ h₂ }⟩, inferInstance,
    fun M => ⟨LinearEquiv.refl ℂ⟦X⟧ M.M, fun _ => Submodule.map_id _⟩⟩

end RefinedNotions.HadicForm
