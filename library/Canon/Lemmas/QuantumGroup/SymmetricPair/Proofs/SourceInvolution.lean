/-
The involution of a symmetric pair by the action of the Kac–Moody group.
-/
import Canon.Lemmas.Checks.Proofs.SymmetricPairInvolution
import Canon.Lemmas.QuantumGroup.SymmetricPair.Exponential

/-!
# The involution `θ(X, τ) = Ad s ∘ τ ∘ ω ∘ Ad m_X`

Kolb defines the involution of an admissible pair with the action on `𝔤` of the element
`m_X = m_(i_1) ⋯ m_(i_k)` of the Kac–Moody group, for a reduced word of the longest element `w_X`
and `m_i = exp e_i exp (-f_i) exp e_i`.

## Main results

* `QuantumGroup.CartanDatum.isSymmetricPairInvolution_iff_exp`: the involution of the library is
  that of the source.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {X : Set I}
  {τ : Equiv.Perm I} {s : I → ℂ}

/-- **The involution of a symmetric pair is that of the source.**  In finite type
`θ(X, τ) = Ad s ∘ τ ∘ ω ∘ Ad m_X`, where `Ad m_X` is the composite of the
`Ad m_i = exp (ad e_i) exp (-ad f_i) exp (ad e_i)` along a reduced word of `w_X`. -/
theorem isSymmetricPairInvolution_iff_exp (hC : C.IsFiniteType)
    {θ : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan}
    {exp : Matrix.ToLieAlgebra ℂ C.cartan → Matrix.ToLieAlgebra ℂ C.cartan →
      Matrix.ToLieAlgebra ℂ C.cartan}
    (hexp : ∀ y x, exp y x = ∑ᶠ n : ℕ, (n.factorial : ℂ)⁻¹ • (LieAlgebra.ad ℂ _ y ^ n) x)
    {m : I → Matrix.ToLieAlgebra ℂ C.cartan → Matrix.ToLieAlgebra ℂ C.cartan}
    (hm : ∀ i x, m i x = exp (C.serreGenerator (.E i)) (exp (-C.serreGenerator (.F i))
      (exp (C.serreGenerator (.E i)) x))) :
    C.IsSymmetricPairInvolution X τ s θ ↔
      C.IsAdmissiblePair X τ ∧ C.IsTwistingCharacter X τ s ∧
        ∃ ω π a, C.IsChevalleyInvolution ω ∧ C.IsDiagramLift τ π ∧ C.IsCharacterAction s a ∧
          ∀ w, C.IsLongestWordIn X w → ∀ x, θ x = a (π (ω (w.foldr m x))) := by
  have key : ∀ {T : I → (Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan)},
      (∀ j ∈ X, C.IsClassicalBraidOperator j (T j)) → ∀ w : List I, (∀ j ∈ w, j ∈ X) →
        ∀ x, w.foldr (fun j y => T j y) x = w.foldr m x := fun hT w hw x => by
    refine List.foldr_ext _ _ x fun j hj y => ?_
    rw [hm, hexp, hexp, hexp]
    exact (C.isClassicalBraidOperator_iff_exp j _).1 (hT j (hw j hj)) y
  rw [Checks.isSymmetricPairInvolution_iff_comp hC]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun ω =>
    exists_congr fun π => exists_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨T, hω, hπ, ha, hT, h⟩
    exact ⟨hω, hπ, ha, fun w hw x => by rw [h w hw, key hT w hw.1]⟩
  · rintro ⟨hω, hπ, ha, h⟩
    have hT : ∀ j ∈ X, C.IsClassicalBraidOperator j (C.braidLieEquiv hC j).toLieHom := fun j _ =>
      C.isClassicalBraidOperator_braidLieEquiv hC j
    exact ⟨_, hω, hπ, ha, hT, fun w hw x => by rw [h w hw, key hT w hw.1]⟩

end QuantumGroup.CartanDatum
