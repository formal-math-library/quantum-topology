import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.TorusWeights
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# The homomorphism of characters of a split torus

The weights of a split torus form a homomorphism from its group of characters to the classes of
line bundles on its classifying stack.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.exists_torusCharacters`.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack LanglandsTheory
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj} {L₁ : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
  {g : (SheafClasses Z)ˣ}

/-- The powers of the class of a line bundle are connective. -/
theorem zpow_mem_connectiveClasses (hL : IsLineBundle Z L₁) (hg : Units.val g = sheafClass L₁)
    (n : ℤ) : Units.val (g ^ n) ∈ connectiveClasses Z := by
  obtain ⟨g', hg', h⟩ := hL.exists_sheafClass_zpow
  obtain rfl : g' = g := Units.ext (hg'.trans hg.symm)
  obtain ⟨M, hM, hMg⟩ := h n
  exact ⟨M, hM.1, hMg⟩

/-- **The characters of a split torus** give weights and have connective classes. -/
theorem exists_torusCharacters (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)
    (hL : IsGeneratingLineBundle Z L₁) (hg : Units.val g = sheafClass L₁) {r : ℕ} {H : Type u}
    [CommRing H] [HopfAlgebra k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) (e : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ))
    {f : Fin r → (BG ⟶ Z)} (hf : ∀ i, IsInducedClassifyingMap (coordinate e i) η ζ (f i))
    {Λ : Type*} [AddCommGroup Λ] (b : Module.Basis (Fin r) ℤ Λ) :
    ∃ ψ : Multiplicative Λ →* (SheafClasses BG)ˣ,
      (∀ l, ψ (.ofAdd l) = ∏ i, Units.map (pullbackClass (f i)) (g ^ b.equivFun l i)) ∧
        (HasWeights BG fun l => (ψ (.ofAdd l)).val) ∧ ∀ l, (ψ l).val ∈ connectiveClasses BG := by
  let ψ : Multiplicative Λ →* (SheafClasses BG)ˣ :=
    { toFun l := ∏ i, Units.map (pullbackClass (f i)) (g ^ b.equivFun l.toAdd i)
      map_one' := by simp
      map_mul' l l' := by simp [zpow_add, Finset.prod_mul_distrib] }
  have hψ (l) : (ψ l).val = ∏ i, pullbackClass (f i) (Units.val (g ^ b.equivFun l.toAdd i)) :=
    Units.coe_prod _ _
  refine ⟨ψ, fun _ => rfl,
    (hasWeights_torus hζ hL hg r hη e hf).reindex b.equivFun.toEquiv fun l => hψ _, fun l => ?_⟩
  rw [hψ]
  exact Submonoid.prod_mem _ fun i _ =>
    pullbackClass_mem_connectiveClasses _ (zpow_mem_connectiveClasses hL.1 hg _)

end SatakeTheory.Tori

end
