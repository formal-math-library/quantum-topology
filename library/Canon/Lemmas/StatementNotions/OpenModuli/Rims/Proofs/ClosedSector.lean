/-
The closed sector of theories on the chains on moduli spaces.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.OpenTheory
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Theories

/-!
# The closed sector over chains on moduli spaces

A derived extension of a theory on the chains on moduli spaces of open surfaces has the tensor power
of the Hochschild chains of the category of its cellular theory as value at an object where it has
the same values as the derived extension of the cellular theory at that many circles.

## Main results

* `StatementNotions.OpenModuli.value_iso_hochschild`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open ChainFactorization.ClosedSector DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {β : OpenBoundary L}
  {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
  [DGSymmetricMonoidalCategory K B] {i : DGSymmetricMonoidalFunctor K (ModuliChains K d L) B}
  {b : B}

/-- The value of a theory at the empty boundary type is exact in a degree when that of its cellular
theory is. -/
theorem exactAt_cellularTheory_iff (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)) (n : ℤ) :
    (valueComplex ((cellularTheory K d L).obj Φ).obj (openObj K d β)).ExactAt n ↔
      (valueComplex Φ.obj ⟨β⟩).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff_isZero_homology]
  obtain ⟨j⟩ := nonempty_valueComplex_homology_iso (E := Φ.obj) ⟨β⟩ n
  obtain ⟨j'⟩ := nonempty_valueComplex_homology_iso (E := ((cellularTheory K d L).obj Φ).obj)
    (openObj K d β) n
  obtain ⟨e⟩ := ((hasHomology_cellularTheory_iff Φ).1
    (hasHomology_homology _ _)).nonempty_homology_iso n
  exact (j' ≪≫ e ≪≫ j.symm).isZero_iff

/-- **The closed sector over chains on moduli spaces.** -/
theorem value_iso_hochschild (s : Splitting i) (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L))
    {P : LeftModule.{u, u, u, u} K (ModuliChains K d L)} {p : P ⟶ Φ.obj}
    {E : LeftModule.{u, u, u, u} K B} {η : P ⟶ (restrict i).obj E}
    (h : IsDerivedPushforward i p E η) {C : ℕ} (hT : ∀ {H}, HasTor (homFunctor i b) Φ.obj H ↔
      HasTor (homFunctor (openInclusion K d L) (closedCircles K d L C))
        ((cellularTheory K d L).obj Φ).obj H)
    (hC : C = 0 → ¬ (valueComplex Φ.obj ⟨.empty L⟩).ExactAt 0) :
    (∀ n : ℤ, Nonempty ((valueComplex E b).homology n ≅ (chainTensorPower (homologyComplex
      ((openTCFTToCalabiYau K d L).obj ((cellularTheory K d L).obj Φ)).hochschildComplex) C).X n)) ∧
    Nonempty ((HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (valueComplex E b) ≅
      (HomologicalComplex.quasiIso (ModuleCat.{u} K) (ComplexShape.down ℤ)).Q.obj
        (chainTensorPower ((openTCFTToCalabiYau K d L).obj
          ((cellularTheory K d L).obj Φ)).hochschildComplex C)) := by
  have h₀ := (exactAt_cellularTheory_iff (β := .empty L) Φ 0).1
  generalize (cellularTheory K d L).obj Φ = Ψ at *
  obtain ⟨P', p', E', η', h'⟩ := (exists_isHomotopyInitial_openInclusion Ψ).1
  have key := (value_iso_hochschild_openTheory Ψ h' C fun hC' => mt h₀ (hC hC')).1
  have hE : HasHomology E.toComplexFamily b (chainTensorPower (homologyComplex
      ((openTCFTToCalabiYau K d L).obj Ψ).hochschildComplex) C).X := by
    refine (hasHomology_iff_hasTor s (barFlatResolution K _) h b).2 (hT.2
      ((hasHomology_iff_hasTor (openSplitting K d L) (barFlatResolution K _) h' _).1 ?_))
    exact (hasHomology_homology _ _).congr fun n =>
      (nonempty_valueComplex_homology_iso (closedCircles K d L C) n).elim fun e =>
        (key n).map fun e' => e.symm ≪≫ e'
  have hn := fun n => (nonempty_valueComplex_homology_iso b n).elim fun e =>
    (hE.nonempty_homology_iso n).map fun e' => e ≪≫ e'
  exact ⟨hn, nonempty_Q_iso_chainTensorPower _ C _ hn⟩

end StatementNotions.OpenModuli
