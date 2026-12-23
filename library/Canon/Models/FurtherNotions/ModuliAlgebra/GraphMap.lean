import Canon.Lemmas.AGS.CiliumOrder
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Matrices
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.SurfaceModel
import Canon.Models.FurtherTheory.AGS.GeneratorUnit

/-!
# The presented moduli algebra maps to the graph algebra

The graph algebra of the standard graph of genus `g` in `Rep_q(G)` has one copy of the coend algebra
for each loop.  The matrices of these copies satisfy the relations by which the moduli algebra is
presented, so the moduli algebra maps to the graph algebra.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_algHom_graphAlgebra`: the map.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup ChainFactorization
  BraidedCategory ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
  [BraidedCategory (LocallyFiniteLusztigRep G ℂ q)]
  [∀ Y : LocallyFiniteLusztigRep G ℂ q, (tensorLeft Y).IsLeftAdjoint]

/-- The matrices of the copies of the coend algebra in the graph algebra are loop families. -/
theorem isLoopFamily_factorIncl {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D)
    (A : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) (g : ℕ) (p : Fin (2 * g)) :
    IsLoopFamily (rFamily D)
      (loopMat (X := (AGS.graphAlgebra A g).X) (AGS.factorIncl A.one (2 * g) p)) :=
  have h := FurtherTheory.AGS.factor_algebra (AGS.graphPattern g 0) A
    (f := AGS.factorIncl A.one) (fun _ => rfl) p
  isLoopFamily_loopMat hβ h.2 h.1

/-- The copies of the coend algebra in the graph algebra have the exchange relations. -/
theorem exchange_factorIncl {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D)
    (A : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) (g : ℕ) {i j : Fin (2 * g)} (hij : i < j) :
    Exchange (rFamily D) (handleColour i j)
      (loopMat (X := (AGS.graphAlgebra A g).X) (AGS.factorIncl A.one (2 * g) i))
      (loopMat (X := (AGS.graphAlgebra A g).X) (AGS.factorIncl A.one (2 * g) j)) := by
  have h := GluingPatternAlgebraSanity.algebra_incl_cross A (AGS.graphPattern g 0) i j hij
  simp only [← FurtherTheory.AGS.factorIncl_eq] at h
  rw [AGS.crossing_rep_puncturedTorus A.linkedCrossing A.nestedCrossing (g := g) hij j.2] at h
  unfold handleColour
  by_cases hh : i.val / 2 = j.val / 2
  · rw [if_pos hh] at h
    rw [decide_eq_false (by simpa using hh)]
    exact exchange_loopMat_linked hβ h
  · rw [if_neg hh] at h
    rw [decide_eq_true hh]
    exact exchange_loopMat_braiding hβ h

/-- **The moduli algebra maps to the graph algebra**, the matrix of each loop to the matrix of the
copy of the coend algebra at its place. -/
theorem exists_algHom_graphAlgebra {D : RibbonDatum G ℂ q} (hβ : IsRBraiding D)
    (A : CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) (g : ℕ) :
    ∃ φ : moduliAlgebra D g →ₐ[ℂ] Carrier (AGS.graphAlgebra A g).X, ∀ p V,
      onEntries φ V (loopMatrix D g (orderedLoop p) V) =
        loopMat (X := (AGS.graphAlgebra A g).X) (AGS.factorIncl A.one (2 * g) p) V := by
  let up : Carrier (AGS.graphAlgebra A g).X ≃ₐ[ℂ] ULift.{1} (Carrier (AGS.graphAlgebra A g).X) :=
    ULift.algEquiv.symm
  obtain ⟨φ, hφ⟩ := exists_algHom_moduliAlgebra D
    (fun p => isLoopFamily_onEntries up.toAlgHom (isLoopFamily_factorIncl hβ A g p))
    (fun i j hij => exchange_onEntries up.toAlgHom (exchange_factorIncl hβ A g hij))
  refine ⟨up.symm.toAlgHom.comp φ, fun p V => ?_⟩
  have h := congrArg (onEntries up.symm.toAlgHom V) (hφ (orderedLoop p) V)
  rw [loopValue_positive _ (orderedLoop_mem_positiveLoops p), loopPosition_orderedLoop,
    ← onEntries_comp] at h
  refine h.trans ?_
  rw [← onEntries_comp]
  have e : up.symm.toAlgHom.comp up.toAlgHom = AlgHom.id ℂ _ := AlgHom.ext fun _ => rfl
  rw [e]
  exact LinearMap.congr_fun TensorProduct.map_id _

end FurtherNotions.ModuliAlgebra

end
