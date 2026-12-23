import Canon.Lemmas.CategoryTheory.Monoidal.DualOfRetract
import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula

/-!
# Traces and duals

Let `Γ` be a functor to a monoidal category and let `Γ E ⟶ 𝟙` represent the maps from values of `Γ`
to the unit.  Such a trace may be carried along an equivalence of monoidal categories.  If the maps
`c ⊗ K ⟶ E` are the maps `c ⟶ K`, for an object `K` with a dual that contains the unit as a retract,
then `E` has a dual: it is a retract of `K`.  This is the case for the dualising sheaf `E` of a
smooth proper scheme and the restriction `K` of its diagonal to itself.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.4, 5.1.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.exists_exactPairing_of_trace`: the dual.
* `SatakeTheory.CoarseFunctor.Vanishing.exists_trace_inv`: traces along equivalences.
-/

open CategoryTheory MonoidalCategory

namespace SatakeTheory.CoarseFunctor.Vanishing

section Dual

variable {C : Type*} [Category* C] [MonoidalCategory C] [IsIdempotentComplete C]

/-- Let the unit be a retract of an object `K` with a dual.  An object `E` has a dual if maps
`c ⊗ K ⟶ E` are maps `c ⟶ K`, naturally in `c`. -/
theorem exists_exactPairing_of_trace {K K' E : C} [ExactPairing K K'] (r : Retract (𝟙_ C) K)
    (Φ : ∀ c, (c ⊗ K ⟶ E) ≃ (c ⟶ K))
    (hΦ : ∀ {c c'} (z : c' ⟶ c) (g : c ⊗ K ⟶ E), Φ c' (z ▷ K ≫ g) = z ≫ Φ c g) :
    ∃ Q, Nonempty (ExactPairing E Q) := by
  let _ : HasRightDual K := ⟨K'⟩
  let r' : Retract (𝟙_ C) K' :=
    { i := rightAdjointMate r.r
      r := rightAdjointMate r.i
      retract := by
        rw [← comp_rightAdjointMate, r.retract]
        exact rightAdjointMate_id }
  let e : E ⊗ K' ≅ K := Yoneda.ext _ _ (fun f => Φ _ ((tensorRightHomEquiv _ K K' E).symm f))
    (fun f => tensorRightHomEquiv _ K K' E ((Φ _).symm f)) (fun f => by simp) (fun f => by simp)
    fun f g => by
      rw [tensorRightHomEquiv_symm_naturality, hΦ]
  let s : Retract E K := ((Retract.ofIso (ρ_ E).symm).trans (r'.map (tensorLeft E))).trans
    (Retract.ofIso e)
  exact exists_exactPairing_of_retract s K'

end Dual

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [MonoidalCategory A]
  [MonoidalCategory B] (V : A ⥤ B) [V.Monoidal] [V.IsEquivalence]

/-- The inverse of a monoidal equivalence keeps duals. -/
theorem exists_exactPairing_inv (n d : B) [ExactPairing n d] :
    ∃ d', Nonempty (ExactPairing (V.inv.obj n) d') :=
  let _ : V.asEquivalence.functor.Monoidal := ‹V.Monoidal›
  let _ := V.asEquivalence.inverseMonoidal
  ⟨_, ⟨Functor.Monoidal.mapExactPairing V.asEquivalence.inverse n d⟩⟩

/-- A trace with values in one of two equivalent categories is one with values in the other. -/
theorem exists_trace_inv {Γ : C ⥤ B} {E : C} {ε : Γ.obj E ⟶ 𝟙_ B}
    (hε : ∀ c, Function.Bijective fun h : c ⟶ E => Γ.map h ≫ ε) :
    ∃ ε' : (Γ ⋙ V.inv).obj E ⟶ 𝟙_ A,
      ∀ c, Function.Bijective fun h : c ⟶ E => (Γ ⋙ V.inv).map h ≫ ε' := by
  let i : V.inv.obj (𝟙_ B) ≅ 𝟙_ A := V.inv.mapIso (Functor.Monoidal.εIso V) ≪≫
    (V.asEquivalence.unitIso.app (𝟙_ A)).symm
  refine ⟨V.inv.map ε ≫ i.hom, fun c => ?_⟩
  refine (congrArg Function.Bijective (funext fun h => ?_)).mp (i.homToEquiv.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful V.inv).map_bijective _ _ |>.comp (hε c)))
  simp

end SatakeTheory.CoarseFunctor.Vanishing
