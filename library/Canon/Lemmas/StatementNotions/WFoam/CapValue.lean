import Canon.Lemmas.StatementNotions.WFoam.WiringPowers
import Canon.Lemmas.WFoam.Classify.Equivalence

/-!
# The value on the cap and the Duflo function

For a group-like, v-small expansion of the orientable w-tangled foams, with the operations of
Bar-Natan–Dancso II, Theorem 4.23, the value on the cap is the exponential of wheels. The series
of these wheels is determined from degree two on: it is half the Duflo function of the solution
that the expansion corresponds to.

## Main results

* `StatementNotions.WFoam.isHomomorphicExpansionWith_univ_iff`: with all operations, homomorphic
  expansions are those of the orientable w-tangled foams.
* `StatementNotions.WFoam.isPlacedOnStrands_capValue_iff`: a series has wheels whose exponential is
  the value on the cap exactly if it is half the Duflo function from degree two on.
-/

open GradedCompletion (component exp)
open KV KV.Ass WFoamB WFoamB.ArrowAlgebra WFoamB.ArrowSpace

namespace StatementNotions.WFoam

variable {K : Type*} [Field K]

/-- **With all operations** the homomorphic expansions are those of the orientable w-tangled
foams. -/
theorem isHomomorphicExpansionWith_univ_iff
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsHomomorphicExpansionWith K Set.univ Z ↔ IsHomomorphicExpansionO K Z :=
  (isHomomorphicExpansionWith_iff_on (fun _ => Set.mem_univ _) Z).trans
    ⟨fun h => ⟨h.1, fun β a => h.2 β a (Set.mem_univ β)⟩,
      fun h => ⟨h.1, fun β a _ => h.2 β a⟩⟩

variable [CharZero K]

/-- **The value on the cap determines the Duflo function from degree two on**, and conversely:
the value is the exponential of the wheels of `c` exactly if the Duflo function is `2 c` there. -/
theorem isPlacedOnStrands_capValue_iff
    {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) (hv : ArrowSpace.IsVSmall K true Z)
    {p : tder K 2 × PowerSeries K} (h : Corresponds K true Z p) (hp : IsDufloFunction p.1 p.2)
    (c : Ass K (Fin 1)) :
    ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
        (GradedCompletion.exp (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (tr.mk c))))
        (ArrowSpace.capValue K true Z) ↔
      ∀ k, 2 ≤ k → PowerSeries.coeff k p.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
        (2 : K) • GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 1)) k c := by
  obtain ⟨V, c₀, hV, hL, hC, hc₀⟩ := h
  rw [wheelSum_mk]
  refine ⟨fun hc k hk => ?_, fun hk => ?_⟩
  · obtain ⟨b, D, hb⟩ := hv
    obtain rfl := ArrowSpace.eq_of_isVertexValue hb hV
    obtain ⟨hVs, hCs⟩ := hZ.series_equations hg b D c hb hc
    obtain ⟨L, a, hD, -, ha, hka⟩ := exists_isSolution_of_isVertexSeries hVs hCs
    obtain ⟨b', e⟩ := StrandWords.exp_wheelSum_add_upper_eq b D
    obtain rfl : L = p.1 := StrandWords.isVertexTangentialAut_unique
      ⟨b', D, e, by rw [hD, tanExp_ins_swap_ins_swap]⟩ hL
    obtain rfl : a = p.2 := eq_of_isDufloFunction ha hp
    exact hka k hk
  · have e : (wheelsOfTr (tr.mk c) : Series K 1) = wheelsOfTr (tr.mk c₀) :=
      wheelSum_mk_congr fun k h2 =>
        smul_right_injective _ (two_ne_zero' K) ((hk k h2).symm.trans (hc₀ k))
    rw [e]
    exact hC

end StatementNotions.WFoam
