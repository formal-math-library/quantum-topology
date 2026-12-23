import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorChart
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChainSpinors

/-!
# Adjoint sections orthogonal to finitely many ones

## Main results

* `SatakeTheory.IsSpinorChart.exists_finset_smul`: the adjoint sections of a bundle that are
  orthogonal to finitely many given ones are multiples by a power of the ideal of the points.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap
open LanglandsTheory.ChainMoves (Disc)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour Label)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H} {A : ChainPoint.{u, w} X (hopfGroup k H)} {i : 𝒜.Chart}

include hH in
/-- The sections of a bundle that are orthogonal to finitely many ones are multiples of sections of
another bundle by a given power of the ideal of the points. -/
theorem IsSpinorChart.exists_finset_smul (hA : IsSpinorChart 𝒜 F A i)
    (hone : (wholeDisc A).points.card = 1) (n m : ChainNode A.operation) (e : ℕ) :
    ∃ Y : Finset (OuterSections A hA.isHecke), ∀ x ∈ outerRange hA.isHecke n,
      (∀ y ∈ Y, polar (chartForm 𝒜 F A hA.isHecke i) x y = 0) →
        ∃ z ∈ (A.graphsSumIdeal Set.univ ^ e • ⊤ : Submodule
            (functionsFunctor.obj (A.discOn Set.univ)) (A.SectionsOn Set.univ m)),
          nodeRestrict (le_topNode hA.isHecke m ∅) z = x := by
  classical
  have P₁ := isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone
    hA.mem rfl (agreesOff_of_eq_univ rfl n m) (le_topNode hA.isHecke n ∅)
    (le_topNode hA.isHecke m ∅) (hA.exists_frame n)
  have P₂ := isPolarised_outerForm F.basis F.invariant hH F.isSymm F.isUnit_det hone
    hA.mem rfl (agreesOff_of_eq_univ rfl m m) (le_topNode hA.isHecke m ∅)
    (le_topNode hA.isHecke m ∅) (hA.exists_frame m)
  exact P₁.nonempty.elim fun s => (P₁.exists_system s ∅).elim fun t ht => ht.2.elim fun _ ht' =>
    ht'.elim fun f hf => (exists_isStage_agreeing hH A (agreesOff_of_eq_univ rfl m m)).elim
    fun e₀ he₀ => (P₂.exists_system ⟨(_, _), (he₀ (max e e₀) (le_max_right _ _)).1⟩ ∅).elim
    fun t' htt => htt.2.elim fun _ ht'' => ht''.elim fun f' hf' =>
      ⟨Finset.univ.image f ∪ Finset.univ.image f', fun _ hx hY => hx.elim fun x hx =>
        ((hf.2.2 x).2 fun j => hx ▸ hY _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem f (Finset.mem_univ j)))).elim fun q hq =>
        have h₁ := (P₁.mem_iff q).1 (t.2.1 hq.1)
        have h₂ := (congrArg _ hq.2).trans hx
        ⟨q.2, Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_left _ _))
          ((he₀ (max e e₀) (le_max_right _ _)).2.le (Submodule.map_mono htt.1
            ((hf'.2.2 q.2).2 fun j => (h₁.symm.trans h₂) ▸ hY _ (Finset.mem_union_right _
              (Finset.mem_image_of_mem f' (Finset.mem_univ j)))))), h₁.symm.trans h₂⟩⟩

end SatakeTheory
