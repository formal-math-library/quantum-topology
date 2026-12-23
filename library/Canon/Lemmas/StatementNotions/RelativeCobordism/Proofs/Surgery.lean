/-
Every relative cobordism is dug from the result of a surgery on a framed tangle in the cube.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.EvidentDig
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Capped
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straighten
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Straightened
import Canon.Lemmas.FiniteTypeFoundations.Topology.HandleSwap

/-!
# Surgery presentations of relative cobordisms

Every tangle in a cobordism of squares comes, up to the margins of its tubes, from surgery on a
framed tangle in the cube, whatever the homology.  So every cobordism from `F_g` to `F_f` is dug
from the result of such a surgery.

## Main results

* `StatementNotions.exists_isSurgeryOn_isEvidentDig`.
-/

open Set Topology FiniteTypeFoundations BottomTopTangle

noncomputable section

namespace StatementNotions

variable {g f : ℕ}

/-- Cobordisms with the tops reparametrised alike are equivalent before that. -/
theorem equivalent_of_reparametrise {M N : Cobordism g f}
    {H : standardSurface g ≃ₜ standardSurface g}
    (hH : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x)
    (h : (M.reparametrise H hH).Equivalent (N.reparametrise H hH)) : M.Equivalent N := by
  obtain ⟨F, hF, -⟩ := h
  refine Cobordism.equivalent_of_homeomorph F fun p => ?_
  rcases modelSurface_cases' p with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
  · have h := hF (modelTop g f (H.symm x))
    have e := M.reparametrise_top H hH (H.symm x)
    have e' := N.reparametrise_top H hH (H.symm x)
    rw [H.apply_symm_apply] at e e'
    exact (congrArg F e).symm.trans (h.trans e')
  · exact (congrArg F (M.reparametrise_side H hH x)).symm.trans
      ((hF (modelSide g f x)).trans (N.reparametrise_side H hH x))
  · exact (congrArg F (M.reparametrise_bottom H hH x)).symm.trans
      ((hF (modelBottom g f x)).trans (N.reparametrise_bottom H hH x))

/-- Every tangle in a cobordism of squares comes, up to the margins of its tubes, from surgery on a
framed tangle in the cube. -/
theorem exists_isSurgeryOn (T : BottomTopTangle g f) :
    ∃ T' : BottomTopTangle g f, (∀ M, T.Presents M → T'.Presents M) ∧
      ∃ (k : ℕ) (S : FramedTangleB (g + f) k), IsSurgeryOn S T' := by
  obtain ⟨N, _, P, a, j, hP, hout, harc, hinj, hloc, hor, hj, hrange, hparam, htube, -⟩ :=
    exists_cappedExterior T
  obtain ⟨L, τ, ψ, σ, D, V, W, e, hL, hτ, hV, hVP, -, hVarc, he, heinj, ⟨hW, hWout, hWV, heid⟩,
      heL, heD⟩ :=
    exists_straightGluing (g := g) (f := f) N hP hout harc hinj hloc hor
  obtain ⟨T', -, hpres, -, -, S, -, hS, -, -⟩ :=
    exists_presentation_of_straightened T N hinj hloc hj hrange hparam htube hL hτ hV hVP hW hWout
      hWV hVarc he heinj heid heL heD
  exact ⟨T', hpres, _, S, hS.isSurgeryPresentation⟩

/-- **Every relative cobordism is dug from a surgery on a framed tangle in the cube.** -/
theorem exists_isSurgeryOn_isEvidentDig (M : Cobordism g f) :
    ∃ (k : ℕ) (S : FramedTangleB (g + f) k) (T : BottomTopTangle g f) (N : Cobordism g f)
      (j : C(N.carrier, T.carrier)), IsSurgeryOn S T ∧ T.IsEvidentDig N j ∧ N.Equivalent M := by
  obtain ⟨T, j, hj⟩ := M.exists_isEvidentDig
  obtain ⟨T', hpres, k, S, hS⟩ := exists_isSurgeryOn T
  obtain ⟨N, j', hj'⟩ := T'.exists_isEvidentDig
  obtain ⟨H, hH, hbase, hloops⟩ := exists_handleSwap g
  have hH' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x :=
    fun x hx => hH x (apply_two_eq_zero_of_rim x.2 hx) hx
  exact ⟨k, S, T', N, j', hS, hj', equivalent_of_reparametrise hH'
    ((hj'.presents_reparametrise hH' hbase hloops).cobordism_equivalent
      (hpres _ (hj.presents_reparametrise hH' hbase hloops)))⟩

end StatementNotions

end
