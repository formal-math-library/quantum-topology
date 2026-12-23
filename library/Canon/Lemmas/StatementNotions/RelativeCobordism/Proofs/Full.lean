/-
Every relative cobordism is the front boundary of a 2-handlebody.
-/
import Canon.Lemmas.FurtherTheory.Kirby.FixedAdmissible
import Canon.Lemmas.StatementNotions.RelativeCobordism.Admissible
import Canon.Lemmas.StatementNotions.RelativeCobordism.Drawn
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Evident
import Canon.Lemmas.StatementNotions.RelativeCobordism.Proofs.Surgery

/-!
# Every relative cobordism is presented

Every relative cobordism is presented by the diagram of a 2-handlebody.

## Main results

* `StatementNotions.exists_tangle_presentsCobordism`.
-/

open CategoryTheory FiniteTypeFoundations Kirby Kirby.KirbyTangleCat
open FurtherTheory.KirbyArcs (IsAdmissible fixed_of_isAdmissible)
open TangleB (FramedHom FT)
open TangleB.RibbonCat (ofList)
open StatementNotions.KirbyReading

namespace StatementNotions

variable {s t : ℕ}

/-- **Every relative cobordism is the front boundary of a 2-handlebody.** -/
theorem exists_tangle_presentsCobordism (x : CobordismClass t s) :
    ∃ (f : (HandlebodyCat.mk s) ⟶ ⟨t⟩) (D : KirbyDiagram (2 * s) (2 * t)),
      homMk D = HandlebodyCat.tangle f ∧ PresentsCobordism D x := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep x
  obtain ⟨k, S, T, N, j, hS, hj, hN⟩ := exists_isSurgeryOn_isEvidentDig M
  obtain ⟨f, hf⟩ := FT.exists_classFunctor_map_eq (v := ofList S.botWord)
    (w := ofList S.topWord) (FramedHom.mk S ⟨rfl, rfl⟩)
  obtain ⟨a, b, D, ha, hb, hD⟩ := exists_draws f
  obtain ⟨ht, hs⟩ := boundary_signs_of_isSurgeryPresentation hS
  obtain rfl : a = 2 * s := ha.trans ((congrArg List.length hs).trans (by simp [mul_comm]))
  obtain rfl : b = 2 * t := hb.trans ((congrArg List.length ht).trans (by simp [mul_comm]))
  have h : PresentsCobordism D (Quot.mk _ M) :=
    presentsCobordism_iff.2 ⟨_, _, _, hD, k, S, T, N, hf ▸ FramedHom.isClassOf_mk S ⟨rfl, rfl⟩, hS,
      isDugFrom_iff.2 ⟨j, hj⟩, Quot.sound hN⟩
  obtain ⟨e₁, e₂⟩ := fixed_of_isAdmissible h.isAdmissible
  exact ⟨HandlebodyCat.ofTangle (homMk D) (by rw [e₂, e₁]), D, rfl, h⟩

end StatementNotions
