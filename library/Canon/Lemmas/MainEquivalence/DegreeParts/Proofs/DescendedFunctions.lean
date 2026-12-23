import Canon.Lemmas.MainEquivalence.DegreeParts.DescendedArrows
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ComparedFunctions

/-!
# Descent of arrows that compare functions

An arrow `ω` between inverse images of sheaves `c` and `b` may compare functions `w` on `c` and `β`
on `b`.  Let `θ` be an arrow from an inverse image of `b` to one of a sheaf `N` with functions `α`
that compares `β` and `α`.  If `ω` followed by `θ` comes from an arrow `t` from an inverse image of
`c` to one of `N`, along a map with faithful inverse images, then `t` compares `w` and `α`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `MainEquivalence.map_comp_pullFunctions_of_pullArrow_eq`: descent.
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack SatakeTheory SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {R' R M' M P' P : Prestack k} {ρ : R' ⟶ R}
  {m : M' ⟶ M} {τ' : M' ⟶ R'} {τ : M ⟶ R} (sM : τ' ≫ ρ = m ≫ τ) {g : P' ⟶ P} {r' : M' ⟶ P'}
  {r : M ⟶ P} (sP : r' ≫ g = m ≫ r) {b : qcohHo.obj (op R)}
  {β : (sheafPullback ρ).obj b ⟶ Tori.unitSheaf R'} {c : qcohHo.obj (op P)}
  {w : (sheafPullback g).obj c ⟶ Tori.unitSheaf P'}
  {ω : (sheafPullback r).obj c ⟶ (sheafPullback τ).obj b}
  (hω : (sheafPullback m).map ω ≫ pullFunctions sM β = pullFunctions sP w)
  {Z' Z Y' Y U' U : Prestack k} {mZ : Z' ⟶ Z} {mY : Y' ⟶ Y} {mU : U' ⟶ U} {e : Z ⟶ M} {e' : Z' ⟶ M'}
  {q : Z ⟶ Y} {q' : Z' ⟶ Y'} {a : Y ⟶ P} {a' : Y' ⟶ P'} (sq : e ≫ r = q ≫ a)
  (sq' : e' ≫ r' = q' ≫ a') {s : Z ⟶ U} {s' : Z' ⟶ U'} {v : U ⟶ R} {v' : U' ⟶ R'}
  (ss : e ≫ τ = s ≫ v) (ss' : e' ≫ τ' = s' ≫ v') (se : e' ≫ m = mZ ≫ e) (s₁ : q' ≫ mY = mZ ≫ q)
  (s₂ : a' ≫ g = mY ≫ a) (s₃ : s' ≫ mU = mZ ≫ s) (s₄ : v' ≫ ρ = mU ≫ v)

variable {S' S : Prestack k} {l : S' ⟶ S} {pY : Y ⟶ S} {pY' : Y' ⟶ S'} {pU : U ⟶ S} {pU' : U' ⟶ S'}
  {p : Z ⟶ S} {p' : Z' ⟶ S'} (hY : q ≫ pY = p) (hY' : q' ≫ pY' = p') (hU : s ≫ pU = p)
  (hU' : s' ≫ pU' = p') (sY : pY' ≫ l = mY ≫ pY) (sU : pU' ≫ l = mU ≫ pU)
  {N : qcohHo.obj (op S)} {α : (sheafPullback l).obj N ⟶ Tori.unitSheaf S'}
  {θ : (sheafPullback v).obj b ⟶ (sheafPullback pU).obj N}
  {t : (sheafPullback a).obj c ⟶ (sheafPullback pY).obj N}

include hω sq' ss' se s₁ s₃ hY' hU' in
/-- **Arrows that compare functions after a faithful inverse image** compare them. -/
theorem map_comp_pullFunctions_of_pullArrow_eq (_ : (sheafPullback q').Faithful)
    (hθ : (sheafPullback mU).map θ ≫ pullFunctions sU α = pullFunctions s₄ β)
    (ht : changePull sq ss ω ≫ pullArrow s hU θ = pullArrow q hY t) :
    (sheafPullback mY).map t ≫ pullFunctions sY α = pullFunctions s₂ w := by
  rw [pullFunctions_eq] at hω hθ ⊢
  rw [pullFunctions_eq] at hω hθ ⊢
  exact map_comp_squareArrow_of_changeArrow_comp _ _ _ _ hω (sheafPullback_square se)
    (sheafPullback_unitSheaf e') (sheafPullback_square sq) (sheafPullback_square sq')
    (sheafPullback_square ss) (sheafPullback_square ss') _ _ (sheafPullback_square s₁)
    (sheafPullback_unitSheaf q') _ _ (sheafPullback_square s₃) (sheafPullback_unitSheaf s')
    (sheafPullback_of_comp hY) (sheafPullback_of_comp hY') (sheafPullback_of_comp hU)
    (sheafPullback_of_comp hU') _ _ _ _ hθ ht

end MainEquivalence
