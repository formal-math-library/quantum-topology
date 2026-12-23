import Canon.InfinityCat.CorrespondenceFamilyPullback

/-!
# Values at loops of families on correspondences

A condition on the values of a section at given loops, such as the half twist of crystals, is kept
by pullbacks along maps of spaces that keep the loops.

## Main definitions

* `MainEquivalence.HasEdgeValues`: the section has values in a given relation at given loops.

## Main results

* `MainEquivalence.HasEdgeValues.pullback`
-/

noncomputable section

universe w

open CategoryTheory Limits MonoidalCategory Simplicial InfinityCat

namespace MainEquivalence

/-- The values of a composite of maps of simplicial sets. -/
theorem simplex_app_app {A B C : SSet.{w}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : f ≫ g = h)
    {n : ℕ} (x : A _⦋n⦌) : g.app _ (f.app _ x) = h.app _ x := by
  subst e
  rfl

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {R : B _⦋0⦌ → E _⦋0⦌ → E _⦋1⦌ → Prop} {N : Set (W _⦋1⦌)}
  {N' : Set (W' _⦋1⦌)} {g : W' ⟶ W} {x : (correspondenceFamily ω β p) _⦋0⦌}

variable (R N x) in
/-- At each part that stays the same along a loop of a set the base point, the value and the loop of
values of a section are in a relation. -/
def HasEdgeValues : Prop :=
  ∀ e : (partPoints ω x.1) _⦋1⦌,
    (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ e =
      (nerve (SubOperation π x.1)).σ 0 ((nerve (SubOperation π x.1)).δ 1
        ((pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ e)) →
    (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ e ∈ N →
    R ((pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω ≫ β).app _
        ((partPoints ω x.1).δ 1 e)) (x.2.1.app _ ((partPoints ω x.1).δ 1 e)) (x.2.1.app _ e)

/-- **Pullbacks keep the relation**, if the map of spaces keeps the loops. -/
theorem HasEdgeValues.pullback (hx : HasEdgeValues R N x) (hω : g ≫ ω = ω') (hβ : g ≫ β = β')
    (hN : ∀ e ∈ N', g.app _ e ∈ N) :
    HasEdgeValues R N' ((correspondenceFamily.pullback p g hω hβ).app _ x) := by
  intro e he hl
  let m := partPoints.map g hω x.1
  have h₁ : m ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have h₂ : m ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := pullback.lift_snd _ _ _
  have h₃ := simplex_app_app h₁ e
  have h₄ := simplex_app_app h₂ e
  have h := hx (m.app _ e) (h₃.trans (he.trans (congrArg (fun t =>
    SimplicialObject.σ (nerve (SubOperation π x.1)) 0
      (SimplicialObject.δ (nerve (SubOperation π x.1)) 1 t)) h₃.symm))) (h₄ ▸ hN _ hl)
  have h₅ : m ≫ pullback.snd _ _ ≫ β = pullback.snd _ _ ≫ β' := by
    rw [reassoc_of% h₂, hβ]
  rw [← SSet.δ_naturality_apply m 1 e] at h
  exact (congrArg (R · _ _) (simplex_app_app h₅ _)).mp h

end MainEquivalence
