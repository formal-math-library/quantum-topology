import Canon.CobordismGeneral.Slices.Proofs.Reindex
import Canon.CobordismLow.Structured.Proofs.Local.Evaluation
import Canon.Lemmas.Supplements.CobordismAction.Proofs.BallElements

/-!
# Cuts gathered at one place

A bordism of revolution all of whose cuts in one direction lie at one place is degenerate in that
direction.  When the cuts can be moved to one place while they stay good, the bordism is degenerate
up to components.

## Main definitions

* `Supplements.degenerateLast Y`: the values that are degenerate in the last direction.
* `Supplements.BallCuts.gather`: the cuts of one direction gathered at one place.

## Main results

* `Supplements.BallCuts.exists_map_eq_restTuple`: bordisms in the image of a structure map.
* `Supplements.BallCuts.exists_degenerateLast`: bordisms that are degenerate up to components.
-/

open CategoryTheory Opposite CobordismLow
open CobordismGeneral.Slices (appendLast appendLastAdjunction forgetLast)
open scoped Simplicial

noncomputable section

namespace Supplements

/-- The values at zero of the last index, mapped to those which are degenerate there. -/
abbrev degenerateLast (Y : Local.Diagram 3) : forgetLast 2 ⋙ appendLast 2 ⋙ Y ⟶ Y :=
  Functor.whiskerRight (appendLastAdjunction 2).counit Y

namespace BallCuts

variable {len k : Fin 3 → ℕ} {Z : Set ℝ} {K K' : Fin 3 → SimplexCategory}

section Images

variable {X : BallCuts (fun i => (K i).len) 0} (S : AxisStrand len ∅)

/-- The structure maps in the three directions select cuts. -/
theorem map_restTuple (f : K' ⟶ K) (hX : X.IsGood ∅) :
    ((withoutBeads len).toDiagram.map (Local.vertexIndex 1 f)).app (op ⦋0⦌)
        (restTuple X S 1 fun _ => hX) =
      restTuple (X.reindex fun i => (f i).toOrderHom) S 1 fun _ => hX.reindex _ := by
  refine Subtype.ext ((congrArg (PictureTuple.reindex fun i => (f i).toOrderHom)
    (gamma_toTuple id rfl)).trans ?_)
  exact reindex_toTuple _

/-- A bordism is in the image of a structure map when some selection of its cuts is constant along
that map. -/
theorem exists_map_eq_restTuple {u : Local.Index.mk 1 K' ⟶ Local.Index.mk 1 K}
    (hu : u.1 = 𝟙 _) {θ : K' ⟶ K}
    (h : ∀ i j, X.cut i ((θ i).toOrderHom ((u.2.unop i).toOrderHom j)) = X.cut i j)
    (hX : X.IsGood ∅) :
    ∃ z, ((withoutBeads len).toDiagram.map u).app (op ⦋0⦌) z = restTuple X S 1 fun _ => hX := by
  obtain ⟨a, b⟩ := u
  obtain rfl : a = 𝟙 _ := hu
  refine ⟨((withoutBeads len).toDiagram.map (Local.vertexIndex 1 θ)).app (op ⦋0⦌)
    (restTuple X S 1 fun _ => hX), ?_⟩
  rw [map_restTuple]
  refine (map_restTuple S b.unop _).trans ?_
  exact Subtype.ext (toTuple_congr (fun i j _ => congrFun (h i j) _)
    (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ _ _ => ⟨rfl, rfl⟩)

end Images

/-- The cuts in the direction `i₀` gathered at the place `p`, with the second parameter `a`. -/
def gather (X : BallCuts k 0) (i₀ : Fin 3) (p a : ℝ) : BallCuts k 0 :=
  .point (fun i j => if i = i₀ then p else X.cut i j 1) (fun i j j' h => by
    dsimp only
    split
    · exact le_rfl
    · exact X.monotone 1 i h) (X.fst 1) a

section Gather

variable {X : BallCuts k 0} {i₀ : Fin 3} {p a : ℝ}
  (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGoodCuts
    (fun i j => if i = i₀ then between (X.cut i j 1) p t else X.cut i j 1) (X.fst 1)
      (between (X.snd 1) a t) Z)

include h

/-- The cuts on the way to gathered ones. -/
theorem isGood_path_gather : (path X (X.gather i₀ p a)).IsGood Z := fun s => by
  have e : (fun i j => (path X (X.gather i₀ p a)).cut i j s) = fun i j =>
      if i = i₀ then between (X.cut i j 1) p (ramp s) else X.cut i j 1 :=
    funext fun i => funext fun j => by
      change between _ (if i = i₀ then p else X.cut i j 1) _ = _
      split
      · rfl
      · exact between_self _ _
  have e' : (path X (X.gather i₀ p a)).fst s = X.fst 1 := between_self _ _
  rw [e, e']
  exact h _ (ramp_mem_Icc s)

/-- Gathered cuts at the end of a good way are good. -/
theorem isGood_gather : (X.gather i₀ p a).IsGood Z := fun s => by
  have e : ∀ x y : ℝ, between x y 1 = y := fun x y => by
    rw [between, one_mul, add_sub_cancel]
  have h' := h 1 ⟨zero_le_one, le_rfl⟩
  simp only [e] at h'
  exact h'

end Gather

/-- **A bordism whose cuts in the last direction can be gathered** is degenerate in that direction
up to components. -/
theorem exists_degenerateLast {X : BallCuts (fun i => (K i).len) 0} (S : AxisStrand len ∅)
    (hX : X.IsGood ∅) {p a : ℝ} (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasGoodCuts
      (fun i j => if i = 2 then between (X.cut i j 1) p t else X.cut i j 1) (X.fst 1)
        (between (X.snd 1) a t) ∅) :
    ∃ z, SSet.π₀.mk (restTuple X S 1 fun _ => hX) =
      SSet.π₀.mk (((degenerateLast (withoutBeads len).toDiagram).app
        (Local.Index.mk 1 K)).app (op ⦋0⦌) z) := by
  have h₁ : (X.gather 2 p a).IsGood ∅ := isGood_gather h
  let u := (appendLastAdjunction 2).counit.app (Local.Index.mk 1 K)
  obtain ⟨z, hz⟩ := exists_map_eq_restTuple S (u := u) rfl
    (θ := fun i => match i with
      | 0 => 𝟙 (K 0)
      | 1 => 𝟙 (K 1)
      | 2 => SimplexCategory.const ⦋0⦌ (K 2) 0) (fun i j => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl) h₁
  exact ⟨z, (π₀_mk_restTuple_eq S (isGood_path_gather h) (fun _ => hX) fun _ => h₁).trans
    (congrArg SSet.π₀.mk hz.symm)⟩

end BallCuts

end Supplements
