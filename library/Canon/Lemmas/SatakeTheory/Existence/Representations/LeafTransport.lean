import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.FamiliesFromInitial
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.UniversalParts

/-!
# Tuples restricted to the positions under an output

An operation of pointed finite sets with a tuple in between has the positions in between and, among
them, those under its output.  In a coCartesian fibration over pointed finite sets the objects over
the former restrict to objects over the latter, functorially in the operation.

## Main definitions and results

* `SatakeTheory.middlePositions`, `SatakeTheory.keepLeaves`: the two tuples of positions.
* `SatakeTheory.exists_leafTransport`: the restriction.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory

/-- Operations of pointed finite sets with a tuple in between. -/
abbrev PositionPart : Type w := UniversalPart (𝟭 FinPtd.{w})

/-- The positions in between. -/
def middlePositions : PositionPart.{w} ⥤ FinPtd.{w} where
  obj x := x.mid
  map f := f.middle

/-- Of the positions in between those under the output are kept. -/
def keepLeaves : middlePositions.{w} ⟶ UniversalPart.toFinPtd (𝟭 FinPtd.{w}) where
  app x := (fun a => if h : a ∈ x.leaves then some ((x.leaves.orderIsoOfFin rfl).symm ⟨a, h⟩)
    else none : Fin x.mid.card → Option (Fin x.leaves.card))
  naturality x y f := by
    refine funext fun (a : Fin x.mid.card) => ?_
    change (positionMap (𝟭 FinPtd.{w}) f.middle a).bind (fun b : Fin y.mid.card =>
        if h : b ∈ y.leaves then some ((y.leaves.orderIsoOfFin rfl).symm ⟨b, h⟩) else none) =
      Option.bind (if h : a ∈ x.leaves then some ((x.leaves.orderIsoOfFin rfl).symm ⟨a, h⟩)
        else none) (UniversalPart.leavesMap f)
    by_cases h : a ∈ x.leaves
    · rw [dif_pos h, Option.bind_some, UniversalPart.leavesMap]
      have e : x.leaves.orderEmbOfFin rfl ((x.leaves.orderIsoOfFin rfl).symm ⟨a, h⟩) = a :=
        congrArg Subtype.val ((x.leaves.orderIsoOfFin rfl).apply_symm_apply ⟨a, h⟩)
      rw [e]
      rfl
    · rw [dif_neg h, Option.bind_none]
      rcases hb : positionMap (𝟭 FinPtd.{w}) f.middle a with _ | b
      · rfl
      · rw [Option.bind_some]
        exact dif_neg fun hy => h (UniversalPart.mem_leaves_of_map f hb hy)

/-- The positions in between, on nerves. -/
def middleNerve : nerve PositionPart.{w} ⟶ NFin.{w} := nerveMap middlePositions

/-- The positions under the output, on nerves. -/
def leafNerve : nerve PositionPart.{w} ⟶ NFin.{w} := nerveMap (UniversalPart.toFinPtd _)

/-- The positions that are kept, on nerves. -/
def keepNerve : nerve PositionPart.{w} ⊗ Δ[1] ⟶ NFin.{w} := InfinityCat.nerveHomotopy keepLeaves

@[reassoc]
theorem ι₀_keepNerve : ι₀ ≫ keepNerve.{w} = middleNerve := ι₀_nerveHomotopy _

@[reassoc]
theorem ι₁_keepNerve : ι₁ ≫ keepNerve.{w} = leafNerve := ι₁_nerveHomotopy _

variable {Q : SSet.{w}} (p : Q ⟶ NFin.{w})

/-- The operations with an object over the tuple in between. -/
abbrev middleObjects : SSet.{w} := pullback middleNerve.{w} p

variable {p}

/-- **Objects over the positions in between restrict to the positions under the output.** -/
theorem exists_leafTransport (hp : IsCoCartesianFibration p) :
    ∃ H : middleObjects p ⊗ Δ[1] ⟶ Q,
      H ≫ p = pullback.fst _ _ ▷ Δ[1] ≫ keepNerve ∧ ι₀ ≫ H = pullback.snd _ _ ∧
      (∀ z : (middleObjects p) _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ e : (middleObjects p) _⦋1⦌, IsCoCartesianEdge p ((pullback.snd _ p).app _ e) →
        IsCoCartesianEdge p ((ι₁ ≫ H).app _ e) := by
  obtain ⟨H, hH, hH₀, hHc⟩ := hp.exists_coCartesian_homotopy (pullback.snd middleNerve.{w} p)
    (pullback.fst _ _ ▷ Δ[1] ≫ keepNerve)
    (by rw [ι₀_comp_assoc, ι₀_keepNerve, pullback.condition])
  exact ⟨H, hH, hH₀, hHc, fun e he => isCoCartesianEdge_app_of_homotopy (D := FinPtd.{w}) hp.1 H hHc
    e (by rwa [hH₀])⟩

end SatakeTheory
