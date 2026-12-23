import Canon.Lemmas.SatakeTheory.Existence.PointwiseTensor.UnitLaw

/-!
# The factors of a pointwise tensor product

The factors of a pointwise tensor product can be exchanged.

See more: Lurie, *Higher algebra*, 2.1.3 and 3.2.1.

## Main results

* `InfinityCat.PointwiseTensor.exists_swap`: the factors exchanged.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.PointwiseTensor

/-- Two copies exchanged. -/
def exchange : double.{u} ⟶ double where
  app a := fun i : Fin (2 * a.card) =>
    some (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))
  naturality a b f := by
    funext (i : Fin (2 * a.card))
    change ((some (finProdFinEquiv.symm i).1).bind fun x =>
        (f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)).bind
          (fun l => some (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm l).1,
            (finProdFinEquiv.symm l).2))) =
      (some (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1,
        (finProdFinEquiv.symm i).2))).1).bind fun x =>
          (f (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1,
            (finProdFinEquiv.symm i).2))).2).map fun y => finProdFinEquiv (x, y)
    rw [Option.bind_some, Option.bind_some, Equiv.symm_apply_apply]
    cases f (finProdFinEquiv.symm i).2 with
    | none => rfl
    | some y => rw [Option.map_some, Option.bind_some, Equiv.symm_apply_apply, Option.map_some]

/-- Keeping a copy after the exchange keeps the other one. -/
theorem exchange_copy (j : Fin 2) : exchange.{u} ≫ copy j = copy (Fin.rev j) := by
  refine NatTrans.ext (funext fun a => funext fun (i : Fin (2 * a.card)) => ?_)
  change (if (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1,
      (finProdFinEquiv.symm i).2))).1 = j then
    some (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1,
      (finProdFinEquiv.symm i).2))).2 else none) =
    if (finProdFinEquiv.symm i).1 = Fin.rev j then some (finProdFinEquiv.symm i).2 else none
  rw [Equiv.symm_apply_apply]
  exact if_congr Fin.rev_eq_iff rfl rfl

/-- Folding forgets the exchange. -/
theorem exchange_fold : exchange.{u} ≫ fold = fold := by
  refine NatTrans.ext (funext fun a => funext fun (i : Fin (2 * a.card)) => ?_)
  change some (finProdFinEquiv.symm (finProdFinEquiv (Fin.rev (finProdFinEquiv.symm i).1,
      (finProdFinEquiv.symm i).2))).2 = some (finProdFinEquiv.symm i).2
  rw [Equiv.symm_apply_apply]

variable {X S K : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {F G H : FinPtd.{u} ⥤ FinPtd.{u}}
  {g : K ⟶ S ⊗ NFin.{u}} {α : F ⟶ G} {a b b' : K ⟶ X}

/-- Equivalent objects are the ends of a transport along the identity. -/
theorem isTupleTransport_id (hq : IsCoCartesianFibration q) (ha : a ≫ q = g ≫ tupleMap S F)
    (h : AreNaturallyEquivalentOver q a b) : IsTupleTransport q g (𝟙 F) a b := by
  obtain ⟨d, hd, h₀, h₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  exact ⟨d, by rw [hd.comp_eq, tupleHomotopy_id, ha], h₀, h₁, hd.component⟩

variable [Quasicategory S]

/-- The end of a transport can be replaced by an equivalent one. -/
theorem IsTupleTransport.trans (hq : IsCoCartesianFibration q) (h : IsTupleTransport q g α a b)
    (e : AreNaturallyEquivalentOver q b b') : IsTupleTransport q g α a b' :=
  Category.comp_id α ▸ h.comp hq.1 (isTupleTransport_id hq h.finish_comp e)

/-- If a transport goes on to an end along a composite, so does its end. -/
theorem IsTupleTransport.of_comp (hq : IsCoCartesianFibration q) {β : G ⟶ H} {c : K ⟶ X}
    (h : IsTupleTransport q g α a b) (h' : IsTupleTransport q g (α ≫ β) a c) :
    IsTupleTransport q g β b c := by
  have := hq.1
  obtain ⟨d, hd⟩ := exists_isTupleTransport hq β h.finish_comp
  exact hd.trans hq ((h.comp hq.1 hd).equivalent hq h'
    (CatTransfer.areNaturallyEquivalentOver_rfl _))

/-- **The factors of a pointwise tensor product can be exchanged.** -/
theorem exists_swap (hq : IsCoCartesianFibration q) (τ : PointwiseTensor q) :
    ∃ τ' : PointwiseTensor q, τ'.map =
      pullback.lift (pullback.snd q q) (pullback.fst q q) pullback.condition.symm ≫ τ.map := by
  let s : Limits.pullback q q ⟶ Limits.pullback q q :=
    pullback.lift (pullback.snd q q) (pullback.fst q q) pullback.condition.symm
  have hs : s ≫ pairsProj q = pairsProj q :=
    (pullback.lift_fst_assoc _ _ _ _).trans pullback.condition.symm
  have h₀ := (τ.isOperation_first.precomp s).isTupleTransport
  have h₁ := (τ.isOperation_second.precomp s).isTupleTransport
  have h₂ := (τ.isOperation_product.precomp s).isTupleTransport
  rw [hs] at h₀ h₁ h₂
  rw [pullback.lift_fst] at h₀
  rw [pullback.lift_snd] at h₁
  obtain ⟨P, hP⟩ := exists_isTupleTransport hq exchange h₀.start_comp
  obtain ⟨d₀, e₀, s₀, t₀, c₀⟩ := hP.of_comp hq ((exchange_copy 0).symm ▸ h₁)
  obtain ⟨d₁, e₁, s₁, t₁, c₁⟩ := hP.of_comp hq ((exchange_copy 1).symm ▸ h₀)
  obtain ⟨d₂, e₂, s₂, t₂, c₂⟩ := hP.of_comp hq (exchange_fold.symm ▸ h₂)
  refine ⟨⟨s ≫ τ.map, P, fun e h h' => ?_, d₀, d₁, d₂, ⟨s₀, t₀, e₀, c₀⟩, ⟨s₁, t₁, e₁, c₁⟩,
    ⟨s₂, t₂, e₂, c₂⟩⟩, rfl⟩
  have := quasicategory_tensor_NFin S
  obtain ⟨d, -, hd, rfl, hc⟩ := hP
  refine isCoCartesianEdge_app_end hq.1 d e ?_ hc
  rw [hd]
  refine τ.isCoCartesianEdge_pair (s.app _ e) ?_ ?_
  · exact (congrArg (fun f : Limits.pullback q q ⟶ X => IsCoCartesianEdge q (f.app _ e))
      (pullback.lift_fst _ _ _)).mpr h'
  · exact (congrArg (fun f : Limits.pullback q q ⟶ X => IsCoCartesianEdge q (f.app _ e))
      (pullback.lift_snd _ _ _)).mpr h

end InfinityCat.PointwiseTensor

end
