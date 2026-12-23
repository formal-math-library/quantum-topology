import Canon.Lemmas.SatakeTheory.Existence.Exchange.Tuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabelFunctor
import Canon.Lemmas.SatakeTheory.Existence.ReverseOrders

/-!
# Commutativity where the orders of operations do not matter

Let a category over the operators have an involution that fixes its objects and lies over the one
that turns the orders of all operations round, and let it fix the arrows over operations without
orders.  Then it takes the join of a pair of values over two labels to the join in the other order.
So a monoidal functor to the objects over one label is commutative if the involution takes the
convolution of each pair to the convolution in the other order.

## Main definitions and results

* `SatakeTheory.OrderReversal P`: the involution, on arrows.
* `SatakeTheory.OrderReversal.isExchanged`: the criterion.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳]

/-- An involution of a category over the operators that fixes all objects and turns the orders of
the operations round.  It fixes the arrows over operations that have no orders. -/
structure OrderReversal (P : 𝒳 ⥤ FactorisationOperad.{w}) where
  /-- The involution on arrows. -/
  map {x y : 𝒳} (φ : x ⟶ y) : x ⟶ y
  map_comp {x y z : 𝒳} (φ : x ⟶ y) (ψ : y ⟶ z) : map (φ ≫ ψ) = map φ ≫ map ψ
  map_map {x y : 𝒳} (φ : x ⟶ y) : map (map φ) = φ
  map_index {x y : 𝒳} (φ : x ⟶ y) : P.map (map φ) = reverseHom (P.map φ)
  map_eq {x y : 𝒳} (φ : x ⟶ y) (h : reverseHom (P.map φ) = P.map φ) : map φ = φ

namespace OrderReversal

variable {P : 𝒳 ⥤ FactorisationOperad.{w}} (τ : OrderReversal P) {X Y : FactorisationOperad.{w}}
  {f : X ⟶ Y} {x y : 𝒳} {φ : x ⟶ y}

/-- The involution turns round the orders of the operation that an arrow lifts. -/
theorem isHomLift_map (h : P.IsHomLift f φ) : P.IsHomLift (reverseHom f) (τ.map φ) := by
  subst_hom_lift P f φ
  exact τ.map_index φ ▸ inferInstance

/-- The involution keeps universal arrows. -/
theorem isStronglyCocartesian_map (h : P.IsStronglyCocartesian f φ) :
    P.IsStronglyCocartesian (reverseHom f) (τ.map φ) := by
  have := τ.isHomLift_map h.toIsHomLift
  refine { universal_property' := fun {z} g ψ hψ => ?_ }
  obtain ⟨χ, hχ, e⟩ := exists_fac h (τ.isHomLift_map hψ) (reverseOrders.map_comp (reverseHom f) g)
  refine ⟨τ.map χ, ⟨τ.isHomLift_map hχ, ?_⟩, fun χ' ⟨h', e'⟩ => ?_⟩
  · rw [← τ.map_comp, e, τ.map_map]
  · rw [← τ.map_map χ']
    refine congrArg τ.map (eq_of_fac h (τ.isHomLift_map h') hχ ?_)
    rw [e, ← e', τ.map_comp, τ.map_map]

/-- The involution fixes the arrows that lift operations without orders. -/
theorem map_eq_of_isHomLift (h : P.IsHomLift f φ) (hf : reverseHom f = f) : τ.map φ = φ := by
  subst_hom_lift P f φ
  exact τ.map_eq φ hf

/-- The join of two steps in the other order. -/
theorem reverseHom_joinSteps :
    reverseHom (joinSteps.{w} 1 (Equiv.refl _)) = joinSteps 1 (Equiv.swap 0 1) :=
  (reverseOrders_joinSteps 1 _).trans (congrArg (joinSteps 1) (by decide))

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- **A monoidal functor is commutative if the involution exchanges the convolutions in both
orders.** -/
theorem isExchanged (hP : HasImages P) (F : OneLabelFunctor C P)
    (h : ∀ (V W : C) (s : F.pair V W ⟶ F.pair W V), s ≫ F.fst W V = F.snd V W →
      s ≫ F.snd W V = F.fst V W →
      τ.map (F.mul V W) ≫ F.toFunctor.map (β_ V W).hom = s ≫ F.mul W V) : F.IsExchanged := by
  intro V W s hs hs'
  have hm := F.isStronglyCocartesian_mul V W
  obtain ⟨J, a, ha⟩ := hP (joinSteps 1 (Equiv.refl _)) (F.pair V W)
    (IsHomLift.domain_eq P (convolveSteps 1) (F.mul V W))
  obtain ⟨J', ρ, hρ⟩ := hP (separateLabels 1) J
    (IsHomLift.codomain_eq P (joinSteps 1 (Equiv.refl _)) a)
  obtain ⟨δ, hδ, haδ⟩ := exists_fac ha hm.toIsHomLift joinSteps_mergeLabels.symm
  have hs₁ : reverseHom (separateLabels.{w} 1) = separateLabels 1 :=
    reverseOrders_map_eq _ fun _ _ _ _ h => h
  have hs₂ : reverseHom (joinSteps.{w} 1 (Equiv.refl _) ≫ separateLabels 1) =
      joinSteps 1 (Equiv.refl _) ≫ separateLabels 1 :=
    (reverseOrders.map_comp _ _).trans ((congrArg₂ (· ≫ ·) reverseHom_joinSteps hs₁).trans
      (joinSteps_separateLabels _ _))
  have hδ' := τ.map_eq_of_isHomLift hδ (reverseOrders_map_eq _ fun _ _ _ _ h => h)
  refine ⟨J, J', a, τ.map a, ρ, δ, ha, reverseHom_joinSteps ▸ τ.isStronglyCocartesian_map ha, hρ,
    isStronglyCocartesian_of_fac ha hδ (haδ ▸ hm) joinSteps_mergeLabels.symm, ?_, haδ, ?_⟩
  · refine (τ.map_eq_of_isHomLift (f := joinSteps 1 (Equiv.refl _) ≫ separateLabels 1)
      inferInstance hs₂).symm.trans ?_
    rw [τ.map_comp, τ.map_eq_of_isHomLift hρ.toIsHomLift hs₁]
  · rw [← h V W s hs hs', ← haδ, τ.map_comp, hδ', Category.assoc]

end OrderReversal

end SatakeTheory

end
