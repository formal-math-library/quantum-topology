import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransportRel
import Canon.Lemmas.SatakeTheory.Existence.Representations.LeafTransport

/-!
# Objects over a space restricted to the positions under an output

In a coCartesian fibration over pointed finite sets and a further base, an object over the
positions in between an operation restricts to the positions under its output, over the same point
of the base.  The restriction can be chosen to be the identity on objects in one position, at the
identity operation.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.onePosition`: the identity operation of one position.
* `SatakeTheory.CoarseFunctor.exists_keptPositions`: the restriction.
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsTheory.FamilyTransform

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- The identity of one position, with this position in between. -/
def onePositionPart : PositionPart.{w} :=
  ⟨FinPtd.of 1, FinPtd.of 1, FinPtd.of 1, 𝟙 _, 𝟙 _, (0 : Fin 1)⟩

/-- The identity of one position, with this position in between. -/
def onePosition : (nerve PositionPart.{w}) _⦋0⦌ :=
  nerveEquiv.symm onePositionPart

/-- The position is kept. -/
theorem keepNerve_onePosition (K : SSet.{w}) :
    (SSet.const onePosition : K ⟶ nerve PositionPart.{w}) ▷ Δ[1] ≫ keepNerve =
      SSet.const (NFin.pt.{w} 1) := by
  have h : (SSet.const onePosition : K ⟶ nerve PositionPart.{w}) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const onePosition) (𝟙 Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by
      rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]) (by
      rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
  have h' : lift (SSet.const onePosition) (𝟙 Δ[1]) ≫ keepNerve = SSet.const (NFin.pt.{w} 1) := by
    refine SSet.yonedaEquiv.injective ((component_nerveHomotopy keepLeaves _).trans ?_)
    have key : ∀ (m : ℕ) (f : FinPtd.of.{w} 1 ⟶ FinPtd.of m), m = 1 →
        (f : Fin 1 → Option (Fin m)) 0 ≠ none → (ComposableArrows.mk₁ f : NFin.{w} _⦋1⦌) =
          SSet.yonedaEquiv (SSet.const (NFin.pt.{w} 1)) := by
      rintro m f rfl hf
      obtain rfl : f = 𝟙 _ := by
        refine funext fun a : Fin 1 => ?_
        obtain rfl : a = 0 := Subsingleton.elim _ _
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hf
        exact hb.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h0 : (0 : Fin 1) ∈ onePositionPart.{w}.leaves := UniversalPart.mem_leaves.2
      (congrFun (positionMap_id (𝟭 FinPtd.{w}) (FinPtd.of 1)) (0 : Fin 1))
    have hk : ∀ {x : PositionPart.{w}} {a : Fin x.mid.card}, a ∈ x.leaves →
        (keepLeaves.app x : Fin x.mid.card → Option (Fin x.leaves.card)) a ≠ none := by
      intro x a h
      change (if h : a ∈ x.leaves then some _ else none) ≠ none
      rw [dif_pos h]
      exact Option.some_ne_none _
    exact key _ _ (le_antisymm (Finset.card_le_univ (α := Fin 1) _) (Finset.card_pos.2 ⟨_, h0⟩))
      (hk h0)
  rw [h, Category.assoc, h', SSet.comp_const]

variable {B E : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w})

/-- The objects in one position, at the identity operation. -/
def atOnePosition : (fibre (p ≫ snd _ _) (NFin.pt.{w} 1) : SSet.{w}) ⟶
    middleObjects (p ≫ snd _ _) :=
  pullback.lift (SSet.const onePosition) (fibre _ _).ι (by
    rw [SSet.const_comp, fibre_ι_comp]
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable {p}

/-- **Objects over the positions in between restrict to those under the output**, and those in one
position to themselves. -/
theorem exists_keptPositions [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) :
    ∃ ρ : middleObjects (p ≫ snd _ _) ⟶ E,
      ρ ≫ p = lift (pullback.snd _ _ ≫ p ≫ fst _ _) (pullback.fst _ _ ≫ leafNerve) ∧
      (∀ e : (middleObjects (p ≫ snd _ _)) _⦋1⦌,
        IsCoCartesianEdge p ((pullback.snd _ _ : _ ⟶ E).app _ e) →
          IsCoCartesianEdge p (ρ.app _ e)) ∧
      atOnePosition p ≫ ρ = (fibre _ _).ι := by
  have hs : atOnePosition p ≫ pullback.snd _ _ = (fibre _ _).ι := pullback.lift_snd _ _ _
  have hf : atOnePosition p ≫ pullback.fst _ _ = SSet.const onePosition := pullback.lift_fst _ _ _
  have : Mono (atOnePosition p) := mono_of_mono_fac hs
  obtain ⟨G, hG, hGi, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy_of_mono (atOnePosition p)
    (pullback.snd _ _) (lift (fst _ _ ≫ pullback.snd _ _ ≫ p ≫ fst _ _)
      (pullback.fst _ _ ▷ Δ[1] ≫ keepNerve)) (fst _ _ ≫ (fibre _ _).ι)
    (by
      rw [comp_lift, ι₀_fst_assoc, ι₀_comp_assoc, ι₀_keepNerve, pullback.condition]
      exact (comp_lift _ _ _).symm.trans (congrArg (_ ≫ ·) (comp_lift p _ _)))
    (by
      rw [comp_lift, whiskerRight_fst_assoc, ← comp_whiskerRight_assoc, hf, keepNerve_onePosition,
        reassoc_of% hs]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc, Category.assoc]
      · rw [lift_snd, Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const])
    (by rw [ι₀_fst_assoc, hs])
    (fun k => (congrArg (IsCoCartesianEdge p) (component_fst_comp _ k)).mpr
      (isCoCartesianEdge_σ hp.1 _))
  refine ⟨ι₁ ≫ G, ?_, fun e he => isCoCartesianEdge_app_end hp.1 G e (by rwa [hG₀]) hGc, ?_⟩
  · rw [Category.assoc, hG, comp_lift, ι₁_fst_assoc, ι₁_comp_assoc, ι₁_keepNerve]
  · rw [← ι₁_comp_assoc, hGi, ι₁_fst_assoc]

end SatakeTheory.CoarseFunctor

end
