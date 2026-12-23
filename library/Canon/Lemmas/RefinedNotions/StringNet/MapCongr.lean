import Canon.Lemmas.BordismPresentation.StringNet.Setting.Map

/-!
# Images of a graph under maps that are equal on it

## Main result

* `RefinedNotions.StringNet.agreeOutside_mapData_congr`: the images agree.
-/

namespace RefinedNotions.StringNet

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe s t v u

/-- **Maps that are equal on a graph** have images of it that agree. -/
theorem agreeOutside_mapData_congr {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {S : Type s} {T : Type t} (G : GraphData C S) {φ ψ : S → T}
    (h : ∀ x ∈ G.support, φ x = ψ x) (K : Set T) :
    (mapData φ G).AgreeOutside (mapData ψ G) K := by
  have key : ∀ {φ ψ : S → T}, (∀ x ∈ G.support, φ x = ψ x) →
      (mapData φ G).OccursOutside (mapData ψ G) K := by
    intro φ ψ h
    have he : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ψ (G.edge e t) = φ (G.edge e t) := fun e t ht =>
      (h _ (.inr (mem_iUnion.2 ⟨e, t, ht, rfl⟩))).symm
    refine ⟨fun e a ha b hb _ _ => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
      Icc_subset_Icc ha.1 hb.2, fun t ht => he e t (Icc_subset_Icc ha.1 hb.2 ht)⟩, fun v _ =>
        ⟨v, (h _ (.inl ⟨v, rfl⟩)).symm, rfl, Category.comp_id _, fun i a ha => ⟨a, ha, 1,
          ⟨one_pos, le_rfl⟩, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id, mapsTo_id _,
            fun t ht => he _ _ ?_⟩⟩⟩
    cases a.2
    exacts [⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩, ht]
  exact ⟨key h, key fun x hx => (h x hx).symm⟩

end RefinedNotions.StringNet
