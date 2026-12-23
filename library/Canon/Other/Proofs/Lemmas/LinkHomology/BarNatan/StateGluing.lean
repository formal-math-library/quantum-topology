import Canon.Other.Proofs.LinkHomology.BarNatan.KhovanovTQFT

/-!
# Gluing two families of components along circles

The functoriality of Khovanov's TQFT, stated for families of components on any labels: summing
the products of two state sums over the labellings of the common circles glues along them.

## Main definitions

* `BarNatan.endWeight`: the weights of the labels of two ends;
* `BarNatan.gluedFamily`: two families glued along their common labels.

## Main results

* `BarNatan.sum_stateValue_glue`.
-/

namespace Canon.BarNatan

open ComponentData Sum LinkHomology

variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- The weights of labels at the source and at the target. -/
def endWeight (x : A → KhovanovLabel) (y : B → KhovanovLabel) : A ⊕ B → ℕ :=
  Sum.elim (fun a => if x a = .x then 1 else 0) fun b => if y b = .one then 1 else 0

variable [Fintype A] [Fintype B] [Fintype C]

/-- Two families glued along the common labels, which are then forgotten. -/
def gluedFamily (F : Multiset (ComponentData (A ⊕ B))) (G : Multiset (ComponentData (B ⊕ C))) :
    Multiset (ComponentData (A ⊕ C)) :=
  (amalgamate (F.map (ComponentData.map (Sum.map id inl)) +
    G.map (ComponentData.map inr))).map (ComponentData.comap (Sum.map id inr))

/-- A closed family on the circles of two ends as a cobordism between them. -/
def familyCobordism {F : Multiset (ComponentData (A ⊕ B))} (hF : IsClosedFamily ∅ F) :
    Cobordism (Smoothing.ofCircles A) (Smoothing.ofCircles B) where
  components := F.map (ComponentData.map (Sum.map id inl))
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    rcases a with a | b | i
    · simpa using hF.countP_eq (inl a)
    · simpa using hF.countP_eq (inr b)
    · exact i.elim0
  isSurface p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨g, hg⟩ := hF.hasGenus q hq
    refine (ComponentData.isSurface_zero_iff _).2 ⟨g, ?_⟩
    rw [map_degree, map_boundary,
      Finset.card_image_of_injective _ (Function.injective_id.sumMap inl_injective)]
    exact hg

variable {k : Type*} [CommRing k]

/-- The coefficient of the cobordism of a family is its state value. -/
theorem cobordismCoeff_familyCobordism {F : Multiset (ComponentData (A ⊕ B))}
    (hF : IsClosedFamily ∅ F) (x : A → KhovanovLabel) (y : B → KhovanovLabel) :
    cobordismCoeff k (familyCobordism hF) x y = stateValue k (endWeight x y) F := by
  rw [cobordismCoeff, familyCobordism, stateValue_map (Function.injective_id.sumMap inl_injective)]
  refine stateValue_congr fun p _ a _ => ?_
  rcases a with a | b <;> rfl

/-- Summing over the labels of the common circles glues two families along them. -/
theorem sum_stateValue_glue {F : Multiset (ComponentData (A ⊕ B))}
    {G : Multiset (ComponentData (B ⊕ C))} (hF : IsClosedFamily ∅ F) (hG : IsClosedFamily ∅ G)
    (x : A → KhovanovLabel) (z : C → KhovanovLabel) :
    ∑ y : B → KhovanovLabel, stateValue k (endWeight x y) F * stateValue k (endWeight y z) G =
      stateValue k (endWeight x z) (gluedFamily F G) := by
  simp only [← cobordismCoeff_familyCobordism hF, ← cobordismCoeff_familyCobordism hG]
  refine (cobordismCoeff_comp (familyCobordism hF) (familyCobordism hG) x z).symm.trans ?_
  rw [cobordismCoeff]
  have hι : Function.Injective (Sum.map id (Sum.map id inl) : A ⊕ (B ⊕ C) → _) :=
    Function.injective_id.sumMap (Function.injective_id.sumMap
      (inl_injective : Function.Injective (inl : C → C ⊕ Fin 0)))
  have hcomp : ((familyCobordism hF).comp (familyCobordism hG)).components =
      (gluedFamily F G).map (ComponentData.map (Sum.map id inl)) := by
    let ι : A ⊕ (B ⊕ C) → A ⊕ (B ⊕ (C ⊕ Fin 0)) := Sum.map id (Sum.map id inl)
    have hp : (familyCobordism hF).components.map (ComponentData.map Cobordism.lowerIncl) +
        (familyCobordism hG).components.map (ComponentData.map Cobordism.upperIncl) =
      (F.map (ComponentData.map (Sum.map id inl)) + G.map (ComponentData.map inr)).map
        (ComponentData.map ι) := by
      simp only [familyCobordism, Multiset.map_add, Multiset.map_map]
      congr 1 <;> refine Multiset.map_congr rfl fun p _ => ?_ <;>
        rw [Function.comp_apply, Function.comp_apply, ComponentData.map_map,
          ComponentData.map_map] <;>
        congr 1 <;> funext a <;> rcases a with a | a <;> rfl
    show (amalgamate _).map _ = _
    rw [hp, amalgamate_map hι, gluedFamily, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun p _ => (map_comap_of_pullback (h := ι) _ ?_ ?_ p).symm
    · rintro (a | c) <;> rfl
    · rintro (a | b | c) (a' | c' | i) h <;> simp [Cobordism.outerIncl, ι] at h <;>
        first
          | exact i.elim0
          | exact ⟨inl a, rfl, congrArg inl h⟩
          | exact ⟨inr c, rfl, congrArg (inr ∘ inl) h⟩
  rw [hcomp, stateValue_map (Function.injective_id.sumMap inl_injective)]
  refine stateValue_congr fun p _ a _ => ?_
  rcases a with a | c <;> rfl

end Canon.BarNatan
