import Canon.Models.FurtherTheory.SetCentres.CentreCriterion
import Canon.Models.FurtherTheory.SetCentres.EndomorphismAction

/-!
# The maps of a pointed set to itself act by all maps

## Main definitions and results

* `FurtherTheory.SetCentres.endPairing A`: the action as a map of two variables.
* `FurtherTheory.SetCentres.isPairing_endPairing`, `FurtherTheory.SetCentres.actsByAll_endPairing`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization FactorizationHomology

noncomputable section

namespace FurtherTheory.SetCentres

variable (A : Type) [Zero A]

/-- The action of the maps of a pointed set to itself as a map of two variables. -/
def endPairing : nerve ModuleFamily.{1} ⊗ nerve (RectFam.{1} 0) ⟶ nerve TypeProd where
  app _ := ↾fun x => Functor.prod' x.1 x.2 ⋙ endAction A
  naturality _ _ _ := rfl

/-- The edge of the action at a pair of morphisms. -/
theorem endPairing_app_pairEdge {c c' : ModuleFamily.{1}} (f : c ⟶ c') {K K' : RectFam.{1} 0}
    (g : K ⟶ K') : (endPairing A).app _ (pairEdge (nerve.edgeMk f) g).edge =
      ComposableArrows.mk₁ ((endAction A).map (X := (c, K)) (Y := (c', K')) (f, g)) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The morphism of the action at a pair of morphisms. -/
theorem pairMap_endPairing {c c' : ModuleFamily.{1}} (f : c ⟶ c') {K K' : RectFam.{1} 0}
    (g : K ⟶ K') : pairMap (endPairing A) (nerve.edgeMk f) g =
      (endAction A).map (X := (c, K)) (Y := (c', K')) (f, g) := by
  change 𝟙 ((endAction A).obj (c, K)) ≫ (endAction A).map (X := (c, K)) (Y := (c', K')) (f, g) ≫
    𝟙 ((endAction A).obj (c', K')) = _
  rw [Category.comp_id, Category.id_comp]

/-- The action is symmetric monoidal in each variable. -/
theorem isPairing_endPairing : IsPairing (endPairing A) where
  over := rfl
  coCartesian f _ _ g hf hg := (congrArg (IsCoCartesianEdge TypeProd.proj)
    (endPairing_app_pairEdge A f g)).mpr (isCoCartesianEdge_endAction hf hg)

/-- The map of all values of the morphism given by a local map is that map. -/
theorem total_map_ofTotal {m k : ℕ} {X : Fin m → Type} {Y : Fin k → Type} [∀ i, Zero (X i)]
    {α : Fin m → Option (Fin k)} {M : (∀ i, X i) → ∀ j, Y j} (hM : TypeProd.IsLocal α M)
    (x : ∀ i, X i) : total.map (TypeProd.ofTotal α M) x = M x :=
  funext fun j => hM j _ _ fun _ hi => TypeProd.extend_of_eq (fun i _ => x i) hi

/-- One point is kept by the identity. -/
theorem index_id_onePoint :
    (RectFam.index.{1} 0).map (𝟙 onePoint) (0 : Fin 1) = some (0 : Fin 1) :=
  congrFun ((RectFam.index 0).map_id onePoint) (0 : Fin 1)

variable {A} {c c' : ModuleFamily.{1}}

/-- The values at the points of a family of colours, at one point. -/
def colourValues (w : (colours (endPairing A) onePoint ⋙ total).obj c) (i : Fin c.points.1) :
    ColourValue A c.points.2 i :=
  valueAt (K := onePoint) w i (𝟙 onePoint)

/-- The values at the points of a family of colours are all families of values. -/
theorem bijective_colourValues :
    Function.Bijective (colourValues (A := A) (c := c)) := by
  refine ⟨fun w w' h => funext fun z => funext fun i => funext fun hi => funext fun h' =>
    funext fun hh => ?_, fun v => ⟨fun _ i _ _ _ => v i, funext fun i => ?_⟩⟩
  · obtain rfl : h' = 𝟙 onePoint := hom_ext_toPoint fun j => by
      obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact iff_of_true (hh.trans_ne (Option.some_ne_none _))
        (index_id_onePoint.trans_ne (Option.some_ne_none _))
    exact (valueAt_eq (K := onePoint) w hi hh).symm.trans ((congrFun h i).trans
      (valueAt_eq (K := onePoint) w' hi hh))
  · have e := finProdFinEquiv.symm_apply_apply (c.index i, (0 : Fin 1))
    exact valueAt_eq (K := onePoint) (fun _ i _ _ _ => v i) (congrArg Prod.fst e).symm
      (index_id_onePoint.trans (congrArg some (congrArg Prod.snd e).symm))

/-- The values at the points of the image: the products over the fibres. -/
theorem colourValues_map (f : c ⟶ c') (w : (colours (endPairing A) onePoint ⋙ total).obj c) :
    colourValues ((colours (endPairing A) onePoint ⋙ total).map f w) =
      fibreProd f.1.1 (colourValues w) := by
  have h : (colours (endPairing A) onePoint ⋙ total).map f w =
      totalValue (K := onePoint) f (𝟙 onePoint) w :=
    (congrArg (fun φ => total.map φ w) (pairMap_endPairing A f (𝟙 onePoint))).trans
      (total_map_ofTotal (isLocal_totalValue f (𝟙 onePoint)) w)
  have hn : (RectFam.index 0).map (𝟙 onePoint) (0 : Fin 1) ≠ none :=
    index_id_onePoint.trans_ne (Option.some_ne_none _)
  refine funext fun i => (congrArg (fun w' => valueAt (K := onePoint) w' i (𝟙 onePoint)) h).trans ?_
  refine (valueAt_totalValue f (𝟙 onePoint) w i hn).trans ?_
  exact pushValue_comp_right f (𝟙 onePoint) (valueAt w) i (h := 𝟙 onePoint) hn

/-- The maps of a pointed set to itself act by all maps. -/
theorem actsByAll_endPairing : ActsByAll (colours (endPairing A) onePoint ⋙ total) := by
  intro α
  let L := colours (endPairing A) onePoint ⋙ total
  -- an element of the set as a value at the module colour
  choose δ hδ using fun x : A => (bijective_colourValues (A := A) (c := ModuleFamily.module)).2
    fun _ => ⟨fun _ => x, fun _ => ⟨x, rfl⟩⟩
  have hδ' : ∀ {m : L.obj ModuleFamily.module} {x : A},
      (colourValues m (0 : Fin 1)).1 = (fun _ => x) → m = δ x := fun {m x} hx => by
    refine bijective_colourValues.1 (Eq.trans (funext fun i => ?_) (hδ x).symm)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Subtype.ext hx
  have hval : ∀ m : L.obj ModuleFamily.module, ∃ x, m = δ x := fun m =>
    ((colourValues m (0 : Fin 1)).2 (Set.mem_univ _)).imp fun x hx => hδ' hx
  have hact : ∀ (z : L.obj ModuleFamily.actingPair) (x : A),
      (colourValues z (1 : Fin 2)).1 = (fun _ => x) →
        L.map toModule z = δ x ∧ L.map actPair z = δ ((colourValues z (0 : Fin 2)).1 x) :=
    fun z x hx => by
      refine ⟨hδ' ?_, hδ' ?_⟩
      · rw [colourValues_map]
        exact (fibreProd_of_singleton (i := (1 : Fin 2)) _ rfl).trans hx
      · rw [colourValues_map]
        have h : (fibreProd actPair.1.1 (colourValues z) (0 : Fin 1)).1 =
            (colourValues z (0 : Fin 2)).1 * ((colourValues z (1 : Fin 2)).1 * 1) := rfl
        rw [h, mul_one, hx]
        rfl
  choose β hβ using fun x => hval (α (δ x))
  obtain ⟨a, ha⟩ := (bijective_colourValues (A := A) (c := ModuleFamily.algebra)).2
    fun _ => ⟨β, fun h => absurd h (Set.notMem_empty _)⟩
  have halg : ∀ z : L.obj ModuleFamily.actingPair,
      (colourValues (L.map ModuleFamily.toAlgebra z) (0 : Fin 1)).1 =
        (colourValues z (0 : Fin 2)).1 := fun z => by
    rw [colourValues_map]
    exact fibreProd_of_singleton (f := ModuleFamily.toAlgebra.{1}.1.1) (i := (0 : Fin 2)) _ rfl
  refine ⟨a, fun z hz => ?_, fun b hb => ?_⟩
  · obtain ⟨x, hx⟩ := (colourValues z (1 : Fin 2)).2 rfl
    obtain ⟨h₁, h₂⟩ := hact z x hx
    have h₃ : (colourValues z (0 : Fin 2)).1 = β := (halg z).symm.trans
      ((congrArg (fun a => (colourValues a (0 : Fin 1)).1) hz).trans
        (congrArg Subtype.val (congrFun ha (0 : Fin 1))))
    exact h₂.trans ((congrArg (fun β : Function.End A => δ (β x)) h₃).trans
      ((hβ x).symm.trans (congrArg α h₁.symm)))
  · refine bijective_colourValues.1 (Eq.trans (funext fun i => ?_) ha.symm)
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨z, hz⟩ := (bijective_colourValues (A := A) (c := ModuleFamily.actingPair)).2
      fun i => ⟨if i.1 = 1 then fun _ => x else (colourValues b (0 : Fin 1)).1,
        fun hi => ⟨x, if_pos (congrArg Fin.val hi)⟩⟩
    have hz₀ : (colourValues z (0 : Fin 2)).1 = (colourValues b (0 : Fin 1)).1 :=
      congrArg Subtype.val (congrFun hz (0 : Fin 2))
    have hzb : L.map ModuleFamily.toAlgebra z = b := bijective_colourValues.1 (funext fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Subtype.ext ((halg z).trans hz₀))
    obtain ⟨h₁, h₂⟩ := hact z x (congrArg Subtype.val (congrFun hz (1 : Fin 2)))
    have h₃ := (h₂.symm.trans (hb z hzb)).trans ((congrArg α h₁).trans (hβ x))
    have h₄ := (hδ _).symm.trans ((congrArg colourValues h₃).trans (hδ _))
    have h₅ := congrFun (congrArg Subtype.val (congrFun h₄ (0 : Fin 1))) x
    exact (congrArg (fun β : Function.End A => β x) hz₀).symm.trans h₅

end FurtherTheory.SetCentres

end
