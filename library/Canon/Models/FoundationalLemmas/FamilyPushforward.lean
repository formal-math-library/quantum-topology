import Canon.InfinityCat.Models.TypeProductsCoCartesian

/-!
# Pushforwards of families of sets along natural maps of pointed sets

A functor to the finite families of sets with the cartesian product is pushed forward along a
natural transformation of the underlying functors to pointed finite sets: the members of the
pushforward are the products over the fibres.

## Main definitions and results

* `FoundationalLemmas.pushFamily A π`: the pushforward, with
  `FoundationalLemmas.toPushFamily A π` the componentwise coCartesian transformation to it.
* `FoundationalLemmas.pushFamilyMore`: the further pushforward along a second transformation.
* `FoundationalLemmas.bijective_pushFamily_map`: when a morphism of the pushforward is coCartesian.
-/

namespace FoundationalLemmas

open CategoryTheory InfinityCat SSet Simplicial Opposite

open InfinityCat.TypeProd (index)

universe v u

section Regroup

variable {X Y Z : TypeProd} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Fin Z.card)

/-- Values over the fibre of a composite, grouped by the fibres of the first map. -/
def regroup (x : ∀ i, (f ≫ g).index i = some k → X.mem i) :
    ∀ j, g.index j = some k → ∀ i, f.index i = some j → X.mem i :=
  fun j hj i hi => x i (by rw [TypeProd.comp_index, hi]; exact hj)

/-- Grouping values by the fibres of the first map is bijective. -/
theorem bijective_regroup : Function.Bijective (regroup f g k) := by
  refine ⟨fun x y h => funext fun i => funext fun hi => ?_, fun z => ?_⟩
  · obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 ((TypeProd.comp_index f g i).symm.trans hi)
    exact congrFun (congrFun (congrFun (congrFun h j) hjk) i) hj
  · have key : ∀ i, (f ≫ g).index i = some k → ∃ j, f.index i = some j ∧ g.index j = some k :=
      fun i hi => Option.bind_eq_some_iff.1 ((TypeProd.comp_index f g i).symm.trans hi)
    choose jj h₁ h₂ using key
    refine ⟨fun i hi => z (jj i hi) (h₂ i hi) i (h₁ i hi), ?_⟩
    funext j hj i hi
    have hi' : (f ≫ g).index i = some k := by rw [TypeProd.comp_index, hi]; exact hj
    obtain rfl : jj i hi' = j := Option.some.inj ((h₁ i hi').symm.trans hi)
    rfl

/-- After a morphism whose maps are bijective over a point, the maps of a composite are bijective
over that point exactly when those of the second morphism are. -/
theorem bijective_comp_map_iff (h : ∀ j, g.index j = some k → Function.Bijective (f.map j)) :
    Function.Bijective ((f ≫ g).map k) ↔ Function.Bijective (g.map k) := by
  have e : (f ≫ g).map k = g.map k ∘
      (fun (y : ∀ j, g.index j = some k → ∀ i, f.index i = some j → X.mem i) j hj =>
        f.map j (y j hj)) ∘ regroup f g k := rfl
  rw [e]
  exact Function.Bijective.of_comp_iff _
    ((Function.Bijective.piMap fun j => Function.Bijective.piMap fun hj => h j hj).comp
      (bijective_regroup f g k))

end Regroup

variable {J : Type u} [Category.{v} J] (A : J ⥤ TypeProd) {G H : J ⥤ FinPtd.{1}}
  (π : A ⋙ index ⟶ G)

/-- The family of the products over the fibres of `π` at `x`. -/
def pushFamilyObj (x : J) : TypeProd :=
  TypeProd.push (k := (G.obj x).card) (π.app x) (A.obj x).mem

/-- The morphism to the products over the fibres. -/
def toPushFamilyAt (x : J) : A.obj x ⟶ pushFamilyObj A π x :=
  TypeProd.toPush (k := (G.obj x).card) (π.app x) (A.obj x).mem

/-- A morphism out of a family whose maps are bijective is determined by its map of pointed sets
and its composite with it. -/
theorem hom_ext_of_bijective {X Y Z : TypeProd} (t : X ⟶ Y)
    (ht : ∀ j, Function.Bijective (t.map j)) {h h' : Y ⟶ Z}
    (hi : index.map h = index.map h') (hc : t ≫ h = t ≫ h') : h = h' := by
  obtain ⟨a, -, hu⟩ := TypeProd.existsUnique_of_bijective t ht (t ≫ h) (index.map h)
    (index.map_comp t h).symm
  exact (hu h ⟨rfl, rfl⟩).trans (hu h' ⟨hi.symm, hc.symm⟩).symm

/-- The morphism of pushforwards over a morphism of `J` exists and is unique. -/
theorem existsUnique_pushFamilyMap {x y : J} (f : x ⟶ y) :
    ∃! h : pushFamilyObj A π x ⟶ pushFamilyObj A π y, index.map h = G.map f ∧
      toPushFamilyAt A π x ≫ h = A.map f ≫ toPushFamilyAt A π y :=
  TypeProd.existsUnique_of_bijective (toPushFamilyAt A π x) (fun _ => Function.bijective_id)
    (A.map f ≫ toPushFamilyAt A π y)
    (show index.obj (pushFamilyObj A π x) ⟶ index.obj (pushFamilyObj A π y) from G.map f)
    ((π.naturality f).symm.trans (index.map_comp (A.map f) (toPushFamilyAt A π y)).symm)

/-- The pushforward of `A` along `π`. -/
noncomputable def pushFamily : J ⥤ TypeProd where
  obj := pushFamilyObj A π
  map f := Classical.choose (existsUnique_pushFamilyMap A π f)
  map_id x := by
    have h := (Classical.choose_spec (existsUnique_pushFamilyMap A π (𝟙 x))).1
    refine hom_ext_of_bijective (toPushFamilyAt A π x) (fun _ => Function.bijective_id)
      (h.1.trans ((G.map_id x).trans (index.map_id (pushFamilyObj A π x)).symm)) ?_
    rw [h.2, A.map_id, Category.id_comp, Category.comp_id]
  map_comp {x y z} f g := by
    have hf := (Classical.choose_spec (existsUnique_pushFamilyMap A π f)).1
    have hg := (Classical.choose_spec (existsUnique_pushFamilyMap A π g)).1
    have h := (Classical.choose_spec (existsUnique_pushFamilyMap A π (f ≫ g))).1
    refine hom_ext_of_bijective (toPushFamilyAt A π x) (fun _ => Function.bijective_id)
      (h.1.trans ?_) ?_
    · rw [index.map_comp, hf.1, hg.1, G.map_comp]
      rfl
    · exact h.2.trans ((congrArg (· ≫ toPushFamilyAt A π z) (A.map_comp f g)).trans
        ((Category.assoc _ _ _).trans ((congrArg (A.map f ≫ ·) hg.2).symm.trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf.2).symm.trans
            (Category.assoc _ _ _))))))

/-- The morphisms of the pushforward lie over those of `G`. -/
theorem index_pushFamily_map {x y : J} (f : x ⟶ y) :
    index.map ((pushFamily A π).map f) = G.map f :=
  (Classical.choose_spec (existsUnique_pushFamilyMap A π f)).1.1

/-- The pushforward lies over `G`. -/
theorem pushFamily_comp_index : pushFamily A π ⋙ index = G :=
  CategoryTheory.Functor.hext (fun _ => rfl)
    fun _ _ f => heq_of_eq (index_pushFamily_map A π f)

/-- The transformation to the pushforward. -/
noncomputable def toPushFamily : A ⟶ pushFamily A π where
  app x := toPushFamilyAt A π x
  naturality _ _ f := (Classical.choose_spec (existsUnique_pushFamilyMap A π f)).1.2.symm

/-- The transformation to the pushforward is componentwise coCartesian. -/
theorem isCoCartesianEdge_toPushFamily (x : J) :
    IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁ ((toPushFamily A π).app x)) :=
  TypeProd.isCoCartesianEdge_of_bijective _ fun _ => Function.bijective_id

/-- A morphism of the pushforward has bijective maps when the morphism of `A` has them at the
points that `π` keeps and the points kept come from one fibre. -/
theorem bijective_pushFamily_map {x y : J} (f : x ⟶ y)
    (h : ∀ j, π.app y j ≠ none → Function.Bijective ((A.map f).map j))
    (k : Fin (G.obj y).card) : Function.Bijective (((pushFamily A π).map f).map k) := by
  refine (bijective_comp_map_iff (toPushFamilyAt A π x) ((pushFamily A π).map f) k
    fun _ _ => Function.bijective_id).1 ?_
  have e : toPushFamilyAt A π x ≫ (pushFamily A π).map f = A.map f ≫ toPushFamilyAt A π y :=
    (Classical.choose_spec (existsUnique_pushFamilyMap A π f)).1.2
  rw [e]
  exact (bijective_comp_map_iff (A.map f) (toPushFamilyAt A π y) k fun j hj => h j fun hn => by
    have hj' : π.app y j = some k := hj
    rw [hn] at hj'
    cases hj').2 Function.bijective_id

/-- A morphism of the pushforward is coCartesian when the morphism of `A` has bijective maps at
the points that `π` keeps. -/
theorem isCoCartesianEdge_pushFamily_map {x y : J} (f : x ⟶ y)
    (h : ∀ j, π.app y j ≠ none → Function.Bijective ((A.map f).map j)) :
    IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁ ((pushFamily A π).map f)) :=
  TypeProd.isCoCartesianEdge_of_bijective _ (bijective_pushFamily_map A π f h)

variable (σ : G ⟶ H)

/-- The morphism from a pushforward to the pushforward along a composite exists uniquely. -/
theorem existsUnique_pushFamilyMoreAt (x : J) :
    ∃! h : pushFamilyObj A π x ⟶ pushFamilyObj A (π ≫ σ) x, index.map h = σ.app x ∧
      toPushFamilyAt A π x ≫ h = toPushFamilyAt A (π ≫ σ) x :=
  TypeProd.existsUnique_of_bijective (toPushFamilyAt A π x) (fun _ => Function.bijective_id)
    (toPushFamilyAt A (π ≫ σ) x)
    (show index.obj (pushFamilyObj A π x) ⟶ index.obj (pushFamilyObj A (π ≫ σ) x) from σ.app x)
    rfl

/-- The further pushforward along `σ`. -/
noncomputable def pushFamilyMore : pushFamily A π ⟶ pushFamily A (π ≫ σ) where
  app x := Classical.choose (existsUnique_pushFamilyMoreAt A π σ x)
  naturality x y f := by
    have hx := (Classical.choose_spec (existsUnique_pushFamilyMoreAt A π σ x)).1
    have hy := (Classical.choose_spec (existsUnique_pushFamilyMoreAt A π σ y)).1
    have hp := (Classical.choose_spec (existsUnique_pushFamilyMap A π f)).1
    have hq := (Classical.choose_spec (existsUnique_pushFamilyMap A (π ≫ σ) f)).1
    refine hom_ext_of_bijective (toPushFamilyAt A π x) (fun _ => Function.bijective_id) ?_ ?_
    · exact (index.map_comp _ _).trans ((congrArg₂ (· ≫ ·) hp.1 hy.1).trans
        ((σ.naturality f).trans ((congrArg₂ (· ≫ ·) hx.1 hq.1).symm.trans
          (index.map_comp _ _).symm)))
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hp.2).trans
        ((Category.assoc _ _ _).trans ((congrArg (A.map f ≫ ·) hy.2).trans
          (hq.2.symm.trans ((congrArg (· ≫ _) hx.2).symm.trans (Category.assoc _ _ _))))))

/-- The further pushforward lies over `σ`. -/
theorem index_pushFamilyMore_app (x : J) :
    index.map ((pushFamilyMore A π σ).app x) = σ.app x :=
  (Classical.choose_spec (existsUnique_pushFamilyMoreAt A π σ x)).1.1

/-- The further pushforward is componentwise coCartesian. -/
theorem isCoCartesianEdge_pushFamilyMore (x : J) :
    IsCoCartesianEdge TypeProd.proj (ComposableArrows.mk₁ ((pushFamilyMore A π σ).app x)) := by
  refine TypeProd.isCoCartesianEdge_of_bijective _ fun k =>
    (bijective_comp_map_iff (toPushFamilyAt A π x) ((pushFamilyMore A π σ).app x) k
      fun _ _ => Function.bijective_id).1 ?_
  have e : toPushFamilyAt A π x ≫ (pushFamilyMore A π σ).app x = toPushFamilyAt A (π ≫ σ) x :=
    (Classical.choose_spec (existsUnique_pushFamilyMoreAt A π σ x)).1.2
  rw [e]
  exact Function.bijective_id

end FoundationalLemmas
