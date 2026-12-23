/-
The strict diagram of a coherent diagram in the proofs is the official rigidification.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentDiagrams
import Canon.Lemmas.Links5.Proofs.Rigidification.Limit

/-!
# The strict diagram of a coherent diagram in the proofs is the official rigidification

The proofs make a coherent diagram `σ` on `J × [m]` strict: the value of `rigidifyObj σ` at `j` is a
limit over the objects under `j`. This limit is the coherent limit of `Published5`, and for `m = 0`
the strict diagram is the rigidification after Cordier and Porter.

## Main definitions

* `Links5.Rigidification.toRigidifyObj`: the map from the coherent limits to the strict diagram of
  the proofs. The value at a chain of arrows is that at the sequence of these arrows.

## Main results

* `Links5.Rigidification.isIso_toRigidifyObj`: this map is an isomorphism.
* `Links5.Rigidification.nonempty_rigidify_iso`: the strict diagram of a coherent diagram on `J` is
  its rigidification.
-/

open CategoryTheory Opposite Simplicial CobordismGeneral.CoherentLimits CobordismGeneral.Models
  Published5

namespace Links5.Rigidification

variable {J : Type} [SmallCategory J] {I : Type} [SmallCategory I]

section General

variable (J) in
/-- The morphisms out of `j`, over `J × [m]`. -/
abbrev underHom (j : J) (m : ℕ) : J × Fin (m + 1) ⥤ Type :=
  CategoryTheory.Prod.fst J (Fin (m + 1)) ⋙ coyoneda.obj (op j)

/-- A morphism out of `j` with a vertex, as an object under `j` with a vertex. -/
def elementsToUnder (j : J) (m : ℕ) : (underHom J j m).Elements ⥤ Under j × Fin (m + 1) where
  obj x := (Under.mk (show j ⟶ x.1.1 from x.2), x.1.2)
  map f := (Under.homMk f.1.1 f.2, f.1.2)

/-- An object under `j` with a vertex, as a morphism out of `j` with a vertex. -/
def underToElements (j : J) (m : ℕ) : Under j × Fin (m + 1) ⥤ (underHom J j m).Elements where
  obj x := ⟨(x.1.right, x.2), x.1.hom⟩
  map f := ⟨(f.1.right, f.2), Under.w f.1⟩

variable {m : ℕ} (σ : CoherentFunctor (J × Fin (m + 1)) I) (d : I)

/-- The map from the coherent limits over the morphisms out of the objects of `J` to the strict
diagram of the proofs. The value at a chain of arrows is that at the sequence of these arrows. -/
noncomputable def toRigidifyObj : coyoneda.rightOp ⋙
    ((Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.fst J (Fin (m + 1)))).op ⋙
      (diagram σ d).coherentLimit ⟶ rigidifyObj σ ⋙ (evaluation I SSet).obj d where
  app j := toLim σ d (W := underHom J j m) (underProj J j m) (fun x => x.1.hom)
    fun _ _ f => Under.w f.1
  naturality _ _ _ := rfl

/-- **The strict diagram of the proofs consists of the coherent limits** over the morphisms out of
the objects of `J`. -/
theorem isIso_toRigidifyObj : IsIso (toRigidifyObj σ d) := by
  have (j : J) : IsIso ((toRigidifyObj σ d).app j) := by
    let r := (σ.restrict (underProj J j m)).limRestrict (elementsToUnder j m)
    have i₁ : IsIso r := isIso_limRestrict _ _ (underToElements j m) rfl rfl
    have i₂ : IsIso ((toRigidifyObj σ d).app j ≫ r.app d) := isIso_toLim (underHom J j m) σ d
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (r.app d) (NatIso.isIso_app_of_isIso r d) i₂
  exact NatIso.isIso_of_isIso_app _

end General

section Single

/-- A morphism out of `j`, as an object under `j` with the only vertex. -/
def elementsToUnderZero (j : J) : (coyoneda.obj (op j)).Elements ⥤ Under j × Fin 1 where
  obj x := (Under.mk (show j ⟶ x.1 from x.2), 0)
  map f := (Under.homMk f.1 f.2, 𝟙 0)

/-- An object under `j` with the only vertex, as a morphism out of `j`. -/
def underToElementsZero (j : J) : Under j × Fin 1 ⥤ (coyoneda.obj (op j)).Elements where
  obj x := ⟨x.1.right, x.1.hom⟩
  map f := ⟨f.1.right, Under.w f.1⟩

/-- The two functors are inverse to each other. -/
theorem underToElementsZero_comp (j : J) : underToElementsZero j ⋙ elementsToUnderZero j = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun x => Prod.ext rfl (Subsingleton.elim _ _)) ?_
  rintro ⟨X, i⟩ ⟨Y, k⟩ ⟨f, g⟩
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl := Subsingleton.elim (α := Fin 1) k 0
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The strict diagram of the proofs is the official rigidification.** -/
theorem nonempty_rigidify_iso (σ : CoherentFunctor (J × Fin 1) I) (d : I) :
    Nonempty ((diagram (σ.restrict (CategoryTheory.Prod.sectL J (0 : Fin 1))) d).rigidify ≅
      rigidifyObj σ ⋙ (evaluation I SSet).obj d) := by
  let F := σ.restrict (CategoryTheory.Prod.sectL J (0 : Fin 1))
  let L (j : J) : SSet := (F.restrict (CategoryOfElements.π (coyoneda.obj (op j)))).lim.obj d
  let T (j : J) : (diagram F d).rigidify.obj j ⟶ L j :=
    toLim F d (CategoryOfElements.π (coyoneda.obj (op j))) Sigma.snd fun _ _ f => f.2
  let r (j : J) : ((rigidifyObj σ).obj j).obj d ⟶ L j :=
    ((σ.restrict (underProj J j 0)).limRestrict (elementsToUnderZero j)).app d
  have i₁ (j : J) : IsIso (T j) := isIso_toLim _ F d
  have i₂ (j : J) : IsIso (r j) :=
    have := isIso_limRestrict (σ.restrict (underProj J j 0)) (elementsToUnderZero j)
      (underToElementsZero j) (underToElementsZero_comp j) rfl
    NatIso.isIso_app_of_isIso ((σ.restrict (underProj J j 0)).limRestrict (elementsToUnderZero j)) d
  refine ⟨NatIso.ofComponents (fun j => asIso (T j) ≪≫ (asIso (r j)).symm) fun {j j'} f => ?_⟩
  let l : L j ⟶ L j' := ((F.restrict (CategoryOfElements.π (coyoneda.obj (op j)))).limRestrict
    (CategoryOfElements.map (coyoneda.map f.op))).app d
  have e : (rigidifyObj σ ⋙ (evaluation I SSet).obj d).map f ≫ r j' = r j ≫ l := rfl
  have e' : (diagram F d).rigidify.map f ≫ T j' = T j ≫ l := rfl
  change (diagram F d).rigidify.map f ≫ T j' ≫ inv (r j') =
    (T j ≫ inv (r j)) ≫ (rigidifyObj σ ⋙ (evaluation I SSet).obj d).map f
  rw [← Category.assoc, IsIso.comp_inv_eq, Category.assoc, e, e', Category.assoc,
    IsIso.inv_hom_id_assoc]

end Single

end Links5.Rigidification
