import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedSpace
import Canon.Lemmas.StringNet.LoopsRebase

/-!
# String nets on an extended surface and the first sides of the ordinary 2-cells

The string-net space `StringNet.extendedClosedSpace` of an extended surface is written with a
first side `base f` of every face `f` of the cell decomposition. For an embedded disc this is
part of the surface: the marked point of the disc is the vertex where its first side starts.
For an ordinary 2-cell it is a choice, from which the legs of the vertex in the cell are read,
and this choice does not matter: for two choices of first sides that agree on the embedded
discs, the string-net spaces are isomorphic, by the isomorphism that turns the colour of the
vertex in every ordinary 2-cell around the vertex, as in `StringNet.rebase`.

## Main definitions and results

* `StringNet.discTurn`: the colour of the vertex in a 2-cell read from another first side;
  turned around the vertex in an ordinary 2-cell, unchanged in an embedded disc.
* `StringNet.discTurn_discCornerDress`: the vertex with loops, read from another first side.
* `StringNet.extendedRebase`, `StringNet.extendedRebase_mk`: the linear isomorphism between
  the spaces of coloured graphs for two choices of first sides of the ordinary 2-cells.
* `StringNet.map_extendedRebase_extendedCrossRelations`: it carries the relations at the
  vertices for the one choice onto those for the other.
* `StringNet.exists_extendedClosed_equiv_rebase`: the string-net spaces of the extended
  surface for the two choices are isomorphic.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The colour of the vertex in a 2-cell of an extended surface, read from the side `d` of the
cell, as a colour read from the side `d'`. In an ordinary 2-cell the colour is turned around
the vertex, by `StringNet.turnWalk`. In an embedded disc the first side is fixed by the marked
point, so that `d = d'`, and the colour is unchanged. -/
noncomputable def discTurn (A : D → C) {d d' : D} (h : M.face d = M.face d') :
    ∀ y : Option (Center C), (y ≠ none → d = d') →
      ((discSource y ⟶ listObj A (walk M d)) ≃ (discSource y ⟶ listObj A (walk M d')))
  | none, _ => turnWalk M A h
  | some y, hy =>
    { toFun := fun ψ => ψ ≫ eqToHom (congrArg (fun x => listObj A (walk M x))
        (hy (Option.some_ne_none y)))
      invFun := fun ψ => ψ ≫ eqToHom (congrArg (fun x => listObj A (walk M x))
        (hy (Option.some_ne_none y)).symm)
      left_inv := fun ψ => by simp
      right_inv := fun ψ => by simp }

variable {M}

/-- Reading the colour of a vertex from another first side is natural in the legs. -/
theorem discTurn_comp_listMap {A B : D → C} (g : ∀ d, A d ⟶ B d) {d d' : D}
    (h : M.face d = M.face d') (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ : discSource y ⟶ listObj A (walk M d)) :
    discTurn M B h y hy (ψ ≫ listMap g (walk M d)) =
      discTurn M A h y hy ψ ≫ listMap g (walk M d') := by
  cases y with
  | none => exact turnWalk_comp_listMap g h ψ
  | some y =>
    obtain rfl := hy (Option.some_ne_none y)
    change (ψ ≫ listMap g (walk M d)) ≫ eqToHom _ = (ψ ≫ eqToHom _) ≫ listMap g (walk M d)
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]

/-- Reading the colour of a vertex back from the first side is natural in the legs. -/
theorem discTurn_symm_comp_listMap {A B : D → C} (g : ∀ d, A d ⟶ B d) {d d' : D}
    (h : M.face d = M.face d') (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ : discSource y ⟶ listObj A (walk M d')) :
    (discTurn M B h y hy).symm (ψ ≫ listMap g (walk M d')) =
      (discTurn M A h y hy).symm ψ ≫ listMap g (walk M d) := by
  rw [Equiv.symm_apply_eq, discTurn_comp_listMap, Equiv.apply_symm_apply]

variable {o : Orientation M}

/-- **The vertex with loops, read from another first side, is the vertex read from that side
with loops.** In an ordinary 2-cell both are turned around the vertex; in an embedded disc the
first side, and with it the marked point whose loop crosses the strand from the marked point,
is the same. -/
theorem discTurn_discCornerDress {base base' : F → D} (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (h : M.face (base f) = M.face (base' f)) (y : Option (Center C))
    (hy : y ≠ none → base f = base' f) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    discTurn M (fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) h
        y hy (discCornerDress o base a κ X f y ψ) =
      discCornerDress o base' a κ X f y (discTurn M (leg M o X) h y hy ψ) := by
  cases y with
  | none => exact turnWalk_cornerDress o a κ X f h ψ
  | some y =>
    have key : ∀ (d d' : D) (e : d = d') (ψ : y.1 ⟶ listObj (leg M o X) (walk M d)),
        crossClose (y.2.β ((a (M.vert d))ᘁ)).hom (pivotalCoevaluation (a (M.vert d)))
            (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert d))
                (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d))) ≫
              ε_ (a (M.vert d)) ((a (M.vert d))ᘁ))
            (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
              (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
              (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d) d) ψ ≫
          eqToHom (congrArg (fun x => listObj (fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗
            a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M x)) e) =
        crossClose (y.2.β ((a (M.vert d'))ᘁ)).hom (pivotalCoevaluation (a (M.vert d')))
            (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert d'))
                (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d'))) ≫
              ε_ (a (M.vert d')) ((a (M.vert d'))ᘁ))
            (thread (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
              (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
              (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d') d')
            (ψ ≫ eqToHom (congrArg (fun x => listObj (leg M o X) (walk M x)) e)) := by
      intro d d' e ψ
      subst e
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact key (base f) (base' f) (hy (Option.some_ne_none y)) ψ

end Turn

section TurnLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

omit [Linear k C] [MonoidalLinear k C] in
/-- Reading the colour of a vertex from another first side is additive. -/
theorem discTurn_add (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ ψ' : discSource y ⟶ listObj A (walk M d)) :
    discTurn M A h y hy (ψ + ψ') = discTurn M A h y hy ψ + discTurn M A h y hy ψ' := by
  cases y with
  | none => exact turnList_add A _ _ _ _ ψ ψ'
  | some y => exact Preadditive.add_comp _ _ _ ψ ψ' _

/-- Reading the colour of a vertex from another first side is homogeneous. -/
theorem discTurn_smul (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d') (c : k)
    (ψ : discSource y ⟶ listObj A (walk M d)) :
    discTurn M A h y hy (c • ψ) = c • discTurn M A h y hy ψ := by
  cases y with
  | none => exact turnList_smul A _ _ _ _ c ψ
  | some y => exact Linear.smul_comp _ _ _ c ψ _

omit [Linear k C] [MonoidalLinear k C] in
/-- Reading the colour of a vertex back from the first side is additive. -/
theorem discTurn_symm_add (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d')
    (ψ ψ' : discSource y ⟶ listObj A (walk M d')) :
    (discTurn M A h y hy).symm (ψ + ψ') =
      (discTurn M A h y hy).symm ψ + (discTurn M A h y hy).symm ψ' := by
  rw [Equiv.symm_apply_eq, discTurn_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Reading the colour of a vertex back from the first side is homogeneous. -/
theorem discTurn_symm_smul (A : D → C) {d d' : D} (h : M.face d = M.face d')
    (y : Option (Center C)) (hy : y ≠ none → d = d') (c : k)
    (ψ : discSource y ⟶ listObj A (walk M d')) :
    (discTurn M A h y hy).symm (c • ψ) = c • (discTurn M A h y hy).symm ψ := by
  rw [Equiv.symm_apply_eq, discTurn_smul, Equiv.apply_symm_apply]

end TurnLinear

section Rebase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : F → D} {Y : F → Option (Center C)}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The linear map between the spaces of coloured graphs of an extended surface for two
choices of first sides of the faces that applies to the colour of the vertex in every face `f`
a map `τ A f` of vertex colours, when these maps are additive, homogeneous and natural in the
legs `A`. -/
noncomputable def extendedMapOfVertexMaps
    (τ : ∀ (A : D → C) (f : F), (discSource (Y f) ⟶ listObj A (walk M (base f))) →
      (discSource (Y f) ⟶ listObj A (walk M (base' f))))
    (hadd : ∀ A f ψ ψ', τ A f (ψ + ψ') = τ A f ψ + τ A f ψ')
    (hsmul : ∀ A f (c : k) ψ, τ A f (c • ψ) = c • τ A f ψ)
    (hnat : ∀ (A B : D → C) (g : ∀ d, A d ⟶ B d) (f : F)
      (ψ : discSource (Y f) ⟶ listObj A (walk M (base f))),
      τ B f (ψ ≫ listMap g (walk M (base f))) = τ A f ψ ≫ listMap g (walk M (base' f))) :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base' Y :=
  extendedLift (fun X ψ => extendedMk k M o base' Y X fun f => τ (leg M o X) f (ψ f))
    (fun X ψ ψ₁ ψ₂ f h hf => extendedMk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩) (by rw [hf, hadd]))
    (fun X ψ ψ₁ f c h hf => extendedMk_smul f c (fun f' hf' => by rw [h f' hf'])
      (by rw [hf, hsmul]))
    (fun X X' g ψ => by
      have key := extendedMk_slide (k := k) (o := o) (base := base') (Y := Y) g
        (fun f => τ _ f (ψ f))
      simp only [hnat]
      exact key)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The value of the map on the class of a coloured graph. -/
theorem extendedMapOfVertexMaps_mk
    (τ : ∀ (A : D → C) (f : F), (discSource (Y f) ⟶ listObj A (walk M (base f))) →
      (discSource (Y f) ⟶ listObj A (walk M (base' f))))
    (hadd : ∀ A f ψ ψ', τ A f (ψ + ψ') = τ A f ψ + τ A f ψ')
    (hsmul : ∀ A f (c : k) ψ, τ A f (c • ψ) = c • τ A f ψ)
    (hnat : ∀ (A B : D → C) (g : ∀ d, A d ⟶ B d) (f : F)
      (ψ : discSource (Y f) ⟶ listObj A (walk M (base f))),
      τ B f (ψ ≫ listMap g (walk M (base f))) = τ A f ψ ≫ listMap g (walk M (base' f)))
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMapOfVertexMaps k o τ hadd hsmul hnat (extendedMk k M o base Y X ψ) =
      extendedMk k M o base' Y X fun f => τ (leg M o X) f (ψ f) :=
  extendedLift_mk _ _ _ _ X ψ

variable (h : ∀ f, M.face (base f) = M.face (base' f))
  (hY : ∀ f, Y f ≠ none → base f = base' f)

/-- The linear map between the spaces of coloured graphs of an extended surface for two
choices of first sides of the ordinary 2-cells that turns the colour of the vertex in every
ordinary 2-cell around the vertex. -/
noncomputable def extendedRebaseHom :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o base' Y :=
  extendedMapOfVertexMaps k o (fun A f => discTurn M A (h f) (Y f) (hY f))
    (fun A f ψ ψ' => discTurn_add A (h f) (Y f) (hY f) ψ ψ')
    (fun A f c ψ => discTurn_smul A (h f) (Y f) (hY f) c ψ)
    (fun _ _ g f ψ => discTurn_comp_listMap g (h f) (Y f) (hY f) ψ)

/-- The linear map between the spaces of coloured graphs of an extended surface for two
choices of first sides of the ordinary 2-cells that turns the colour of the vertex in every
ordinary 2-cell back. -/
noncomputable def extendedRebaseInv :
    extendedSpace k C M o base' Y →ₗ[k] extendedSpace k C M o base Y :=
  extendedMapOfVertexMaps k o (fun A f => (discTurn M A (h f) (Y f) (hY f)).symm)
    (fun A f ψ ψ' => discTurn_symm_add A (h f) (Y f) (hY f) ψ ψ')
    (fun A f c ψ => discTurn_symm_smul A (h f) (Y f) (hY f) c ψ)
    (fun _ _ g f ψ => discTurn_symm_comp_listMap g (h f) (Y f) (hY f) ψ)

/-- The value of the turning map on the class of a coloured graph. -/
theorem extendedRebaseHom_mk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedRebaseHom k o h hY (extendedMk k M o base Y X ψ) =
      extendedMk k M o base' Y X fun f => discTurn M (leg M o X) (h f) (Y f) (hY f) (ψ f) :=
  extendedMapOfVertexMaps_mk k o _ _ _ _ X ψ

/-- The value of the map that turns back on the class of a coloured graph. -/
theorem extendedRebaseInv_mk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base' X f) :
    extendedRebaseInv k o h hY (extendedMk k M o base' Y X ψ) =
      extendedMk k M o base Y X fun f =>
        (discTurn M (leg M o X) (h f) (Y f) (hY f)).symm (ψ f) :=
  extendedMapOfVertexMaps_mk k o _ _ _ _ X ψ

/-- **The space of coloured graphs of an extended surface does not depend on the first sides of
the ordinary 2-cells.** For two choices `base`, `base'` of first sides of the faces that agree
on the embedded discs, the spaces of coloured graphs are isomorphic, by the isomorphism that
turns the colour of the vertex in every ordinary 2-cell `f` around the vertex, from the side
`base f` to the side `base' f`. -/
noncomputable def extendedRebase :
    extendedSpace k C M o base Y ≃ₗ[k] extendedSpace k C M o base' Y :=
  LinearEquiv.ofLinearMap (extendedRebaseHom k o h hY) (extendedRebaseInv k o h hY)
    (extendedHom_ext fun X ψ => by
      rw [LinearMap.comp_apply, extendedRebaseInv_mk, extendedRebaseHom_mk, LinearMap.id_apply]
      simp only [Equiv.apply_symm_apply])
    (extendedHom_ext fun X ψ => by
      rw [LinearMap.comp_apply, extendedRebaseHom_mk, extendedRebaseInv_mk, LinearMap.id_apply]
      simp only [Equiv.symm_apply_apply])

/-- The isomorphism between the spaces of coloured graphs of an extended surface for two
choices of first sides of the ordinary 2-cells sends the class of a coloured graph to the
class of the graph with the same colours of the strands, the colour of the vertex in every
ordinary 2-cell turned around the vertex, and the same vertices in the embedded discs. -/
theorem extendedRebase_mk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedRebase k o h hY (extendedMk k M o base Y X ψ) =
      extendedMk k M o base' Y X fun f => discTurn M (leg M o X) (h f) (Y f) (hY f) (ψ f) :=
  extendedRebaseHom_mk k o h hY X ψ

/-- The identification of the spaces of coloured graphs of an extended surface for two choices
of first sides of the ordinary 2-cells sends a relation that lets a strand cross a vertex, or
a marked point, to the relation for the graph with the turned vertices. -/
theorem extendedRebase_crossRelation (A : C) (G : ExtendedGraph C M o base Y) (d₀ : D)
    (φ : ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
      ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀) :
    extendedRebase k o h hY
        (extendedMk k M o base Y (loopColour o (loopAt (M.vert d₀) A) G.1) (fun f =>
            discCornerDress o base (loopAt (M.vert d₀) A)
                (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
                G.1 f (Y f) (G.2 f) ≫
              listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base f)) ≫
              listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base f))) -
          extendedMk k M o base Y G.1 fun f =>
            G.2 f ≫ listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base f))) =
      extendedMk k M o base' Y (loopColour o (loopAt (M.vert d₀) A) G.1) (fun f =>
          discCornerDress o base' (loopAt (M.vert d₀) A)
              (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
              G.1 f (Y f) (discTurn M (leg M o G.1) (h f) (Y f) (hY f) (G.2 f)) ≫
            listMap (couponAt o (loopAt (M.vert d₀) A) G.1 d₀ φ) (walk M (base' f)) ≫
            listMap (loopConv o (loopAt (M.vert d₀) A) G.1) (walk M (base' f))) -
        extendedMk k M o base' Y G.1 fun f =>
          discTurn M (leg M o G.1) (h f) (Y f) (hY f) (G.2 f) ≫
            listMap (legAt o G.1 d₀ (traceLeft _ _ φ)) (walk M (base' f)) := by
  rw [map_sub, extendedRebase_mk, extendedRebase_mk]
  congr 2
  · funext f
    rw [← listMap_comp, ← listMap_comp, discTurn_comp_listMap, discTurn_discCornerDress]
  · funext f
    rw [discTurn_comp_listMap]

/-- **The relations that fill the vertices of an extended surface in do not depend on the
first sides of the ordinary 2-cells**: the identification of the spaces of coloured graphs for
two choices of first sides that agree on the embedded discs carries the relations for the one
onto the relations for the other. -/
theorem map_extendedRebase_extendedCrossRelations :
    (extendedCrossRelations k C M o base Y).map (extendedRebase k o h hY).toLinearMap =
      extendedCrossRelations k C M o base' Y := by
  rw [extendedCrossRelations_eq_span, extendedCrossRelations_eq_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨A, G, d₀, φ, hd₀, rfl⟩
    unfold loopContraction
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, extendedRebase_crossRelation]
    exact Submodule.subset_span ⟨A,
      ⟨G.1, fun f => discTurn M (leg M o G.1) (h f) (Y f) (hY f) (G.2 f)⟩, d₀, φ,
      mem_walk_base_of_mem_walk_base h hd₀, rfl⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨A, G, d₀, φ, hd₀, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨A,
      ⟨G.1, fun f => (discTurn M (leg M o G.1) (h f) (Y f) (hY f)).symm (G.2 f)⟩, d₀, φ,
      mem_walk_base_of_mem_walk_base (fun f => (h f).symm) hd₀, rfl⟩, ?_⟩
    unfold loopContraction
    change extendedRebase k o h hY _ = _
    rw [extendedRebase_crossRelation]
    simp only [Equiv.apply_symm_apply]

/-- **The string-net space of an extended surface does not depend on the first sides of the
ordinary 2-cells.** For two choices `base`, `base'` of first sides of the faces that agree on
the embedded discs, where the first side is given by the marked point, the string-net spaces
of the extended surface are isomorphic, by an isomorphism that carries the class of a coloured
graph to the class of the graph with the same colours of the strands, the colour of the vertex
in every ordinary 2-cell turned around the vertex, and the same vertices in the embedded
discs. -/
theorem exists_extendedClosed_equiv_rebase :
    ∃ T : (extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) ≃ₗ[k]
        extendedSpace k C M o base' Y ⧸ extendedCrossRelations k C M o base' Y,
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
        T (Submodule.Quotient.mk (extendedMk k M o base Y X ψ)) =
          Submodule.Quotient.mk (extendedMk k M o base' Y X fun f =>
            discTurn M (leg M o X) (h f) (Y f) (hY f) (ψ f)) :=
  ⟨Submodule.Quotient.equiv _ _ (extendedRebase k o h hY)
      (map_extendedRebase_extendedCrossRelations k o h hY),
    fun X ψ => congrArg Submodule.Quotient.mk (extendedRebase_mk k o h hY X ψ)⟩

end Rebase

end StringNet
