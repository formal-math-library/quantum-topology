import Canon.Lemmas.StringNet.ExtendedCrossSpan
import Canon.Lemmas.StringNet.ExtendedFunctorial
import Canon.Lemmas.StringNet.LoopsReorient

/-!
# String nets on an extended surface for another orientation of the edges

The string-net space `StringNet.extendedClosedSpace` of an extended surface is written, like
the string-net space of a closed surface, with an orientation of the edges of the cell
decomposition: the strand across an edge is directed from the left to the right of the
positive dart. The choice does not matter. A coloured graph for the orientation `o` is a graph
for another orientation `o'` once the colour of every strand on whose edge the two orientations
differ is replaced by its dual, as in `StringNet.reorient`; the strands from the marked points
are not touched. This identification carries the relations that fill the vertices in, those at
the marked points included, onto the same relations for the other orientation.

## Main definitions and results

* `StringNet.crossClose_natural_leg`, `StringNet.discCornerDress_natural_leg`: a strand laid
  around a vertex is natural in the legs of the vertex.
* `StringNet.extendedReorient`, `StringNet.extendedReorient_mk`: the linear isomorphism between
  the spaces of coloured graphs for two orientations, and its value on the class of a graph.
* `StringNet.map_extendedReorient_extendedCrossRelations`: the relations at the vertices for the
  one orientation are carried onto those for the other.
* `StringNet.exists_extendedClosed_equiv_reorient`: the string-net spaces of the extended
  surface for two orientations are isomorphic, by an isomorphism that re-reads the class of
  every coloured graph.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Cross

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A strand laid around a vertex is natural in the legs of the vertex: a morphism `u` of the
legs that the strand passes through as `u'` may be applied before or after the strand is laid
around the vertex. -/
theorem crossClose_natural_leg {P H W W' L L' P' Q : C} (c : H ⊗ P ⟶ P ⊗ H) (cl : 𝟙_ C ⟶ P ⊗ Q)
    (ev : P' ⊗ Q ⟶ 𝟙_ C) {t : P ⊗ W ⟶ L ⊗ P'} {t' : P ⊗ W' ⟶ L' ⊗ P'} {u : W ⟶ W'}
    {u' : L ⟶ L'} (h : P ◁ u ≫ t' = t ≫ u' ▷ P') (ψ : H ⟶ W) :
    crossClose c cl ev t' (ψ ≫ u) = crossClose c cl ev t ψ ≫ u' := by
  have hT : c ≫ P ◁ (ψ ≫ u) ≫ t' = (c ≫ P ◁ ψ ≫ t) ≫ u' ▷ P' := by
    rw [whiskerLeft_comp, Category.assoc, h, Category.assoc, Category.assoc]
  unfold crossClose
  rw [hT, comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

end Cross

section Dress

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  (base : F → D)

/-- The vertex of a face with loops added around the vertices of the map is natural in the
legs of the vertex, for an ordinary 2-cell and for an embedded disc alike: a family of
morphisms of the legs, for two orientations of the edges and two colourings of the strands,
may be applied before or after the loops are added. -/
theorem discCornerDress_natural_leg (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X X' : E → C) (u : ∀ d : D, leg M o X d ⟶ leg M o' X' d) (f : F)
    (y : Option (Center C)) (ψ : discSource y ⟶ boundaryWord M o base X f) :
    discCornerDress o' base a κ X' f y (ψ ≫ listMap u (walk M (base f))) =
      discCornerDress o base a κ X f y ψ ≫
        listMap (fun d => ((a (M.vert d))ᘁ ◁ u d) ▷ a (M.vert ((M.rot⁻¹ * M.flip) d)))
          (walk M (base f)) := by
  rw [discCornerDress_eq_crossClose, discCornerDress_eq_crossClose]
  exact crossClose_natural_leg _ _ _
    (thread_natural_leg (A := leg M o X) (B := leg M o' X') (P := fun d => (a (M.vert d))ᘁ)
      (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ u _ (base f)) ψ

end Dress

section Space

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o o' : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

variable {M} in
omit [PivotalCategoryB C] in
/-- The class of a coloured graph of an extended surface does not change when the colours of
the strands are replaced by isomorphic ones and the isomorphisms are absorbed in the
vertices. -/
theorem extendedMk_comp_signedHom {X X' : E → C} (g : ∀ e, X e ≅ X' e)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedMk k M o base Y X ψ =
      extendedMk k M o base Y X' (fun f => ψ f ≫
        listMap (fun d => signedHom (o.1 d) (g (M.edge d))) (walk M (base f))) := by
  have h := extendedMk_slide (k := k) (M := M) (o := o) (base := base) (Y := Y)
    (fun e => (g e).hom)
    (fun f => ψ f ≫ listMap (fun d => signedToMixedIso (o.1 d) (g (M.edge d))) (walk M (base f)))
  simp only [Category.assoc, ← listMap_comp, signedToMixedIso_comp_toSource,
    signedToMixedIso_comp_toTarget, listMap_id, Category.comp_id] at h
  exact h

/-- The linear map between the spaces of coloured graphs of an extended surface for two
orientations of the edges that reads a coloured graph as a graph for the other orientation. -/
noncomputable def extendedReorientMap :
    extendedSpace k C M o base Y →ₗ[k] extendedSpace k C M o' base Y :=
  extendedLift
    (fun X ψ => extendedMk k M o' base Y (reverseColour M o o' X) fun f =>
      ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)))
    (fun X ψ ψ₁ ψ₂ f h hf => extendedMk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩)
      (by rw [hf, Preadditive.add_comp]))
    (fun X ψ ψ₁ f c h hf => extendedMk_smul f c (fun f' hf' => by rw [h f' hf'])
      (by rw [hf, Linear.smul_comp]))
    (fun X X' g ψ => by
      have s1 := extendedMk_slide (k := k) (M := M) (o := o') (base := base) (Y := Y)
        (fun e => midHom₁ (agree M o o' e) (g e))
        (fun f => ψ f ≫ listMap (fun d => midIn₁ (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
          (beq_eq_agree M o o' d) (g (M.edge d))) (walk M (base f)))
      have s2 := extendedMk_slide (k := k) (M := M) (o := o') (base := base) (Y := Y)
        (fun e => midHom₂ (agree M o o' e) (g e))
        (fun f => ψ f ≫ listMap (fun d => midIn₂ (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
          (beq_eq_agree M o o' d) (g (M.edge d))) (walk M (base f)))
      simp only [Category.assoc, ← listMap_comp, midIn₁_comp_toSource, midIn₁_comp_toTarget,
        midIn₂_comp_toSource] at s1 s2
      simp only [Category.assoc, ← listMap_comp]
      exact s1.trans s2.symm)

/-- The value of the map between the spaces of coloured graphs of an extended surface for two
orientations on the class of a coloured graph. -/
theorem extendedReorientMap_mk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedReorientMap k M o o' base Y (extendedMk k M o base Y X ψ) =
      extendedMk k M o' base Y (reverseColour M o o' X) fun f =>
        ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)) :=
  extendedLift_mk ..

/-- Reading a coloured graph of an extended surface for another orientation of the edges and
back gives the graph. -/
theorem extendedReorientMap_comp_extendedReorientMap :
    extendedReorientMap k (C := C) M o' o base Y ∘ₗ extendedReorientMap k M o o' base Y =
      LinearMap.id := by
  refine extendedHom_ext fun X ψ => ?_
  rw [LinearMap.comp_apply, extendedReorientMap_mk, extendedReorientMap_mk, LinearMap.id_apply,
    extendedMk_comp_signedHom (k := k) o base Y (fun e => reverseReverseIso (agree M o o' e)
      (agree M o' o e) (agree_comm M o o' e) (X e)) ψ]
  congr 1
  funext f
  rw [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  exact reverseLeg_reverseLeg (o.1 d) (o'.1 d) (agree M o o' (M.edge d))
    (agree M o' o (M.edge d)) (beq_eq_agree M o o' d) (beq_eq_agree M o' o d)
    (agree_comm M o o' (M.edge d)) (X (M.edge d))

/-- **The space of coloured graphs of an extended surface does not depend on the orientation
of the edges.** The linear isomorphism between the spaces for two orientations reads a
coloured graph as a graph for the other orientation. -/
noncomputable def extendedReorient :
    extendedSpace k C M o base Y ≃ₗ[k] extendedSpace k C M o' base Y :=
  LinearEquiv.ofLinearMap (extendedReorientMap k M o o' base Y)
    (extendedReorientMap k M o' o base Y)
    (extendedReorientMap_comp_extendedReorientMap k M o' o base Y)
    (extendedReorientMap_comp_extendedReorientMap k M o o' base Y)

/-- The isomorphism between the spaces of coloured graphs of an extended surface for two
orientations of the edges maps the class of a coloured graph to the class of the graph with
the dual colours on the strands on whose edges the orientations differ, and the same vertices,
re-read. -/
theorem extendedReorient_mk (X : E → C)
    (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f) :
    extendedReorient k M o o' base Y (extendedMk k M o base Y X ψ) =
      extendedMk k M o' base Y (reverseColour M o o' X) fun f =>
        ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f)) :=
  extendedReorientMap_mk k M o o' base Y X ψ

end Space

section Closed

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)
  (base : F → D) (Y : F → Option (Center C))

/-- **A coloured graph of an extended surface with loops joined to its strands, read for
another orientation of the edges**, is the graph read for the other orientation with the same
loops, joined to its strands by the same endomorphisms, re-read. The loop around a marked point
crosses the strand from the marked point for both orientations. -/
theorem extendedReorient_coupon (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    extendedReorient k M o o' base Y (extendedMk k M o base Y (loopColour o a X) fun f =>
        discCornerDress o base a κ X f (Y f) (ψ f) ≫ listMap Θ (walk M (base f)) ≫
          listMap (loopConv o a X) (walk M (base f))) =
      extendedMk k M o' base Y (loopColour o' a (reverseColour M o o' X)) fun f =>
        discCornerDress o' base a κ (reverseColour M o o' X) f (Y f)
            (ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))) ≫
          listMap (fun d => ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).inv) ▷
              a (M.vert ((M.rot⁻¹ * M.flip) d)) ≫ Θ d ≫
            ((a (M.vert d))ᘁ ◁ (reverseLegIso M o o' X d).hom) ▷
              a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base f)) ≫
          listMap (loopConv o' a (reverseColour M o o' X)) (walk M (base f)) := by
  rw [extendedReorient_mk,
    extendedMk_comp_signedHom (k := k) o' base Y (loopColourReverse o o' a X)]
  congr 1
  funext f
  rw [discCornerDress_natural_leg o o' base a κ X (reverseColour M o o' X)
    (fun d => (reverseLegIso M o o' X d).hom) f (Y f) (ψ f)]
  simp only [Category.assoc, ← listMap_comp]
  congr 2
  funext d
  rw [loopConv_comp_reverseLegIso, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- The isomorphism between the spaces of coloured graphs of an extended surface for two
orientations of the edges maps a relation that lets a strand cross a vertex, or a marked
point, to such a relation. -/
theorem extendedReorient_mem_extendedCrossRelations {x : extendedSpace k C M o base Y}
    (hx : x ∈ extendedCrossRelations k C M o base Y) :
    extendedReorient k M o o' base Y x ∈ extendedCrossRelations k C M o' base Y := by
  have hle : extendedCrossRelations k C M o base Y ≤
      (extendedCrossRelations k C M o' base Y).comap
        (extendedReorient k M o o' base Y).toLinearMap := by
    rw [extendedCrossRelations_eq_span k C M o base Y]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨A, ⟨X, ψ⟩, d₀, φ, hd₀, rfl⟩
    change extendedReorient k M o o' base Y _ ∈ extendedCrossRelations k C M o' base Y
    rw [loopContraction, map_sub, extendedReorient_coupon, extendedReorient_mk]
    have hgen : extendedMk k M o' base Y
          (loopColour o' (loopAt (M.vert d₀) A) (reverseColour M o o' X)) (fun f =>
            discCornerDress o' base (loopAt (M.vert d₀) A)
                (fun d => η_ (loopAt (M.vert d₀) A (M.vert ((M.rot⁻¹ * M.flip) d))) _)
                (reverseColour M o o' X) f (Y f)
                (ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))) ≫
              listMap (couponAt o' (loopAt (M.vert d₀) A) (reverseColour M o o' X) d₀
                ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).inv ≫ φ ≫
                  (loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).hom))
                (walk M (base f)) ≫
              listMap (loopConv o' (loopAt (M.vert d₀) A) (reverseColour M o o' X))
                (walk M (base f))) -
        extendedMk k M o' base Y (reverseColour M o o' X) (fun f =>
          (ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))) ≫
            listMap (legAt o' (reverseColour M o o' X) d₀ (traceLeft _ _
              ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).inv ≫ φ ≫
                (loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).hom)))
              (walk M (base f))) ∈ extendedCrossRelations k C M o' base Y :=
      loopContraction_mem_extendedCrossRelations k C M o' base Y A ⟨reverseColour M o o' X, fun f => ψ f ≫
        listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))⟩ d₀
        ((loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).inv ≫ φ ≫
          (loopAt (M.vert d₀) A (M.vert d₀))ᘁ ◁ (reverseLegIso M o o' X d₀).hom) hd₀
    rw [traceLeft_whiskerLeft_comp] at hgen
    convert hgen using 2
    · congr 1
      funext f
      congr 3
      funext d
      exact reverseLegIso_conj_couponAt o o' (loopAt (M.vert d₀) A) X d₀ φ d
    · congr 1
      funext f
      rw [Category.assoc, Category.assoc, ← listMap_comp, ← listMap_comp]
      congr 2
      funext d
      exact legAt_comp_reverseLegIso o o' X d₀ _ d
  exact hle hx

/-- **The relations that fill the vertices of an extended surface in do not depend on the
orientation of the edges**: the isomorphism between the spaces of coloured graphs for two
orientations carries the relations for the one onto the relations for the other. -/
theorem map_extendedReorient_extendedCrossRelations :
    (extendedCrossRelations k C M o base Y).map (extendedReorient k M o o' base Y).toLinearMap =
      extendedCrossRelations k C M o' base Y := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact extendedReorient_mem_extendedCrossRelations o o' base Y hx
  · refine ⟨extendedReorient k M o' o base Y x,
      extendedReorient_mem_extendedCrossRelations o' o base Y hx, ?_⟩
    exact (extendedReorient k M o o' base Y).apply_symm_apply x

/-- **The string-net space of an extended surface does not depend on the orientation of the
edges.** For two orientations `o`, `o'` of the edges of the cell decomposition, the string-net
spaces of the extended surface are isomorphic, by an isomorphism that carries the class of a
coloured graph to the class of the graph with the dual colours on the strands on whose edges
the orientations differ, and the same vertices, re-read. -/
theorem exists_extendedClosed_equiv_reorient :
    ∃ T : (extendedSpace k C M o base Y ⧸ extendedCrossRelations k C M o base Y) ≃ₗ[k]
        extendedSpace k C M o' base Y ⧸ extendedCrossRelations k C M o' base Y,
      ∀ (X : E → C) (ψ : ∀ f : F, discSource (Y f) ⟶ boundaryWord M o base X f),
        T (Submodule.Quotient.mk (extendedMk k M o base Y X ψ)) =
          Submodule.Quotient.mk (extendedMk k M o' base Y (reverseColour M o o' X) fun f =>
            ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base f))) :=
  ⟨Submodule.Quotient.equiv _ _ (extendedReorient k M o o' base Y)
      (map_extendedReorient_extendedCrossRelations o o' base Y),
    fun X ψ => congrArg Submodule.Quotient.mk (extendedReorient_mk k M o o' base Y X ψ)⟩

end Closed

end StringNet
