/-
The string-net space of a cell decomposition does not depend on the first sides of the faces.
-/
import Canon.Lemmas.Pivotal.Turn
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.LoopStrandSlide

/-!
# Independence of the first sides of the faces

The string-net space `StringNet.space` of a cell decomposition is defined with a first side
`base f` of every face `f`, from which the legs of the vertex in `f` are read. This file shows
that another choice of first sides gives an isomorphic space, by the isomorphism that turns the
colour of every vertex around the vertex.

## Main results

* `StringNet.turnEquiv`: in a pivotal category, the morphisms `𝟙 ⟶ A ⊗ W` correspond to the
  morphisms `𝟙 ⟶ W ⊗ A`: the factor `A` is turned around to the end.
* `StringNet.rebase`: the isomorphism between the string-net spaces for two choices of first
  sides of the faces.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Turn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Turning the first factor of a morphism out of the unit object around to the end: the
morphisms `𝟙 ⟶ A ⊗ W` correspond to the morphisms `𝟙 ⟶ W ⊗ A`. The strand `A` is bent down on
the left by the evaluation of `A` and comes back up on the right by the coevaluation of a
pivotal category. -/
noncomputable def turnEquiv (A W : C) : (𝟙_ C ⟶ A ⊗ W) ≃ (𝟙_ C ⟶ W ⊗ A) :=
  (tensorLeftHomEquiv (𝟙_ C) A (Aᘁ : C) W).symm.trans
    ((Iso.homCongr (ρ_ (Aᘁ : C) ≪≫ (λ_ (Aᘁ : C)).symm) (Iso.refl W)).trans
      (@tensorRightHomEquiv C _ _ (𝟙_ C) (Aᘁ : C) A W
        (exactPairingCongrRight (PivotalCategoryB.pivotalIso A))))

/-- The turned morphism: the coevaluation of a pivotal category, with the strand `Aᘁ` followed
by the morphism `Aᘁ ⟶ W` that corresponds to `ψ`. -/
theorem turnEquiv_apply (A W : C) (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W ψ = pivotalCoevaluation A ≫ Pivotal.bendLeft A (Aᘁ : C) ψ ▷ A := by
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ pivotalCoevaluation A ≫ (α_ (𝟙_ C) (Aᘁ : C) A).inv ≫
    (((ρ_ (Aᘁ : C)) ≪≫ (λ_ (Aᘁ : C)).symm).inv ≫ ((Aᘁ : C) ◁ ψ ≫ (α_ (Aᘁ : C) A W).inv ≫
      ε_ A (Aᘁ : C) ▷ W ≫ (λ_ W).hom) ≫ (Iso.refl W).hom) ▷ A =
    pivotalCoevaluation A ≫ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ ψ ≫ (α_ (Aᘁ : C) A W).inv ≫
      ε_ A (Aᘁ : C) ▷ W ≫ (λ_ W).hom) ▷ A
  simp only [Iso.trans_inv, Iso.symm_inv, Iso.refl_hom, Category.comp_id]
  monoidal

/-- Turning is natural in the two factors. -/
theorem turnEquiv_comp_tensorHom {A A' W W' : C} (ψ : 𝟙_ C ⟶ A ⊗ W) (a : A ⟶ A')
    (g : W ⟶ W') : turnEquiv A' W' (ψ ≫ (a ⊗ₘ g)) = turnEquiv A W ψ ≫ (g ⊗ₘ a) := by
  rw [turnEquiv_apply, turnEquiv_apply, tensorHom_def, ← Category.assoc ψ,
    Pivotal.bendLeft_comp_whiskerLeft, Pivotal.bendLeft_comp_whiskerRight (V' := (Aᘁ : C))]
  change pivotalCoevaluation A' ≫ ((aᘁ ≫ Pivotal.bendLeft A (Aᘁ : C) ψ) ≫ g) ▷ A' = _
  rw [comp_whiskerRight, comp_whiskerRight, ← Category.assoc, ← Category.assoc,
    pivotalCoevaluation_dinatural a, Category.assoc, Category.assoc, Category.assoc,
    whisker_exchange_assoc, tensorHom_def']

end Turn

section TurnLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [Linear k C] [MonoidalLinear k C] in
/-- Turning is additive. -/
theorem turnEquiv_add (A W : C) (ψ ψ' : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W (ψ + ψ') = turnEquiv A W ψ + turnEquiv A W ψ' := by
  simp only [turnEquiv_apply, Pivotal.bendLeft, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight]

/-- Turning is homogeneous. -/
theorem turnEquiv_smul (A W : C) (c : k) (ψ : 𝟙_ C ⟶ A ⊗ W) :
    turnEquiv A W (c • ψ) = c • turnEquiv A W ψ := by
  simp only [turnEquiv_apply, Pivotal.bendLeft, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, MonoidalLinear.smul_whiskerRight]

end TurnLinear

section TurnList

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t}

/-- Turning the first legs of a vertex around the vertex to the end: for a list `K` of legs
that is the list `L₁` followed by the list `L₂`, the colours of a vertex with the legs `K`
correspond to the colours of a vertex with the legs `L₂` followed by `L₁`. -/
noncomputable def turnList (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) : (𝟙_ C ⟶ listObj A K) ≃ (𝟙_ C ⟶ listObj A K') :=
  (Iso.homCongr (Iso.refl (𝟙_ C)) (castIso A e₁ ≪≫ appIso A L₁ L₂)).trans
    ((turnEquiv (listObj A L₁) (listObj A L₂)).trans
      (Iso.homCongr (Iso.refl (𝟙_ C)) ((appIso A L₂ L₁).symm ≪≫ (castIso A e₂).symm)))

/-- Turning the first legs of a vertex is natural in the legs. -/
theorem turnList_comp_listMap {A B : ι → C} (g : ∀ x, A x ⟶ B x) {K K' : List ι}
    (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList B L₁ L₂ e₁ e₂ (ψ ≫ listMap g K) = turnList A L₁ L₂ e₁ e₂ ψ ≫ listMap g K' := by
  subst e₁ e₂
  have h1 := listMap_append g L₁ L₂
  have h2 : (listMap g L₂ ⊗ₘ listMap g L₁) ≫ (appIso B L₂ L₁).inv =
      (appIso A L₂ L₁).inv ≫ listMap g (L₂ ++ L₁) := by
    rw [Iso.comp_inv_eq, Category.assoc, listMap_append, Iso.inv_hom_id_assoc]
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.trans_hom, castIso_refl, Iso.refl_hom, Iso.symm_hom, Iso.refl_symm, Category.comp_id,
    Category.assoc]
  rw [h1, ← Category.assoc ψ, turnEquiv_comp_tensorHom, Category.assoc, h2]

/-- Turning the legs back is natural in the legs. -/
theorem turnList_symm_comp_listMap {A B : ι → C} (g : ∀ x, A x ⟶ B x) {K K' : List ι}
    (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) (ψ : 𝟙_ C ⟶ listObj A K') :
    (turnList B L₁ L₂ e₁ e₂).symm (ψ ≫ listMap g K') =
      (turnList A L₁ L₂ e₁ e₂).symm ψ ≫ listMap g K := by
  rw [Equiv.symm_apply_eq, turnList_comp_listMap, Equiv.apply_symm_apply]

end TurnList

section TurnListLinear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {ι : Type t}

omit [Linear k C] [MonoidalLinear k C] in
/-- Turning the first legs of a vertex is additive. -/
theorem turnList_add (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (ψ ψ' : 𝟙_ C ⟶ listObj A K) :
    turnList A L₁ L₂ e₁ e₂ (ψ + ψ') = turnList A L₁ L₂ e₁ e₂ ψ + turnList A L₁ L₂ e₁ e₂ ψ' := by
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Preadditive.add_comp, turnEquiv_add]

/-- Turning the first legs of a vertex is homogeneous. -/
theorem turnList_smul (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (c : k) (ψ : 𝟙_ C ⟶ listObj A K) :
    turnList A L₁ L₂ e₁ e₂ (c • ψ) = c • turnList A L₁ L₂ e₁ e₂ ψ := by
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Linear.smul_comp, turnEquiv_smul]

omit [Linear k C] [MonoidalLinear k C] in
/-- Turning the legs back is additive. -/
theorem turnList_symm_add (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (ψ ψ' : 𝟙_ C ⟶ listObj A K') :
    (turnList A L₁ L₂ e₁ e₂).symm (ψ + ψ') =
      (turnList A L₁ L₂ e₁ e₂).symm ψ + (turnList A L₁ L₂ e₁ e₂).symm ψ' := by
  rw [Equiv.symm_apply_eq, turnList_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Turning the legs back is homogeneous. -/
theorem turnList_symm_smul (A : ι → C) {K K' : List ι} (L₁ L₂ : List ι) (e₁ : K = L₁ ++ L₂)
    (e₂ : K' = L₂ ++ L₁) (c : k) (ψ : 𝟙_ C ⟶ listObj A K') :
    (turnList A L₁ L₂ e₁ e₂).symm (c • ψ) = c • (turnList A L₁ L₂ e₁ e₂).symm ψ := by
  rw [Equiv.symm_apply_eq, turnList_smul, Equiv.apply_symm_apply]

end TurnListLinear

section Walk

variable {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

open Classical in
/-- The number of steps along the boundary of a face from its side `d` to its side `d'`. -/
noncomputable def walkIndex (d d' : D) : ℕ :=
  (walk M d).idxOf d'

variable {M} in
/-- A side of a face is reached from another side of it before the walk around the face
returns. -/
theorem walkIndex_lt {d d' : D} (h : M.face d = M.face d') :
    walkIndex M d d' < Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
  classical
  have hmem : d' ∈ walk M d := (mem_walk_iff M d d').2 h.symm
  have := List.idxOf_lt_length_iff.2 hmem
  rwa [List.length_iterate] at this

variable {M} in
/-- The walk around a face from its side `d` reaches its side `d'` after `walkIndex M d d'`
steps. -/
theorem iterate_walkIndex {d d' : D} (h : M.face d = M.face d') :
    (⇑(M.rot⁻¹ * M.flip))^[walkIndex M d d'] d = d' := by
  classical
  have hmem : d' ∈ walk M d := (mem_walk_iff M d d').2 h.symm
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_iff.2 hmem)
  rwa [List.getElem_iterate] at h1

variable {M} in
/-- The sides of a face from `d`: the sides from `d` up to `d'`, followed by the sides from
`d'` on. -/
theorem walk_eq_append {d d' : D} (h : M.face d = M.face d') :
    walk M d = List.iterate (⇑(M.rot⁻¹ * M.flip)) d (walkIndex M d d') ++
      List.iterate (⇑(M.rot⁻¹ * M.flip)) d'
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - walkIndex M d d') := by
  have h1 := List.iterate_add (⇑(M.rot⁻¹ * M.flip)) d (walkIndex M d d')
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - walkIndex M d d')
  rw [Nat.add_sub_of_le (walkIndex_lt h).le, iterate_walkIndex h] at h1
  exact h1

variable {M} in
/-- The sides of a face from `d'`: the sides from `d'` on, followed by the sides from `d` up to
`d'`. -/
theorem walk_eq_append' {d d' : D} (h : M.face d = M.face d') :
    walk M d' = List.iterate (⇑(M.rot⁻¹ * M.flip)) d'
        (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - walkIndex M d d') ++
      List.iterate (⇑(M.rot⁻¹ * M.flip)) d (walkIndex M d d') := by
  have hper : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d' =
      Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d := by
    rw [← iterate_walkIndex h]
    exact Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d) _
  have h1 := List.iterate_add (⇑(M.rot⁻¹ * M.flip)) d'
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d - walkIndex M d d') (walkIndex M d d')
  have h2 : (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d -
      walkIndex M d d'] d' = d := by
    have h3 : (⇑(M.rot⁻¹ * M.flip))^[Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d -
        walkIndex M d d'] ((⇑(M.rot⁻¹ * M.flip))^[walkIndex M d d'] d) = d := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (walkIndex_lt h).le,
        Function.iterate_minimalPeriod]
    rwa [iterate_walkIndex h] at h3
  rw [Nat.sub_add_cancel (walkIndex_lt h).le, h2] at h1
  rw [walk, hper]
  exact h1

end Walk

section TurnWalk

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)

/-- The colour of the vertex in a face, read from the side `d` of the face, turned around the
vertex so that it is read from the side `d'`: the legs across the sides from `d` up to `d'`
pass to the end. -/
noncomputable def turnWalk (A : D → C) {d d' : D} (h : M.face d = M.face d') :
    (𝟙_ C ⟶ listObj A (walk M d)) ≃ (𝟙_ C ⟶ listObj A (walk M d')) :=
  turnList A _ _ (walk_eq_append h) (walk_eq_append' h)

end TurnWalk

section Rebase

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o : Orientation M)
  {base base' : F → D}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The linear map between the string-net spaces for two choices of first sides of the faces
that applies to the colour of the vertex in every face `f` a map `τ A f` of vertex colours,
when these maps are additive, homogeneous and natural in the legs `A`. -/
noncomputable def mapOfVertexMaps
    (τ : ∀ (A : D → C) (f : F), (𝟙_ C ⟶ listObj A (walk M (base f))) →
      (𝟙_ C ⟶ listObj A (walk M (base' f))))
    (hadd : ∀ A f ψ ψ', τ A f (ψ + ψ') = τ A f ψ + τ A f ψ')
    (hsmul : ∀ A f (c : k) ψ, τ A f (c • ψ) = c • τ A f ψ)
    (hnat : ∀ (A B : D → C) (g : ∀ d, A d ⟶ B d) (f : F)
      (ψ : 𝟙_ C ⟶ listObj A (walk M (base f))),
      τ B f (ψ ≫ listMap g (walk M (base f))) = τ A f ψ ≫ listMap g (walk M (base' f))) :
    space k C M o base →ₗ[k] space k C M o base' :=
  lift (fun X ψ => mk k M o base' X fun f => τ (leg M o X) f (ψ f))
    (fun X ψ ψ₁ ψ₂ f h hf => mk_add f
      (fun f' hf' => ⟨by rw [(h f' hf').1], by rw [(h f' hf').2]⟩) (by rw [hf, hadd]))
    (fun X ψ ψ₁ f c h hf => mk_smul f c (fun f' hf' => by rw [h f' hf']) (by rw [hf, hsmul]))
    (fun X Y g ψ => by
      have key := mk_slide (k := k) (o := o) (base := base') g (fun f => τ _ f (ψ f))
      simp only [hnat]
      exact key)

/-- The value of the map on the class of a coloured graph. -/
theorem mapOfVertexMaps_mk
    (τ : ∀ (A : D → C) (f : F), (𝟙_ C ⟶ listObj A (walk M (base f))) →
      (𝟙_ C ⟶ listObj A (walk M (base' f))))
    (hadd : ∀ A f ψ ψ', τ A f (ψ + ψ') = τ A f ψ + τ A f ψ')
    (hsmul : ∀ A f (c : k) ψ, τ A f (c • ψ) = c • τ A f ψ)
    (hnat : ∀ (A B : D → C) (g : ∀ d, A d ⟶ B d) (f : F)
      (ψ : 𝟙_ C ⟶ listObj A (walk M (base f))),
      τ B f (ψ ≫ listMap g (walk M (base f))) = τ A f ψ ≫ listMap g (walk M (base' f)))
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    mapOfVertexMaps k o τ hadd hsmul hnat (mk k M o base X ψ) =
      mk k M o base' X fun f => τ (leg M o X) f (ψ f) :=
  lift_mk _ _ _ _ X ψ

/-- The linear map between the string-net spaces for two choices of first sides of the faces
that turns the colour of every vertex around the vertex. -/
noncomputable def rebaseHom (h : ∀ f, M.face (base f) = M.face (base' f)) :
    space k C M o base →ₗ[k] space k C M o base' :=
  mapOfVertexMaps k o (fun A f => turnWalk M A (h f))
    (fun A _ ψ ψ' => turnList_add A _ _ _ _ ψ ψ')
    (fun A _ c ψ => turnList_smul A _ _ _ _ c ψ)
    (fun _ _ g _ ψ => turnList_comp_listMap g _ _ _ _ ψ)

/-- The linear map between the string-net spaces for two choices of first sides of the faces
that turns the colour of every vertex back. -/
noncomputable def rebaseInv (h : ∀ f, M.face (base f) = M.face (base' f)) :
    space k C M o base' →ₗ[k] space k C M o base :=
  mapOfVertexMaps k o (fun A f => (turnWalk M A (h f)).symm)
    (fun A _ ψ ψ' => turnList_symm_add A _ _ _ _ ψ ψ')
    (fun A _ c ψ => turnList_symm_smul A _ _ _ _ c ψ)
    (fun _ _ g _ ψ => turnList_symm_comp_listMap g _ _ _ _ ψ)

/-- The value of the turning map on the class of a coloured graph. -/
theorem rebaseHom_mk (h : ∀ f, M.face (base f) = M.face (base' f)) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    rebaseHom k o h (mk k M o base X ψ) =
      mk k M o base' X fun f => turnWalk M (leg M o X) (h f) (ψ f) :=
  mapOfVertexMaps_mk k o _ _ _ _ X ψ

/-- The value of the map that turns back on the class of a coloured graph. -/
theorem rebaseInv_mk (h : ∀ f, M.face (base f) = M.face (base' f)) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base' X f) :
    rebaseInv k o h (mk k M o base' X ψ) =
      mk k M o base X fun f => (turnWalk M (leg M o X) (h f)).symm (ψ f) :=
  mapOfVertexMaps_mk k o _ _ _ _ X ψ

/-- **The string-net space does not depend on the first sides of the faces.** For two choices
`base f` and `base' f` of a first side of every face `f`, the string-net spaces are isomorphic,
by the isomorphism that turns the colour of the vertex in `f` around the vertex, from the side
`base f` to the side `base' f`. -/
noncomputable def rebase (h : ∀ f, M.face (base f) = M.face (base' f)) :
    space k C M o base ≃ₗ[k] space k C M o base' :=
  LinearEquiv.ofLinearMap (rebaseHom k o h) (rebaseInv k o h)
    (hom_ext fun X ψ => by
      rw [LinearMap.comp_apply, rebaseInv_mk, rebaseHom_mk, LinearMap.id_apply]
      simp only [Equiv.apply_symm_apply])
    (hom_ext fun X ψ => by
      rw [LinearMap.comp_apply, rebaseHom_mk, rebaseInv_mk, LinearMap.id_apply]
      simp only [Equiv.symm_apply_apply])

/-- The isomorphism between the string-net spaces for two choices of first sides sends the
class of a coloured graph to the class of the graph with the same colours of the strands and
the colour of every vertex turned around the vertex. -/
theorem rebase_mk (h : ∀ f, M.face (base f) = M.face (base' f)) (X : E → C)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    rebase k o h (mk k M o base X ψ) =
      mk k M o base' X fun f => turnWalk M (leg M o X) (h f) (ψ f) :=
  rebaseHom_mk k o h X ψ

end Rebase

end StringNet
