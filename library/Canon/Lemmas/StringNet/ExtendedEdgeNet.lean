/-
The bijection of the spaces of coloured graphs on an extended surface when an edge is erased.
-/
import Canon.Lemmas.StringNet.ExtendedEdgeErase

/-!
# Erasing an edge: the spaces of coloured graphs on an extended surface

When an edge between two different ordinary 2-cells of an extended surface is erased, the
vertices at its ends are contracted along it. This file shows that this induces a linear
bijection between the spaces of coloured graphs of the two decompositions, as on a closed
surface (`StringNet.bijective_eraseEdgeNet`).

## Main definitions and results

* `StringNet.extendedEraseEdgeNet`: the map of spaces of coloured graphs.
* `StringNet.bijective_extendedEraseEdgeNet`: it is bijective.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

/-- Erasing an edge under a graph that has absorbed a family of morphisms on the strands at
their sources. -/
theorem extendedEraseVertex_toSource (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {X X₂ : E → C} (g : ∀ e, X e ⟶ X₂ e)
    (ψ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (X₂ (M.edge y))) (walk M (base f)))
    (f' : F') :
    extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d)
        (fun f => ψ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)))
        f' =
      extendedEraseVertex hc hY (fun b e => mixed b (X e) (X₂ e))
          (dartPairing M o (fun b e => mixed b (X e) (X₂ e))
            (fun b e => (toSource (!b) (g e) ⊗ₘ toSource b (g e)) ≫ signedPairing b (X e))
            d) ψ f' ≫
        listMap (fun x => toSource (o'.1 x) (g (hc.1.edgeMap (M'.edge x))))
          (walk M' (base' f')) := by
  rw [← dartPairing_natural M o (fun b e => toSource b (g e))
    (fun b e => signedPairing b (X e)) d]
  exact extendedEraseVertex_natural hc hY (fun b e => toSource b (g e)) _ ψ f'

/-- Erasing an edge under a graph that has absorbed a family of morphisms on the strands at
their targets. -/
theorem extendedEraseVertex_toTarget (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {X X₂ : E → C} (g : ∀ e, X e ⟶ X₂ e)
    (ψ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (X₂ (M.edge y))) (walk M (base f)))
    (f' : F') :
    extendedEraseVertex hc hY (fun b e => signed b (X₂ e)) (legPairing o X₂ d)
        (fun f => ψ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f)))
        f' =
      extendedEraseVertex hc hY (fun b e => mixed b (X e) (X₂ e))
          (dartPairing M o (fun b e => mixed b (X e) (X₂ e))
            (fun b e => (toSource (!b) (g e) ⊗ₘ toSource b (g e)) ≫ signedPairing b (X e))
            d) ψ f' ≫
        listMap (fun x => toTarget (o'.1 x) (g (hc.1.edgeMap (M'.edge x))))
          (walk M' (base' f')) := by
  rw [dartPairing_toSource g d, ← dartPairing_natural M o (fun b e => toTarget b (g e))
    (fun b e => signedPairing b (X₂ e)) d]
  exact extendedEraseVertex_natural hc hY (fun b e => toTarget b (g e)) _ ψ f'

/-- The two graphs of a slide along morphisms of equalities away from the erased edge have the
same vertices after the edge is erased. -/
theorem heq_extendedEraseVertex_of_slide (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {X X₂ : E → C}
    (g : ∀ e, X e ⟶ X₂ e) (hg : ∀ e, e ≠ M.edge d → ∃ h : X e = X₂ e, g e = eqToHom h)
    (μ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (X₂ (M.edge y))) (walk M (base f)))
    (f' : F') :
    HEq
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d)
        (fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)))
        f')
      (extendedEraseVertex hc hY (fun b e => signed b (X₂ e)) (legPairing o X₂ d)
        (fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f)))
        f') := by
  rw [extendedEraseVertex_toSource hc hY g μ f', extendedEraseVertex_toTarget hc hY g μ f']
  have hne : ∀ x : D', hc.1.edgeMap (M'.edge x) ≠ M.edge d := fun x => by
    rw [hc.1.edgeMap_edge]
    exact hc.edge_ne x
  obtain ⟨hS, eS⟩ := exists_listMap_eq_eqToHom
    (fun x => toSource (o'.1 x) (g (hc.1.edgeMap (M'.edge x)))) (walk M' (base' f'))
    (fun x _ => by
      obtain ⟨h, e⟩ := hg _ (hne x)
      rw [e]
      exact exists_toSource_eq_eqToHom _ h)
  obtain ⟨hT, eT⟩ := exists_listMap_eq_eqToHom
    (fun x => toTarget (o'.1 x) (g (hc.1.edgeMap (M'.edge x)))) (walk M' (base' f'))
    (fun x _ => by
      obtain ⟨h, e⟩ := hg _ (hne x)
      rw [e]
      exact exists_toTarget_eq_eqToHom _ h)
  rw [eS, eT]
  exact (comp_eqToHom_heq_iff _ _ _).2 ((heq_comp_eqToHom_iff _ _ _).2 HEq.rfl)

end Slide

section Vertices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {base : F → D}

/-- Vertices of an extended surface are made by a family of morphisms on the legs when their
hollow vertices are and the family consists of morphisms of equalities in the discs. -/
theorem exists_vertices_of_hollowVertex {P P₁ : D → C} (G : ∀ y, P y ⟶ P₁ y)
    (Y : F → Option (Center C))
    (hG : ∀ f, Y f ≠ none → ∀ y ∈ walk M (base f), ∃ h : P y = P₁ y, G y = eqToHom h)
    (ψ : ∀ f, discSource (Y f) ⟶ listObj P₁ (walk M (base f)))
    (μ₀ : ∀ f, 𝟙_ C ⟶ listObj P (walk M (base f)))
    (hμ₀ : (fun f => μ₀ f ≫ listMap G (walk M (base f))) = hollowVertex Y ψ) :
    ∃ μ : ∀ f, discSource (Y f) ⟶ listObj P (walk M (base f)),
      (fun f => μ f ≫ listMap G (walk M (base f))) = ψ ∧
        ∀ f, Y f = none → hollowVertex Y μ f = μ₀ f := by
  classical
  have hall : ∀ f, ∃ μf : discSource (Y f) ⟶ listObj P (walk M (base f)),
      μf ≫ listMap G (walk M (base f)) = ψ f ∧
        ∀ hy : Y f = none, eqToHom (discSource_eq_unit hy).symm ≫ μf = μ₀ f := by
    intro f
    by_cases hy : Y f = none
    · refine ⟨eqToHom (discSource_eq_unit hy) ≫ μ₀ f, ?_, fun _ => ?_⟩
      · rw [Category.assoc, congrFun hμ₀ f, hollowVertex_of_eq ψ hy, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
      · rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    · obtain ⟨h, e⟩ := exists_listMap_eq_eqToHom G _ (hG f hy)
      exact ⟨ψ f ≫ eqToHom h.symm,
        by rw [e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id],
        fun hy' => absurd hy' hy⟩
  choose μ hμ hμ' using hall
  exact ⟨μ, funext hμ, fun f hy => (hollowVertex_of_eq μ hy).trans (hμ' f hy)⟩

end Vertices

section Retraction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

/-- A coloured graph on an extended surface has the class of the graph obtained by erasing the
edge of `d` and adding it again: the vertex in the face of `d` slides across the edge. -/
theorem extendedMk_eq_extendedMk_addVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {X Z : E → C}
    (hXZ : ∀ e, e ≠ M.edge d → X e = Z e)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f)
    (c : 𝟙_ C ⟶ signed (o.1 d) (Z (M.edge d)) ⊗ listObj (leg M o Z) (walk M d).tail)
    (m : listObj (leg M o Z) (walk M d).tail ⟶ signed (!o.1 d) (Z (M.edge d)))
    (hmc : m ≫ contractLeg (signedPairing (o.1 d) (Z (M.edge d))) c = 𝟙 _)
    (hcm : contractLeg (signedPairing (o.1 d) (Z (M.edge d))) c ≫ m = 𝟙 _)
    (ψ' : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' (fun e => Z (hc.1.edgeMap e)) f')
    (hψ' : ∀ f', HEq (ψ' f')
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ f')) :
    extendedMk k M o base (fun f => Y' (hc.1.faceMap f)) X ψ =
      extendedMk k M o base (fun f => Y' (hc.1.faceMap f)) Z
        (extendedAddVertex hc hY (fun b e => signed b (Z e)) c m ψ') := by
  have hW : listObj (leg M o Z) (walk M d).tail = listObj (leg M o X) (walk M d).tail :=
    listObj_congr fun y hy => by
      change signed (o.1 y) (Z (M.edge y)) = signed (o.1 y) (X (M.edge y))
      rw [hXZ _ (hc.edge_ne_of_mem_tail hy)]
  have hcm' : contractLeg (legPairing o Z d) c ≫ m ≫
      eqToHom (obj_flip_eq M o (fun b e => signed b (Z e)) d) = 𝟙 _ := by
    unfold legPairing
    rw [contractLeg_eqToHom_comp (obj_flip_eq M o (fun b e => signed b (Z e)) d).symm,
      Category.assoc, reassoc_of% hcm, eqToHom_trans, eqToHom_refl]
  have hdisc : ∀ f, Y' (hc.1.faceMap f) ≠ none → f ≠ M.face d ∧ f ≠ M.face (M.flip d) := by
    refine fun f hf => ⟨?_, ?_⟩
    · rintro rfl
      exact hf hY
    · rintro rfl
      exact hf ((congrArg Y' hc.faceMap_face_flip).trans hY)
  obtain hb | hb : o.1 d = false ∨ o.1 d = true := by cases o.1 d <;> simp
  · obtain ⟨g₀, ν, hh, h1, h2⟩ := exists_mixed_of_false hb hW
      (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face d) ≫
        (castIso (leg M o X) hc.walk_face).hom) c m hmc
    obtain ⟨g, rfl, hg⟩ := exists_hom_extend (M.edge d) hXZ g₀
    obtain ⟨μ₀, hμ₀, hh', hμ₀'⟩ := exists_comp_listMap_eq
      (P := fun y => mixed (o.1 y) (X (M.edge y)) (Z (M.edge y))) (P₁ := leg M o X)
      (P₂ := leg M o Z)
      (fun y => toSource (o.1 y) (g (M.edge y))) (fun y => toTarget (o.1 y) (g (M.edge y)))
      hc.walk_face
      (fun f hf y hy => by
        rcases hc.edge_ne_or_eq_flip hf hy with he | rfl
        · obtain ⟨h, e⟩ := hg _ he
          rw [e]
          exact exists_toSource_eq_eqToHom _ h
        · exact exists_toSource_eq_eqToHom_of_true (by rw [o.2 d, hb]; rfl) _)
      (fun y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_tail hy)
        rw [e]
        exact exists_toSource_eq_eqToHom _ h)
      (fun y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_tail hy)
        rw [e]
        exact exists_toTarget_eq_eqToHom _ h)
      (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ) ν h1
    obtain ⟨μ, hμ, hμ'⟩ := exists_vertices_of_hollowVertex
      (fun y => toSource (o.1 y) (g (M.edge y))) (fun f => Y' (hc.1.faceMap f))
      (fun f hf y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_walk (hdisc f hf).1 (hdisc f hf).2 hy)
        rw [e]
        exact exists_toSource_eq_eqToHom _ h)
      ψ μ₀ hμ₀
    subst hμ
    rw [extendedMk_slide g μ]
    congr 1
    have hχ : hollowVertex (fun f => Y' (hc.1.faceMap f))
        (fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f)))
          (M.face d) ≫ (castIso (leg M o Z) hc.walk_face).hom = c := by
      rw [hollowVertex_comp, hμ' _ hY, hμ₀', h2]
    refine (extendedAddVertex_eraseVertex hc hY (fun b e => signed b (Z e)) (legPairing o Z d)
      c m hcm' _ hχ).symm.trans ?_
    congr 1
    funext f'
    exact eq_of_heq ((heq_extendedEraseVertex_of_slide hc hY g hg μ f').symm.trans (hψ' f').symm)
  · obtain ⟨g₀, ν, hh, h1, h2⟩ := exists_mixed_of_true hb hW
      (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ (M.face d) ≫
        (castIso (leg M o X) hc.walk_face).hom) c m hmc
    obtain ⟨g, rfl, hg⟩ := exists_hom_extend (M.edge d) (fun e he => (hXZ e he).symm) g₀
    obtain ⟨μ₀, hμ₀, hh', hμ₀'⟩ := exists_comp_listMap_eq
      (P := fun y => mixed (o.1 y) (Z (M.edge y)) (X (M.edge y))) (P₁ := leg M o X)
      (P₂ := leg M o Z)
      (fun y => toTarget (o.1 y) (g (M.edge y))) (fun y => toSource (o.1 y) (g (M.edge y)))
      hc.walk_face
      (fun f hf y hy => by
        rcases hc.edge_ne_or_eq_flip hf hy with he | rfl
        · obtain ⟨h, e⟩ := hg _ he
          rw [e]
          exact exists_toTarget_eq_eqToHom _ h
        · exact exists_toTarget_eq_eqToHom_of_false (by rw [o.2 d, hb]; rfl) _)
      (fun y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_tail hy)
        rw [e]
        exact exists_toTarget_eq_eqToHom _ h)
      (fun y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_tail hy)
        rw [e]
        exact exists_toSource_eq_eqToHom _ h)
      (hollowVertex (fun f => Y' (hc.1.faceMap f)) ψ) ν h1
    obtain ⟨μ, hμ, hμ'⟩ := exists_vertices_of_hollowVertex
      (fun y => toTarget (o.1 y) (g (M.edge y))) (fun f => Y' (hc.1.faceMap f))
      (fun f hf y hy => by
        obtain ⟨h, e⟩ := hg _ (hc.edge_ne_of_mem_walk (hdisc f hf).1 (hdisc f hf).2 hy)
        rw [e]
        exact exists_toTarget_eq_eqToHom _ h)
      ψ μ₀ hμ₀
    subst hμ
    rw [← extendedMk_slide g μ]
    congr 1
    have hχ : hollowVertex (fun f => Y' (hc.1.faceMap f))
        (fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)))
          (M.face d) ≫ (castIso (leg M o Z) hc.walk_face).hom = c := by
      rw [hollowVertex_comp, hμ' _ hY, hμ₀', h2]
    refine (extendedAddVertex_eraseVertex hc hY (fun b e => signed b (Z e)) (legPairing o Z d)
      c m hcm' _ hχ).symm.trans ?_
    congr 1
    funext f'
    exact eq_of_heq ((heq_extendedEraseVertex_of_slide hc hY g hg μ f').trans (hψ' f').symm)

end Retraction

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

/-- The coloured graph on the extended surface of `M'` obtained by erasing the edge of `d`
under a coloured graph on that of `M`. -/
noncomputable def extendedEraseEdgeGraph (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none)
    (G : ExtendedGraph C M o base fun f => Y' (hc.1.faceMap f)) :
    ExtendedGraph C M' o' base' Y' :=
  ⟨fun e => G.1 (hc.1.edgeMap e),
    extendedEraseVertex hc hY (fun b e => signed b (G.1 e)) (legPairing o G.1 d) G.2⟩

/-- Erasing the edge under the graph with the edge added gives the graph back. -/
theorem extendedEraseEdgeGraph_addVertex (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (X : E → C)
    (c : 𝟙_ C ⟶ signed (o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M d).tail)
    (m : listObj (leg M o X) (walk M d).tail ⟶ signed (!o.1 d) (X (M.edge d)))
    (hmc : m ≫ contractLeg (signedPairing (o.1 d) (X (M.edge d))) c = 𝟙 _)
    (ψ' : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f') :
    extendedEraseEdgeGraph hc hY
        ⟨X, extendedAddVertex hc hY (fun b e => signed b (X e)) c m ψ'⟩ = ⟨_, ψ'⟩ := by
  refine congrArg (Sigma.mk _) ?_
  refine extendedEraseVertex_addVertex hc hY (fun b e => signed b (X e)) (legPairing o X d)
    c m ?_ ψ'
  unfold legPairing
  rw [contractLeg_eqToHom_comp (obj_flip_eq M o (fun b e => signed b (X e)) d).symm,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hmc]

omit [Preadditive C] [PivotalCategoryB C] in
/-- Two equal coloured graphs on an extended surface have the same colours and, up to their
equality, the same vertices. -/
theorem heq_of_extendedGraph_eq {Y : F → Option (Center C)} {X X₂ : E → C}
    {φ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}
    {φ' : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X₂ f}
    (h : (⟨X, φ⟩ : ExtendedGraph C M o base Y) = ⟨X₂, φ'⟩) :
    X = X₂ ∧ ∀ f, HEq (φ f) (φ' f) := by
  cases h
  exact ⟨rfl, fun _ => HEq.rfl⟩

omit [Preadditive C] [PivotalCategoryB C] in
/-- The vertices of a coloured graph on an extended surface, for an equal colouring. -/
theorem exists_heq_extendedVertex {Y : F → Option (Center C)} {X Z : E → C} (h : Z = X)
    (φ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f) :
    ∃ ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base Z f, ∀ f, HEq (ψ f) (φ f) := by
  subst h
  exact ⟨φ, fun _ => HEq.rfl⟩

/-- A slide on the extended surface of `M'` is obtained from a slide on that of `M`. -/
theorem exists_slide_extendedEraseEdgeGraph_eq (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) {X' Z' : E' → C} (g' : ∀ e', X' e' ⟶ Z' e')
    (μ' : ∀ f' : F', discSource (Y' f') ⟶
      listObj (fun x => mixed (o'.1 x) (X' (M'.edge x)) (Z' (M'.edge x)))
        (walk M' (base' f'))) :
    ∃ (X Z : E → C) (g : ∀ e, X e ⟶ Z e)
      (μ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
        listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Z (M.edge y))) (walk M (base f))),
      extendedEraseEdgeGraph hc hY
          ⟨X, fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) _⟩ =
        ⟨X', fun f' => μ' f' ≫ listMap (fun x => toSource (o'.1 x) (g' (M'.edge x))) _⟩ ∧
      extendedEraseEdgeGraph hc hY
          ⟨Z, fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) _⟩ =
        ⟨Z', fun f' => μ' f' ≫ listMap (fun x => toTarget (o'.1 x) (g' (M'.edge x))) _⟩ := by
  suffices H : ∀ (a' : E' → Arrow C)
      (μ' : ∀ f' : F', discSource (Y' f') ⟶
        listObj (fun x => mixed (o'.1 x) (a' (M'.edge x)).left (a' (M'.edge x)).right)
          (walk M' (base' f'))),
      ∃ (a : E → Arrow C)
        (μ : ∀ f : F, discSource (Y' (hc.1.faceMap f)) ⟶
          listObj (fun y => mixed (o.1 y) (a (M.edge y)).left (a (M.edge y)).right)
            (walk M (base f))),
        extendedEraseEdgeGraph hc hY
            ⟨fun e => (a e).left,
              fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (a (M.edge y)).hom) _⟩ =
          ⟨fun e' => (a' e').left,
            fun f' => μ' f' ≫ listMap (fun x => toSource (o'.1 x) (a' (M'.edge x)).hom) _⟩ ∧
        extendedEraseEdgeGraph hc hY
            ⟨fun e => (a e).right,
              fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (a (M.edge y)).hom) _⟩ =
          ⟨fun e' => (a' e').right,
            fun f' => μ' f' ≫ listMap (fun x => toTarget (o'.1 x) (a' (M'.edge x)).hom) _⟩ by
    obtain ⟨a, μ, h1, h2⟩ := H (fun e' => Arrow.mk (g' e')) μ'
    exact ⟨fun e => (a e).left, fun e => (a e).right, fun e => (a e).hom, μ, h1, h2⟩
  intro a' μ'
  obtain ⟨l₁, l₂, -, hl₁, -⟩ := List.map_eq_append_iff.1 (hc.map_walk_new _ hc.new_faceMap)
  obtain ⟨a, rfl, ha⟩ := hc.exists_extend a' (Arrow.mk (𝟙 (capSource (o.1 d)
    (listObj (fun x => mixed (o'.1 x) (a' (M'.edge x)).left (a' (M'.edge x)).right) l₁))))
  have hW : listObj (fun y => mixed (o.1 y) (a (M.edge y)).left (a (M.edge y)).right)
        (walk M d).tail =
      listObj (fun x => mixed (o'.1 x) (a (hc.1.edgeMap (M'.edge x))).left
        (a (hc.1.edgeMap (M'.edge x))).right) l₁ :=
    (listObj_eq_of_map (hc.obj_eq (fun b e => mixed b (a e).left (a e).right)) hl₁).symm
  obtain ⟨c, m, hmc⟩ := exists_mixed_cap (o.1 d) hW (a (M.edge d)) ha
  have hm : (m ≫ eqToHom (obj_flip_eq M o (fun b e => mixed b (a e).left (a e).right) d)) ≫
      contractLeg (dartPairing M o (fun b e => mixed b (a e).left (a e).right)
        (fun b e => (toSource (!b) (a e).hom ⊗ₘ toSource b (a e).hom) ≫
          signedPairing b (a e).left) d) c = 𝟙 _ := by
    unfold dartPairing
    rw [contractLeg_eqToHom_comp
        (obj_flip_eq M o (fun b e => mixed b (a e).left (a e).right) d).symm,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hmc
  refine ⟨a, extendedAddVertex hc hY (fun b e => mixed b (a e).left (a e).right) c m μ', ?_, ?_⟩
  · refine congrArg (Sigma.mk _) ?_
    funext f'
    rw [extendedEraseVertex_toSource hc hY (fun e => (a e).hom) _ f',
      extendedEraseVertex_addVertex hc hY (fun b e => mixed b (a e).left (a e).right) _ c m hm μ']
  · refine congrArg (Sigma.mk _) ?_
    funext f'
    rw [extendedEraseVertex_toTarget hc hY (fun e => (a e).hom) _ f',
      extendedEraseVertex_addVertex hc hY (fun b e => mixed b (a e).left (a e).right) _ c m hm μ']

end Lift

section Net

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  {Y' : F' → Option (Center C)}

/-- The linear map of the spaces of coloured graphs on extended surfaces that erases an edge
between two ordinary 2-cells. -/
noncomputable def extendedEraseEdgeNet (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) :
    extendedSpace k C M o base (fun f => Y' (hc.1.faceMap f)) →ₗ[k]
      extendedSpace k C M' o' base' Y' :=
  extendedLift
    (fun X ψ => extendedMk k M' o' base' Y' (fun e => X (hc.1.edgeMap e))
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ))
    (fun _ _ _ _ f h hf => extendedMk_add _ (extendedEraseVertex_add hc hY _ _ f h hf).1
      (extendedEraseVertex_add hc hY _ _ f h hf).2)
    (fun _ _ _ f c h hf => extendedMk_smul _ c (extendedEraseVertex_smul hc hY _ _ f c h hf).1
      (extendedEraseVertex_smul hc hY _ _ f c h hf).2)
    (fun X X₂ g ψ => by
      rw [funext (extendedEraseVertex_toSource hc hY g ψ),
        funext (extendedEraseVertex_toTarget hc hY g ψ)]
      exact extendedMk_slide (fun e' => g (hc.1.edgeMap e')) _)

/-- The value of `StringNet.extendedEraseEdgeNet` on the class of a coloured graph. -/
theorem extendedEraseEdgeNet_mk (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) (X : E → C)
    (ψ : ∀ f, discSource (Y' (hc.1.faceMap f)) ⟶ boundaryWord M o base X f) :
    extendedEraseEdgeNet k hc hY (extendedMk k M o base _ X ψ) =
      extendedMk k M' o' base' Y' (fun e => X (hc.1.edgeMap e))
        (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ) :=
  extendedLift_mk _ _ _ _ X ψ

/-- **Erasing an edge between two ordinary 2-cells is a bijection of the spaces of coloured
graphs on the extended surfaces.** -/
theorem bijective_extendedEraseEdgeNet (hc : EraseCompatible M M' ι d o o' base base')
    (hY : Y' (hc.1.faceMap (M.face d)) = none) :
    Function.Bijective (extendedEraseEdgeNet k (Y' := Y') hc hY) := by
  have hsurj : ∀ G' : ExtendedGraph C M' o' base' Y',
      ∃ G : ExtendedGraph C M o base fun f => Y' (hc.1.faceMap f),
        extendedEraseEdgeGraph hc hY G = G' := by
    rintro ⟨X', ψ'⟩
    obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
    exact ⟨⟨X, extendedAddVertex hc hY (fun b e => signed b (X e)) c m ψ'⟩,
      extendedEraseEdgeGraph_addVertex hc hY X c m hmc ψ'⟩
  choose s hs using hsurj
  have hfib : ∀ (G : ExtendedGraph C M o base fun f => Y' (hc.1.faceMap f))
      (G' : ExtendedGraph C M' o' base' Y'), extendedEraseEdgeGraph hc hY G = G' →
      extendedMk k M o base (fun f => Y' (hc.1.faceMap f)) (s G').1 (s G').2 =
        extendedMk k M o base (fun f => Y' (hc.1.faceMap f)) G.1 G.2 := by
    intro G G' hG
    have hG₂ := (hs G').trans hG.symm
    generalize s G' = G₂ at hG₂ ⊢
    obtain ⟨X, ψ⟩ := G₂
    obtain ⟨X₂, φ⟩ := G
    obtain ⟨hXY, hφ⟩ := heq_of_extendedGraph_eq hG₂
    obtain ⟨Z, hZ, c, m, hmc, hcm⟩ := exists_section hc (fun e' => X (hc.1.edgeMap e'))
    obtain ⟨ψ', hψ'⟩ := exists_heq_extendedVertex hZ
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X d) ψ)
    exact (extendedMk_eq_extendedMk_addVertex (k := k) hc hY
        (fun e he => (hc.eq_of_comp_edgeMap_eq hZ he).symm) ψ c m hmc hcm ψ' hψ').trans
      (extendedMk_eq_extendedMk_addVertex (k := k) hc hY
        (fun e he => (hc.eq_of_comp_edgeMap_eq (hZ.trans hXY) he).symm) φ c m hmc hcm ψ'
        fun f' => (hψ' f').trans (hφ f')).symm
  obtain ⟨σ, hσ⟩ : ∃ σ : extendedSpace k C M' o' base' Y' →ₗ[k]
        extendedSpace k C M o base (fun f => Y' (hc.1.faceMap f)),
      ∀ (X' : E' → C) (ψ' : ∀ f', discSource (Y' f') ⟶ boundaryWord M' o' base' X' f'),
        σ (extendedMk k M' o' base' Y' X' ψ') =
          extendedMk k M o base _ (s ⟨X', ψ'⟩).1 (s ⟨X', ψ'⟩).2 := by
    refine ⟨extendedLift
      (fun X' ψ' => extendedMk k M o base _ (s ⟨X', ψ'⟩).1 (s ⟨X', ψ'⟩).2) ?_ ?_ ?_,
      fun X' ψ' => extendedLift_mk _ _ _ _ X' ψ'⟩
    · intro X' ψ' ψ₁ ψ₂ f' hψ hf
      obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
      obtain ⟨f₀, h1, h2⟩ := extendedAddVertex_add hc hY (fun b e => signed b (X e)) c m f' hψ hf
      have e : ∀ φ : ∀ f', discSource (Y' f') ⟶
            boundaryWord M' o' base' (fun e' => X (hc.1.edgeMap e')) f',
          extendedMk k M o base _ (s ⟨_, φ⟩).1 (s ⟨_, φ⟩).2 = extendedMk k M o base _ X
            (extendedAddVertex hc hY (fun b e => signed b (X e)) c m φ) := fun φ =>
        hfib ⟨X, _⟩ _ (extendedEraseEdgeGraph_addVertex hc hY X c m hmc φ)
      rw [e ψ', e ψ₁, e ψ₂]
      exact extendedMk_add f₀ h1 h2
    · intro X' ψ' ψ₁ f' a hψ hf
      obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
      obtain ⟨f₀, h1, h2⟩ :=
        extendedAddVertex_smul hc hY (fun b e => signed b (X e)) c m f' a hψ hf
      have e : ∀ φ : ∀ f', discSource (Y' f') ⟶
            boundaryWord M' o' base' (fun e' => X (hc.1.edgeMap e')) f',
          extendedMk k M o base _ (s ⟨_, φ⟩).1 (s ⟨_, φ⟩).2 = extendedMk k M o base _ X
            (extendedAddVertex hc hY (fun b e => signed b (X e)) c m φ) := fun φ =>
        hfib ⟨X, _⟩ _ (extendedEraseEdgeGraph_addVertex hc hY X c m hmc φ)
      rw [e ψ', e ψ₁]
      exact extendedMk_smul f₀ a h1 h2
    · intro X' Z' g' μ'
      obtain ⟨X, Z, g, μ, h1, h2⟩ := exists_slide_extendedEraseEdgeGraph_eq hc hY g' μ'
      rw [hfib _ _ h1, hfib _ _ h2]
      exact extendedMk_slide g μ
  refine Function.bijective_iff_has_inverse.2 ⟨σ, fun x => ?_, fun y => ?_⟩
  · refine LinearMap.congr_fun (extendedHom_ext
      (φ := σ ∘ₗ extendedEraseEdgeNet k hc hY) (φ' := LinearMap.id) fun X ψ => ?_) x
    rw [LinearMap.comp_apply, extendedEraseEdgeNet_mk, hσ, LinearMap.id_apply]
    exact hfib ⟨X, ψ⟩ _ rfl
  · refine LinearMap.congr_fun (extendedHom_ext
      (φ := extendedEraseEdgeNet k hc hY ∘ₗ σ) (φ' := LinearMap.id) fun X' ψ' => ?_) y
    rw [LinearMap.comp_apply, hσ, extendedEraseEdgeNet_mk, LinearMap.id_apply]
    exact congrArg (fun G : ExtendedGraph C M' o' base' Y' =>
      extendedMk k M' o' base' Y' G.1 G.2) (hs ⟨X', ψ'⟩)

end Net

end StringNet
