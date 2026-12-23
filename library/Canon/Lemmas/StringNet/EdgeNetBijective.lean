import Canon.Lemmas.StringNet.EdgeSlide
import Canon.StringNet.EdgeMove

/-!
# Erasing an edge is a bijection of string-net spaces

Let `M'` be the combinatorial map `M` with the edge of the dart `d` erased, an edge with two
different faces on its two sides. The map `StringNet.eraseEdgeNet` of string-net spaces reads
a coloured graph dual to `M` as a graph dual to `M'`, by contracting the strand across the
erased edge. This file proves that it is bijective, for any linear pivotal category.

Every graph dual to `M'` is obtained from a graph dual to `M`: the vertex in the new face is
cut along a new strand whose colour is the product of the legs on one side, with a cap in the
face of `d` (`StringNet.exists_section`, `StringNet.eraseEdgeVertex_addVertex`). Two graphs
dual to `M` that give the same graph have the same class: the vertex in the face of `d`
slides across the edge, so that each of them has the class of the graph cut in this way
(`StringNet.mk_eq_mk_addVertex`, `StringNet.mk_eq_mk_of_eraseEdgeGraph_eq`). The relations
between graphs dual to `M'` are obtained from relations between graphs dual to `M`
(`StringNet.exists_slide_eraseEdgeGraph_eq` for the slide relation), so the classes of the
graphs cut in this way define the inverse map.

## Main results

* `StringNet.addVertex_eraseVertex`: adding the edge again under the graph with an edge erased
  gives the graph back, when its vertex in the face of `d` is the cap.
* `StringNet.mk_eq_mk_of_eraseEdgeGraph_eq`: two graphs with the same graph after the edge is
  erased have the same class.
* `StringNet.bijective_eraseEdgeNet`: the map of string-net spaces is bijective.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous Function

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Adding the edge again under the graph with an edge erased gives the graph back, when its
vertex in the face of `d` is the cap and the mate of the cap followed by the morphism from the
legs of the cap to the new strand is the identity. -/
theorem addVertex_eraseVertex (hc : EraseCompatible M M' ι d o o' base base')
    (Q : Bool → E → C)
    (ev : Q (o.1 (M.flip d)) (M.edge (M.flip d)) ⊗ Q (o.1 d) (M.edge d) ⟶ 𝟙_ C)
    (c : 𝟙_ C ⟶ Q (o.1 d) (M.edge d) ⊗ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail)
    (m : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M d).tail ⟶ Q (!o.1 d) (M.edge d))
    (hm : contractLeg ev c ≫ m ≫ eqToHom (obj_flip_eq M o Q d) = 𝟙 _)
    (χ : ∀ f : F, 𝟙_ C ⟶ listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f)))
    (hχ : χ (M.face d) ≫ (castIso _ hc.walk_face).hom = c) :
    addVertex hc Q c m (eraseVertex hc Q ev χ) = χ := by
  have key : ∀ (f₁ f₂ : F) (h : f₁ = f₂)
      (hh : listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f₁)) =
        listObj (fun y => Q (o.1 y) (M.edge y)) (walk M (base f₂))),
      χ f₁ ≫ eqToHom hh = χ f₂ := by
    intro f₁ f₂ h hh
    subst h
    rw [eqToHom_refl, Category.comp_id]
  funext f
  by_cases h1 : f = M.face d
  · subst h1
    simp only [addVertex, dite_true]
    rw [← hχ]
    simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  · by_cases h2 : f = M.face (M.flip d)
    · subst h2
      simp only [addVertex, dif_neg h1, dite_true, eraseVertex, dif_pos hc.new_faceMap]
      rw [hχ]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        Iso.inv_hom_id_assoc, ← comp_whiskerRight_assoc, hm, id_whiskerRight, castIso,
        eqToIso.hom, eqToHom_trans, Category.comp_id]
    · simp only [addVertex, dif_neg h1, dif_neg h2, eraseVertex,
        dif_neg (hc.not_new_faceMap f h1 h2), Category.assoc, eqToHom_trans]
      exact key _ _ (hc.face_base'_faceMap f h1 h2) _

end Vertex

section Avoid

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The edge in `M` of a dart of `M'` is not the erased edge. -/
theorem EraseCompatible.edge_ne (hc : EraseCompatible M M' ι d o o' base base') (x : D') :
    M.edge (ι x) ≠ M.edge d :=
  (Set.ext_iff.1 hc.1.range_edgeMap (M.edge (ι x))).1 ⟨M'.edge x, hc.1.edgeMap_edge x⟩

/-- The sides of the face of `d` after `d` are not on the erased edge. -/
theorem EraseCompatible.edge_ne_of_mem_tail (hc : EraseCompatible M M' ι d o o' base base')
    {y : D} (hy : y ∈ (walk M d).tail) : M.edge y ≠ M.edge d := by
  have hy' : y ∈ (walk M' (base' (hc.1.faceMap (M.face d)))).map ι := by
    rw [hc.map_walk_new _ hc.new_faceMap]
    exact List.mem_append_left _ hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy'
  exact hc.edge_ne x

/-- The sides of the face of `flip d` after `flip d` are not on the erased edge. -/
theorem EraseCompatible.edge_ne_of_mem_tail_flip
    (hc : EraseCompatible M M' ι d o o' base base') {y : D}
    (hy : y ∈ (walk M (M.flip d)).tail) : M.edge y ≠ M.edge d := by
  have hy' : y ∈ (walk M' (base' (hc.1.faceMap (M.face d)))).map ι := by
    rw [hc.map_walk_new _ hc.new_faceMap]
    exact List.mem_append_right _ hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy'
  exact hc.edge_ne x

/-- The sides of a face of `M` other than the two faces at the erased edge are not on the
erased edge. -/
theorem EraseCompatible.edge_ne_of_mem_walk (hc : EraseCompatible M M' ι d o o' base base')
    {f : F} (h1 : f ≠ M.face d) (h2 : f ≠ M.face (M.flip d)) {y : D}
    (hy : y ∈ walk M (base f)) : M.edge y ≠ M.edge d := by
  have h := hc.map_walk_old _ (hc.not_new_faceMap f h1 h2)
  rw [hc.face_base'_faceMap f h1 h2] at h
  have hy' : y ∈ (walk M' (base' (hc.1.faceMap f))).map ι := by
    rw [h]
    exact hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy'
  exact hc.edge_ne x

/-- A side of a face of `M` other than the face of `d` is not on the erased edge, or it is
`flip d`. -/
theorem EraseCompatible.edge_ne_or_eq_flip (hc : EraseCompatible M M' ι d o o' base base')
    {f : F} (h1 : f ≠ M.face d) {y : D} (hy : y ∈ walk M (base f)) :
    M.edge y ≠ M.edge d ∨ y = M.flip d := by
  by_cases h2 : f = M.face (M.flip d)
  · subst h2
    rw [hc.walk_face_flip] at hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inr rfl
    · exact Or.inl (hc.edge_ne_of_mem_tail_flip hy)
  · exact Or.inl (hc.edge_ne_of_mem_walk h1 h2 hy)

end Avoid

section Slide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The two graphs of a slide along a family of morphisms on the strands that are morphisms of
equalities away from the erased edge have the same vertices after the edge is erased, up to
the equalities of the colours. -/
theorem heq_eraseVertex_of_slide (hc : EraseCompatible M M' ι d o o' base base') {X Y : E → C}
    (g : ∀ e, X e ⟶ Y e) (hg : ∀ e, e ≠ M.edge d → ∃ h : X e = Y e, g e = eqToHom h)
    (μ : ∀ f : F, 𝟙_ C ⟶
      listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f)))
    (f' : F') :
    HEq
      (eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d)
        (fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) (walk M (base f)))
        f')
      (eraseVertex hc (fun b e => signed b (Y e)) (legPairing o Y d)
        (fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) (walk M (base f)))
        f') := by
  rw [eraseVertex_toSource hc g μ f', eraseVertex_toTarget hc g μ f']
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

section Retraction

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- A coloured graph dual to `M` has the class of the graph obtained by erasing the edge of
`d` under it and adding the edge again, with any colour of the new strand and any cap whose
mate is inverse to the morphism from its legs to the new strand: the vertex in the face of
`d` slides across the edge. -/
theorem mk_eq_mk_addVertex (hc : EraseCompatible M M' ι d o o' base base') {X Z : E → C}
    (hXZ : ∀ e, e ≠ M.edge d → X e = Z e) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f)
    (c : 𝟙_ C ⟶ signed (o.1 d) (Z (M.edge d)) ⊗ listObj (leg M o Z) (walk M d).tail)
    (m : listObj (leg M o Z) (walk M d).tail ⟶ signed (!o.1 d) (Z (M.edge d)))
    (hmc : m ≫ contractLeg (signedPairing (o.1 d) (Z (M.edge d))) c = 𝟙 _)
    (hcm : contractLeg (signedPairing (o.1 d) (Z (M.edge d))) c ≫ m = 𝟙 _)
    (ψ' : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => Z (hc.1.edgeMap e)) f')
    (hψ' : ∀ f', HEq (ψ' f')
      (eraseVertex hc (fun b e => signed b (X e)) (legPairing o X d) ψ f')) :
    mk k M o base X ψ = mk k M o base Z (addVertex hc (fun b e => signed b (Z e)) c m ψ') := by
  have hW : listObj (leg M o Z) (walk M d).tail = listObj (leg M o X) (walk M d).tail :=
    listObj_congr fun y hy => by
      change signed (o.1 y) (Z (M.edge y)) = signed (o.1 y) (X (M.edge y))
      rw [hXZ _ (hc.edge_ne_of_mem_tail hy)]
  have hcm' : contractLeg (legPairing o Z d) c ≫ m ≫
      eqToHom (obj_flip_eq M o (fun b e => signed b (Z e)) d) = 𝟙 _ := by
    unfold legPairing
    rw [contractLeg_eqToHom_comp (obj_flip_eq M o (fun b e => signed b (Z e)) d).symm,
      Category.assoc, reassoc_of% hcm, eqToHom_trans, eqToHom_refl]
  obtain hb | hb : o.1 d = false ∨ o.1 d = true := by cases o.1 d <;> simp
  · obtain ⟨g₀, ν, hh, h1, h2⟩ := exists_mixed_of_false hb hW
      (ψ (M.face d) ≫ (castIso (leg M o X) hc.walk_face).hom) c m hmc
    obtain ⟨g, rfl, hg⟩ := exists_hom_extend (M.edge d) hXZ g₀
    obtain ⟨μ, hμ, hh', hμ'⟩ := exists_comp_listMap_eq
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
      ψ ν h1
    subst hμ
    rw [mk_slide g μ]
    congr 1
    have hχ : (μ (M.face d) ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y)))
        (walk M (base (M.face d)))) ≫ (castIso (leg M o Z) hc.walk_face).hom = c := by
      rw [hμ', h2]
    refine (addVertex_eraseVertex hc (fun b e => signed b (Z e)) (legPairing o Z d) c m hcm'
      _ hχ).symm.trans ?_
    congr 1
    funext f'
    exact eq_of_heq ((heq_eraseVertex_of_slide hc g hg μ f').symm.trans (hψ' f').symm)
  · obtain ⟨g₀, ν, hh, h1, h2⟩ := exists_mixed_of_true hb hW
      (ψ (M.face d) ≫ (castIso (leg M o X) hc.walk_face).hom) c m hmc
    obtain ⟨g, rfl, hg⟩ := exists_hom_extend (M.edge d) (fun e he => (hXZ e he).symm) g₀
    obtain ⟨μ, hμ, hh', hμ'⟩ := exists_comp_listMap_eq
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
      ψ ν h1
    subst hμ
    rw [← mk_slide g μ]
    congr 1
    have hχ : (μ (M.face d) ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y)))
        (walk M (base (M.face d)))) ≫ (castIso (leg M o Z) hc.walk_face).hom = c := by
      rw [hμ', h2]
    refine (addVertex_eraseVertex hc (fun b e => signed b (Z e)) (legPairing o Z d) c m hcm'
      _ hχ).symm.trans ?_
    congr 1
    funext f'
    exact eq_of_heq ((heq_eraseVertex_of_slide hc g hg μ f').trans (hψ' f').symm)

end Retraction

section Extend

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- A function on the edges of `M'` is the restriction of a function on the edges of `M` with
any given value at the erased edge. -/
theorem EraseCompatible.exists_extend {α : Type*}
    (hc : EraseCompatible M M' ι d o o' base base') (a' : E' → α) (a₀ : α) :
    ∃ a : E → α, (fun e' => a (hc.1.edgeMap e')) = a' ∧ a (M.edge d) = a₀ := by
  refine ⟨Function.extend hc.1.edgeMap a' (fun _ => a₀),
    funext fun e' => hc.1.edgeMap_injective.extend_apply _ _ _, ?_⟩
  rw [Function.extend_apply']
  rintro ⟨e', he'⟩
  exact (Set.ext_iff.1 hc.1.range_edgeMap (M.edge d)).1 ⟨e', he'⟩ rfl

/-- Two functions on the edges of `M` with the same restriction to the edges of `M'` agree
away from the erased edge. -/
theorem EraseCompatible.eq_of_comp_edgeMap_eq {α : Type*}
    (hc : EraseCompatible M M' ι d o o' base base') {a b : E → α}
    (h : (fun e' => a (hc.1.edgeMap e')) = fun e' => b (hc.1.edgeMap e')) {e : E}
    (he : e ≠ M.edge d) : a e = b e := by
  obtain ⟨e', rfl⟩ := (Set.ext_iff.1 hc.1.range_edgeMap e).2 he
  exact congrFun h e'

end Extend

section Cap

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- For the colour of the new strand made from the legs `W`, there is a cap with the legs `W`
and a morphism from `W` to the new strand that is inverse to the mate of the cap. -/
theorem exists_cap (b : Bool) {W W' A : C} (hW : W' = W) (hA : A = capSource b W) :
    ∃ (c : 𝟙_ C ⟶ signed b A ⊗ W') (m : W' ⟶ signed (!b) A),
      m ≫ contractLeg (signedPairing b A) c = 𝟙 W' ∧
        contractLeg (signedPairing b A) c ≫ m = 𝟙 _ := by
  subst hW hA
  exact ⟨capVertex b (𝟙 _) (𝟙 _), capMap b (𝟙 _) (𝟙 _),
    capMap_comp_contractLeg_capVertex b _ _ (Category.id_comp _),
    contractLeg_capVertex_comp_capMap b _ _ (Category.id_comp _)⟩

/-- For the identity of the colour of the new strand made from the legs `W`, as a morphism
on the strand: a cap with the legs `W` and a morphism from `W` to the new strand, for the legs
on which the morphism acts, whose composite with the mate of the cap is the identity. -/
theorem exists_mixed_cap (b : Bool) {W W' : C} (hW : W' = W) (a : Arrow C)
    (ha : a = Arrow.mk (𝟙 (capSource b W))) :
    ∃ (c : 𝟙_ C ⟶ mixed b a.left a.right ⊗ W') (m : W' ⟶ mixed (!b) a.left a.right),
      m ≫ contractLeg
        ((toSource (!b) a.hom ⊗ₘ toSource b a.hom) ≫ signedPairing b a.left) c = 𝟙 W' := by
  subst hW ha
  cases b
  · refine ⟨capVertex false (𝟙 _) (𝟙 _), capMap false (𝟙 _) (𝟙 _), ?_⟩
    have e : (toSource (!false) (𝟙 (capSource false W')) ⊗ₘ
        toSource false (𝟙 (capSource false W'))) ≫ signedPairing false (capSource false W') =
        signedPairing false (capSource false W') := by
      change (𝟙 W' ⊗ₘ (𝟙 W')ᘁ) ≫ pivotalEvaluation W' = pivotalEvaluation W'
      rw [rightAdjointMate_id, id_tensorHom_id, Category.id_comp]
    exact (congrArg (fun t => capMap false (𝟙 _) (𝟙 _) ≫ contractLeg t _) e).trans
      (capMap_comp_contractLeg_capVertex false _ _ (Category.id_comp _))
  · refine ⟨capVertex true (𝟙 _) (𝟙 _), capMap true (𝟙 _) (𝟙 _), ?_⟩
    have e : (toSource (!true) (𝟙 (capSource true W')) ⊗ₘ
        toSource true (𝟙 (capSource true W'))) ≫ signedPairing true (capSource true W') =
        signedPairing true (capSource true W') := by
      change ((𝟙 (W'ᘁ : C))ᘁ ⊗ₘ 𝟙 (W'ᘁ : C)) ≫ ε_ (W'ᘁ : C) ((W'ᘁ : C)ᘁ : C) = ε_ _ _
      rw [rightAdjointMate_id, id_tensorHom_id, Category.id_comp]
    exact (congrArg (fun t => capMap true (𝟙 _) (𝟙 _) ≫ contractLeg t _) e).trans
      (capMap_comp_contractLeg_capVertex true _ _ (Category.id_comp _))

end Cap

section Lift

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- Every colouring of the edges of `M'` is the restriction of a colouring of the edges of
`M` that has, for the colour of the erased edge, a cap in the face of `d` and a morphism from
its legs to the new strand that is inverse to the mate of the cap. -/
theorem exists_section (hc : EraseCompatible M M' ι d o o' base base') (X' : E' → C) :
    ∃ X : E → C, (fun e' => X (hc.1.edgeMap e')) = X' ∧
      ∃ (c : 𝟙_ C ⟶ signed (o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M d).tail)
        (m : listObj (leg M o X) (walk M d).tail ⟶ signed (!o.1 d) (X (M.edge d))),
        m ≫ contractLeg (signedPairing (o.1 d) (X (M.edge d))) c = 𝟙 _ ∧
          contractLeg (signedPairing (o.1 d) (X (M.edge d))) c ≫ m = 𝟙 _ := by
  obtain ⟨l₁, l₂, -, h₁, -⟩ := List.map_eq_append_iff.1 (hc.map_walk_new _ hc.new_faceMap)
  obtain ⟨X, rfl, hA⟩ :=
    hc.exists_extend X' (capSource (o.1 d) (listObj (leg M' o' X') l₁))
  have hW : listObj (leg M o X) (walk M d).tail =
      listObj (leg M' o' (fun e' => X (hc.1.edgeMap e'))) l₁ := by
    rw [listObj_leg_eraseEdge hc.1 hc.2.1, h₁]
  exact ⟨X, rfl, exists_cap (o.1 d) hW hA⟩

/-- Erasing the edge under the graph with an edge added gives the graph back, for the colours
of the strands as legs, when the morphism from the legs of the cap to the new strand followed
by the mate of the cap is the identity. -/
theorem eraseEdgeVertex_addVertex (hc : EraseCompatible M M' ι d o o' base base') (X : E → C)
    (c : 𝟙_ C ⟶ signed (o.1 d) (X (M.edge d)) ⊗ listObj (leg M o X) (walk M d).tail)
    (m : listObj (leg M o X) (walk M d).tail ⟶ signed (!o.1 d) (X (M.edge d)))
    (hmc : m ≫ contractLeg (signedPairing (o.1 d) (X (M.edge d))) c = 𝟙 _)
    (ψ' : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f') :
    eraseEdgeVertex hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2.2 X
      (addVertex hc (fun b e => signed b (X e)) c m ψ') = ψ' := by
  rw [eraseEdgeVertex_eq hc X]
  refine eraseVertex_addVertex hc (fun b e => signed b (X e)) (legPairing o X d) c m ?_ ψ'
  unfold legPairing
  rw [contractLeg_eqToHom_comp (obj_flip_eq M o (fun b e => signed b (X e)) d).symm,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hmc]

end Lift

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- Two equal coloured graphs have the same colours, and the same vertices up to the
equality of the colours. -/
theorem heq_of_graph_eq {X Y : E → C} {φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f}
    {φ' : ∀ f, 𝟙_ C ⟶ boundaryWord M o base Y f}
    (h : (⟨X, φ⟩ : Graph C M o base) = ⟨Y, φ'⟩) : X = Y ∧ ∀ f, HEq (φ f) (φ' f) := by
  cases h
  exact ⟨rfl, fun _ => HEq.rfl⟩

/-- The vertices of a coloured graph, for an equal colouring. -/
theorem exists_heq_vertex {X Z : E → C} (h : Z = X)
    (φ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f) :
    ∃ ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base Z f, ∀ f, HEq (ψ f) (φ f) := by
  subst h
  exact ⟨φ, fun _ => HEq.rfl⟩

end Graph

section Class

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}
  (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x)) (hd : base (M.face d) = d)
  (hd' : base (M.face (M.flip d)) = M.flip d)
  (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨ base (M.face (ι (base' f))) = ι (base' f))
  (hbase' : ∀ f, M'.face (base' f) = f)
include hbase'

/-- Two coloured graphs dual to `M` that give the same graph dual to `M'` when the edge of
`d` is erased have the same class. -/
theorem mk_eq_mk_of_eraseEdgeGraph_eq {G G₂ : Graph C M o base}
    (hG : eraseEdgeGraph C h ho hd hd' hbase G = eraseEdgeGraph C h ho hd hd' hbase G₂) :
    mk k M o base G.1 G.2 = mk k M o base G₂.1 G₂.2 := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  obtain ⟨X, ψ⟩ := G
  obtain ⟨Y, φ⟩ := G₂
  obtain ⟨hXY, hφ⟩ := heq_of_graph_eq hG
  obtain ⟨Z, hZ, c, m, hmc, hcm⟩ := exists_section hc (fun e' => X (h.edgeMap e'))
  obtain ⟨ψ', hψ'⟩ := exists_heq_vertex hZ (eraseEdgeVertex h ho hd hd' hbase X ψ)
  have e1 := mk_eq_mk_addVertex (k := k) hc
    (fun e he => (hc.eq_of_comp_edgeMap_eq hZ he).symm) ψ c m hmc hcm ψ'
    (fun f' => by rw [← eraseEdgeVertex_eq hc X]; exact hψ' f')
  have e2 := mk_eq_mk_addVertex (k := k) hc
    (fun e he => (hc.eq_of_comp_edgeMap_eq (hZ.trans hXY) he).symm) φ c m hmc hcm ψ'
    (fun f' => by rw [← eraseEdgeVertex_eq hc Y]; exact (hψ' f').trans (hφ f'))
  exact e1.trans e2.symm

omit [Field k] [Preadditive C] [Linear k C] in
/-- A slide of coloured graphs dual to `M'` is obtained from a slide of coloured graphs dual
to `M` by erasing the edge of `d`. -/
theorem exists_slide_eraseEdgeGraph_eq {X' Y' : E' → C} (g' : ∀ e', X' e' ⟶ Y' e')
    (μ' : ∀ f' : F', 𝟙_ C ⟶
      listObj (fun x => mixed (o'.1 x) (X' (M'.edge x)) (Y' (M'.edge x)))
        (walk M' (base' f'))) :
    ∃ (X Y : E → C) (g : ∀ e, X e ⟶ Y e)
      (μ : ∀ f : F, 𝟙_ C ⟶
        listObj (fun y => mixed (o.1 y) (X (M.edge y)) (Y (M.edge y))) (walk M (base f))),
      eraseEdgeGraph C h ho hd hd' hbase
          ⟨X, fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (g (M.edge y))) _⟩ =
        ⟨X', fun f' => μ' f' ≫ listMap (fun x => toSource (o'.1 x) (g' (M'.edge x))) _⟩ ∧
      eraseEdgeGraph C h ho hd hd' hbase
          ⟨Y, fun f => μ f ≫ listMap (fun y => toTarget (o.1 y) (g (M.edge y))) _⟩ =
        ⟨Y', fun f' => μ' f' ≫ listMap (fun x => toTarget (o'.1 x) (g' (M'.edge x))) _⟩ := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  suffices H : ∀ (a' : E' → Arrow C)
      (μ' : ∀ f' : F', 𝟙_ C ⟶
        listObj (fun x => mixed (o'.1 x) (a' (M'.edge x)).left (a' (M'.edge x)).right)
          (walk M' (base' f'))),
      ∃ (a : E → Arrow C)
        (μ : ∀ f : F, 𝟙_ C ⟶
          listObj (fun y => mixed (o.1 y) (a (M.edge y)).left (a (M.edge y)).right)
            (walk M (base f))),
        eraseEdgeGraph C h ho hd hd' hbase
            ⟨fun e => (a e).left,
              fun f => μ f ≫ listMap (fun y => toSource (o.1 y) (a (M.edge y)).hom) _⟩ =
          ⟨fun e' => (a' e').left,
            fun f' => μ' f' ≫ listMap (fun x => toSource (o'.1 x) (a' (M'.edge x)).hom) _⟩ ∧
        eraseEdgeGraph C h ho hd hd' hbase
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
      listObj (fun x => mixed (o'.1 x) (a (h.edgeMap (M'.edge x))).left
        (a (h.edgeMap (M'.edge x))).right) l₁ :=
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
  refine ⟨a, addVertex hc (fun b e => mixed b (a e).left (a e).right) c m μ', ?_, ?_⟩
  · refine congrArg (Sigma.mk _) ?_
    rw [eraseEdgeVertex_eq hc]
    funext f'
    rw [eraseVertex_toSource hc (fun e => (a e).hom) _ f',
      eraseVertex_addVertex hc (fun b e => mixed b (a e).left (a e).right) _ c m hm μ']
  · refine congrArg (Sigma.mk _) ?_
    rw [eraseEdgeVertex_eq hc]
    funext f'
    rw [eraseVertex_toTarget hc (fun e => (a e).hom) _ f',
      eraseVertex_addVertex hc (fun b e => mixed b (a e).left (a e).right) _ c m hm μ']

end Class

section Net

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The map of string-net spaces for the move that erases an edge of a cell decomposition is
bijective: every coloured graph dual to the new map is obtained from a graph dual to the old
map, two graphs with the same image have the same class, and the relations between graphs
dual to the new map are obtained from relations between graphs dual to the old map. -/
theorem bijective_eraseEdgeNet (h : M.IsEdgeErasure M' ι d) (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hd : base (M.face d) = d) (hd' : base (M.face (M.flip d)) = M.flip d)
    (hbase : ∀ f, ι (base' f) = (M.rot⁻¹ * M.flip) d ∨
      base (M.face (ι (base' f))) = ι (base' f))
    (hbase' : ∀ f, M'.face (base' f) = f) :
    Function.Bijective (eraseEdgeNet k C h ho hd hd' hbase hbase') := by
  have hc : EraseCompatible M M' ι d o o' base base' := ⟨h, ho, hd, hd', hbase', hbase⟩
  have hsurj : ∀ G' : Graph C M' o' base',
      ∃ G : Graph C M o base, eraseEdgeGraph C h ho hd hd' hbase G = G' := by
    rintro ⟨X', ψ'⟩
    obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
    exact ⟨⟨X, addVertex hc (fun b e => signed b (X e)) c m ψ'⟩,
      congrArg (Sigma.mk _) (eraseEdgeVertex_addVertex hc X c m hmc ψ')⟩
  choose s hs using hsurj
  have hfib : ∀ (G : Graph C M o base) (G' : Graph C M' o' base'),
      eraseEdgeGraph C h ho hd hd' hbase G = G' →
      mk k M o base (s G').1 (s G').2 = mk k M o base G.1 G.2 := fun G G' hG =>
    mk_eq_mk_of_eraseEdgeGraph_eq h ho hd hd' hbase hbase' ((hs G').trans hG.symm)
  obtain ⟨σ, hσ⟩ : ∃ σ : space k C M' o' base' →ₗ[k] space k C M o base,
      ∀ (X' : E' → C) (ψ' : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' X' f'),
        σ (mk k M' o' base' X' ψ') = mk k M o base (s ⟨X', ψ'⟩).1 (s ⟨X', ψ'⟩).2 := by
    refine ⟨lift (fun X' ψ' => mk k M o base (s ⟨X', ψ'⟩).1 (s ⟨X', ψ'⟩).2) ?_ ?_ ?_,
      fun X' ψ' => lift_mk _ _ _ _ X' ψ'⟩
    · intro X' ψ' ψ₁ ψ₂ f' hψ hf
      obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
      obtain ⟨f₀, h1, h2⟩ := addVertex_add hc (fun b e => signed b (X e)) c m f' hψ hf
      have e : ∀ φ : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e' => X (h.edgeMap e')) f',
          mk k M o base (s ⟨_, φ⟩).1 (s ⟨_, φ⟩).2 =
            mk k M o base X (addVertex hc (fun b e => signed b (X e)) c m φ) := fun φ =>
        hfib ⟨X, addVertex hc (fun b e => signed b (X e)) c m φ⟩ _
          (congrArg (Sigma.mk _) (eraseEdgeVertex_addVertex hc X c m hmc φ))
      rw [e ψ', e ψ₁, e ψ₂]
      exact mk_add f₀ h1 h2
    · intro X' ψ' ψ₁ f' a hψ hf
      obtain ⟨X, rfl, c, m, hmc, -⟩ := exists_section hc X'
      obtain ⟨f₀, h1, h2⟩ := addVertex_smul hc (fun b e => signed b (X e)) c m f' a hψ hf
      have e : ∀ φ : ∀ f', 𝟙_ C ⟶ boundaryWord M' o' base' (fun e' => X (h.edgeMap e')) f',
          mk k M o base (s ⟨_, φ⟩).1 (s ⟨_, φ⟩).2 =
            mk k M o base X (addVertex hc (fun b e => signed b (X e)) c m φ) := fun φ =>
        hfib ⟨X, addVertex hc (fun b e => signed b (X e)) c m φ⟩ _
          (congrArg (Sigma.mk _) (eraseEdgeVertex_addVertex hc X c m hmc φ))
      rw [e ψ', e ψ₁]
      exact mk_smul f₀ a h1 h2
    · intro X' Y' g' μ'
      obtain ⟨X, Y, g, μ, h1, h2⟩ :=
        exists_slide_eraseEdgeGraph_eq h ho hd hd' hbase hbase' g' μ'
      rw [hfib _ _ h1, hfib _ _ h2]
      exact mk_slide g μ
  have hτ : ∀ (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base X f),
      eraseEdgeNet k C h ho hd hd' hbase hbase' (mk k M o base X ψ) =
        mk k M' o' base' (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).1
          (eraseEdgeGraph C h ho hd hd' hbase ⟨X, ψ⟩).2 := fun X ψ => lift_mk _ _ _ _ X ψ
  refine Function.bijective_iff_has_inverse.2 ⟨σ, fun x => ?_, fun y => ?_⟩
  · refine LinearMap.congr_fun (hom_ext (φ := σ ∘ₗ eraseEdgeNet k C h ho hd hd' hbase hbase')
      (φ' := LinearMap.id) fun X ψ => ?_) x
    rw [LinearMap.comp_apply, hτ, hσ, LinearMap.id_apply]
    exact hfib ⟨X, ψ⟩ _ rfl
  · refine LinearMap.congr_fun (hom_ext (φ := eraseEdgeNet k C h ho hd hd' hbase hbase' ∘ₗ σ)
      (φ' := LinearMap.id) fun X' ψ' => ?_) y
    rw [LinearMap.comp_apply, hσ, hτ, LinearMap.id_apply, hs]

end Net

end StringNet
