import Canon.Other.Proofs.HigherCategory.Quasicategory.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentTriangle

/-!
# Equivalence edges of coherent nerves

An edge of a mapping space from a vertex to the composite of two vertices gives a triangle of the
coherent nerve. So an arrow with an inverse up to edges of mapping spaces is an equivalence.

## Main results

* `Canon.coherentNerve.compositeTriangle`
* `Canon.coherentNerve.isEquivalenceEdge_coherentEdge`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open Canon.manifoldDiagram (middle middle_congr)

universe u

namespace Canon.coherentNerve

/-- Between two paths there is at most one inclusion. -/
theorem subsingleton_pathHom {J : Type*} [LinearOrder J] {x y : SimplicialThickening J}
    (p q : x ⟶ y) : Subsingleton (p ⟶ q) :=
  ⟨fun ⟨⟨⟨_⟩⟩⟩ ⟨⟨⟨_⟩⟩⟩ ↦ rfl⟩

variable {C : Type u} [EnrichedCategory SSet.{0} C] {A B D : C}

/-- The three objects of a composite, by position. -/
def corners (A B D : C) : Fin 3 → C :=
  Fin.cons A (Fin.cons B (Fin.cons D finZeroElim))

/-- The maps between the corners given by maps at the two short and at the long edge. -/
def cornersHom {L : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{0}] B).obj L)
    (g : (B ⟶[SSet.{0}] D).obj L) (h : (A ⟶[SSet.{0}] D).obj L) :
    ∀ i j : Fin 3, i ≤ j → (corners A B D i ⟶[SSet.{0}] corners A B D j).obj L :=
  Fin.cons (Fin.cons (fun _ ↦ (eId SSet.{0} A).app L PUnit.unit)
      (Fin.cons (fun _ ↦ f) (Fin.cons (fun _ ↦ h) finZeroElim)))
    (Fin.cons (Fin.cons (fun e ↦ absurd e (by decide))
        (Fin.cons (fun _ ↦ (eId SSet.{0} B).app L PUnit.unit)
          (Fin.cons (fun _ ↦ g) finZeroElim)))
      (Fin.cons (Fin.cons (fun e ↦ absurd e (by decide)) (Fin.cons (fun e ↦ absurd e (by decide))
        (Fin.cons (fun _ ↦ (eId SSet.{0} D).app L PUnit.unit) finZeroElim))) finZeroElim))

theorem cornersHom_self {L : SimplexCategoryᵒᵖ} (f : (A ⟶[SSet.{0}] B).obj L)
    (g : (B ⟶[SSet.{0}] D).obj L) (h : (A ⟶[SSet.{0}] D).obj L) (i : Fin 3) (e : i ≤ i) :
    cornersHom f g h i i e = (eId SSet.{0} (corners A B D i)).app L PUnit.unit := by
  fin_cases i <;> rfl

theorem cornersHom_map {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L') (f : (A ⟶[SSet.{0}] B).obj L)
    (g : (B ⟶[SSet.{0}] D).obj L) (h : (A ⟶[SSet.{0}] D).obj L) (i j : Fin 3) (e : i ≤ j) :
    (corners A B D i ⟶[SSet.{0}] corners A B D j).map u (cornersHom f g h i j e) =
      cornersHom ((A ⟶[SSet.{0}] B).map u f) ((B ⟶[SSet.{0}] D).map u g)
        ((A ⟶[SSet.{0}] D).map u h) i j e := by
  fin_cases i <;> fin_cases j
  · exact (NatTrans.naturality_apply (eId SSet.{0} A) u PUnit.unit).symm
  · rfl
  · rfl
  · exact absurd e (by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{0} B) u PUnit.unit).symm
  · rfl
  · exact absurd e (by decide)
  · exact absurd e (by decide)
  · exact (NatTrans.naturality_apply (eId SSet.{0} D) u PUnit.unit).symm

theorem cornersHom_congr {L : SimplexCategoryᵒᵖ} {f f' : (A ⟶[SSet.{0}] B).obj L}
    {g g' : (B ⟶[SSet.{0}] D).obj L} {h h' : (A ⟶[SSet.{0}] D).obj L} (ef : f = f') (eg : g = g')
    (eh : h = h') (i j : Fin 3) (e : i ≤ j) :
    cornersHom f g h i j e = cornersHom f' g' h' i j e := by
  subst ef eg eh
  rfl

/-- The simplices of a vertex. -/
abbrev constAt {X : SSet.{0}} (x : X.obj (op ⦋0⦌)) (L : SimplexCategoryᵒᵖ) : X.obj L :=
  X.map (SimplexCategory.const L.unop ⦋0⦌ 0).op x

theorem map_constAt {X : SSet.{0}} (x : X.obj (op ⦋0⦌)) {L L' : SimplexCategoryᵒᵖ} (u : L ⟶ L') :
    X.map u (constAt x L) = constAt x L' :=
  (X.map_comp_apply _ u x).symm.trans
    (congrArg (fun l ↦ X.map l x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

variable (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) (b : (B ⟶[SSet.{0}] D).obj (op ⦋0⦌))
  {c : (A ⟶[SSet.{0}] D).obj (op ⦋0⦌)}
  (H : SSet.Edge c ((eComp SSet.{0} A B D).app (op ⦋0⦌) (a, b)))

/-- The triangle of the coherent nerve on two vertices of mapping spaces and an edge to their
composite. -/
noncomputable def compositeTriangle :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋2⦌) where
  obj x := ForgetEnrichment.of SSet.{0} (corners A B D x.as.down)
  map x y :=
    { app := fun L ↦ ↾fun p ↦ cornersHom (constAt a L) (constAt b L)
        ((A ⟶[SSet.{0}] D).map (coherentTriangle.middleOp p) H.edge) x.as.down y.as.down
        (ULift.down_le.2 (SimplicialThickening.Path.le (i := x.as) (j := y.as) (p.obj 0)))
      naturality := fun L L' u ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
        refine Eq.trans ?_ (cornersHom_map u _ _ _ _ _ _).symm
        refine cornersHom_congr (map_constAt a u).symm (map_constAt b u).symm ?_ _ _ _
        exact (congrArg (fun g ↦ (A ⟶[SSet.{0}] D).map g H.edge) (rfl :
          coherentTriangle.middleOp ((nerve (x ⟶ y)).map u p) =
            coherentTriangle.middleOp p ≫ u)).trans
              ((A ⟶[SSet.{0}] D).map_comp_apply (coherentTriangle.middleOp p) u H.edge) }
  map_id x := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    cornersHom_self _ _ _ x.as.down _)
  map_comp x y z := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨i⟩⟩ := x
    obtain ⟨⟨j⟩⟩ := y
    obtain ⟨⟨k⟩⟩ := z
    have hij : i ≤ j := ULift.down_le.2 (SimplicialThickening.Path.le (p.1.obj 0))
    have hjk : j ≤ k := ULift.down_le.2 (SimplicialThickening.Path.le (p.2.obj 0))
    let m {x y : SimplicialThickening (ULift.{0} (Fin 3))} (q : (nerve (x ⟶ y)).obj L) :=
      (A ⟶[SSet.{0}] D).map (coherentTriangle.middleOp q) H.edge
    let pq := p.1.prod' p.2 ⋙ SimplicialThickening.compFunctor _ _ _
    show cornersHom (constAt a L) (constAt b L) (m pq) i k _ =
      (eComp SSet.{0} _ _ _).app L (cornersHom (constAt a L) (constAt b L) (m p.1) i j hij,
        cornersHom (constAt a L) (constAt b L) (m p.2) j k hjk)
    obtain rfl | hij' := eq_or_lt_of_le hij
    · rw [cornersHom_self, coherentTriangle.eId_comp_apply]
      refine congrArg (fun φ ↦ cornersHom _ _ φ i k _) (congrArg
        (fun g ↦ (A ⟶[SSet.{0}] D).map g H.edge) (congrArg Quiver.Hom.op
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ middle_congr ?_)))))
      refine ⟨fun hm ↦ hm.elim (fun hm ↦ ?_) id, fun hm ↦ Or.inr hm⟩
      rw [le_antisymm ((p.1.obj t).le_right _ hm) ((p.1.obj t).left_le _ hm)]
      exact (p.2.obj t).left
    obtain rfl | hjk' := eq_or_lt_of_le hjk
    · rw [cornersHom_self _ _ _ j hjk, coherentTriangle.comp_eId_apply]
      refine congrArg (fun φ ↦ cornersHom _ _ φ i j _) (congrArg
        (fun g ↦ (A ⟶[SSet.{0}] D).map g H.edge) (congrArg Quiver.Hom.op
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ middle_congr ?_)))))
      refine ⟨fun hm ↦ hm.elim id fun hm ↦ ?_, fun hm ↦ Or.inl hm⟩
      rw [le_antisymm ((p.2.obj t).le_right _ hm) ((p.2.obj t).left_le _ hm)]
      exact (p.1.obj t).right
    have hk : (k : ℕ) < 3 := k.2
    have h₁ : (i : ℕ) < j := hij'
    have h₂ : (j : ℕ) < k := hjk'
    obtain rfl : i = (0 : Fin 3) := Fin.ext (show (i : ℕ) = 0 by omega)
    obtain rfl : j = (1 : Fin 3) := Fin.ext (show (j : ℕ) = 1 by omega)
    obtain rfl : k = (2 : Fin 3) := Fin.ext (show (k : ℕ) = 2 by omega)
    show (A ⟶[SSet.{0}] D).map (coherentTriangle.middleOp pq) H.edge =
      (eComp SSet.{0} A B D).app L (constAt a L, constAt b L)
    have e : coherentTriangle.middleOp pq =
        (SimplexCategory.δ (0 : Fin 2)).op ≫ (SimplexCategory.const L.unop ⦋0⦌ 0).op :=
      congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦
        if_pos (Or.inl (p.1.obj t).right))))
    rw [e]
    exact (((A ⟶[SSet.{0}] D).map_comp_apply _ _ H.edge).trans
      (congrArg ((A ⟶[SSet.{0}] D).map (SimplexCategory.const L.unop ⦋0⦌ 0).op) H.tgt_eq)).trans
        (NatTrans.naturality_apply (eComp SSet.{0} A B D)
          (SimplexCategory.const L.unop ⦋0⦌ 0).op
          ((a, b) : ((A ⟶[SSet.{0}] B) ⊗ (B ⟶[SSet.{0}] D)).obj (op ⦋0⦌))).symm)

/-- The first edge of the triangle is the first vertex. -/
theorem δ_two_compositeTriangle :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).δ 2 (compositeTriangle a b H) =
      coherentEdge a :=
  edge_ext rfl rfl (heq_of_eq (((A ⟶[SSet.{0}] B).map_id_apply (op ⦋0⦌) a |> fun h ↦
    Eq.trans (congrArg (fun l ↦ (A ⟶[SSet.{0}] B).map l a)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) h).trans (edgeMap_coherentEdge a).symm))

/-- The second edge of the triangle is the second vertex. -/
theorem δ_zero_compositeTriangle :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).δ 0 (compositeTriangle a b H) =
      coherentEdge b :=
  edge_ext rfl rfl (heq_of_eq (((B ⟶[SSet.{0}] D).map_id_apply (op ⦋0⦌) b |> fun h ↦
    Eq.trans (congrArg (fun l ↦ (B ⟶[SSet.{0}] D).map l b)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))) h).trans (edgeMap_coherentEdge b).symm))

/-- The long edge of the triangle is the start of the edge. -/
theorem δ_one_compositeTriangle :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).δ 1 (compositeTriangle a b H) =
      coherentEdge c :=
  edge_ext rfl rfl (heq_of_eq ((Eq.trans (congrArg (fun l ↦ (A ⟶[SSet.{0}] D).map l H.edge)
    (congrArg Quiver.Hom.op (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ by
      fin_cases t
      exact if_neg (by
        rintro ⟨x, hx, e⟩
        rcases hx with rfl | rfl <;> exact absurd (congrArg ULift.down e) (by decide)))))))
          H.src_eq).trans (edgeMap_coherentEdge c).symm))

/-- The degenerate edge at the source of an edge given by a vertex is given by the identity. -/
theorem σ_δ_one_coherentEdge :
    (SimplicialNerve (ForgetEnrichment SSet.{0} C)).σ 0
        ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).δ 1 (coherentEdge a)) =
      coherentEdge ((eId SSet.{0} A).app (op ⦋0⦌) PUnit.unit) := by
  refine edge_ext rfl rfl (heq_of_eq (Eq.trans ?_ (edgeMap_coherentEdge _).symm))
  let σ := (SimplicialNerve (ForgetEnrichment SSet.{0} C)).δ 1 (coherentEdge a)
  let x : SimplicialThickening (ULift.{0} (Fin 1)) := ⟨⟨0⟩⟩
  have : Subsingleton (x ⟶ x) := ⟨fun p q ↦ SimplicialThickening.hom_ext _ _ _ _ fun t ↦ by
    rw [Subsingleton.elim t x.as]; exact iff_of_true p.left q.left⟩
  have key : ∀ p : (nerve (x ⟶ x)).obj (op ⦋0⦌),
      (σ.map x x).app (op ⦋0⦌) p = (eId SSet.{0} _).app (op ⦋0⦌) PUnit.unit := fun p ↦ by
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (σ.map_id x) (op ⦋0⦌)) PUnit.unit)
    exact congrArg ((σ.map x x).app (op ⦋0⦌)) (ComposableArrows.ext₀ (Subsingleton.elim _ _) :
      p = (eId SSet.{0} x).app (op ⦋0⦌) PUnit.unit)
  let x₀ : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let x₁ : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  exact key (((SimplicialThickening.functor
    (SimplexCategory.σ (0 : Fin 1)).toOrderHom.uliftMap).map x₀ x₁).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CoherentProjection.twoPointPath x₀ x₁
        (show (0 : Fin 2) ≤ 1 from Fin.zero_le _))))

/-- An arrow of a coherent nerve with an inverse up to edges of the mapping spaces from the
identities is an equivalence. -/
theorem isEquivalenceEdge_coherentEdge (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌))
    (b : (B ⟶[SSet.{0}] A).obj (op ⦋0⦌))
    (h : SSet.Edge ((eId SSet.{0} A).app (op ⦋0⦌) PUnit.unit)
      ((eComp SSet.{0} A B A).app (op ⦋0⦌) (a, b)))
    (h' : SSet.Edge ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit)
      ((eComp SSet.{0} B A B).app (op ⦋0⦌) (b, a))) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (coherentEdge a)) := by
  refine ⟨{ inv := SSet.Edge.mk (coherentEdge b) ?_ ?_
            homInvId := SSet.Edge.CompStruct.mk (compositeTriangle a b h)
              (δ_two_compositeTriangle a b h) (δ_zero_compositeTriangle a b h) ?_
            invHomId := SSet.Edge.CompStruct.mk (compositeTriangle b a h')
              (δ_two_compositeTriangle b a h') (δ_zero_compositeTriangle b a h') ?_ }⟩
  · exact vertex_ext rfl
  · exact vertex_ext rfl
  · exact (δ_one_compositeTriangle a b h).trans (σ_δ_one_coherentEdge a).symm
  · refine (δ_one_compositeTriangle b a h').trans ?_
    refine (σ_δ_one_coherentEdge b).symm.trans ?_
    exact congrArg ((SimplicialNerve (ForgetEnrichment SSet.{0} C)).σ 0) (vertex_ext rfl)

end Canon.coherentNerve
