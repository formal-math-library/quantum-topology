import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.BoxRoom
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes
import Canon.Other.Proofs.Lemmas.HigherCategory.SimplicialSpace.AppendVertex

/-!
# Boxes of one index ending at one vertex

Over an index over `k` and a vertex of `Δ^a`, the families of interior boxes with that index whose
simplices end at that vertex form a category with weakly contractible nerve. Its inclusion into
the families mapping to the index and the vertex has weakly contractible categories of structured
arrows.

## Main results

* `Canon.Bordism.FamilyBoxes.isWeakEquivalence_terminalFrom_nerve_at`
* `Canon.Bordism.FamilyBoxes.at_toComma_final`
-/

open CategoryTheory Limits Opposite

namespace Canon.Bordism

variable {n : ℕ} {k : MultiSimplex n} {a : SimplexCategory}

/-- The ends of interior boxes over each simplex, under pullback. -/
noncomputable def BoxEnds.boxesFunctor (I : IntervalGrid (fun i ↦ (k i).len) a.len) (θ : Over k) :
    (Over a)ᵒᵖ ⥤ Preord.{0} where
  obj A := Preord.of {z : BoxEnds θ A.unop // z.IsBoxes I}
  map g := Preord.ofHom
    ⟨fun z ↦ ⟨pull g.unop z.1, z.2.pull g.unop⟩, fun _ _ h ↦ (pull g.unop).monotone h⟩
  map_id _ := Preord.ext fun z ↦ Subtype.ext (pull_id z.1)
  map_comp g g' := Preord.ext fun z ↦ Subtype.ext (pull_comp g'.unop g.unop z.1)

theorem BoxEnds.Contains.pull {θ : Over k} {A A' : Over a} {T : Type} [TopologicalSpace T]
    {j : MultiSimplex n} {ψ : θ.left ⟶ j} {L R : ∀ i, Fin (j i).len → C(T, ℝ)}
    {f : C(T, TopologicalSimplex A.left.len)} (g : A ⟶ A') {z : BoxEnds θ A'}
    (hz : z.Contains ((TopologicalSimplex.map g.left).comp f) ψ L R) :
    (BoxEnds.pull g z).Contains f ψ L R :=
  fun i e γ h s ↦ hz i e γ h s

namespace FamilyBoxes

variable (I : IntervalGrid (fun i ↦ (k i).len) a.len) (θ : Over k) (r : Fin (a.len + 1))

/-- The families of boxes with index `θ` over `k` whose simplices end at `r`, and the maps over
the identity of the index. -/
abbrev At : Type :=
  OrderTotal ((EndsAt r).ι.op ⋙ BoxEnds.boxesFunctor I θ)

namespace At

/-- The family of boxes. -/
noncomputable def forget : At I θ r ⥤ FamilyBoxes k I where
  obj X :=
    { base := X.base.obj.left
      toParam := X.base.obj.hom
      index := θ.left
      over := θ.hom
      left := X.point.1.left
      right := X.point.1.right
      left_lt_right := X.point.2.left_lt_right
      left_mem := X.point.2.left_mem
      right_mem := X.point.2.right_mem
      ordered := X.point.2.ordered }
  map {X Y} g :=
    { base := g.base.hom.left
      index := 𝟙 _
      base_comp := Over.w g.base.hom
      index_comp := Category.id_comp _
      nests := fun i e γ h s ↦ by
        obtain rfl : γ = e := h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
        exact ⟨(OrderTotal.Hom.le g ⟨i, γ⟩).1 s, (OrderTotal.Hom.le g ⟨i, γ⟩).2 s⟩ }
  map_id X := FamilyBoxes.hom_ext rfl rfl
  map_comp f g := FamilyBoxes.hom_ext rfl (Category.id_comp _).symm

/-- The families as families mapping to the index and the vertex. -/
noncomputable def toComma : At I θ r ⥤ CostructuredArrow (toOver k I) (op θ, r) where
  obj X := CostructuredArrow.mk (Y := (forget I θ r).obj X)
    (((Over.homMk (V := Over.mk θ.hom) (𝟙 θ.left) (Category.id_comp _)).op,
      homOfLE X.base.property.le) : (toOver k I).obj ((forget I θ r).obj X) ⟶ (op θ, r))
  map g := CostructuredArrow.homMk ((forget I θ r).map g)
    (Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Category.id_comp _)))
      (Subsingleton.elim _ _))
  map_id X := CostructuredArrow.hom_ext _ _ ((forget I θ r).map_id X)
  map_comp f g := CostructuredArrow.hom_ext _ _ ((forget I θ r).map_comp f g)

end At

/-- The boxes of an index ending at a vertex form a category with weakly contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_at :
    IsWeakEquivalence (terminal.from (nerve (At I θ r))) :=
  OrderTotal.isWeakEquivalence_terminalFrom_nerve _
    (fun A ↦ BoxEnds.isWeakEquivalence_terminalFrom_nerve (P := {z | z.IsBoxes I})
      (BoxEnds.exists_isBoxes I θ A.obj) (fun _ h ↦ h) (fun _ _ _ _ _ h ↦ h)
      (fun _ _ _ _ _ h ↦ h))
    EndsAt.isWeakEquivalence_terminalFrom_nerve

variable {I θ r} (x : CostructuredArrow (toOver k I) (op θ, r))

/-- The map of indices of an object over the index and the vertex. -/
def indexMap : θ.left ⟶ x.left.index :=
  x.hom.1.unop.left

theorem indexMap_over : indexMap x ≫ x.left.over = θ.hom :=
  Over.w x.hom.1.unop

/-- The simplex of an object over the index and the vertex. -/
abbrev simplex : Over a :=
  Over.mk x.left.toParam

/-- Over each simplex under that of `x`, ending at the vertex, the ends of interior boxes which
contain those of `x`. -/
noncomputable def containing : (StructuredArrow (simplex x) (EndsAt r).ι)ᵒᵖ ⥤ Preord.{0} where
  obj A := Preord.of {z : BoxEnds θ A.unop.right.obj // z.IsBoxes I ∧
    z.Contains (TopologicalSimplex.map A.unop.hom.left) (indexMap x) x.left.left x.left.right}
  map {A B} g := Preord.ofHom
    ⟨fun z ↦ ⟨BoxEnds.pull g.unop.right.hom z.1, z.2.1.pull _, BoxEnds.Contains.pull _ (by
      have h : B.unop.hom.left ≫ g.unop.right.hom.left = A.unop.hom.left :=
        congrArg Over.Hom.left (StructuredArrow.w g.unop)
      rw [← TopologicalSimplex.map_comp]
      exact (congrArg (fun φ ↦ z.1.Contains (TopologicalSimplex.map φ) _ _ _) h).mpr z.2.2)⟩,
          fun _ _ h ↦ (BoxEnds.pull g.unop.right.hom).monotone h⟩
  map_id A := Preord.ext fun z ↦ Subtype.ext (BoxEnds.pull_id z.1)
  map_comp g g' := Preord.ext fun z ↦ Subtype.ext
    (BoxEnds.pull_comp g'.unop.right.hom g.unop.right.hom z.1)

/-- The simplices under that of `x` over which some boxes contain those of `x`. -/
abbrev HasRoom : ObjectProperty (StructuredArrow (simplex x) (EndsAt r).ι) :=
  fun A ↦ Nonempty ((containing x).obj (op A))

theorem index_eq (S : StructuredArrow x (At.toComma I θ r)) :
    S.hom.left.index = indexMap x :=
  (Category.id_comp _).symm.trans
    (congrArg (fun h ↦ h.1.unop.left) (CostructuredArrow.w S.hom))

/-- The inclusion of the boxes of an index ending at a vertex into those mapping to the index and
the vertex is final: its categories of structured arrows have weakly contractible nerves. -/
theorem at_toComma_final :
    IsWeakEquivalence (terminal.from (nerve (StructuredArrow x (At.toComma I θ r)))) := by
  let M := (HasRoom x).ι.op ⋙ containing x
  have hM : IsWeakEquivalence (terminal.from (nerve (OrderTotal M))) := by
    refine OrderTotal.isWeakEquivalence_terminalFrom_nerve M (fun A ↦ ?_) ?_
    · exact BoxEnds.isWeakEquivalence_terminalFrom_nerve
        (P := {z | z.IsBoxes I ∧ z.Contains (TopologicalSimplex.map A.obj.hom.left) (indexMap x)
          x.left.left x.left.right})
        (let ⟨z⟩ := A.property; ⟨z.1, z.2⟩) (fun _ h ↦ h.1)
        (fun _ _ hy _ hz h ↦ ⟨h, hy.2.splice hz.2⟩) (fun _ _ hy _ hz h ↦ ⟨h, hy.2.join hz.2⟩)
    · refine EndsAt.isWeakEquivalence_terminalFrom_nerve_under (c := simplex x)
        (leOfHom x.hom.2) (HasRoom x) (fun g h ↦ h.map ((containing x).map g.op)) ?_
      let c' := EndsAt.append (simplex x) (leOfHom x.hom.2)
      let ι := EndsAt.face (simplex x) (leOfHom x.hom.2)
      have hι : ∀ s, TopologicalSimplex.map c'.obj.hom (TopologicalSimplex.map ι.left s) =
          TopologicalSimplex.map x.left.toParam s := fun s ↦ by
        rw [← ContinuousMap.comp_apply, ← TopologicalSimplex.map_comp, Over.w ι]
        rfl
      obtain ⟨z, hz, hz'⟩ := BoxEnds.exists_isBoxes_contains (I := I) (θ := θ) (A := c'.obj)
        (f := TopologicalSimplex.map ι.left)
        (TopologicalSimplex.isClosedEmbedding_map (EndsAt.face_injective _ _))
        x.left.over (indexMap x) (indexMap_over x) (L := x.left.left) (R := x.left.right)
        (fun i e s ↦ by rw [hι]; exact x.left.left_mem i e s)
        (fun i e s ↦ by rw [hι]; exact x.left.right_mem i e s) x.left.ordered
      exact ⟨⟨z, hz, hz'⟩⟩
  let F : StructuredArrow x (At.toComma I θ r) ⥤ OrderTotal M :=
    { obj := fun S ↦
        { base := ⟨StructuredArrow.mk (Y := S.right.base)
              (Over.homMk (U := simplex x) S.hom.left.base S.hom.left.base_comp),
            ⟨⟨S.right.point.1, S.right.point.2, fun i e γ h s ↦
              S.hom.left.nests i e γ (by rw [index_eq]; exact h) s⟩⟩⟩
          point := ⟨S.right.point.1, S.right.point.2, fun i e γ h s ↦
            S.hom.left.nests i e γ (by rw [index_eq]; exact h) s⟩ }
      map := fun {S S'} g ↦ ⟨ObjectProperty.homMk (StructuredArrow.homMk g.right.base
        (Over.OverMorphism.ext (congrArg (fun h ↦ h.left.base) (StructuredArrow.w g)))),
        OrderTotal.Hom.le g.right⟩ }
  let G : OrderTotal M ⥤ StructuredArrow x (At.toComma I θ r) :=
    { obj := fun T ↦ StructuredArrow.mk
        (Y := (⟨T.base.obj.right, ⟨T.point.1, T.point.2.1⟩⟩ : At I θ r))
        (CostructuredArrow.homMk
          { base := T.base.obj.hom.left
            index := indexMap x
            base_comp := Over.w T.base.obj.hom
            index_comp := indexMap_over x
            nests := T.point.2.2 }
          (Prod.ext (Quiver.Hom.unop_inj (Over.OverMorphism.ext (Category.id_comp _)))
            (Subsingleton.elim _ _)))
      map := fun {T T'} g ↦ StructuredArrow.homMk ⟨g.base.hom.right, OrderTotal.Hom.le g⟩
        (CostructuredArrow.hom_ext _ _ (FamilyBoxes.hom_ext
          (congrArg Over.Hom.left (StructuredArrow.w g.base.hom)) (Category.id_comp _))) }
  let η : 𝟭 _ ⟶ F ⋙ G :=
    { app := fun S ↦ StructuredArrow.homMk (𝟙 S.right : S.right ⟶ ((F ⋙ G).obj S).right)
        (CostructuredArrow.hom_ext _ _ (FamilyBoxes.hom_ext (Category.comp_id _)
          ((Category.id_comp _).trans (index_eq x S))))
      naturality := fun S S' g ↦ StructuredArrow.hom_ext _ _ (OrderTotal.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)) }
  have := (isWeakEquivalence_nerveMap_of_eqvGen F G (.symm _ _ (.rel _ _ ⟨η⟩))
    (.rel _ _ ⟨{ app := fun T ↦ 𝟙 T }⟩)).comp hM
  rwa [terminal.comp_from] at this

end FamilyBoxes

end Canon.Bordism
