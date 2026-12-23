/-
The parts of the stages of a tower over a vertex as spaces of morphisms.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerEdges
import Canon.Lemmas.StableMappingClass.Trace.Proofs.StageSlide

/-!
# The stages of a tower over a vertex

Over a vertex `A` with time before that of the `i`th vertex `b` of a tower, the chains of length
one that end at `b` are the morphisms with positive boundary from `A` to `b`.  Prolonging along
the tower adds the bordism of the edge at the end, and precomposition by an edge adds its bordism
at the beginning.

## Main definitions

* `StableMappingClass.HomSpaces.positiveHom A B`: the morphisms with positive boundary.
* `StableMappingClass.HomSpaces.unionLeft`, `StableMappingClass.HomSpaces.unionRight`: the maps
  given by adding a bordism.
* `StableMappingClass.HomSpaces.stageToHom`: the graph of a chain of a stage.

## Main results

* `StableMappingClass.HomSpaces.bijective_stageToHom`
* `StableMappingClass.HomSpaces.stageToHom_link`
* `StableMappingClass.HomSpaces.stageToHom_precomp`
-/

open Bundle CategoryTheory Simplicial Opposite HigherBord CobordismProgram
open CobordismProgram.Bisimplicial CobordismProgram.LongManifold
open StableMappingClass.TimeBounded StableMappingClass.GroupCompletion StableMappingClass.Trace
open StableMappingClass.PositiveBoundary (Reaches slice slice_preimage_map IsPositiveBordism)
open StableMappingClass.Classifying (homSSet IsHomGraph constObj constObj_time
  exists_bordism_graph_eq)

noncomputable section

namespace StableMappingClass.HomSpaces

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l : ℕ}

/-- A bordism between constant families has positive boundary when its slices reach the outgoing
time. -/
theorem isPositiveBordism_constObj_iff {A B : CobObj F E d 0}
    (W : Bordism (constObj A l) (constObj B l)) :
    IsPositiveBordism W ↔ ∀ s, Reaches (slice W.graph s) Prod.snd
      (A.time (ExtSimplex.vertex 0)) (B.time (ExtSimplex.vertex 0)) :=
  forall_congr' fun s => by rw [constObj_time, constObj_time]

/-- The members with positive boundary. -/
def positiveHom (A B : CobObj F E d 0) : (homSSet A B).Subcomplex where
  obj D := {G | ∀ s, Reaches (slice G.1 s) Prod.snd
    (A.time (ExtSimplex.vertex 0)) (B.time (ExtSimplex.vertex 0))}
  map θ G hG s := by
    change Reaches (slice (GraphInf.map _ ⁻¹' G.1) s) _ _ _
    rw [slice_preimage_map]
    exact hG _

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The pullback of a graph over a point to a simplex, pulled back again, is the pullback. -/
theorem map_preimage_constant (G : Set (GraphInf F E 1 0)) {m : ℕ}
    (f : Fin (m + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' (GraphInf.map (fun _ : Fin (l + 1) => (0 : Fin 1)) ⁻¹' G) =
      GraphInf.map (fun _ : Fin (m + 1) => (0 : Fin 1)) ⁻¹' G :=
  Set.ext fun z => Iff.of_eq (congrArg (· ∈ G) (GraphInf.map_comp f (fun _ => 0) z).symm)

variable {A B C : CobObj F E d 0}

/-- Adding a fixed bordism at the beginning. -/
def unionLeft (W : Bordism A B) (C : CobObj F E d 0) : homSSet B C ⟶ homSSet A C where
  app D := ↾fun G => ⟨GraphInf.map (fun _ => 0) ⁻¹' W.graph ∪ G.1, by
    obtain ⟨V, hV⟩ := G.2
    exact ⟨(W.pullback fun _ => 0).comp V, congrArg (_ ∪ ·) hV⟩⟩
  naturality D D' θ := by
    refine ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_
    exact (Set.preimage_union.trans
      (congrArg (fun x => x ∪ GraphInf.map θ.unop.toOrderHom ⁻¹' G.1)
        (map_preimage_constant W.graph θ.unop.toOrderHom))).symm

/-- Adding a fixed bordism at the end. -/
def unionRight (A : CobObj F E d 0) (W : Bordism B C) : homSSet A B ⟶ homSSet A C where
  app D := ↾fun G => ⟨G.1 ∪ GraphInf.map (fun _ => 0) ⁻¹' W.graph, by
    obtain ⟨V, hV⟩ := G.2
    exact ⟨V.comp (W.pullback fun _ => 0), congrArg (· ∪ _) hV⟩⟩
  naturality D D' θ := by
    refine ConcreteCategory.hom_ext _ _ fun G => Subtype.ext ?_
    exact (Set.preimage_union.trans
      (congrArg (fun x => GraphInf.map θ.unop.toOrderHom ⁻¹' G.1 ∪ x)
        (map_preimage_constant W.graph θ.unop.toOrderHom))).symm

/-- Adding a bordism with positive boundary at the beginning keeps positive boundary. -/
theorem unionLeft_mem {W : Bordism A B} (hW : IsPositiveBordism W) {D : SimplexCategoryᵒᵖ}
    {G : (homSSet B C).obj D} (hG : G ∈ (positiveHom B C).obj D) :
    (unionLeft W C).app D G ∈ (positiveHom A C).obj D := by
  obtain ⟨V, hV⟩ := G.2
  have hWp : IsPositiveBordism (W.pullback fun _ : Fin (D.unop.len + 1) => 0) :=
    PositiveBoundary.isPositive_pullback (fun _ : Fin (D.unop.len + 1) => (0 : Fin 1))
      (g := (CobHom.bordism W : A ⟶ B)) hW
  have h := (isPositiveBordism_constObj_iff _).1 (IsPositiveBordism.comp hWp
    (show IsPositiveBordism V from (isPositiveBordism_constObj_iff V).2 (by rw [hV]; exact hG)))
  show ∀ s, Reaches (slice (GraphInf.map (fun _ => 0) ⁻¹' W.graph ∪ G.1) s) _ _ _
  rw [← hV]
  exact h

/-- Adding a bordism with positive boundary at the end keeps positive boundary. -/
theorem unionRight_mem {W : Bordism B C} (hW : IsPositiveBordism W) {D : SimplexCategoryᵒᵖ}
    {G : (homSSet A B).obj D} (hG : G ∈ (positiveHom A B).obj D) :
    (unionRight A W).app D G ∈ (positiveHom A C).obj D := by
  obtain ⟨V, hV⟩ := G.2
  have hWp : IsPositiveBordism (W.pullback fun _ : Fin (D.unop.len + 1) => 0) :=
    PositiveBoundary.isPositive_pullback (fun _ : Fin (D.unop.len + 1) => (0 : Fin 1))
      (g := (CobHom.bordism W : B ⟶ C)) hW
  have h := (isPositiveBordism_constObj_iff _).1 (IsPositiveBordism.comp
    (show IsPositiveBordism V from (isPositiveBordism_constObj_iff V).2 (by rw [hV]; exact hG))
    hWp)
  show ∀ s, Reaches (slice (G.1 ∪ GraphInf.map (fun _ => 0) ⁻¹' W.graph) s) _ _ _
  rw [← hV]
  exact h

/-- The vertex under a map of the point to the families of objects. -/
abbrev pointObj (a : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) : CobObj F E d 0 :=
  objAt a (point (op ⦋0⦌))

/-- The value of a map out of the point at a simplex is constant. -/
theorem app_point_eq {p : ℕ} (a : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋p⦌))
    (L : SimplexCategoryᵒᵖ) (κ : (Δ[0] : SSet.{0}).obj L) :
    a.app L κ = ((boundedNerve F E d).obj (op ⦋p⦌)).map
      (SimplexCategory.const L.unop ⦋0⦌ 0).op (a.app _ (point (op ⦋0⦌))) := by
  rw [map_app_point]
  exact congrArg (a.app L) (SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The objects at a simplex of the point are the constant family at the vertex. -/
theorem objAt_eq_constObj (a : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋0⦌))
    (L : SimplexCategoryᵒᵖ) (κ : (Δ[0] : SSet.{0}).obj L) :
    objAt a κ = constObj (pointObj a) L.unop.len :=
  congrArg (fun x : BoundedChain F E d 0 L.unop.len => chainObj x 0) (app_point_eq a L κ)

/-- The graph of an edge over the point is the constant one. -/
theorem chainGraph_app_point (f : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋1⦌))
    (L : SimplexCategoryᵒᵖ) (κ : (Δ[0] : SSet.{0}).obj L) {G : Set (GraphInf F E 1 0)}
    (hG : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain F E d 1 0) = some G) :
    chainGraph (f.app L κ : BoundedChain F E d 1 L.unop.len) =
      some (GraphInf.map (fun _ => (0 : Fin 1)) ⁻¹' G) := by
  refine (congrArg (chainGraph (F := F) (E := E) (d := d) (l := L.unop.len))
    (app_point_eq f L κ)).trans ?_
  exact (chainGraph_map (F := F) (E := E) (d := d) _ _).trans (congrArg (Option.map _) hG)

variable {T : Tower (boundedNerve F E d)} (hZ : HasExtensions (boundedNerve F E d))
  (a : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋0⦌)) {i : ℕ}

/-- A chain of a late stage is a bordism between the constant families. -/
theorem exists_bordism_stage
    (h : (pointObj a).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    {L : SimplexCategoryᵒᵖ} (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj i).obj L) :
    ∃ W : Bordism (constObj (pointObj a) L.unop.len)
        (constObj (pointObj (T.vertex i)) L.unop.len),
      IsPositiveBordism W ∧
      chainGraph (z.1.1.1 : BoundedChain F E d 1 L.unop.len) = some W.graph := by
  have e₀ : chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 0 = constObj (pointObj a) _ :=
    (chainObj_zero_stage hZ z).trans (objAt_eq_constObj a L _)
  have e₁ : chainObj (z.1.1.1 : BoundedChain F E d 1 L.unop.len) 1 =
      constObj (pointObj (T.vertex i)) _ :=
    (chainObj_one_stage hZ z).trans (objAt_eq_constObj (T.vertex i) L _)
  obtain ⟨W, hW, hWp⟩ := Trace.exists_bordism
    (x := (z.1.1.1 : BoundedChain F E d 1 L.unop.len)) fun s => by
    rw [e₀, e₁, constObj_time, constObj_time]
    exact h
  obtain ⟨W', hW'⟩ := exists_bordism_graph_eq e₀ e₁ W
  refine ⟨W', fun s => ?_, (congrArg CobHom.graph? hW).trans (congrArg some hW'.symm)⟩
  rw [hW', ← e₀, ← e₁]
  exact hWp s

variable (h : (pointObj a).time (ExtSimplex.vertex 0) <
  (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))

/-- The member of the morphisms that is the graph of a chain of a late stage. -/
def stageToHom : (T.fibreSequence hZ (op ⦋0⦌) a).obj i ⟶
    (positiveHom (pointObj a) (pointObj (T.vertex i)) : SSet.{0}) where
  app L := ↾fun z => ⟨⟨(chainGraph (z.1.1.1 : BoundedChain F E d 1 L.unop.len)).getD ∅, by
      obtain ⟨W, -, hW⟩ := exists_bordism_stage hZ a h z
      exact ⟨W, by rw [hW]; rfl⟩⟩, by
    obtain ⟨W, hWp, hW⟩ := exists_bordism_stage hZ a h z
    show ∀ s, Reaches (slice ((chainGraph _).getD ∅) s) _ _ _
    intro s
    rw [hW]
    exact (isPositiveBordism_constObj_iff W).1 hWp s⟩
  naturality L L' θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Subtype.ext ?_)
    obtain ⟨W, -, hW⟩ := exists_bordism_stage hZ a h z
    have hm : chainGraph (((boundedNerve F E d).obj (op ⦋1⦌)).map θ z.1.1.1 :
        BoundedChain F E d 1 L'.unop.len) = some (GraphInf.map θ.unop.toOrderHom ⁻¹' W.graph) :=
      (chainGraph_map (F := F) (E := E) (d := d) θ.unop _).trans (congrArg (Option.map _) hW)
    exact (congrArg (Option.getD · ∅) hm).trans
      (congrArg (fun o : Option _ => GraphInf.map θ.unop.toOrderHom ⁻¹' o.getD ∅) hW).symm

/-- A chain of a late stage has the graph of its member. -/
theorem chainGraph_eq_stageToHom {L : SimplexCategoryᵒᵖ}
    (z : ((T.fibreSequence hZ (op ⦋0⦌) a).obj i).obj L) :
    chainGraph (z.1.1.1 : BoundedChain F E d 1 L.unop.len) =
      some ((stageToHom hZ a h).app L z).1.1 := by
  obtain ⟨W, -, hW⟩ := exists_bordism_stage hZ a h z
  exact hW.trans (congrArg (fun o : Option _ => some (o.getD ∅)) hW).symm

/-- **A late stage over a vertex is the space of morphisms with positive boundary.** -/
theorem bijective_stageToHom (L : SimplexCategoryᵒᵖ) :
    Function.Bijective ((stageToHom hZ a h).app L) := by
  constructor
  · intro z z' e
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · refine chain_ext (F := F) (E := E) (d := d) (l := L.unop.len) ?_ ?_ ?_
      · rw [chainObj_zero_stage hZ z, chainObj_zero_stage hZ z', objAt_eq_constObj,
          objAt_eq_constObj]
      · rw [chainObj_one_stage hZ z, chainObj_one_stage hZ z']
      · rw [chainGraph_eq_stageToHom hZ a h z, chainGraph_eq_stageToHom hZ a h z', e]
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · intro G
    obtain ⟨V, hV⟩ := G.1.2
    obtain ⟨W, hW⟩ := exists_bordism_graph_eq (objAt_eq_constObj a L (point L)).symm
      (objAt_eq_constObj (T.vertex i) L (point L)).symm V
    have hWp : IsPositiveBordism W := fun s => by
      rw [hW, hV, objAt_eq_constObj, objAt_eq_constObj, constObj_time, constObj_time]
      exact (show ∀ s, Reaches (slice G.1.1 s) Prod.snd _ _ from G.2) s
    let x : BoundedChain F E d 1 L.unop.len := ComposableArrows.mk₁
      (⟨⟨CobHom.bordism W, hWp⟩⟩ :
        (a.app L (point L) : BoundedChain F E d 0 L.unop.len).obj 0 ⟶
          ((T.vertex i).app L (point L) : BoundedChain F E d 0 L.unop.len).obj 0)
    exact ⟨⟨(⟨x, ComposableArrows.ext₀ rfl⟩, point L), ComposableArrows.ext₀ rfl⟩,
      Subtype.ext (Subtype.ext (hW.trans hV))⟩

/-- **Prolonging along the tower adds the bordism of its edge at the end.** -/
theorem stageToHom_link (h' : (pointObj a).time (ExtSimplex.vertex 0) <
      (pointObj (T.vertex (i + 1))).time (ExtSimplex.vertex 0))
    {W : Bordism (pointObj (T.vertex i)) (pointObj (T.vertex (i + 1)))}
    (hW : chainGraph ((T.edge i).app _ (point (op ⦋0⦌)) : BoundedChain F E d 1 0) =
      some W.graph) :
    (T.fibreSequence hZ (op ⦋0⦌) a).map (homOfLE (Nat.le_add_right i 1)) ≫ stageToHom hZ a h' ≫
        (positiveHom _ _).ι =
      stageToHom hZ a h ≫ (positiveHom _ _).ι ≫ unionRight (pointObj a) W := by
  rw [T.fibreSequence_map_succ hZ (op ⦋0⦌) a i]
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  obtain ⟨y, ⟨hy₁, hy₂⟩, -⟩ := T.exists_extension hZ z.1.1
  have hlink : (Tower.linkFun hZ z.1.1).1 =
      act (boundedNerve F E d) (SimplexCategory.δ 1) (l := L) y :=
    (Tower.linkFun_eq hZ z.1.1 hy₁ hy₂).trans
      (congrArg (act (boundedNerve F E d) · y) Trace.extendLast_front_zero)
  have hg : chainGraph ((Tower.linkFun hZ z.1.1).1 : BoundedChain F E d 1 L.unop.len) =
      some (((stageToHom hZ a h).app L z).1.1 ∪
        GraphInf.map (fun _ => (0 : Fin 1)) ⁻¹' W.graph) := by
    refine (congrArg (chainGraph (F := F) (E := E) (d := d)) hlink).trans
      ((chainGraph_long y front_one lastEdge_one rfl).trans ?_)
    exact congrArg₂ (Option.merge (· ∪ ·))
      ((congrArg (chainGraph (F := F) (E := E) (d := d)) hy₁).trans
        (chainGraph_eq_stageToHom hZ a h z))
      ((congrArg (chainGraph (F := F) (E := E) (d := d)) hy₂).trans
        (chainGraph_app_point (T.edge i) L (point L) hW))
  exact (congrArg (fun o : Option _ => o.getD ∅) hg :)

variable (f : Δ[0] ⟶ (boundedNerve F E d).obj (op ⦋1⦌))

/-- **Precomposition by an edge adds its bordism at the beginning.** -/
theorem stageToHom_precomp
    (h₀ : (pointObj (f ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op)).time
      (ExtSimplex.vertex 0) < (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    (h₁ : (pointObj (f ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op)).time
      (ExtSimplex.vertex 0) < (pointObj (T.vertex i)).time (ExtSimplex.vertex 0))
    {W : Bordism (pointObj (f ≫ (boundedNerve F E d).map (SimplexCategory.δ 1).op))
      (pointObj (f ≫ (boundedNerve F E d).map (SimplexCategory.δ 0).op))}
    (hW : chainGraph (f.app _ (point (op ⦋0⦌)) : BoundedChain F E d 1 0) = some W.graph) :
    (T.precompSequence hZ f).app i ≫ stageToHom hZ _ h₁ ≫ (positiveHom _ _).ι =
      stageToHom hZ _ h₀ ≫ (positiveHom _ _).ι ≫ unionLeft W _ := by
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  obtain ⟨y, rfl⟩ := ((T.liftsUniquely_stageForget hZ i).bijective_atTarget f L).2 z
  have hsrc := precompEdge_app (T.liftsUniquely_stageForget hZ i) f y
  have hg : chainGraph (((atSource (T.stageForget i) f).app L y).1.1.1 :
      BoundedChain F E d 1 L.unop.len) =
      some (GraphInf.map (fun _ => (0 : Fin 1)) ⁻¹' W.graph ∪
        ((stageToHom hZ _ h₀).app L ((atTarget (T.stageForget i) f).app L y)).1.1) := by
    refine (chainGraph_long (y.1.1.1 : BoundedChain F E d 2 L.unop.len) front_one rfl
      extendLast_δ_one).trans ?_
    refine congrArg₂ (Option.merge (· ∪ ·))
      ((congrArg (chainGraph (F := F) (E := E) (d := d)) y.2).trans
        (chainGraph_app_point f L y.1.2 hW))
      ((congrArg (chainGraph (F := F) (E := E) (d := d)) ?_).trans
        (chainGraph_eq_stageToHom hZ _ h₀ _))
    change act (boundedNerve F E d) _ y.1.1.1 = act (boundedNerve F E d) _ y.1.1.1
    congr 1
    ext k
    fin_cases k <;> rfl
  exact ((congrArg (fun w => (chainGraph (w.1.1.1 : BoundedChain F E d 1 L.unop.len)).getD ∅)
    hsrc).trans (congrArg (fun o : Option _ => o.getD ∅) hg) :)

end StableMappingClass.HomSpaces
