import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomotopyCategoryProduct

/-!
# Paths of objects and squares in the homotopy category of a Segal space

Classes of paths in the space of objects form a functor to the homotopy category. A morphism given
by a simplex and paths to its ends is the simplex conjugated by the classes of the paths.

## Main definitions

* `SimplicialSpace.pathPoint`: the point of a homotopy fibre given by a simplex and edges.
* `SimplicialSpace.HomotopyCategory.ofPaths`: the functor on the path groupoid of the objects.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex

variable {X : SimplicialSpace} {a b : SimplexCategory}

/-- The point of a homotopy fibre given by a simplex and an edge to each of its vertices. -/
noncomputable def pathPoint {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} (σ : (X.obj (op a)) _⦋0⦌)
    (p : ∀ i, SSet.Edge (x i) ((X.vertexMap a i).app _ σ)) : (X.vertexFibre x) _⦋0⦌ where
  simplex := σ
  path i := edgePath (p i)
  path_zero i := edgePath_zero (p i)
  path_one i := edgePath_one (p i)

theorem pathPoint_edge {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} (σ : (X.obj (op a)) _⦋0⦌)
    (p : ∀ i, SSet.Edge (x i) ((X.vertexMap a i).app _ σ)) (i : Fin (a.len + 1)) :
    (VertexFibreSimplex.edge (pathPoint σ p) i).edge = (p i).edge :=
  pathEdge_edgePath (p i) (edgePath_zero _) (edgePath_one _)

theorem reindex_pathPoint {x : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌}
    {x' : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} (θ : a ⟶ b) (h : ∀ i, x' i = x (θ.toOrderHom i))
    {σ : (X.obj (op b)) _⦋0⦌} {σ' : (X.obj (op a)) _⦋0⦌} (hσ : (X.map θ.op).app _ σ = σ')
    (p : ∀ i, SSet.Edge (x i) ((X.vertexMap b i).app _ σ))
    (p' : ∀ i, SSet.Edge (x' i) ((X.vertexMap a i).app _ σ'))
    (hp : ∀ i, (p' i).edge = (p (θ.toOrderHom i)).edge) :
    SSet.mapπ₀ (vertexFibre.reindex θ h) (SSet.π₀.mk (pathPoint σ p)) =
      SSet.π₀.mk (pathPoint σ' p') := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext hσ (funext fun i ↦ ?_))
  exact congrArg (fun w ↦ snd _ _ ≫ SSet.yonedaEquiv.symm w) (hp i).symm

/-- An edge of simplices carrying the edges of one point to those of the other joins the points. -/
theorem π₀_mk_pathPoint_eq [∀ a, SSet.KanComplex (X.obj a)] {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    {σ τ : (X.obj (op a)) _⦋0⦌} (r : SSet.Edge σ τ)
    {p : ∀ i, SSet.Edge (x i) ((X.vertexMap a i).app _ σ)}
    {q : ∀ i, SSet.Edge (x i) ((X.vertexMap a i).app _ τ)}
    (h : ∀ i, cls (p i) ≫ cls (r.map (X.vertexMap a i)) = cls (q i)) :
    SSet.π₀.mk (pathPoint σ p) = SSet.π₀.mk (pathPoint τ q) :=
  π₀_mk_eq_of_related ⟨r, fun i ↦
    triangle_congr (h i) (pathPoint_edge σ p i).symm rfl (pathPoint_edge τ q i).symm⟩

/-- A point over the vertices of its simplex with constant paths. -/
theorem ofSimplex_eq_pathPoint {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (σ : (X.obj (op a)) _⦋0⦌) (h : ∀ i, x i = (X.vertexMap a i).app _ σ) :
    vertexFibre.ofSimplex σ h =
      pathPoint σ fun i ↦ (SSet.Edge.id (x i)).ofEq rfl (h i) := by
  refine VertexFibreSimplex.ext rfl (funext fun i ↦ ?_)
  have hsub : (snd (Δ[0] : SSet.{0}) Δ[1]) ≫ SSet.const (x i) = fst _ _ ≫ SSet.const (x i) := by
    simp
  exact hsub.symm.trans (congrArg (snd _ _ ≫ ·)
    (SSet.yonedaEquiv.injective ((yonedaEquiv_const_edge (x i)).trans
      (Equiv.apply_symm_apply _ _).symm)))

/-- A point of a homotopy fibre is given by its simplex and the edges of its paths. -/
theorem pathPoint_edge_eq_self [∀ a, SSet.KanComplex (X.obj a)]
    {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (s : (X.vertexFibre x) _⦋0⦌) :
    pathPoint s.simplex (fun i ↦ VertexFibreSimplex.edge s i) = s :=
  VertexFibreSimplex.ext rfl (funext fun _ ↦ snd_comp_pathEdge _ _ _)

namespace HomotopyCategory

variable {hX : X.IsSegalSpace}

/-- The class of an edge of the space of objects. -/
noncomputable def pathHom {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩ :=
  (isoOfEdge e).inv

instance isIso_pathHom {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) :
    IsIso (pathHom (hX := hX) e) :=
  inferInstanceAs (IsIso (isoOfEdge e).inv)

/-- Paths with equal edges have equal classes. -/
theorem pathHom_congr_edge {x y x' y' : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge x' y')
    (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    pathHom (hX := hX) e = eqToHom (congrArg HomotopyCategory.mk hx) ≫ pathHom e' ≫
      eqToHom (congrArg HomotopyCategory.mk hy.symm) := by
  subst hx hy
  rw [show e = e' from SSet.Edge.ext he]
  simp

/-- The class of an edge is that of a degenerate simplex and two edges. -/
theorem pathHom_eq {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge x y) {τ : (X _⦋1⦌) _⦋0⦌}
    (hτ : τ = (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ y)
    (p : ∀ i, SSet.Edge (![x, y] i) ((X.vertexMap ⦋1⦌ i).app _ τ))
    (h₀ : (p 0).edge = e.edge) (h₁ : (p 1).edge = (SSet.Edge.id y).edge) :
    pathHom (hX := hX) e = SSet.π₀.mk (pathPoint τ p) := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext hτ.symm (funext fun i ↦ ?_))
  fin_cases i
  · exact congrArg (fun w ↦ snd _ _ ≫ SSet.yonedaEquiv.symm w) h₀.symm
  · exact congrArg (fun w ↦ snd _ _ ≫ SSet.yonedaEquiv.symm w) h₁.symm

theorem vertexMap_σ (y : (X _⦋0⦌) _⦋0⦌) (i : Fin 2) :
    (X.vertexMap ⦋1⦌ i).app _ ((X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ y) = y :=
  vertexMap_degenerate ⦋1⦌ y i

theorem pathHom_id (x : (X _⦋0⦌) _⦋0⦌) :
    pathHom (hX := hX) (SSet.Edge.id x) = 𝟙 (⟨x⟩ : HomotopyCategory X hX) := by
  have := hX.isKan
  exact (HomClass.id_eq_degeneratePoint (SSet.Edge.id x) _
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).symm

theorem pathHom_congr [∀ a, SSet.KanComplex (X.obj a)] {x y : (X _⦋0⦌) _⦋0⦌}
    {e e' : SSet.Edge x y} (h : cls e = cls e') :
    pathHom (hX := hX) e = pathHom e' := by
  let τ := (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) y
  let pe : ∀ f : SSet.Edge x y, ∀ i, SSet.Edge (![x, y] i) ((X.vertexMap ⦋1⦌ i).app _ τ) :=
    fun f ↦ Fin.cons (f.ofEq rfl (vertexMap_σ y 0).symm)
      fun j ↦ (SSet.Edge.id y).ofEq (by fin_cases j; rfl) (vertexMap_σ y _).symm
  rw [pathHom_eq e rfl (pe e) rfl rfl, pathHom_eq e' rfl (pe e') rfl rfl]
  refine π₀_mk_pathPoint_eq (SSet.Edge.id τ) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · refine triangle_congr (a := e) (b := SSet.Edge.id y) (c := e')
      (by rw [cls_id, Category.comp_id, h]) rfl ?_ rfl
    exact ((congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexMap_σ y 0)).symm).trans
      (congrArg SSet.Edge.edge (SSet.Edge.map_id _ _)).symm
  · refine triangle_congr (a := SSet.Edge.id y) (b := SSet.Edge.id y) (c := SSet.Edge.id y)
      (by rw [cls_id, Category.comp_id]) rfl ?_ rfl
    exact ((congrArg (fun w ↦ (SSet.Edge.id w).edge) (vertexMap_σ y 1)).symm).trans
      (congrArg SSet.Edge.edge (SSet.Edge.map_id _ _)).symm

theorem pathHom_comp [∀ a, SSet.KanComplex (X.obj a)] {x y z : (X _⦋0⦌) _⦋0⦌}
    {e : SSet.Edge x y} {f : SSet.Edge y z} {g : SSet.Edge x z} (h : cls e ≫ cls f = cls g) :
    pathHom (hX := hX) e ≫ pathHom f = pathHom g := by
  let D (w : (X _⦋0⦌) _⦋0⦌) := (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) w
  let pt {u v w : (X _⦋0⦌) _⦋0⦌} (p : SSet.Edge u w) (q : SSet.Edge v w) :
      ∀ i, SSet.Edge (![u, v] i) ((X.vertexMap ⦋1⦌ i).app _ (D w)) :=
    Fin.cons (p.ofEq rfl (vertexMap_σ w 0).symm)
      fun j ↦ q.ofEq (by fin_cases j; rfl) (vertexMap_σ w _).symm
  rw [pathHom_eq e rfl (pt e (SSet.Edge.id y)) rfl rfl,
    pathHom_eq f rfl (pt f (SSet.Edge.id z)) rfl rfl,
    pathHom_eq g rfl (pt g (SSet.Edge.id z)) rfl rfl]
  have move : SSet.π₀.mk (pathPoint _ (pt e (SSet.Edge.id y))) =
      SSet.π₀.mk (pathPoint _ (pt g f)) := by
    refine π₀_mk_pathPoint_eq (f.map (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact triangle_congr h rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (show X.map _ ≫ X.vertexMap ⦋1⦌ 0 = 𝟙 _ by
          rw [← X.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), op_id, X.map_id]) _)
            f.edge).symm rfl
    · exact triangle_congr (a := SSet.Edge.id y) (b := f) (c := f)
        (by rw [cls_id, Category.id_comp]) rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (show X.map _ ≫ X.vertexMap ⦋1⦌ 1 = 𝟙 _ by
          rw [← X.map_comp, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 _), op_id, X.map_id]) _)
            f.edge).symm rfl
  let τ := (X.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) z
  have hτ : ∀ θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌, (X.map θ.op).app _ τ = D z := fun θ ↦ by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (θ ≫ SimplexCategory.const ⦋2⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  let p : ∀ i, SSet.Edge (![x, y, z] i) ((X.vertexMap ⦋2⦌ i).app _ τ) :=
    Fin.cons (g.ofEq rfl (vertexMap_degenerate ⦋2⦌ z 0).symm)
      (Fin.cons (f.ofEq rfl (vertexMap_degenerate ⦋2⦌ z 1).symm)
        fun j ↦ (SSet.Edge.id z).ofEq (by fin_cases j; rfl) (vertexMap_degenerate ⦋2⦌ z _).symm)
  have tri := HomClass.comp_triangle hX (SSet.π₀.mk (pathPoint τ p)) (𝟙 ⦋2⦌)
    (x := x) (y := y) (z := z) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [reindex_pathPoint _ _ (hτ _) p (pt g f) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    reindex_pathPoint _ _ (hτ _) p (pt f (SSet.Edge.id z)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    reindex_pathPoint _ _ (hτ _) p (pt g (SSet.Edge.id z)) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at tri
  exact (congrArg (HomClass.comp hX · _) move).trans tri

variable (hX) in
/-- Classes of paths of objects as morphisms of the homotopy category. -/
noncomputable def ofPaths [∀ a, SSet.KanComplex (X.obj a)] :
    PathGroupoid (X _⦋0⦌) ⥤ HomotopyCategory X hX where
  obj x := ⟨x.pt⟩
  map {x y} := Quotient.lift
    (fun e : SSet.Truncated.Edge x.pt y.pt ↦ pathHom (SSet.Edge.ofTruncated e))
    (fun e e' h ↦ pathHom_congr (by
      obtain ⟨h⟩ := h
      have := cls_comp (SSet.Edge.CompStruct.ofTruncated
        (e₀₁ := SSet.Edge.ofTruncated e) (e₁₂ := SSet.Edge.id y.pt)
        (e₀₂ := SSet.Edge.ofTruncated e') h)
      exact (Category.comp_id _).symm.trans this))
  map_id x := pathHom_id x.pt
  map_comp {x y z} u v := by
    obtain ⟨e, rfl⟩ := cls_surjective u
    obtain ⟨f, rfl⟩ := cls_surjective v
    obtain ⟨g, hg⟩ := cls_surjective (cls e ≫ cls f)
    rw [← hg]
    exact (pathHom_comp hg.symm).symm

@[simp] theorem ofPaths_map [∀ a, SSet.KanComplex (X.obj a)] {x y : (X _⦋0⦌) _⦋0⦌}
    (e : SSet.Edge x y) : (ofPaths hX).map (cls e) = pathHom e := rfl

/-- A class with a given simplex and paths is the class of the simplex between its own ends,
conjugated by the paths. -/
theorem pathPoint_comp {τ : (X _⦋1⦌) _⦋0⦌} {w₀ w₁ u v : (X _⦋0⦌) _⦋0⦌}
    (h₀ : (X.vertexMap ⦋1⦌ 0).app _ τ = w₀) (h₁ : (X.vertexMap ⦋1⦌ 1).app _ τ = w₁)
    (p : SSet.Edge u w₀) (q : SSet.Edge v w₁)
    (s : ∀ i, SSet.Edge (![u, v] i) ((X.vertexMap ⦋1⦌ i).app _ τ))
    (hs₀ : (s 0).edge = p.edge) (hs₁ : (s 1).edge = q.edge)
    (t : ∀ i, SSet.Edge (![w₀, w₁] i) ((X.vertexMap ⦋1⦌ i).app _ τ))
    (ht₀ : (t 0).edge = (SSet.Edge.id w₀).edge) (ht₁ : (t 1).edge = (SSet.Edge.id w₁).edge) :
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk (pathPoint τ s)) ≫ pathHom q =
      pathHom p ≫
        (show (⟨w₀⟩ : HomotopyCategory X hX) ⟶ ⟨w₁⟩ from SSet.π₀.mk (pathPoint τ t)) := by
  subst h₀ h₁
  have hdeg : ∀ (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) (j : Fin 2) (i : Fin 2),
      θ ≫ SimplexCategory.σ j = SimplexCategory.const ⦋1⦌ ⦋1⦌ i →
      (X.map θ.op).app _ ((X.σ j).app (op ⦋0⦌) τ) =
        (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app _ ((X.vertexMap ⦋1⦌ i).app _ τ) := by
    intro θ j i h
    rw [SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h,
      ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
    rfl
  have hkeep : ∀ (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) (j : Fin 2),
      θ ≫ SimplexCategory.σ j = 𝟙 _ → (X.map θ.op).app _ ((X.σ j).app (op ⦋0⦌) τ) = τ := by
    intro θ j h
    rw [SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, h,
      op_id, X.map_id]
    rfl
  have hv : ∀ (j : Fin 2) (i : Fin 3), (X.vertexMap ⦋2⦌ i).app (op ⦋0⦌) ((X.σ j).app _ τ) =
      (X.vertexMap ⦋1⦌ (Fin.predAbove j i)).app _ τ := fun j i ↦ by
    rw [SimplicialObject.σ_def, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp]
    congr 1
  let w₀ := (X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) τ
  let w₁ := (X.vertexMap ⦋1⦌ 1).app (op ⦋0⦌) τ
  let m : ∀ i, SSet.Edge (![u, w₁] i) ((X.vertexMap ⦋1⦌ i).app _ τ) :=
    Fin.cons p fun j ↦ (SSet.Edge.id w₁).ofEq (by fin_cases j; rfl) (by fin_cases j; rfl)
  let U : ∀ i, SSet.Edge (![u, v, w₁] i) ((X.vertexMap ⦋2⦌ i).app _ ((X.σ 1).app _ τ)) :=
    Fin.cons (p.ofEq rfl (hv 1 0).symm) (Fin.cons (q.ofEq rfl (hv 1 1).symm)
      fun j ↦ (SSet.Edge.id w₁).ofEq (by fin_cases j; rfl) (by fin_cases j; exact (hv 1 2).symm))
  let U' : ∀ i, SSet.Edge (![u, w₀, w₁] i) ((X.vertexMap ⦋2⦌ i).app _ ((X.σ 0).app _ τ)) :=
    Fin.cons (p.ofEq rfl (hv 0 0).symm) (Fin.cons ((SSet.Edge.id w₀).ofEq rfl (hv 0 1).symm)
      fun j ↦ (SSet.Edge.id w₁).ofEq (by fin_cases j; rfl) (by fin_cases j; exact (hv 0 2).symm))
  let D (w : (X _⦋0⦌) _⦋0⦌) := (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) w
  let pq : ∀ i, SSet.Edge (![v, w₁] i) ((X.vertexMap ⦋1⦌ i).app _ (D w₁)) :=
    Fin.cons (q.ofEq rfl (vertexMap_σ w₁ 0).symm)
      fun j ↦ (SSet.Edge.id w₁).ofEq (by fin_cases j; rfl) (vertexMap_σ w₁ _).symm
  let pp : ∀ i, SSet.Edge (![u, w₀] i) ((X.vertexMap ⦋1⦌ i).app _ (D w₀)) :=
    Fin.cons (p.ofEq rfl (vertexMap_σ w₀ 0).symm)
      fun j ↦ (SSet.Edge.id w₀).ofEq (by fin_cases j; rfl) (vertexMap_σ w₀ _).symm
  rw [pathHom_eq q rfl pq rfl rfl, pathHom_eq p rfl pp rfl rfl]
  have tri := HomClass.comp_triangle hX (SSet.π₀.mk (pathPoint _ U)) (𝟙 ⦋2⦌)
    (x := u) (y := v) (z := w₁) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have tri' := HomClass.comp_triangle hX (SSet.π₀.mk (pathPoint _ U')) (𝟙 ⦋2⦌)
    (x := u) (y := w₀) (z := w₁) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  rw [reindex_pathPoint (SimplexCategory.δ (2 : Fin 3)) _ (hkeep _ 1 (by decide)) U s
      (Fin.forall_fin_two.2 ⟨hs₀, hs₁⟩),
    reindex_pathPoint (SimplexCategory.δ (0 : Fin 3)) _ (hdeg _ 1 1 (by decide)) U pq
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    reindex_pathPoint (SimplexCategory.δ (1 : Fin 3)) _ (hkeep _ 1 (by decide)) U m
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at tri
  rw [reindex_pathPoint (SimplexCategory.δ (2 : Fin 3)) _ (hdeg _ 0 0 (by decide)) U' pp
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩),
    reindex_pathPoint (SimplexCategory.δ (0 : Fin 3)) _ (hkeep _ 0 (by decide)) U' t
      (Fin.forall_fin_two.2 ⟨ht₀, ht₁⟩),
    reindex_pathPoint (SimplexCategory.δ (1 : Fin 3)) _ (hkeep _ 0 (by decide)) U' m
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)] at tri'
  exact tri.trans tri'.symm

/-- A class of paths of simplices exchanges the simplices between their ends, the classes of the
paths of the ends being its images. -/
theorem ofSimplex_comp_ofPaths [∀ a, SSet.KanComplex (X.obj a)] {τ σ : (X _⦋1⦌) _⦋0⦌}
    (c : PathGroupoid.vertex τ ⟶ PathGroupoid.vertex σ) {u v w₀ w₁ : (X _⦋0⦌) _⦋0⦌}
    (hu : ∀ i, ![u, v] i = (X.vertexMap ⦋1⦌ i).app _ τ)
    (hw : ∀ i, ![w₀, w₁] i = (X.vertexMap ⦋1⦌ i).app _ σ)
    (c₀ : PathGroupoid.vertex u ⟶ PathGroupoid.vertex w₀)
    (c₁ : PathGroupoid.vertex v ⟶ PathGroupoid.vertex w₁)
    (h₀ : c₀ = eqToHom (congrArg PathGroupoid.vertex (hu 0)) ≫
      (PathGroupoid.map (X.vertexMap ⦋1⦌ 0)).map c ≫
        eqToHom (congrArg PathGroupoid.vertex (hw 0)).symm)
    (h₁ : c₁ = eqToHom (congrArg PathGroupoid.vertex (hu 1)) ≫
      (PathGroupoid.map (X.vertexMap ⦋1⦌ 1)).map c ≫
        eqToHom (congrArg PathGroupoid.vertex (hw 1)).symm) :
    (show (⟨u⟩ : HomotopyCategory X hX) ⟶ ⟨v⟩ from SSet.π₀.mk (vertexFibre.ofSimplex τ hu)) ≫
        (ofPaths hX).map c₁ =
      (ofPaths hX).map c₀ ≫
        (show (⟨w₀⟩ : HomotopyCategory X hX) ⟶ ⟨w₁⟩ from
          SSet.π₀.mk (vertexFibre.ofSimplex σ hw)) := by
  obtain rfl : u = (X.vertexMap ⦋1⦌ 0).app _ τ := hu 0
  obtain rfl : v = (X.vertexMap ⦋1⦌ 1).app _ τ := hu 1
  obtain rfl : w₀ = (X.vertexMap ⦋1⦌ 0).app _ σ := hw 0
  obtain rfl : w₁ = (X.vertexMap ⦋1⦌ 1).app _ σ := hw 1
  obtain ⟨r, rfl⟩ := cls_surjective c
  replace h₀ : c₀ = cls (r.map (X.vertexMap ⦋1⦌ 0)) :=
    h₀.trans ((Category.id_comp _).trans (Category.comp_id _))
  replace h₁ : c₁ = cls (r.map (X.vertexMap ⦋1⦌ 1)) :=
    h₁.trans ((Category.id_comp _).trans (Category.comp_id _))
  subst h₀ h₁
  rw [ofPaths_map, ofPaths_map, ofSimplex_eq_pathPoint τ hu, ofSimplex_eq_pathPoint σ hw]
  let s : ∀ i, SSet.Edge (![(X.vertexMap ⦋1⦌ 0).app _ τ, (X.vertexMap ⦋1⦌ 1).app _ τ] i)
      ((X.vertexMap ⦋1⦌ i).app _ σ) :=
    fun i ↦ (r.map (X.vertexMap ⦋1⦌ i)).ofEq (hu i).symm rfl
  refine Eq.trans ?_ (pathPoint_comp rfl rfl (r.map (X.vertexMap ⦋1⦌ 0))
    (r.map (X.vertexMap ⦋1⦌ 1)) s rfl rfl _ rfl rfl)
  congr 1
  refine π₀_mk_pathPoint_eq r fun i ↦ ?_
  fin_cases i <;>
    exact triangle_congr (a := SSet.Edge.id _) (b := r.map _) (c := r.map _)
      (by rw [cls_id, Category.id_comp]) rfl rfl rfl

end HomotopyCategory

end SimplicialSpace

end Canon
