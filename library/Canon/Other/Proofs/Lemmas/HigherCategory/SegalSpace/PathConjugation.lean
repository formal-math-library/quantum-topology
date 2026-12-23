import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.EdgeClass
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleClass

/-!
# Conjugating classes of edges by paths

A path of edges conjugates the class of its start into that of its end by the classes of the two
paths of vertices, and conversely a commuting square of this shape comes from a path of edges.
Every class of morphisms is the class of an edge conjugated by classes of paths.

## Main results

* `SimplicialSpace.HomotopyCategory.imageEdge_comp_pathHom`
* `SimplicialSpace.HomotopyCategory.edgeClass_comm_iff`
* `SimplicialSpace.HomotopyCategory.exists_edgeClass_conj`
-/

open CategoryTheory Simplicial Opposite

namespace Canon.SimplicialSpace

open PathGroupoid VertexFibreSimplex

namespace HomotopyCategory

variable {X Y : SimplicialSpace} (hX : X.IsSegalSpace) (hY : Y.IsSegalSpace)

/-- A path of edges conjugates the classes of their images by the classes of the paths of their
ends. -/
theorem imageEdge_comp_pathHom (F : X ⟶ Y) {σ σ' : (X _⦋1⦌) _⦋0⦌} (r : SSet.Edge σ σ') :
    imageEdge hY F σ ≫
        pathHom (hX := hY) ((r.map (X.vertexMap ⦋1⦌ 1)).map (F.app (op ⦋0⦌))) =
      pathHom ((r.map (X.vertexMap ⦋1⦌ 0)).map (F.app (op ⦋0⦌))) ≫ imageEdge hY F σ' := by
  have := hY.isKan
  have nat : ∀ {l} (i : Fin 2) (z : (X _⦋1⦌).obj l),
      (F.app (op ⦋0⦌)).app l ((X.vertexMap ⦋1⦌ i).app l z) =
        (Y.vertexMap ⦋1⦌ i).app l ((F.app (op ⦋1⦌)).app l z) := fun _ z ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (F.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ _).op) _) z
  let u := (F.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexMap ⦋1⦌ 0).app _ σ)
  let v := (F.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexMap ⦋1⦌ 1).app _ σ)
  let p := (r.map (X.vertexMap ⦋1⦌ 0)).map (F.app (op ⦋0⦌))
  let q := (r.map (X.vertexMap ⦋1⦌ 1)).map (F.app (op ⦋0⦌))
  let τ := (F.app (op ⦋1⦌)).app (op ⦋0⦌) σ'
  let s : ∀ i, SSet.Edge (![u, v] i) ((Y.vertexMap ⦋1⦌ i).app _ τ) :=
    Fin.cons (p.ofEq rfl (nat 0 σ'))
      fun j ↦ q.ofEq (by fin_cases j; rfl) (by fin_cases j; exact nat 1 σ')
  have hv : ∀ (ρ : (X _⦋1⦌) _⦋0⦌) (i : Fin 2),
      ![(F.app (op ⦋0⦌)).app (op ⦋0⦌) ((X.vertexMap ⦋1⦌ 0).app _ ρ),
        (F.app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ 1).app _ ρ)] i =
        (Y.vertexMap ⦋1⦌ i).app _ ((F.app (op ⦋1⦌)).app _ ρ) := fun ρ ↦
    Fin.forall_fin_two.2 ⟨nat 0 ρ, nat 1 ρ⟩
  have h₁ : imageEdge hY F σ = SSet.π₀.mk (pathPoint τ s) := by
    refine (congrArg SSet.π₀.mk (ofSimplex_eq_pathPoint (X := Y) _ (hv σ))).trans ?_
    refine π₀_mk_pathPoint_eq (r.map (F.app (op ⦋1⦌))) (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact triangle_congr (a := SSet.Edge.id u) (b := p) (c := p)
        (by rw [cls_id, Category.id_comp]) rfl (nat 0 r.edge) rfl
    · exact triangle_congr (a := SSet.Edge.id v) (b := q) (c := q)
        (by rw [cls_id, Category.id_comp]) rfl (nat 1 r.edge) rfl
  rw [h₁]
  refine (pathPoint_comp (hX := hY) (τ := τ) (nat 0 σ').symm (nat 1 σ').symm p q s rfl rfl
    (fun i ↦ (SSet.Edge.id _).ofEq rfl (hv σ' i)) rfl rfl).trans ?_
  exact congrArg (_ ≫ ·) (congrArg SSet.π₀.mk (ofSimplex_eq_pathPoint (X := Y) _ (hv σ'))).symm

variable [∀ a, SSet.KanComplex (X.obj a)]

/-- The class of an edge and that of another commute with classes of paths between their ends
exactly when these are the classes of the ends of a path of edges. -/
theorem edgeClass_comm_iff {σ σ' : (X _⦋1⦌) _⦋0⦌}
    (g : ∀ i, PathGroupoid.vertex ((X.vertexMap ⦋1⦌ i).app _ σ) ⟶
      PathGroupoid.vertex ((X.vertexMap ⦋1⦌ i).app _ σ')) :
    edgeClass hX σ ≫ (ofPaths hX).map (g 1) = (ofPaths hX).map (g 0) ≫ edgeClass hX σ' ↔
      ∃ r : SSet.Edge σ σ', ∀ i, cls (r.map (X.vertexMap ⦋1⦌ i)) = g i := by
  constructor
  · intro h
    choose e he using fun i ↦ cls_surjective (g i)
    let s : ∀ i, SSet.Edge
        (![(X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) σ, (X.vertexMap ⦋1⦌ 1).app _ σ] i)
        ((X.vertexMap ⦋1⦌ i).app _ σ') :=
      Fin.cons (e 0) fun j ↦ (e 1).ofEq (by fin_cases j; rfl) (by fin_cases j; rfl)
    have hv : ∀ (ρ : (X _⦋1⦌) _⦋0⦌) (i : Fin 2),
        ![(X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) ρ, (X.vertexMap ⦋1⦌ 1).app _ ρ] i =
          (X.vertexMap ⦋1⦌ i).app _ ρ := fun ρ ↦ Fin.forall_fin_two.2 ⟨rfl, rfl⟩
    have hs := pathPoint_comp (hX := hX) (τ := σ') rfl rfl (e 0) (e 1) s rfl rfl
      (fun i ↦ (SSet.Edge.id _).ofEq rfl (hv σ' i)) rfl rfl
    have hpt : SSet.π₀.mk (pathPoint σ' fun i ↦ (SSet.Edge.id _).ofEq rfl (hv σ' i)) =
        edgeClass hX σ' := congrArg SSet.π₀.mk (ofSimplex_eq_pathPoint (X := X) _ (hv σ')).symm
    rw [hpt] at hs
    rw [← he 0, ← he 1] at h
    have key : edgeClass hX σ = SSet.π₀.mk (pathPoint σ' s) :=
      (cancel_mono (pathHom (hX := hX) (e 1))).1 (h.trans hs.symm)
    obtain ⟨r, hr⟩ := π₀_mk_eq_iff_related.1
      ((congrArg SSet.π₀.mk (ofSimplex_eq_pathPoint (X := X) σ (hv σ))).symm.trans key)
    refine ⟨r, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · refine Eq.trans ?_ (he 0)
      refine (Category.id_comp _).symm.trans ?_
      rw [← cls_id]
      exact triangle_congr (hr 0) (pathPoint_edge _ _ 0) rfl (pathPoint_edge _ _ 0)
    · refine Eq.trans ?_ (he 1)
      refine (Category.id_comp _).symm.trans ?_
      rw [← cls_id]
      exact triangle_congr (hr 1) (pathPoint_edge _ _ 1) rfl (pathPoint_edge _ _ 1)
  · rintro ⟨r, hr⟩
    rw [← hr 0, ← hr 1]
    exact imageEdge_comp_pathHom hX (𝟙 X) r

/-- Every class of morphisms is the class of an edge conjugated by classes of paths. -/
theorem exists_edgeClass_conj {x y : (X _⦋0⦌) _⦋0⦌}
    (c : (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩) :
    ∃ (σ : (X _⦋1⦌) _⦋0⦌)
      (g₀ : PathGroupoid.vertex x ⟶ PathGroupoid.vertex ((X.vertexMap ⦋1⦌ 0).app _ σ))
      (g₁ : PathGroupoid.vertex y ⟶ PathGroupoid.vertex ((X.vertexMap ⦋1⦌ 1).app _ σ)),
      c ≫ (ofPaths hX).map g₁ = (ofPaths hX).map g₀ ≫ edgeClass hX σ := by
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨s.simplex, cls (VertexFibreSimplex.edge s 0), cls (VertexFibreSimplex.edge s 1), ?_⟩
  have hv : ∀ i : Fin 2,
      ![(X.vertexMap ⦋1⦌ 0).app (op ⦋0⦌) s.simplex, (X.vertexMap ⦋1⦌ 1).app _ s.simplex] i =
        (X.vertexMap ⦋1⦌ i).app _ s.simplex := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  have h := pathPoint_comp (hX := hX) (τ := s.simplex) rfl rfl (VertexFibreSimplex.edge s 0)
    (VertexFibreSimplex.edge s 1) (fun i ↦ VertexFibreSimplex.edge s i) rfl rfl
    (fun i ↦ (SSet.Edge.id _).ofEq rfl (hv i)) rfl rfl
  refine Eq.trans (congrArg (fun c : (⟨x⟩ : HomotopyCategory X hX) ⟶ ⟨y⟩ ↦ c ≫ _)
    (congrArg SSet.π₀.mk (pathPoint_edge_eq_self s)).symm) ?_
  exact h.trans
    (congrArg (_ ≫ ·) (congrArg SSet.π₀.mk (ofSimplex_eq_pathPoint (X := X) _ hv)).symm)

end HomotopyCategory

end Canon.SimplicialSpace
