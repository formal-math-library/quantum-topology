import Canon.Other.Proofs.HigherCategory.SegalSpace.HomotopyCategory
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Homotopy categories and families of maps

A path between objects gives an isomorphism in the homotopy category. A family of maps of Segal
spaces which is jointly an equivalence of path groupoids on objects and on morphisms is jointly an
equivalence of homotopy categories.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace Canon

namespace SimplicialSpace

open PathGroupoid VertexFibreSimplex

variable {X : SimplicialSpace} {hX : X.IsSegalSpace}

theorem cls_ofEq_eq {K : SSet.{0}} [SSet.KanComplex K] {x y x' y' : K _⦋0⦌} (e : SSet.Edge x y)
    (e' : SSet.Edge x' y') (h₁ : x' = x) (h₂ : y' = y) (h : cls e = cls (e'.ofEq h₁ h₂)) :
    cls (e.ofEq h₁.symm h₂.symm) = cls e' := by
  subst h₁ h₂
  exact h

theorem vertexMap_degenerate (a : SimplexCategory) (x : (X _⦋0⦌) _⦋0⦌) (i : Fin (a.len + 1)) :
    (X.vertexMap a i).app _ ((X.map (SimplexCategory.const a ⦋0⦌ 0).op).app _ x) = x := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
    Subsingleton.elim (SimplexCategory.const ⦋0⦌ a i ≫ SimplexCategory.const a ⦋0⦌ 0) (𝟙 _),
    op_id, X.map_id]
  rfl

/-- The point over a tuple given by a degenerate simplex and edges from the objects to its one
vertex. -/
noncomputable def degeneratePoint {a : SimplexCategory} {z : (X _⦋0⦌) _⦋0⦌}
    {x : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌} (e : ∀ i, SSet.Edge (x i) z) :
    (X.vertexFibre x) _⦋0⦌ where
  simplex := (X.map (SimplexCategory.const a ⦋0⦌ 0).op).app _ z
  path i := edgePath (e i)
  path_zero i := edgePath_zero (e i)
  path_one i := by
    rw [edgePath_one]
    exact congrArg SSet.yonedaEquiv.symm (vertexMap_degenerate a z i).symm

theorem reindex_degeneratePoint {a b : SimplexCategory} (θ : a ⟶ b) {z : (X _⦋0⦌) _⦋0⦌}
    {x : Fin (b.len + 1) → (X _⦋0⦌) _⦋0⦌} {x' : Fin (a.len + 1) → (X _⦋0⦌) _⦋0⦌}
    (h : ∀ i, x' i = x (θ.toOrderHom i)) (e : ∀ i, SSet.Edge (x i) z)
    (e' : ∀ i, SSet.Edge (x' i) z) (he : ∀ i, (e' i).edge = (e (θ.toOrderHom i)).edge) :
    SSet.mapπ₀ (vertexFibre.reindex θ h) (SSet.π₀.mk (degeneratePoint e)) =
      SSet.π₀.mk (degeneratePoint e') := by
  refine congrArg SSet.π₀.mk (VertexFibreSimplex.ext ?_ (funext fun i ↦ ?_))
  · change (X.map θ.op).app _ ((X.map _).app _ z) = _
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (θ ≫ SimplexCategory.const b ⦋0⦌ 0) (SimplexCategory.const a ⦋0⦌ 0)]
    rfl
  · exact congrArg (fun w ↦ snd _ _ ≫ SSet.yonedaEquiv.symm w) (he i).symm

/-- The identity of an object is any degenerate point over it with equal edges. -/
theorem HomClass.id_eq_degeneratePoint [∀ a, SSet.KanComplex (X.obj a)] {x z : (X _⦋0⦌) _⦋0⦌}
    (e : SSet.Edge x z) (e' : ∀ i, SSet.Edge (![x, x] i) z) (he : ∀ i, (e' i).edge = e.edge) :
    HomClass.id x = SSet.π₀.mk (degeneratePoint e') := by
  refine Eq.trans (congrArg _ ((vertexFibre.subsingleton_π₀ ![x]).elim _
    (SSet.π₀.mk (degeneratePoint (a := ⦋0⦌) (x := ![x]) fun i ↦ e.ofEq
      (by fin_cases i; rfl) rfl)))) ?_
  exact reindex_degeneratePoint _ _ _ _ he

namespace HomotopyCategory

/-- An edge of the space of objects gives an isomorphism. -/
noncomputable def isoOfEdge {x y : (X _⦋0⦌) _⦋0⦌} (e : SSet.Edge y x) :
    (⟨x⟩ : HomotopyCategory X hX) ≅ ⟨y⟩ where
  hom := SSet.π₀.mk (degeneratePoint (a := ⦋1⦌) (x := ![x, y])
    (Fin.cons (SSet.Edge.id x) fun _ ↦ e.ofEq (by simp) rfl))
  inv := SSet.π₀.mk (degeneratePoint (a := ⦋1⦌) (x := ![y, x])
    (Fin.cons (e.ofEq (by simp) rfl) fun _ ↦ (SSet.Edge.id x).ofEq (by simp) rfl))
  hom_inv_id := by
    have := hX.isKan
    let u := SSet.π₀.mk (degeneratePoint (a := ⦋2⦌) (x := ![x, y, x])
      (Fin.cons (SSet.Edge.id x) (Fin.cons (e.ofEq rfl rfl) fun _ ↦ (SSet.Edge.id x).ofEq
        (by simp) rfl)))
    have h := HomClass.comp_triangle hX u (𝟙 ⦋2⦌) (x := x) (y := y) (z := x)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine Eq.trans ?_ (h.trans ?_)
    · refine congrArg₂ (HomClass.comp hX) (Eq.symm ?_) (Eq.symm ?_) <;>
        exact reindex_degeneratePoint _ _ _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · exact (reindex_degeneratePoint _ _ _
        (fun i ↦ (SSet.Edge.id x).ofEq (by fin_cases i <;> rfl) rfl)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).trans
        (HomClass.id_eq_degeneratePoint (SSet.Edge.id x) _ fun _ ↦ rfl).symm
  inv_hom_id := by
    have := hX.isKan
    let u := SSet.π₀.mk (degeneratePoint (a := ⦋2⦌) (x := ![y, x, y])
      (Fin.cons e (Fin.cons (SSet.Edge.id x) fun _ ↦ e.ofEq
        (by simp) rfl)))
    have h := HomClass.comp_triangle hX u (𝟙 ⦋2⦌) (x := y) (y := x) (z := y)
      (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine Eq.trans ?_ (h.trans ?_)
    · refine congrArg₂ (HomClass.comp hX) (Eq.symm ?_) (Eq.symm ?_) <;>
        exact reindex_degeneratePoint _ _ _ _ (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    · exact (reindex_degeneratePoint _ _ _
        (fun i ↦ e.ofEq (by fin_cases i <;> rfl) rfl)
        (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)).trans
        (HomClass.id_eq_degeneratePoint e _ fun _ ↦ rfl).symm

theorem mk_congr {x y : (X _⦋0⦌) _⦋0⦌} (h : Nonempty (SSet.Edge y x)) :
    Nonempty ((⟨x⟩ : HomotopyCategory X hX) ≅ ⟨y⟩) :=
  ⟨isoOfEdge h.some⟩

variable {I : Type} {Y : I → SimplicialSpace} {hY : ∀ β, (Y β).IsSegalSpace}
  (F : ∀ β, X ⟶ Y β) [∀ a, SSet.KanComplex (X.obj a)] [∀ β a, SSet.KanComplex ((Y β).obj a)]

variable (hX hY) in
/-- A family of maps jointly inducing equivalences of path groupoids at `[0]` and `[1]` induces
an equivalence of homotopy categories. -/
theorem isEquivalence_pi'
    (h₀ : (Functor.pi' fun β ↦ PathGroupoid.map ((F β).app (op ⦋0⦌))).IsEquivalence)
    (h₁ : (Functor.pi' fun β ↦ PathGroupoid.map ((F β).app (op ⦋1⦌))).IsEquivalence) :
    (Functor.pi' fun β ↦ map (hX := hX) (hY := hY β) (F β)).IsEquivalence where
  faithful := ⟨fun {a b u v} h ↦ by
    obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective u
    obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective v
    choose e he using fun β ↦ π₀_mk_eq_iff_related.1 (congrFun h β)
    obtain ⟨c, hc⟩ := (Functor.pi' fun β ↦ PathGroupoid.map ((F β).app (op ⦋1⦌))).map_surjective
      (X := PathGroupoid.vertex s.simplex) (Y := PathGroupoid.vertex t.simplex)
      fun β ↦ cls (e β)
    obtain ⟨r, rfl⟩ := cls_surjective (x := s.simplex) (y := t.simplex) c
    refine π₀_mk_eq_of_related ⟨r, fun i ↦ ?_⟩
    refine (Functor.pi' fun β ↦ PathGroupoid.map ((F β).app (op ⦋0⦌))).map_injective
      (funext fun β ↦ ?_)
    have hv : cls ((r.map ((F β).app (op ⦋1⦌))).map ((Y β).vertexMap ⦋1⦌ i)) =
        cls ((e β).map ((Y β).vertexMap ⦋1⦌ i)) :=
      congrArg (PathGroupoid.map ((Y β).vertexMap ⦋1⦌ i)).map (congrFun hc β)
    obtain ⟨w, hw⟩ := cls_surjective (cls (VertexFibreSimplex.edge s i) ≫
      cls (r.map (X.vertexMap ⦋1⦌ i)))
    refine (congrArg (PathGroupoid.map ((F β).app (op ⦋0⦌))).map hw.symm).trans ?_
    have hF := triangle_map ((F β).app (op ⦋0⦌)) hw.symm
    have key := (congrArg (_ ≫ ·) hv).trans (he β i)
    refine hF.symm.trans (triangle_congr key ?_ ?_ ?_)
    · rfl
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((F β).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) _) r.edge).symm
    · rfl⟩
  full := ⟨fun {a b} u ↦ by
    choose s hs using fun β ↦ SSet.π₀.mk_surjective (u β)
    obtain ⟨⟨σ⟩, ⟨iso⟩⟩ := h₁.essSurj.mem_essImage fun β ↦ PathGroupoid.vertex (s β).simplex
    choose e he using fun β ↦ cls_surjective (x := ((F β).app (op ⦋1⦌)).app _ σ)
      (y := (s β).simplex) (iso.hom β)
    have hp : ∀ i, ∃ r : SSet.Edge (![a.pt, b.pt] i) ((X.vertexMap ⦋1⦌ i).app _ σ),
        ∀ β, ∃ r' : SSet.Edge
            (![((F β).app (op ⦋0⦌)).app _ a.pt, ((F β).app (op ⦋0⦌)).app _ b.pt] i)
            (((Y β).vertexMap ⦋1⦌ i).app _ (((F β).app (op ⦋1⦌)).app _ σ)),
          r'.edge = ((F β).app (op ⦋0⦌)).app _ r.edge ∧
            cls r' ≫ cls ((e β).map ((Y β).vertexMap ⦋1⦌ i)) =
              cls (VertexFibreSimplex.edge (s β) i) := fun i ↦ by
      have hend : ∀ β, ![((F β).app (op ⦋0⦌)).app _ a.pt, ((F β).app (op ⦋0⦌)).app _ b.pt] i =
          ((F β).app (op ⦋0⦌)).app _ (![a.pt, b.pt] i) := fun β ↦ by fin_cases i <;> rfl
      have hvert : ∀ β, ((Y β).vertexMap ⦋1⦌ i).app _ (((F β).app (op ⦋1⦌)).app _ σ) =
          ((F β).app (op ⦋0⦌)).app _ ((X.vertexMap ⦋1⦌ i).app _ σ) := fun β ↦
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((F β).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) _) σ).symm
      choose q hq using fun β ↦ cls_surjective (cls (VertexFibreSimplex.edge (s β) i) ≫
        inv (cls ((e β).map ((Y β).vertexMap ⦋1⦌ i))))
      obtain ⟨c, hc⟩ := h₀.full.map_surjective (X := PathGroupoid.vertex (![a.pt, b.pt] i))
        (Y := PathGroupoid.vertex ((X.vertexMap ⦋1⦌ i).app _ σ))
        fun β ↦ cls ((q β).ofEq (hend β) (hvert β))
      obtain ⟨r, rfl⟩ := cls_surjective (x := ![a.pt, b.pt] i) c
      refine ⟨r, fun β ↦ ⟨(r.map ((F β).app (op ⦋0⦌))).ofEq (hend β).symm (hvert β).symm,
        rfl, ?_⟩⟩
      have hr : cls ((r.map ((F β).app (op ⦋0⦌))).ofEq (hend β).symm (hvert β).symm) =
          cls (q β) :=
        cls_ofEq_eq _ _ (hend β) (hvert β) (congrFun hc β)
      exact (congrArg (· ≫ _) (hr.trans (hq β))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)))
    choose r r' hr₁ hr₂ using hp
    let v : (X.vertexFibre (a := ⦋1⦌) ![a.pt, b.pt]) _⦋0⦌ :=
      { simplex := σ
        path := fun i ↦ edgePath (r i)
        path_zero := fun i ↦ edgePath_zero (r i)
        path_one := fun i ↦ edgePath_one (r i) }
    refine ⟨SSet.π₀.mk v, funext fun β ↦ Eq.trans ?_ (hs β)⟩
    refine π₀_mk_eq_of_related ⟨e β, fun i ↦ triangle_congr (hr₂ i β) ?_ rfl rfl⟩
    refine (hr₁ i β).trans ?_
    exact congrArg (((F β).app (op ⦋0⦌)).app _) (pathEdge_edgePath (r i) (edgePath_zero _)
      (edgePath_one _)).symm⟩
  essSurj := ⟨fun y ↦ by
    obtain ⟨⟨x⟩, ⟨iso⟩⟩ := h₀.essSurj.mem_essImage fun β ↦ PathGroupoid.vertex (y β).pt
    choose e he using fun β ↦ cls_surjective (x := (y β).pt)
      (y := ((F β).app (op ⦋0⦌)).app _ x) (iso.inv β)
    exact ⟨⟨x⟩, ⟨Pi.isoMk fun β ↦ isoOfEdge (hX := hY β) (e β)⟩⟩⟩

end HomotopyCategory

end SimplicialSpace

end Canon
