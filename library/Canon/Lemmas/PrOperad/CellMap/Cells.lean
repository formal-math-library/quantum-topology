/-
The edges and triangles of maps into the simplicial set of locally presentable linear categories
given by data, and the replacement of their edges by isomorphic ones.
-/
import Canon.Lemmas.PrOperad.CellMap.Skeletal
import Canon.PrTensor.OperadTriangles

/-!
# Edges, triangles and replacement of edges

* `OrderData.arr_ofFunctor_edge`, `OrderData.tri_ofFunctor_triangle`: the readings of the edge of
  a morphism and of the triangle of an isomorphism;
* `CellMap.toHom_app_edge`, `CellMap.toHom_app_triangle`: a map given by data sends an edge to
  the edge of its morphism and a triangle to the triangle of its isomorphism;
* `CellMap.arr_eq_of_app_edge`, `CellMap.tri_eq_of_app_triangle`: the converse readings;
* `CellMap.replace`: isomorphic morphisms may be put on the edges.
-/

universe w

open CategoryTheory Simplicial Opposite
open CoherentNerve (edgePath)

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

namespace OrderData

section Underlying

variable {J : Type (w + 1)} [LinearOrder J]
  (S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening J) (PrOp.Fam.{w} k))

theorem homFunctor_obj_eq_underlying {i j : SimplicialThickening J} (p : i ⟶ j) :
    (homFunctor S i j).obj p = (CoherentNerve.underlying S).map p := by
  refine Eq.trans ?_ (CoherentNerve.underlying_map S p).symm
  refine Eq.trans ?_ (PrOp.Fam.homEquiv'_symm_eq _).symm
  rw [← nerveMap_homFunctor S i j]
  rfl

end Underlying

/-- The edge of a morphism of families reads as that morphism. -/
theorem arr_ofFunctor_edge {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) :
    (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from PrOp.edge f)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) = ⟨X, Y, f⟩ := by
  refine (Arr.mk_eq_iff rfl rfl).2 ?_
  refine (homFunctor_obj_eq_underlying _ _).trans
    ((PrOp.hom_edge f).trans (Eq.symm ?_))
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- An edge is the edge of the morphism that it reads as. -/
theorem eq_edge_of_arr {X Y : PrOp.Fam.{w} k} {f : X ⟶ Y} (E : (PrOp.{w} k) _⦋1⦌)
    (h : (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from E)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) = ⟨X, Y, f⟩) : E = PrOp.edge f := by
  have key : E = (fun a : Arr k => PrOp.edge a.hom) ((ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from E)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2))) :=
    (PrOp.edge_hom E).symm.trans
      (congrArg PrOp.edge (homFunctor_obj_eq_underlying _ _).symm)
  exact key.trans (congrArg (fun a : Arr k => PrOp.edge a.hom) h)

theorem arr_ofFunctor_face (S : (PrOp.{w} k) _⦋2⦌) (l : Fin 3) :
    (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from
        (PrOp.{w} k).δ l S)).arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) =
      (ofFunctor (show EnrichedFunctor SSet.{w + 1}
        (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from S)).arr
          (i := ⟨(SimplexCategory.δ l).toOrderHom 0⟩) (j := ⟨(SimplexCategory.δ l).toOrderHom 1⟩)
          ((SimplexCategory.δ l).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))) :=
  congrArg (fun D : OrderData k (ULift.{w + 1} (Fin 2)) =>
      D.arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
    (ofFunctor_comp (k := k) _ (SimplexCategory.δ l).toOrderHom.uliftMap)

theorem eqToHom_conj_of_eq {C : Type*} [Category C] {a b a₁ b₁ b₂ : C} (c : a ⟶ b) (u : a₁ ⟶ b₁)
    {ha : a₁ = a} {hb : b = b₁} (hu : u = eqToHom ha ≫ c ≫ eqToHom hb) (h₁ : a = a₁)
    (h₂ : b₁ = b₂) (h₃ : b₂ = b) : eqToHom h₁ ≫ (u ≫ eqToHom h₂) ≫ eqToHom h₃ = c := by
  subst_vars
  simp

/-- The triangle of an isomorphism reads as that isomorphism. -/
theorem tri_ofFunctor_triangle {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (a : h ⟶ f ≫ g) :
    (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from
        PrOp.triangle f g a)).tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩)
          (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) = ⟨X, Y, Z, f, g, h, a⟩ := by
  have e₀₁ := (arr_ofFunctor_face (PrOp.triangle f g a) 2).symm.trans
    ((congrArg (fun E : (PrOp.{w} k) _⦋1⦌ => (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from E)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
      (PrOp.δ_two_triangle f g a)).trans (arr_ofFunctor_edge f))
  have e₁₂ := (arr_ofFunctor_face (PrOp.triangle f g a) 0).symm.trans
    ((congrArg (fun E : (PrOp.{w} k) _⦋1⦌ => (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from E)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
      (PrOp.δ_zero_triangle f g a)).trans (arr_ofFunctor_edge g))
  have e₀₂ := (arr_ofFunctor_face (PrOp.triangle f g a) 1).symm.trans
    ((congrArg (fun E : (PrOp.{w} k) _⦋1⦌ => (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 2))) (PrOp.Fam.{w} k) from E)).arr
        (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)))
      (PrOp.δ_one_triangle f g a)).trans (arr_ofFunctor_edge h))
  have hf := (Arr.mk_eq_iff rfl rfl).1 e₀₁
  have hg := (Arr.mk_eq_iff rfl rfl).1 e₁₂
  have hh := (Arr.mk_eq_iff rfl rfl).1 e₀₂
  simp only [eqToHom_refl, Category.id_comp] at hf hg hh
  refine tri_mk_eq hf hg hh ?_
  have hu : pathHom (edgePath_subset_comp
      (show (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ from (by decide : (0 : Fin 3) ≤ 1))
      (show (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ from (by decide : (1 : Fin 3) ≤ 2))) =
        CoherentNerve.shortToLong.{w + 1} :=
    subsingleton_pathHom _ _
  have hc : ((nerveMap (homFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from PrOp.triangle f g a)
        ⟨⟨0⟩⟩ ⟨⟨2⟩⟩)).app (op ⦋1⦌) (ComposableArrows.mk₁ CoherentNerve.shortToLong.{w + 1})) =
      PrOp.Fam.homEdge a := by
    rw [nerveMap_homFunctor]
    exact CoherentNerve.twoCell_triangle f g (PrOp.Fam.homEdge a) (PrOp.δ_zero_homEdge a)
  have hm : (homFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from PrOp.triangle f g a)
        ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).map CoherentNerve.shortToLong.{w + 1} = eqToHom _ ≫ a ≫ eqToHom _ :=
    Functor.congr_hom hc (homOfLE (Fin.zero_le (1 : Fin 2)))
  change eqToHom _ ≫ ((homFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from PrOp.triangle f g a)
        ⟨⟨0⟩⟩ ⟨⟨2⟩⟩).map (pathHom _) ≫ eqToHom _) ≫ eqToHom _ = a
  rw [hu]
  exact eqToHom_conj_of_eq a _ hm _ _ _

/-- Two diagrams on three elements with the same triangle of the three elements are equal. -/
theorem ext_three {D D' : OrderData k (ULift.{w + 1} (Fin 3))}
    (h : D.tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2) =
      D'.tri (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2)) : D = D' := by
  obtain ⟨obj, map, cell, hm, hl, hr, _⟩ := D
  obtain ⟨obj', map', cell', hm', hl', hr', _⟩ := D'
  obtain rfl : obj = obj' := funext fun i => by
    rcases CoherentNerve.up_fin_three_cases i with rfl | rfl | rfl
    · exact congrArg Tri.pt₀ h
    · exact congrArg Tri.pt₁ h
    · exact congrArg Tri.pt₂ h
  simp only [tri, Tri.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨h₀₁, h₁₂, h₀₂, hc⟩ := h
  have hmap : @map = @map' := by
    funext i j hij
    rcases CoherentNerve.up_fin_three_cases i with rfl | rfl | rfl <;>
      rcases CoherentNerve.up_fin_three_cases j with rfl | rfl | rfl
    all_goals first
      | exact h₀₁
      | exact h₁₂
      | exact h₀₂
      | exact (hm _).trans (hm' _).symm
      | exact absurd (show _ ≤ (_ : Fin 3) from hij) (by decide)
  subst hmap
  obtain rfl : @cell = @cell' := by
    funext i j l hij hjl
    rcases eq_or_ne i j with rfl | hne
    · exact (hl hjl).trans (hl' hjl).symm
    rcases eq_or_ne j l with rfl | hne'
    · exact (hr hij).trans (hr' hij).symm
    rcases CoherentNerve.up_fin_three_cases i with rfl | rfl | rfl <;>
      rcases CoherentNerve.up_fin_three_cases j with rfl | rfl | rfl <;>
      rcases CoherentNerve.up_fin_three_cases l with rfl | rfl | rfl
    all_goals first
      | exact eq_of_heq hc
      | exact absurd rfl hne
      | exact absurd rfl hne'
      | exact absurd (show _ ≤ (_ : Fin 3) from hij) (by decide)
      | exact absurd (show _ ≤ (_ : Fin 3) from hjl) (by decide)
  rfl

/-- A 2-simplex is the triangle of the isomorphism that it reads as. -/
theorem eq_triangle_of_tri {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    {a : h ⟶ f ≫ g} (S : (PrOp.{w} k) _⦋2⦌)
    (hS : (ofFunctor (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin 3))) (PrOp.Fam.{w} k) from S)).tri
        (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 1)
          (by decide : (1 : Fin 3) ≤ 2) = ⟨X, Y, Z, f, g, h, a⟩) :
    S = PrOp.triangle f g a :=
  ((toFunctor_ofFunctor (k := k) _).symm.trans
    (congrArg toFunctor (ext_three (hS.trans (tri_ofFunctor_triangle f g a).symm)))).trans
    (toFunctor_ofFunctor (k := k) _)

end OrderData

namespace CellMap

variable {K : SSet.{w + 2}} (D : CellMap k K)

theorem obj_eq_family (a : K _⦋0⦌) : D.obj a = PrOp.family (D.toHom.app (op ⦋0⦌) a) :=
  congrArg D.obj (by
    change a = K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl)

/-- The map of data sends an edge to the edge of its morphism. -/
theorem toHom_app_edge {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    D.toHom.app (op ⦋1⦌) e.edge = PrOp.edge (D.map e) :=
  OrderData.eq_edge_of_arr _ ((arr_imageHom D.toHom e).symm.trans
    (congrArg (fun D' : CellMap k K => (⟨D'.obj a, D'.obj b, D'.map e⟩ : Arr k)) (ofHom_toHom D)))

/-- The map of data sends a triangle to the triangle of its isomorphism. -/
theorem toHom_app_triangle {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    D.toHom.app (op ⦋2⦌) h.simplex = PrOp.triangle (D.map e₀₁) (D.map e₁₂) (D.cell h) :=
  OrderData.eq_triangle_of_tri _ ((tri_ofHom D.toHom h).symm.trans
    (congrArg (fun D' : CellMap k K => D'.tri h) (ofHom_toHom D)))

theorem arr_eq_of_app_edge (F : K ⟶ PrOp.{w} k) {a b : K _⦋0⦌} (e : SSet.Edge a b)
    {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (h : F.app (op ⦋1⦌) e.edge = PrOp.edge f) :
    (⟨(ofHom F).obj a, (ofHom F).obj b, (ofHom F).map e⟩ : Arr k) = ⟨X, Y, f⟩ := by
  refine (arr_imageHom F e).trans ?_
  unfold imageData
  rw [h]
  exact OrderData.arr_ofFunctor_edge f

theorem tri_eq_of_app_triangle (F : K ⟶ PrOp.{w} k) {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {X Y Z : PrOp.Fam.{w} k} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z} (p : h ⟶ f ≫ g)
    (ht : F.app (op ⦋2⦌) t.simplex = PrOp.triangle f g p) :
    (ofHom F).tri t = ⟨X, Y, Z, f, g, h, p⟩ := by
  refine (tri_ofHom F t).trans ?_
  unfold imageTri imageData
  rw [ht]
  exact OrderData.tri_ofFunctor_triangle f g p

/-! ### Replacing the morphisms of the edges -/

theorem hom_inv_comp_cellApp {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) (x : X.total) :
    cellApp a x ≫ cellApp (Groupoid.inv a) x = 𝟙 _ := by
  rw [← cellApp_comp, Groupoid.comp_inv, cellApp_id]

theorem inv_hom_comp_cellApp {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (a : f ⟶ g) (x : X.total) :
    cellApp (Groupoid.inv a) x ≫ cellApp a x = 𝟙 _ := by
  rw [← cellApp_comp, Groupoid.inv_comp, cellApp_id]

theorem inv_eqToHom {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h : f = g) :
    Groupoid.inv (eqToHom h) = eqToHom h.symm := by
  subst h
  exact ((Category.id_comp _).symm.trans (Groupoid.comp_inv _))

/-- A degenerate triangle after the replacement, with the degenerate side on the left. -/
theorem replace_unit_left {X Y : PrOp.Fam.{w} k} {i i' : X ⟶ X} {f f' : X ⟶ Y} (hi : i = 𝟙 X)
    (hi' : i' = 𝟙 X) (η : f' ⟶ f) {a : f ⟶ i ≫ f} {e : f = i ≫ f} (ha : a = eqToHom e)
    {θ : i' ⟶ i} (hθ : θ = eqToHom (hi'.trans hi.symm)) (e' : f' = i' ≫ f') :
    η ≫ a ≫ hcomp (Groupoid.inv θ) (Groupoid.inv η) = eqToHom e' := by
  subst hi hi' ha hθ
  refine cell_ext fun x => ?_
  rw [cellApp_comp, cellApp_comp, cellApp_hcomp', inv_eqToHom]
  change cellApp η x ≫ 𝟙 _ ≫ (Hom.functor f).map (𝟙 x) ≫ cellApp (Groupoid.inv η) x = 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, hom_inv_comp_cellApp]

/-- A degenerate triangle after the replacement, with the degenerate side on the right. -/
theorem replace_unit_right {X Y : PrOp.Fam.{w} k} {i i' : Y ⟶ Y} {f f' : X ⟶ Y} (hi : i = 𝟙 Y)
    (hi' : i' = 𝟙 Y) (η : f' ⟶ f) {a : f ⟶ f ≫ i} {e : f = f ≫ i} (ha : a = eqToHom e)
    {θ : i' ⟶ i} (hθ : θ = eqToHom (hi'.trans hi.symm)) (e' : f' = f' ≫ i') :
    η ≫ a ≫ hcomp (Groupoid.inv η) (Groupoid.inv θ) = eqToHom e' := by
  subst hi hi' ha hθ
  refine cell_ext fun x => ?_
  rw [cellApp_comp, cellApp_comp, cellApp_hcomp', inv_eqToHom]
  change cellApp η x ≫ 𝟙 _ ≫ cellApp (Groupoid.inv η) x ≫ 𝟙 _ = 𝟙 _
  rw [Category.id_comp, Category.comp_id, hom_inv_comp_cellApp]

/-- The equation of four vertices after conjugation by isomorphisms. -/
theorem conj_cocycle {A B C : Type*} [Category A] [Category B] [Category C] {F F' : A ⥤ B}
    {G G' : B ⥤ C} {H H' : A ⥤ C} (n : F ⟶ F') (m : G ⟶ G') (i : H ⟶ H') (j : H' ⟶ H)
    (hij : ∀ y, i.app y ≫ j.app y = 𝟙 _) (t : H ⟶ F ⋙ G) {y y' : A} (u : y ⟶ y') {p p' : C}
    {q q' : B} (e : p' ⟶ p) (c : p ⟶ G.obj q) (d : p ⟶ H.obj y) (r : q ⟶ q') (r' : q' ⟶ q)
    (hr : r ≫ r' = 𝟙 q) (a : q ⟶ F.obj y) (h : c ≫ G.map a = d ≫ t.app y) :
    (e ≫ c ≫ m.app q ≫ G'.map r) ≫ G'.map (r' ≫ a ≫ n.app y ≫ F'.map u) =
      (e ≫ d ≫ i.app y ≫ H'.map u) ≫ j.app y' ≫ t.app y' ≫ m.app (F.obj y') ≫
        G'.map (n.app y') := by
  simp only [Category.assoc]
  rw [← Functor.map_comp, ← Category.assoc r r', hr, Category.id_comp, Functor.map_comp,
    ← m.naturality_assoc, reassoc_of% h, j.naturality_assoc, reassoc_of% (hij y),
    t.naturality_assoc, Functor.comp_map, m.naturality_assoc, ← Functor.map_comp (G'),
    ← n.naturality]

/-- The equation of four vertices after the replacement of six morphisms. -/
theorem replace_cocycle {X₀ X₁ X₂ X₃ : PrOp.Fam.{w} k} {f₀₁ f₀₁' : X₀ ⟶ X₁}
    {f₁₂ f₁₂' : X₁ ⟶ X₂} {f₂₃ f₂₃' : X₂ ⟶ X₃} {f₀₂ f₀₂' : X₀ ⟶ X₂} {f₁₃ f₁₃' : X₁ ⟶ X₃}
    {f₀₃ f₀₃' : X₀ ⟶ X₃} (η₀₁ : f₀₁' ⟶ f₀₁) (η₁₂ : f₁₂' ⟶ f₁₂) (η₂₃ : f₂₃' ⟶ f₂₃)
    (η₀₂ : f₀₂' ⟶ f₀₂) (η₁₃ : f₁₃' ⟶ f₁₃) (η₀₃ : f₀₃' ⟶ f₀₃) (a : f₀₂ ⟶ f₀₁ ≫ f₁₂)
    (b : f₁₃ ⟶ f₁₂ ≫ f₂₃) (c : f₀₃ ⟶ f₀₂ ≫ f₂₃) (d : f₀₃ ⟶ f₀₁ ≫ f₁₃) (x : X₀.total)
    (h : cellApp c x ≫ (Hom.functor f₂₃).map (cellApp a x) =
      cellApp d x ≫ cellApp b ((Hom.functor f₀₁).obj x)) :
    cellApp (η₀₃ ≫ c ≫ hcomp (Groupoid.inv η₀₂) (Groupoid.inv η₂₃)) x ≫
        (Hom.functor f₂₃').map
          (cellApp (η₀₂ ≫ a ≫ hcomp (Groupoid.inv η₀₁) (Groupoid.inv η₁₂)) x) =
      cellApp (η₀₃ ≫ d ≫ hcomp (Groupoid.inv η₀₁) (Groupoid.inv η₁₃)) x ≫
        cellApp (η₁₃ ≫ b ≫ hcomp (Groupoid.inv η₁₂) (Groupoid.inv η₂₃))
          ((Hom.functor f₀₁').obj x) := by
  simp only [cellApp_comp, cellApp_hcomp]
  exact conj_cocycle (Groupoid.inv η₁₂).1.hom (Groupoid.inv η₂₃).1.hom (Groupoid.inv η₁₃).1.hom
    η₁₃.1.hom (inv_hom_comp_cellApp η₁₃) b.1.hom (cellApp (Groupoid.inv η₀₁) x) (cellApp η₀₃ x)
    (cellApp c x) (cellApp d x) (cellApp (Groupoid.inv η₀₂) x) (cellApp η₀₂ x)
    (inv_hom_comp_cellApp η₀₂ x) (cellApp a x) h

/-- The data with the morphism of every edge replaced by an isomorphic one. -/
def replace (g : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (D.obj a ⟶ D.obj b))
    (η : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g e ⟶ D.map e)
    (g_id : ∀ a : K _⦋0⦌, g (SSet.Edge.id a) = 𝟙 (D.obj a))
    (η_id : ∀ a : K _⦋0⦌, η (SSet.Edge.id a) = eqToHom ((g_id a).trans (D.map_id a).symm)) :
    CellMap k K where
  obj := D.obj
  map e := g e
  cell {_ _ _ e₀₁ e₁₂ e₀₂} h :=
    η e₀₂ ≫ D.cell h ≫ hcomp (Groupoid.inv (η e₀₁)) (Groupoid.inv (η e₁₂))
  map_id := g_id
  cell_idComp e := replace_unit_left (D.map_id _) (g_id _) (η e) (D.cell_idComp e) (η_id _) _
  cell_compId e := replace_unit_right (D.map_id _) (g_id _) (η e) (D.cell_compId e) (η_id _) _
  cocycle {_ _ _ _ _ _ _ _ _ _} h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x :=
    replace_cocycle _ _ _ _ _ _ _ _ _ _ x (D.cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x)

end CellMap

end FactorizationHomology.Bridge
