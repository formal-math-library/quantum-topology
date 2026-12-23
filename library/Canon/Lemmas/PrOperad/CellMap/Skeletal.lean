/-
Maps to the simplicial set of locally presentable linear categories from data on vertices, edges
and triangles.
-/
import Canon.Lemmas.PrOperad.CellMap.Simplex
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Maps into `PrOp k` from data in dimensions up to two

A map of simplicial sets `K ⟶ PrOp k` amounts to families at the vertices, morphisms of families
at the edges and isomorphisms at the triangles, subject to the units and to one equation for
every tetrahedron.

* `FactorizationHomology.Bridge.CellMap k K`: these data;
* `CellMap.toHom`: the map that they define, and `CellMap.ofHom`: the data of a map;
* `CellMap.ofHom_toHom`, `CellMap.toHom_ofHom`: the two are inverse.
-/

universe w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

namespace Arr

theorem mk_eqToHom_comp {X X' Y Y' : PrOp.Fam.{w} k} (h : X' = X) (f : X ⟶ Y) (h' : Y = Y') :
    (⟨X', Y', eqToHom h ≫ f ≫ eqToHom h'⟩ : Arr k) = ⟨X, Y, f⟩ := by
  subst h h'
  simp

theorem eqToHom_comp_of_eq {X X' Y Y' : PrOp.Fam.{w} k} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : (⟨X, Y, f⟩ : Arr k) = ⟨X', Y', f'⟩) :
    eqToHom (congrArg Arr.src h) ≫ f' ≫ eqToHom (congrArg Arr.tgt h).symm = f := by
  cases h
  simp

theorem hom_eq_of_eq {X Y : PrOp.Fam.{w} k} {f g : X ⟶ Y} (h : (⟨X, Y, f⟩ : Arr k) = ⟨X, Y, g⟩) :
    f = g := by
  cases h
  rfl

theorem mk_eq_iff {X X' Y Y' : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : X' ⟶ Y'} (h : X = X')
    (h' : Y = Y') : (⟨X, Y, f⟩ : Arr k) = ⟨X', Y', g⟩ ↔ f = eqToHom h ≫ g ≫ eqToHom h'.symm := by
  subst h h'
  simp

end Arr

namespace Tri

/-- The isomorphism of a triangle is the identity of composites. -/
def IsUnit (T : Tri k) : Prop :=
  ∃ h : T.hom₀₂ = T.hom₀₁ ≫ T.hom₁₂, T.cell = eqToHom h

theorem isUnit_mk_iff {X Y Z : PrOp.Fam.{w} k} {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    {a : e ⟶ f ≫ g} (h : e = f ≫ g) : (Tri.mk X Y Z f g e a).IsUnit ↔ a = eqToHom h :=
  ⟨fun ⟨_, ha⟩ => ha, fun ha => ⟨h, ha⟩⟩

/-- The isomorphism of a triangle between given morphisms equal to its sides. -/
def castCell (T : Tri k) {X Y Z : PrOp.Fam.{w} k} (h₀ : T.pt₀ = X) (h₁ : T.pt₁ = Y)
    (h₂ : T.pt₂ = Z) {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    (hf : eqToHom h₀.symm ≫ T.hom₀₁ ≫ eqToHom h₁ = f)
    (hg : eqToHom h₁.symm ≫ T.hom₁₂ ≫ eqToHom h₂ = g)
    (he : eqToHom h₀.symm ≫ T.hom₀₂ ≫ eqToHom h₂ = e) : e ⟶ f ≫ g := by
  subst h₀ h₁ h₂
  exact eqToHom (by rw [← he]; simp) ≫ T.cell ≫ eqToHom (by rw [← hf, ← hg]; simp)

theorem mk_castCell (T : Tri k) {X Y Z : PrOp.Fam.{w} k} (h₀ : T.pt₀ = X) (h₁ : T.pt₁ = Y)
    (h₂ : T.pt₂ = Z) {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    (hf : eqToHom h₀.symm ≫ T.hom₀₁ ≫ eqToHom h₁ = f)
    (hg : eqToHom h₁.symm ≫ T.hom₁₂ ≫ eqToHom h₂ = g)
    (he : eqToHom h₀.symm ≫ T.hom₀₂ ≫ eqToHom h₂ = e) :
    (⟨X, Y, Z, f, g, e, T.castCell h₀ h₁ h₂ hf hg he⟩ : Tri k) = T := by
  subst h₀ h₁ h₂
  refine OrderData.tri_mk_eq (hf.symm.trans (by simp)) (hg.symm.trans (by simp))
    (he.symm.trans (by simp)) ?_
  dsimp only [castCell]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.comp_id]

/-- The equation of four vertices, for four triangles that are those of a diagram. -/
theorem cocycle_of_eq {J : Type*} [LinearOrder J] (D : OrderData k J) {i j l m : J} {h₁ : i ≤ j}
    {h₂ : j ≤ l} {h₃ : l ≤ m} {X₀ X₁ X₂ X₃ : PrOp.Fam.{w} k} {f₀₁ : X₀ ⟶ X₁} {f₁₂ : X₁ ⟶ X₂}
    {f₂₃ : X₂ ⟶ X₃} {f₀₂ : X₀ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₀₃ : X₀ ⟶ X₃} {a : f₀₂ ⟶ f₀₁ ≫ f₁₂}
    {b : f₁₃ ⟶ f₁₂ ≫ f₂₃} {c : f₀₃ ⟶ f₀₂ ≫ f₂₃} {d : f₀₃ ⟶ f₀₁ ≫ f₁₃}
    (ha : (⟨X₀, X₁, X₂, f₀₁, f₁₂, f₀₂, a⟩ : Tri k) = D.tri h₁ h₂)
    (hb : (⟨X₁, X₂, X₃, f₁₂, f₂₃, f₁₃, b⟩ : Tri k) = D.tri h₂ h₃)
    (hc : (⟨X₀, X₂, X₃, f₀₂, f₂₃, f₀₃, c⟩ : Tri k) = D.tri (h₁.trans h₂) h₃)
    (hd : (⟨X₀, X₁, X₃, f₀₁, f₁₃, f₀₃, d⟩ : Tri k) = D.tri h₁ (h₂.trans h₃))
    (x : X₀.total) :
    cellApp c x ≫ (Hom.functor f₂₃).map (cellApp a x) =
      cellApp d x ≫ cellApp b ((Hom.functor f₀₁).obj x) := by
  simp only [OrderData.tri, Tri.mk.injEq] at ha hb hc hd
  obtain ⟨rfl, rfl, rfl, ha⟩ := ha
  obtain ⟨-, -, rfl, hb⟩ := hb
  obtain ⟨-, -, -, hc⟩ := hc
  obtain ⟨-, -, -, hd⟩ := hd
  simp only [heq_eq_eq] at ha hb hc hd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
  obtain ⟨-, rfl, rfl, rfl⟩ := hb
  obtain ⟨-, -, rfl, rfl⟩ := hc
  obtain ⟨-, -, -, rfl⟩ := hd
  exact D.cocycle h₁ h₂ h₃ x

end Tri

/-- The data of a map from a simplicial set to `PrOp k` in dimensions up to two, with the
equations in dimension three. -/
structure CellMap (k : Type w) [CommRing k] (K : SSet.{w + 2}) where
  /-- The family at a vertex. -/
  obj : K _⦋0⦌ → PrOp.Fam.{w} k
  /-- The morphism of families at an edge. -/
  map : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (obj a ⟶ obj b)
  /-- The isomorphism at a triangle. -/
  cell : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c},
    SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ → (map e₀₂ ⟶ map e₀₁ ≫ map e₁₂)
  map_id : ∀ a : K _⦋0⦌, map (SSet.Edge.id a) = 𝟙 (obj a)
  cell_idComp : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
    cell (SSet.Edge.CompStruct.idComp e) = eqToHom (by rw [map_id, Category.id_comp])
  cell_compId : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b),
    cell (SSet.Edge.CompStruct.compId e) = eqToHom (by rw [map_id, Category.comp_id])
  cocycle : ∀ {a b c d : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₂₃ : SSet.Edge c d} {e₀₂ : SSet.Edge a c} {e₁₃ : SSet.Edge b d} {e₀₃ : SSet.Edge a d}
    (h₃ : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) (h₀ : SSet.Edge.CompStruct e₁₂ e₂₃ e₁₃)
    (h₁ : SSet.Edge.CompStruct e₀₂ e₂₃ e₀₃) (h₂ : SSet.Edge.CompStruct e₀₁ e₁₃ e₀₃)
    (τ : K _⦋3⦌), K.δ 0 τ = h₀.simplex → K.δ 1 τ = h₁.simplex → K.δ 2 τ = h₂.simplex →
      K.δ 3 τ = h₃.simplex → ∀ x : (obj a).total,
        cellApp (cell h₁) x ≫ (Hom.functor (map e₂₃)).map (cellApp (cell h₃) x) =
          cellApp (cell h₂) x ≫ cellApp (cell h₀) ((Hom.functor (map e₀₁)).obj x)

/-- The vertices, the edges and the triangles of a simplex, as edges and composition
structures. -/
def vertexAt {K : SSet.{w + 2}} {n : ℕ} (σ : K _⦋n⦌) (i : Fin (n + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ

theorem δ_map_mkOfLe {K : SSet.{w + 2}} {n : ℕ} (σ : K _⦋n⦌) {m : ℕ} (f : ⦋m + 1⦌ ⟶ ⦋n⦌)
    (l : Fin (m + 2)) (g : ⦋m⦌ ⟶ ⦋n⦌) (h : SimplexCategory.δ l ≫ f = g) :
    K.δ l (K.map f.op σ) = K.map g.op σ := by
  subst h
  rw [op_comp]
  exact (Functor.map_comp_apply K _ _ σ).symm

theorem map_op_congr {K : SSet.{w + 2}} {n m : ℕ} (σ : K _⦋n⦌) {f g : ⦋m⦌ ⟶ ⦋n⦌} (h : f = g) :
    K.map f.op σ = K.map g.op σ :=
  h ▸ rfl

/-- The edge between two vertices of a simplex. -/
def edgeAt {K : SSet.{w + 2}} {n : ℕ} (σ : K _⦋n⦌) {i j : Fin (n + 1)} (h : i ≤ j) :
    SSet.Edge (vertexAt σ i) (vertexAt σ j) :=
  SSet.Edge.mk (K.map (SimplexCategory.mkOfLe i j h).op σ)
    (δ_map_mkOfLe σ _ 1 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l; rfl))))
    (δ_map_mkOfLe σ _ 0 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l; rfl))))

/-- The triangle between three vertices of a simplex. -/
def triangleAt {K : SSet.{w + 2}} {n : ℕ} (σ : K _⦋n⦌) {i j l : Fin (n + 1)} (h : i ≤ j)
    (h' : j ≤ l) :
    SSet.Edge.CompStruct (edgeAt σ h) (edgeAt σ h') (edgeAt σ (h.trans h')) :=
  SSet.Edge.CompStruct.mk (K.map (SimplexCategory.mkOfLeComp i j l h h').op σ)
    (δ_map_mkOfLe σ _ 2 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))
    (δ_map_mkOfLe σ _ 0 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))
    (δ_map_mkOfLe σ _ 1 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))

namespace CellMap

variable {K : SSet.{w + 2}} (D : CellMap k K)

/-- The triangle of families at a triangle of the simplicial set. -/
def tri {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) : Tri k :=
  ⟨D.obj a, D.obj b, D.obj c, D.map e₀₁, D.map e₁₂, D.map e₀₂, D.cell h⟩

/-- The triangle of families depends only on the 2-simplex. -/
theorem tri_congr {a b c a' b' c' : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} {h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂} {f₀₁ : SSet.Edge a' b'}
    {f₁₂ : SSet.Edge b' c'} {f₀₂ : SSet.Edge a' c'} {h' : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂}
    (eq : h.simplex = h'.simplex) : D.tri h = D.tri h' := by
  have h₂ : e₀₁.edge = f₀₁.edge := h.d₂.symm.trans ((congrArg (K.δ 2) eq).trans h'.d₂)
  have h₀ : e₁₂.edge = f₁₂.edge := h.d₀.symm.trans ((congrArg (K.δ 0) eq).trans h'.d₀)
  have h₁ : e₀₂.edge = f₀₂.edge := h.d₁.symm.trans ((congrArg (K.δ 1) eq).trans h'.d₁)
  obtain rfl : a = a' := e₀₁.src_eq.symm.trans ((congrArg (K.δ 1) h₂).trans f₀₁.src_eq)
  obtain rfl : b = b' := e₀₁.tgt_eq.symm.trans ((congrArg (K.δ 0) h₂).trans f₀₁.tgt_eq)
  obtain rfl : c = c' := e₁₂.tgt_eq.symm.trans ((congrArg (K.δ 0) h₀).trans f₁₂.tgt_eq)
  obtain rfl := SSet.Edge.ext h₂
  obtain rfl := SSet.Edge.ext h₀
  obtain rfl := SSet.Edge.ext h₁
  obtain rfl := SSet.Edge.CompStruct.ext eq
  rfl

theorem map_eq_id {a : K _⦋0⦌} (e : SSet.Edge a a) (he : e.edge = K.σ 0 a) :
    D.map e = 𝟙 (D.obj a) := by
  obtain rfl : e = SSet.Edge.id a := SSet.Edge.ext he
  exact D.map_id a

theorem cell_eq_eqToHom_of_simplex {a b c a' b' c' : K _⦋0⦌} {e₀₁ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂)
    {f₀₁ : SSet.Edge a' b'} {f₁₂ : SSet.Edge b' c'} {f₀₂ : SSet.Edge a' c'}
    (h' : SSet.Edge.CompStruct f₀₁ f₁₂ f₀₂) (eq : h.simplex = h'.simplex)
    (hu : (D.tri h').IsUnit) (he : D.map e₀₂ = D.map e₀₁ ≫ D.map e₁₂) :
    D.cell h = eqToHom he :=
  (Tri.isUnit_mk_iff he).1 (show (D.tri h).IsUnit from D.tri_congr eq ▸ hu)

/-- The diagram indexed by the vertices of a simplex. -/
@[implicit_reducible] def simplexData {n : ℕ} (σ : K _⦋n⦌) :
    OrderData k (ULift.{w + 1} (Fin (n + 1))) where
  obj i := D.obj (vertexAt σ i.down)
  map h := D.map (edgeAt σ h)
  cell h h' := D.cell (triangleAt σ h h')
  map_refl i := D.map_eq_id _ (by
    change K.map (SimplexCategory.mkOfLe i.down i.down le_rfl).op σ =
      K.map (SimplexCategory.σ (0 : Fin 1)).op (vertexAt σ i.down)
    rw [vertexAt, ← Functor.map_comp_apply, ← op_comp]
    exact map_op_congr σ
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))))
  cell_refl_left {i j} h := D.cell_eq_eqToHom_of_simplex _
    (SSet.Edge.CompStruct.idComp (edgeAt σ h)) (by
      change K.map (SimplexCategory.mkOfLeComp i.down i.down j.down le_rfl h).op σ =
        K.map (SimplexCategory.σ (0 : Fin 2)).op (K.map (SimplexCategory.mkOfLe _ _ h).op σ)
      rw [← Functor.map_comp_apply, ← op_comp]
      exact map_op_congr σ
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))))
    ((Tri.isUnit_mk_iff _).2 (D.cell_idComp _)) _
  cell_refl_right {i j} h := D.cell_eq_eqToHom_of_simplex _
    (SSet.Edge.CompStruct.compId (edgeAt σ h)) (by
      change K.map (SimplexCategory.mkOfLeComp i.down j.down j.down h le_rfl).op σ =
        K.map (SimplexCategory.σ (1 : Fin 2)).op (K.map (SimplexCategory.mkOfLe _ _ h).op σ)
      rw [← Functor.map_comp_apply, ← op_comp]
      exact map_op_congr σ
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))))
    ((Tri.isUnit_mk_iff _).2 (D.cell_compId _)) _
  cocycle {i j l m} h₁ h₂ h₃ x := D.cocycle (triangleAt σ h₁ h₂) (triangleAt σ h₂ h₃)
    (triangleAt σ (h₁.trans h₂) h₃) (triangleAt σ h₁ (h₂.trans h₃))
    (K.map (SimplexCategory.mkHom
      (⟨![i.down, j.down, l.down, m.down], OrderData.monotone_four h₁ h₂ h₃⟩ :
        Fin 4 →o Fin (n + 1))).op σ)
    (δ_map_mkOfLe σ _ 0 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))
    (δ_map_mkOfLe σ _ 1 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))
    (δ_map_mkOfLe σ _ 2 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl))))
    (δ_map_mkOfLe σ _ 3 _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun l => by fin_cases l <;> rfl)))) x

theorem simplexData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) :
    D.simplexData (K.map g.op σ) = (D.simplexData σ).comap g.toOrderHom.uliftMap := by
  refine OrderData.ext_of_tri fun i j l h h' => D.tri_congr ?_
  change K.map (SimplexCategory.mkOfLeComp i.down j.down l.down h h').op (K.map g.op σ) = K.map _ σ
  rw [← Functor.map_comp_apply, ← op_comp]
  exact map_op_congr σ
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)))

/-- The map defined by the data. -/
def toHom : K ⟶ PrOp.{w} k where
  app d := ↾fun σ => OrderData.toFunctor (D.simplexData (n := d.unop.len) σ)
  naturality d d' g := by
    ext σ
    exact (congrArg OrderData.toFunctor (D.simplexData_map g.unop σ)).trans
      (OrderData.toFunctor_comap _ _)

end CellMap

/-! ### The data of a map -/

section OfHom

variable {K : SSet.{w + 2}} (F : K ⟶ PrOp.{w} k)

/-- The diagram of the image of a simplex. -/
def imageData {n : ℕ} (σ : K _⦋n⦌) : OrderData k (ULift.{w + 1} (Fin (n + 1))) :=
  OrderData.ofFunctor
    (show EnrichedFunctor SSet.{w + 1}
      (SimplicialThickening (ULift.{w + 1} (Fin (n + 1)))) (PrOp.Fam.{w} k) from
      F.app (op ⦋n⦌) σ)

theorem imageData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) :
    imageData F (K.map g.op σ) = (imageData F σ).comap g.toOrderHom.uliftMap := by
  unfold imageData
  rw [← OrderData.ofFunctor_comp]
  exact congrArg OrderData.ofFunctor (NatTrans.naturality_apply F g.op σ)

/-- The triangle between three vertices of the image of a simplex. -/
def imageTri {n : ℕ} (σ : K _⦋n⦌) {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) : Tri k :=
  OrderData.tri (imageData F σ) (i := ULift.up i) (j := ULift.up j) (l := ULift.up l) h h'

theorem imageTri_congr {n : ℕ} (σ : K _⦋n⦌) {i j l i' j' l' : Fin (n + 1)} {h : i ≤ j} {h' : j ≤ l}
    {g : i' ≤ j'} {g' : j' ≤ l'} (hi : i = i') (hj : j = j') (hl : l = l') :
    imageTri F σ h h' = imageTri F σ g g' := by
  subst hi hj hl
  rfl

theorem imageTri_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) {i j l : Fin (m + 1)} (h : i ≤ j)
    (h' : j ≤ l) :
    imageTri F (K.map g.op σ) h h' =
      imageTri F σ (g.toOrderHom.monotone h) (g.toOrderHom.monotone h') := by
  unfold imageTri
  rw [imageData_map]
  rfl

theorem obj_imageData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) (i : Fin (m + 1)) :
    (imageData F (K.map g.op σ)).obj ⟨i⟩ = (imageData F σ).obj ⟨g.toOrderHom i⟩ :=
  congrArg Tri.pt₀ (imageTri_map F g σ (le_refl i) (le_refl i))

theorem obj_imageData_src {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (imageData F e.edge).obj ⟨0⟩ = (imageData F a).obj ⟨0⟩ :=
  ((congrArg (fun v => (imageData F v).obj ⟨0⟩) e.src_eq.symm).trans
    (obj_imageData_map F (SimplexCategory.δ 1) e.edge 0)).symm

theorem obj_imageData_tgt {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (imageData F e.edge).obj ⟨1⟩ = (imageData F b).obj ⟨0⟩ :=
  ((congrArg (fun v => (imageData F v).obj ⟨0⟩) e.tgt_eq.symm).trans
    (obj_imageData_map F (SimplexCategory.δ 0) e.edge 0)).symm

/-- The morphism of families of the image of an edge. -/
def imageHom {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (imageData F a).obj ⟨0⟩ ⟶ (imageData F b).obj ⟨0⟩ :=
  eqToHom (obj_imageData_src F e).symm ≫
    (imageData F e.edge).map (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) ≫
      eqToHom (obj_imageData_tgt F e)

theorem hom₀₂_eq_of_tri {T T' : Tri k} (h : T = T') :
    (⟨T.pt₀, T.pt₂, T.hom₀₂⟩ : Arr k) = ⟨T'.pt₀, T'.pt₂, T'.hom₀₂⟩ :=
  h ▸ rfl

theorem arr_imageHom {a b : K _⦋0⦌} (e : SSet.Edge a b) :
    (⟨(imageData F a).obj ⟨0⟩, (imageData F b).obj ⟨0⟩, imageHom F e⟩ : Arr k) =
      (imageData F e.edge).arr (i := ⟨0⟩) (j := ⟨1⟩) (Fin.zero_le (1 : Fin 2)) :=
  Arr.mk_eqToHom_comp _ _ _

theorem arr_imageData_map {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) {i j : Fin (m + 1)}
    (h : i ≤ j) :
    (imageData F (K.map g.op σ)).arr (i := ⟨i⟩) (j := ⟨j⟩) h =
      (imageData F σ).arr (i := ⟨g.toOrderHom i⟩) (j := ⟨g.toOrderHom j⟩)
        (g.toOrderHom.monotone h) :=
  hom₀₂_eq_of_tri (imageTri_map F g σ (le_refl i) h)

theorem sides_imageTri {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (⟨(imageData F a).obj ⟨0⟩, (imageData F b).obj ⟨0⟩, imageHom F e₀₁⟩ : Arr k) =
        (imageData F h.simplex).arr (i := ⟨0⟩) (j := ⟨1⟩) (by decide : (0 : Fin 3) ≤ 1) ∧
      (⟨(imageData F b).obj ⟨0⟩, (imageData F c).obj ⟨0⟩, imageHom F e₁₂⟩ : Arr k) =
        (imageData F h.simplex).arr (i := ⟨1⟩) (j := ⟨2⟩) (by decide : (1 : Fin 3) ≤ 2) ∧
      (⟨(imageData F a).obj ⟨0⟩, (imageData F c).obj ⟨0⟩, imageHom F e₀₂⟩ : Arr k) =
        (imageData F h.simplex).arr (i := ⟨0⟩) (j := ⟨2⟩) (by decide : (0 : Fin 3) ≤ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (arr_imageHom F e₀₁).trans ((congrArg (fun s => (imageData F s).arr (i := ⟨0⟩) (j := ⟨1⟩)
      (Fin.zero_le (1 : Fin 2))) h.d₂.symm).trans
      (arr_imageData_map F (SimplexCategory.δ 2) h.simplex (Fin.zero_le (1 : Fin 2))))
  · exact (arr_imageHom F e₁₂).trans ((congrArg (fun s => (imageData F s).arr (i := ⟨0⟩) (j := ⟨1⟩)
      (Fin.zero_le (1 : Fin 2))) h.d₀.symm).trans
      (arr_imageData_map F (SimplexCategory.δ 0) h.simplex (Fin.zero_le (1 : Fin 2))))
  · exact (arr_imageHom F e₀₂).trans ((congrArg (fun s => (imageData F s).arr (i := ⟨0⟩) (j := ⟨1⟩)
      (Fin.zero_le (1 : Fin 2))) h.d₁.symm).trans
      (arr_imageData_map F (SimplexCategory.δ 1) h.simplex (Fin.zero_le (1 : Fin 2))))

/-- The isomorphism of the image of a triangle. -/
def imageCell {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    imageHom F e₀₂ ⟶ imageHom F e₀₁ ≫ imageHom F e₁₂ :=
  (imageTri F h.simplex (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)).castCell
    (congrArg Arr.src (sides_imageTri F h).1).symm
    (congrArg Arr.tgt (sides_imageTri F h).1).symm
    (congrArg Arr.tgt (sides_imageTri F h).2.1).symm
    (Arr.eqToHom_comp_of_eq (sides_imageTri F h).1)
    (Arr.eqToHom_comp_of_eq (sides_imageTri F h).2.1)
    (Arr.eqToHom_comp_of_eq (sides_imageTri F h).2.2)

theorem tri_imageCell {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (⟨_, _, _, imageHom F e₀₁, imageHom F e₁₂, imageHom F e₀₂, imageCell F h⟩ : Tri k) =
      imageTri F h.simplex (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) :=
  Tri.mk_castCell _ _ _ _ _ _ _

theorem imageTri_map_eq {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌) {i j l : Fin (m + 1)} (h : i ≤ j)
    (h' : j ≤ l) {i' j' l' : Fin (n + 1)} {q : i' ≤ j'} {q' : j' ≤ l'}
    (hi : g.toOrderHom i = i') (hj : g.toOrderHom j = j') (hl : g.toOrderHom l = l') :
    imageTri F (K.map g.op σ) h h' = imageTri F σ q q' :=
  (imageTri_map F g σ h h').trans (imageTri_congr F σ hi hj hl)

theorem isUnit_tri_refl_left {J : Type*} [LinearOrder J] (D : OrderData k J) {i j : J}
    (h : i ≤ j) : (D.tri (le_refl i) h).IsUnit :=
  (Tri.isUnit_mk_iff _).2 (D.cell_refl_left h)

theorem isUnit_tri_refl_right {J : Type*} [LinearOrder J] (D : OrderData k J) {i j : J}
    (h : i ≤ j) : (D.tri h (le_refl j)).IsUnit :=
  (Tri.isUnit_mk_iff _).2 (D.cell_refl_right h)

theorem imageHom_id (a : K _⦋0⦌) : imageHom F (SSet.Edge.id a) = 𝟙 ((imageData F a).obj ⟨0⟩) := by
  refine Arr.hom_eq_of_eq ((arr_imageHom F (SSet.Edge.id a)).trans
    ((arr_imageData_map F (SimplexCategory.σ (0 : Fin 1)) a (Fin.zero_le (1 : Fin 2))).trans ?_))
  exact congrArg (fun f => Arr.mk _ _ f) ((imageData F a).map_refl ⟨0⟩)

/-- The data of a map to `PrOp k`. -/
def CellMap.ofHom : CellMap k K where
  obj a := (imageData F a).obj ⟨0⟩
  map e := imageHom F e
  cell h := imageCell F h
  map_id := imageHom_id F
  cell_idComp {a b} e := (Tri.isUnit_mk_iff _).1 (by
    have key : imageTri F (SSet.Edge.CompStruct.idComp e).simplex (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2) = imageTri F e.edge (le_refl 0) (Fin.zero_le 1) :=
      imageTri_map_eq F (SimplexCategory.σ (0 : Fin 2)) e.edge _ _ rfl rfl rfl
    exact ((tri_imageCell F (SSet.Edge.CompStruct.idComp e)).trans key).symm ▸
      isUnit_tri_refl_left (imageData F e.edge) _)
  cell_compId {a b} e := (Tri.isUnit_mk_iff _).1 (by
    have key : imageTri F (SSet.Edge.CompStruct.compId e).simplex (by decide : (0 : Fin 3) ≤ 1)
        (by decide : (1 : Fin 3) ≤ 2) = imageTri F e.edge (Fin.zero_le 1) (le_refl 1) :=
      imageTri_map_eq F (SimplexCategory.σ (1 : Fin 2)) e.edge _ _ rfl rfl rfl
    exact ((tri_imageCell F (SSet.Edge.CompStruct.compId e)).trans key).symm ▸
      isUnit_tri_refl_right (imageData F e.edge) _)
  cocycle {a b c d} {e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃} h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x :=
    Tri.cocycle_of_eq (imageData F τ) (i := ⟨0⟩) (j := ⟨1⟩) (l := ⟨2⟩) (m := ⟨3⟩)
      (h₁ := (by decide : (0 : Fin 4) ≤ 1)) (h₂ := (by decide : (1 : Fin 4) ≤ 2))
      (h₃ := (by decide : (2 : Fin 4) ≤ 3))
      ((tri_imageCell F h₃).trans ((congrArg (fun s => imageTri F s _ _) t₃.symm).trans
        (imageTri_map_eq F (SimplexCategory.δ 3) τ _ _ rfl rfl rfl)))
      ((tri_imageCell F h₀).trans ((congrArg (fun s => imageTri F s _ _) t₀.symm).trans
        (imageTri_map_eq F (SimplexCategory.δ 0) τ _ _ rfl rfl rfl)))
      ((tri_imageCell F h₁).trans ((congrArg (fun s => imageTri F s _ _) t₁.symm).trans
        (imageTri_map_eq F (SimplexCategory.δ 1) τ _ _ rfl rfl rfl)))
      ((tri_imageCell F h₂).trans ((congrArg (fun s => imageTri F s _ _) t₂.symm).trans
        (imageTri_map_eq F (SimplexCategory.δ 2) τ _ _ rfl rfl rfl)))
      x

theorem tri_ofHom {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c}
    {e₀₂ : SSet.Edge a c} (h : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (CellMap.ofHom F).tri h =
      imageTri F h.simplex (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) :=
  tri_imageCell F h

end OfHom

namespace CellMap

variable {K : SSet.{w + 2}}

/-- Data with the same triangles of families are equal. -/
theorem ext_of_tri {D D' : CellMap k K}
    (h : ∀ {a b c : K _⦋0⦌} {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
      (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂), D.tri t = D'.tri t) : D = D' := by
  obtain ⟨obj, map, cell, _, _, _, _⟩ := D
  obtain ⟨obj', map', cell', _, _, _, _⟩ := D'
  obtain rfl : obj = obj' := funext fun a => congrArg Tri.pt₀ (h (SSet.Edge.CompStruct.idCompId a))
  have hmap : @map = @map' := by
    funext a b e
    have h1 := h (SSet.Edge.CompStruct.compId e)
    simp only [tri, Tri.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1.1
  subst hmap
  obtain rfl : @cell = @cell' := by
    funext a b c e₀₁ e₁₂ e₀₂ t
    have h1 := h t
    simp only [tri, Tri.mk.injEq, heq_eq_eq, true_and] at h1
    exact h1
  rfl

theorem simplexData_ofHom (F : K ⟶ PrOp.{w} k) {n : ℕ} (σ : K _⦋n⦌) :
    (ofHom F).simplexData σ = imageData F σ :=
  OrderData.ext_of_tri fun i j l h h' => (tri_ofHom F (triangleAt σ h h')).trans
    (imageTri_map_eq F (SimplexCategory.mkOfLeComp i.down j.down l.down h h') σ _ _
      (q := h) (q' := h') rfl rfl rfl)

/-- The map of the data of a map is that map. -/
theorem toHom_ofHom (F : K ⟶ PrOp.{w} k) : (ofHom F).toHom = F := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  exact (congrArg OrderData.toFunctor (simplexData_ofHom F (n := d.unop.len) σ)).trans
    (OrderData.toFunctor_ofFunctor _)

theorem imageData_toHom (D : CellMap k K) {n : ℕ} (σ : K _⦋n⦌) :
    imageData D.toHom σ = D.simplexData σ :=
  OrderData.ofFunctor_toFunctor _

/-- The data of the map of data are those data. -/
theorem ofHom_toHom (D : CellMap k K) : ofHom D.toHom = D := by
  refine ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => (tri_ofHom D.toHom t).trans ?_
  rw [imageTri, imageData_toHom]
  refine D.tri_congr ?_
  change K.map (SimplexCategory.mkOfLeComp 0 1 2 _ _).op t.simplex = t.simplex
  refine (map_op_congr t.simplex (g := 𝟙 _) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun l => by fin_cases l <;> rfl)))).trans ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

end CellMap


end FactorizationHomology.Bridge
