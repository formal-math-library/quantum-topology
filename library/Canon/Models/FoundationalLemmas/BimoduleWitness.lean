import Canon.InfinityCat.BimoduleCategory
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.FoundationalLemmas.BimoduleActions
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.TruthValuesAlgebra

/-!
# Bimodules over monoids in the types with the cartesian product

Let `W` be a monoid and let `P a b`, for `a ≤ b` in `{0, 1}`, be parts of `W` that contain `1`
for `a = b` and are closed under products along `a ≤ b ≤ c`.  Thus `P 0 0` and `P 1 1` are
monoids, which need not commute, and `P 0 1` is a set on which the first acts from the left and
the second from the right.  These data give an object of the category of bimodules in the
types with products between the algebras of the two monoids: a simplex of the interval goes to
the family of the parts at its cells and a map of simplices multiplies, in the order of the
cells, the elements over each cell of its source.

## Main definitions and results

* `FoundationalLemmas.BimoduleWitness.Data`: the data.
* `Data.functor`, `Data.obj`, `Data.alg`: the bimodule and its two algebras;
  `Data.obj_mem_bimoduleCategory`: it is an object of the bimodule category.
* `isDeltaAlg_endpoint_comp`: the ends of every bimodule are algebras.
* `Data.map_activeEdge`: over the active edge out of a simplex with two intervals the object
  multiplies the element at the first cell by the element at the second, in this order;
  `Data.leftAction`, `Data.rightAction`, `Data.algMul` are its three cases.
* `permData`: all permutations of three letters act on themselves from the left and only the
  identity from the right; `permData_obj_not_mem_swap`, `permData_obj_not_mem_left_twice`: the
  sides cannot be exchanged or forgotten, and
  `permData_leftAction_ne`: the left action is not the reversed product.
-/

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite InfinityCat

open FoundationalLemmas.BimoduleActions (interval simplex face)

namespace FoundationalLemmas.BimoduleWitness

/-- Restricting an algebra over the simplices of the interval to an end gives an algebra over
the base. -/
theorem isDeltaAlg_endpoint_comp {C : SSet.{1}} {p : C ⟶ NDelta.{1} 1}
    {M : NDelta.over.{1} interval ⟶ C}
    (hM : IsDeltaAlg (NDelta.overProj.{1} interval) p M) (i : Fin 2) :
    IsDeltaAlg (𝟙 (NDelta.{1} 1)) p (NDelta.endpoint.{1} i ≫ M) := by
  refine ⟨?_, fun e _ hi => ?_⟩
  · rw [Category.assoc, hM.1]
    rfl
  · obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    change IsCoCartesianEdge p (M.app _ ((NDelta.endpoint.{1} i).app _ (ComposableArrows.mk₁ f)))
    erw [nerveMap_app_mk₁]
    refine hM.2 _ (isCoCartesianEdge_nerveMap_over_forget_op _ _) ?_
    erw [nerveMap_app_mk₁]
    exact hi

section Products

variable {W : Type} [Monoid W]

/-- The product `v a * v (a + 1) * ⋯ * v (b - 1)`. -/
def seg (v : ℕ → W) (a b : ℕ) : W :=
  ((List.range' a (b - a)).map v).prod

/-- An empty product is `1`. -/
theorem seg_self (v : ℕ → W) (a : ℕ) : seg v a a = 1 := by
  simp [seg]

/-- A product of one factor is that factor. -/
theorem seg_single (v : ℕ → W) (a : ℕ) : seg v a (a + 1) = v a := by
  simp [seg]

/-- A product of two factors. -/
theorem seg_two (v : ℕ → W) (a : ℕ) : seg v a (a + 2) = v a * v (a + 1) := by
  simp [seg, List.range'_succ]

/-- Products over adjacent intervals multiply. -/
theorem seg_trans (v : ℕ → W) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seg v a c = seg v a b * seg v b c := by
  unfold seg
  rw [← List.prod_append, ← List.map_append, show c - a = b - a + (c - b) by omega,
    ← List.range'_append_1 (s := a) (m := b - a) (n := c - b), show a + (b - a) = b by omega]

/-- A product depends only on the factors in its interval. -/
theorem seg_congr {v v' : ℕ → W} {a b : ℕ} (h : ∀ n, a ≤ n → n < b → v n = v' n) :
    seg v a b = seg v' a b := by
  unfold seg
  exact congrArg List.prod (List.map_congr_left fun n hn => by
    rw [List.mem_range'_1] at hn
    exact h n hn.1 (by omega))

/-- A product over an interval of products over the intervals cut out by a monotone map is the
product over the image interval. -/
theorem seg_comp (v t : ℕ → W) (g : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ m n, a ≤ m → m ≤ n → n ≤ b → g m ≤ g n)
    (ht : ∀ m, a ≤ m → m < b → t m = seg v (g m) (g (m + 1))) :
    seg t a b = seg v (g a) (g b) := by
  induction b, hab using Nat.le_induction with
  | base => rw [seg_self, seg_self]
  | succ b hab ih =>
    rw [seg_trans t hab b.le_succ, seg_single, ht b hab b.lt_succ_self,
      ih (fun m n h1 h2 h3 => hg m n h1 h2 (h3.trans b.le_succ))
        (fun m h1 h2 => ht m h1 (h2.trans b.lt_succ_self)),
      ← seg_trans v (hg a b le_rfl hab b.le_succ) (hg b (b + 1) hab b.le_succ le_rfl)]

end Products

/-- A monoid with parts `P a b` that contain `1` for `a = b` and are closed under the products
along `a ≤ b ≤ c`. -/
structure Data where
  /-- The monoid in which all products are taken. -/
  W : Type
  /-- Its product. -/
  [monoid : Monoid W]
  /-- The two monoids and the set on which they act. -/
  P : Fin 2 → Fin 2 → Set W
  /-- The units of the two monoids. -/
  one_mem : ∀ a, (1 : W) ∈ P a a
  /-- Products along `a ≤ b ≤ c`. -/
  mul_mem : ∀ {a b c}, a ≤ b → b ≤ c → ∀ {x y}, x ∈ P a b → y ∈ P b c → x * y ∈ P a c

instance Data.instMonoid (D : Data) : Monoid D.W := D.monoid

/-- The objects of the category of simplices of the interval. -/
abbrev Simplices : Type 1 := (Over (DeltaN.of.{1} interval))ᵒᵖ

variable (y : Simplices)

/-- The number of intervals of a simplex of the interval. -/
abbrev size : ℕ := (y.unop.left.shape 0).len

/-- The vertex map of a simplex of the interval. -/
abbrev vertex : Fin (size y + 1) →o Fin 2 := (y.unop.hom 0).toOrderHom

/-- The number of the cell at a place. -/
def num (c : Fin (size y)) : Fin (DeltaN.numCells y.unop.left.shape) :=
  DeltaN.cellEquiv _ fun k => Fin.cast (by rw [Subsingleton.elim k 0]) c

/-- The place of the cell with a number. -/
def place (i : Fin (DeltaN.numCells y.unop.left.shape)) : Fin (size y) :=
  (DeltaN.cellEquiv _).symm i 0

/-- The cell at a place has that place. -/
@[simp]
theorem place_num (c : Fin (size y)) : place y (num y c) = c := by
  simp [place, num]

/-- A cell is the cell at its place. -/
@[simp]
theorem num_place (i : Fin (DeltaN.numCells y.unop.left.shape)) : num y (place y i) = i := by
  rw [num, ← Equiv.eq_symm_apply]
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rfl

variable {y} {z : Simplices} (f : y ⟶ z)

/-- The map of simplices under a morphism, on vertices. -/
abbrev under : Fin (size z + 1) →o Fin (size y + 1) := (f.unop.left 0).toOrderHom

/-- A morphism commutes with the maps to the interval. -/
theorem vertex_under (a : Fin (size z + 1)) : vertex y (under f a) = vertex z a :=
  congrArg (fun φ : z.unop.left ⟶ DeltaN.of.{1} interval => (φ 0).toOrderHom a) (Over.w f.unop)

/-- The map of cells under a morphism. -/
abbrev cellMap : Fin (DeltaN.numCells y.unop.left.shape) →
    Option (Fin (DeltaN.numCells z.unop.left.shape)) :=
  (DeltaN.cut.{1} 1).map f.unop.left.op

/-- A cell goes to another exactly when it lies in the image interval of that one. -/
theorem cellMap_eq_some_iff (i : Fin (DeltaN.numCells y.unop.left.shape))
    (j : Fin (DeltaN.numCells z.unop.left.shape)) :
    cellMap f i = some j ↔ under f (place z j).castSucc ≤ (place y i).castSucc ∧
      (place y i).succ ≤ under f (place z j).succ := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv y.unop.left.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv z.unop.left.shape).surjective j
  refine (DeltaN.cut_map_eq_some_iff f.unop.left c d).trans ?_
  simp only [place, Equiv.symm_apply_apply]
  exact Fin.forall_fin_one

variable (D : Data)

/-- The part at a cell. -/
abbrev mem (y : Simplices) (i : Fin (DeltaN.numCells y.unop.left.shape)) : Type :=
  D.P (vertex y (place y i).castSucc) (vertex y (place y i).succ)

/-- The underlying values of elements over some of the cells, with `1` elsewhere. -/
def vals {y : Simplices} {Q : Fin (DeltaN.numCells y.unop.left.shape) → Prop} [DecidablePred Q]
    (x : ∀ i, Q i → mem D y i) (n : ℕ) : D.W :=
  if h : n < size y then if hq : Q (num y ⟨n, h⟩) then (x _ hq).1 else 1 else 1

/-- The value at the place of a cell over which an element is given. -/
theorem vals_place {y : Simplices} {Q : Fin (DeltaN.numCells y.unop.left.shape) → Prop}
    [DecidablePred Q] (x : ∀ i, Q i → mem D y i) (i) (hi : Q i) :
    vals D x (place y i : ℕ) = (x i hi).1 := by
  have key : ∀ i' (_ : i' = i) (h' : Q i'), (x i' h').1 = (x i hi).1 := by
    rintro _ rfl _
    rfl
  have h' : Q (num y ⟨(place y i : ℕ), (place y i).isLt⟩) := by simpa using hi
  rw [vals, dif_pos (place y i).isLt, dif_pos h']
  exact key _ (num_place y i) _

/-- The product of the values over an interval of cells lies in the part at its ends. -/
theorem seg_vals_mem {y : Simplices} {Q : Fin (DeltaN.numCells y.unop.left.shape) → Prop}
    [DecidablePred Q] (x : ∀ i, Q i → mem D y i) (a b : Fin (size y + 1)) (hab : a ≤ b)
    (hQ : ∀ i, a ≤ (place y i).castSucc → (place y i).succ ≤ b → Q i) :
    seg (vals D x) a b ∈ D.P (vertex y a) (vertex y b) := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl : a = 0 := Fin.le_zero_iff.1 hab
    rw [seg_self]
    exact D.one_mem _
  | succ c ih =>
    rcases lt_or_eq_of_le hab with h | h
    · have hc : a ≤ c.castSucc := Fin.le_castSucc_iff.2 h
      have hQc : Q (num y c) := hQ _ (by simpa using hc) (by simp)
      have hv : vals D x c = (x _ hQc).1 :=
        (congrArg (fun d : Fin (size y) => vals D x d) (place_num y c)).symm.trans
          (vals_place D x _ hQc)
      rw [Fin.val_succ, seg_trans (vals D x) (b := (c : ℕ)) (by simpa [Fin.le_def] using hc)
        (c : ℕ).le_succ, seg_single, hv]
      refine D.mul_mem ((vertex y).monotone hc) ((vertex y).monotone c.castSucc_le_succ)
        (ih hc fun i h1 h2 => hQ i h1 (h2.trans c.castSucc_le_succ)) ?_
      exact (congrArg (fun d : Fin (size y) =>
        (x _ hQc).1 ∈ D.P (vertex y d.castSucc) (vertex y d.succ)) (place_num y c)).mp (x _ hQc).2
    · subst h
      rw [seg_self]
      exact D.one_mem _

/-- The morphism of families over a morphism of simplices: the product, in the order of the
cells, of the elements over each cell. -/
def hom {y z : Simplices} (f : y ⟶ z) :
    (⟨_, mem D y⟩ : TypeProd) ⟶ ⟨_, mem D z⟩ where
  index := cellMap f
  map j x := ⟨seg (vals D x) (under f (place z j).castSucc) (under f (place z j).succ), by
    rw [← vertex_under f, ← vertex_under f]
    exact seg_vals_mem D x _ _ ((under f).monotone (place z j).castSucc_le_succ)
      fun i h1 h2 => (cellMap_eq_some_iff f i j).2 ⟨h1, h2⟩⟩

/-- The functor to families of types of the data. -/
def Data.functor : Simplices ⥤ TypeProd where
  obj y := ⟨_, mem D y⟩
  map f := hom D f
  map_id y := by
    refine TypeProd.hom_ext (?_ : cellMap (𝟙 y) = some) fun j x => Subtype.ext ?_
    · exact (DeltaN.cut.{1} 1).map_id _
    · change seg (vals D x) ((place y j).castSucc : ℕ) ((place y j).succ : ℕ) = _
      rw [Fin.val_castSucc, Fin.val_succ, seg_single]
      exact vals_place D x j _
  map_comp {y z w} f g := by
    refine TypeProd.hom_ext ?_ fun k x => Subtype.ext ?_
    · change cellMap (f ≫ g) = fun i => (cellMap f i).bind (cellMap g)
      exact (DeltaN.cut.{1} 1).map_comp f.unop.left.op g.unop.left.op
    · change seg (vals D x) (under f (under g (place w k).castSucc))
        (under f (under g (place w k).succ)) =
        seg _ (under g (place w k).castSucc) (under g (place w k).succ)
      let h : ℕ → ℕ := fun m => if hm : m < size z + 1 then under f ⟨m, hm⟩ else 0
      have hh : ∀ a : Fin (size z + 1), h a = under f a := fun a => dif_pos a.isLt
      rw [← hh, ← hh]
      refine (seg_comp _ _ h (by
        exact (under g).monotone (place w k).castSucc_le_succ) (fun m n h1 h2 h3 => ?_)
        (fun m h1 h2 => ?_)).symm
      · have hn : n < size z + 1 := lt_of_le_of_lt h3 (Fin.isLt _)
        rw [show h m = _ from hh ⟨m, lt_of_le_of_lt h2 hn⟩, show h n = _ from hh ⟨n, hn⟩]
        exact (under f).monotone h2
      · have hm : m < size z := lt_of_lt_of_le h2 (Nat.le_of_lt_succ (Fin.isLt _))
        have hj : cellMap g (num z ⟨m, hm⟩) = some k :=
          (cellMap_eq_some_iff g _ k).2 ⟨by rw [place_num]; exact h1, by rw [place_num]; exact h2⟩
        have e := vals_place D (fun j hj => (hom D f).map j fun i hi => x i (by
          change (DeltaN.cut.{1} 1).map (f.unop.left.op ≫ g.unop.left.op) i = some k
          rw [Functor.map_comp]
          exact (congrArg (Option.bind · (cellMap g)) hi).trans hj)) _ hj
        replace e :=
          (congrArg (fun d : Fin (size z) => vals D _ d) (place_num z ⟨m, hm⟩)).symm.trans e
        refine Eq.trans ?_ (e.trans ?_)
        · rfl
        · refine Eq.trans (b := seg _ ((under f (place z (num z ⟨m, hm⟩)).castSucc : Fin _) : ℕ)
            ((under f (place z (num z ⟨m, hm⟩)).succ : Fin _) : ℕ)) rfl ?_
          rw [place_num, ← hh, ← hh]
          refine seg_congr fun n hn1 hn2 => ?_
          rw [hh] at hn1 hn2
          have hn' : n < size y :=
            lt_of_lt_of_le hn2 (Nat.le_of_lt_succ (under f (Fin.succ ⟨m, hm⟩)).isLt)
          have hi : cellMap f (num y ⟨n, hn'⟩) = some (num z ⟨m, hm⟩) := by
            refine (cellMap_eq_some_iff f _ _).2 ?_
            rw [place_num, place_num]
            exact ⟨hn1, hn2⟩
          have hi' : cellMap (f ≫ g) (num y ⟨n, hn'⟩) = some k := by
            change (DeltaN.cut.{1} 1).map (f.unop.left.op ≫ g.unop.left.op) _ = some k
            rw [Functor.map_comp]
            exact (congrArg (Option.bind · (cellMap g)) hi).trans hj
          simp only [vals]
          rw [dif_pos hn', dif_pos hn']
          refine (dif_pos hi).trans ?_
          exact Eq.symm (dif_pos hi')

/-- The types with the cartesian product, as a symmetric monoidal infinity-category. -/
noncomputable abbrev types : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨nerve TypeProd, TypeProd.proj, TypeProd.isSymmetricMonoidal_proj⟩

/-- The object over the interval of the data. -/
noncomputable def Data.obj : NDelta.over.{1} interval ⟶ types.deltaTotal :=
  pullback.lift (nerveMap D.functor) (NDelta.overProj.{1} interval) rfl

/-- The families of the object. -/
theorem Data.obj_fst : D.obj ≫ pullback.fst _ _ = nerveMap D.functor :=
  pullback.lift_fst _ _ _

/-- The object lies over the simplices of the interval. -/
theorem Data.obj_snd : D.obj ≫ types.deltaProj = NDelta.overProj.{1} interval :=
  pullback.lift_snd _ _ _

/-- Over an inert morphism the maps are bijections. -/
theorem bijective_hom_of_isInert {y z : Simplices} {f : y ⟶ z}
    (hf : DeltaN.IsInert f.unop.left) (j : Fin (DeltaN.numCells z.unop.left.shape)) :
    Function.Bijective ((hom D f).map j) := by
  have hstep : (under f (place z j).succ : ℕ) = under f (place z j).castSucc + 1 := by
    have h1 : (under f (place z j).succ : ℕ) = (under f 0 : ℕ) + ((place z j).succ : ℕ) :=
      hf 0 _
    have h2 : (under f (place z j).castSucc : ℕ) = (under f 0 : ℕ) + ((place z j).castSucc : ℕ) :=
      hf 0 _
    rw [Fin.val_succ] at h1
    rw [Fin.val_castSucc] at h2
    omega
  have hone : ∀ i, cellMap f i = some j →
      (place y i : ℕ) = under f (place z j).castSucc := by
    intro i hi
    obtain ⟨h1, h2⟩ := (cellMap_eq_some_iff f i j).1 hi
    rw [Fin.le_def, Fin.val_castSucc] at h1
    rw [Fin.le_def, Fin.val_succ, hstep] at h2
    omega
  have hval : ∀ (x : ∀ i, cellMap f i = some j → mem D y i) i hi,
      ((hom D f).map j x).1 = (x i hi).1 := by
    intro x i hi
    refine Eq.trans (?_ : seg (vals D x) _ _ = _) (vals_place D x i hi)
    rw [hstep, seg_single, hone i hi]
  obtain ⟨i₀, hi₀, -⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hf j
  refine ⟨fun x x' h => funext fun i => funext fun hi => Subtype.ext ?_, fun w => ?_⟩
  · exact (hval x i hi).symm.trans ((congrArg Subtype.val h).trans (hval x' i hi))
  · refine ⟨fun i hi => ⟨w.1, ?_⟩, Subtype.ext (hval _ i₀ hi₀)⟩
    have e1 : (place y i).castSucc = under f (place z j).castSucc :=
      Fin.ext ((Fin.val_castSucc _).trans (hone i hi))
    have e2 : (place y i).succ = under f (place z j).succ :=
      Fin.ext ((Fin.val_succ _).trans ((congrArg (· + 1) (hone i hi)).trans hstep.symm))
    rw [e1, e2, vertex_under, vertex_under]
    exact w.2

/-- The object is an algebra over the simplices of the interval. -/
theorem Data.isDeltaAlg_obj :
    IsDeltaAlg (NDelta.overProj.{1} interval) types.deltaProj D.obj := by
  refine ⟨D.obj_snd, fun e _ hi => IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback types.proj (NDelta.cut.{1} 1)) ?_⟩
  obtain ⟨y, z, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  change IsCoCartesianEdge TypeProd.proj ((D.obj ≫ pullback.fst _ _).app _ _)
  rw [D.obj_fst]
  erw [nerveMap_app_mk₁]
  erw [nerveMap_app_mk₁] at hi
  exact TypeProd.isCoCartesianEdge_of_bijective _ (bijective_hom_of_isInert D hi)

/-- The algebra of the monoid at an end. -/
noncomputable def Data.alg (i : Fin 2) : types.AssociativeAlgebraObject :=
  ⟨NDelta.endpoint.{1} i ≫ D.obj, isDeltaAlg_endpoint_comp D.isDeltaAlg_obj i⟩

/-- The set `P 0 1`, with its two actions, is an object of the category of bimodules between
the algebras of the monoids `P 0 0` and `P 1 1`. -/
theorem Data.obj_mem_bimoduleCategory :
    homVertexEquiv _ _ D.obj ∈ (types.bimoduleCategory (D.alg 0) (D.alg 1)).obj (op ⦋0⦌) :=
  (SymmetricMonoidalInfinityCategory.homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).2
    ⟨D.isDeltaAlg_obj, rfl, rfl⟩

/-- The object over the vertex of a map of simplices: the edge of the products. -/
theorem Data.obj_app_fst {y z : Simplices} (f : y ⟶ z) :
    (pullback.fst types.proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        (D.obj.app (op ⦋1⦌) (ComposableArrows.mk₁ f : (NDelta.over.{1} interval) _⦋1⦌)) =
      (ComposableArrows.mk₁ (hom D f) : (nerve TypeProd) _⦋1⦌) := by
  change (D.obj ≫ pullback.fst _ _).app _ _ = _
  rw [D.obj_fst]
  exact nerveMap_app_mk₁ D.functor f

/-- The active edge that joins the two intervals of a simplex. -/
abbrev activeEdge (x : ⦋2⦌ ⟶ ⦋1⦌) : simplex.{1} x ⟶ simplex.{1} (SimplexCategory.δ 1 ≫ x) :=
  face (SimplexCategory.δ 1) rfl

/-- Both cells of a simplex with two intervals lie over the cell of the long edge. -/
theorem cellMap_activeEdge (x : ⦋2⦌ ⟶ ⦋1⦌) (c : Fin 2) :
    cellMap (activeEdge x) (num (simplex x) c) =
      some (num (simplex (SimplexCategory.δ 1 ≫ x)) (0 : Fin 1)) := by
  refine (cellMap_eq_some_iff _ _ _).2 ?_
  rw [place_num, place_num]
  have h : ∀ c : Fin 2, (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).castSucc ≤
      c.castSucc ∧ c.succ ≤ (SimplexCategory.δ (1 : Fin 3)).toOrderHom (0 : Fin 1).succ := by
    decide
  exact h c

/-- The elements that the active edge multiplies: one over each of the two cells. -/
abbrev Pair (x : ⦋2⦌ ⟶ ⦋1⦌) : Type :=
  ∀ i, cellMap (activeEdge x) i = some (num (simplex (SimplexCategory.δ 1 ≫ x)) (0 : Fin 1)) →
    mem D (simplex x) i

variable {D} in
/-- The element of a pair at the cell with a place. -/
abbrev Pair.el {x : ⦋2⦌ ⟶ ⦋1⦌} (w : Pair D x) (c : Fin 2) : D.W :=
  (w _ (cellMap_activeEdge x c)).1

variable {D} in
/-- The image of a pair under the active edge. -/
abbrev Pair.image {x : ⦋2⦌ ⟶ ⦋1⦌} (w : Pair D x) : D.W :=
  ((hom D (activeEdge x)).map _ w).1

/-- **The order of the product.** Over the active edge the element at the first cell is
multiplied by the element at the second. -/
theorem Data.map_activeEdge (x : ⦋2⦌ ⟶ ⦋1⦌) (w : Pair D x) :
    w.image = w.el 0 * w.el 1 := by
  rw [Pair.el, Pair.el, ← vals_place D w _ (cellMap_activeEdge x 0),
    ← vals_place D w _ (cellMap_activeEdge x 1)]
  refine Eq.trans (b := seg (vals D w) 0 (0 + 2)) ?_ ((seg_two _ 0).trans ?_)
  · change seg (vals D w) _ _ = _
    rw [place_num]
    rfl
  · rw [place_num, place_num]
    rfl

/-- Two elements at the two cells of a simplex with two intervals, and their product. -/
theorem Data.exists_map_activeEdge (x : ⦋2⦌ ⟶ ⦋1⦌) {a b : D.W}
    (ha : a ∈ D.P (x.toOrderHom (0 : Fin 3)) (x.toOrderHom (1 : Fin 3)))
    (hb : b ∈ D.P (x.toOrderHom (1 : Fin 3)) (x.toOrderHom (2 : Fin 3))) :
    ∃ w : Pair D x, w.el 0 = a ∧ w.el 1 = b ∧ w.image = a * b := by
  have hall : ∀ c : Fin 2, (if c = 0 then a else b) ∈
      D.P (x.toOrderHom c.castSucc) (x.toOrderHom c.succ) := by
    intro c
    fin_cases c
    exacts [ha, hb]
  let w : Pair D x := fun i _ => ⟨_, hall (place (simplex x) i)⟩
  have h0 : w.el 0 = a := by
    change (if place (simplex x) (num (simplex x) (0 : Fin 2)) = (0 : Fin 2) then a else b) = a
    rw [place_num]
    rfl
  have h1 : w.el 1 = b := by
    change (if place (simplex x) (num (simplex x) (1 : Fin 2)) = (0 : Fin 2) then a else b) = b
    rw [place_num]
    rfl
  exact ⟨w, h0, h1, by rw [D.map_activeEdge x w, h0, h1]⟩

/-- The left action: over `0 ≤ 0 ≤ 1` the pair `(g, m)` goes to `g * m`. -/
theorem Data.leftAction {g m : D.W} (hg : g ∈ D.P 0 0) (hm : m ∈ D.P 0 1) :
    ∃ w : Pair D (SimplexCategory.σ 0), w.el 0 = g ∧ w.el 1 = m ∧ w.image = g * m :=
  D.exists_map_activeEdge _ hg hm

/-- The right action: over `0 ≤ 1 ≤ 1` the pair `(m, h)` goes to `m * h`. -/
theorem Data.rightAction {m h : D.W} (hm : m ∈ D.P 0 1) (hh : h ∈ D.P 1 1) :
    ∃ w : Pair D (SimplexCategory.σ 1), w.el 0 = m ∧ w.el 1 = h ∧ w.image = m * h :=
  D.exists_map_activeEdge _ hm hh

/-- The product of the algebra at an end: over the constant simplex with two intervals the
pair `(g, g')` goes to `g * g'`. -/
theorem Data.algMul (i : Fin 2) {g g' : D.W} (hg : g ∈ D.P i i) (hg' : g' ∈ D.P i i) :
    ∃ w : Pair D (SimplexCategory.const ⦋2⦌ ⦋1⦌ i),
      w.el 0 = g ∧ w.el 1 = g' ∧ w.image = g * g' :=
  D.exists_map_activeEdge _ hg hg'

/-- All permutations of three letters act on themselves from the left, and only the identity
from the right. -/
def permData : Data where
  W := Equiv.Perm (Fin 3)
  P a _ := if a = 0 then Set.univ else {1}
  one_mem a := by split_ifs <;> simp
  mul_mem {a b c} hab _ {x y} hx hy := by
    split_ifs at hx ⊢ with h0
    · exact Set.mem_univ _
    · rw [if_neg] at hy
      · rw [Set.mem_singleton_iff] at hx hy
        subst hx hy
        simp
      · rintro rfl
        exact h0 (Fin.le_zero_iff.1 hab)

/-- The left action of the permutations is not the product in the other order. -/
theorem permData_leftAction_ne :
    ∃ g m : Equiv.Perm (Fin 3), ∃ w : Pair permData (SimplexCategory.σ 0),
      w.el 0 = g ∧ w.el 1 = m ∧ w.image ≠ m * g := by
  obtain ⟨w, h0, h1, h2⟩ := permData.leftAction (g := Equiv.swap 0 1) (m := Equiv.swap 1 2)
    (Set.mem_univ _) (Set.mem_univ _)
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, w, h0, h1, fun h => ?_⟩
  have := h2.symm.trans h
  exact absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0) this) (by decide)

/-- The algebras of the two monoids of `permData` are different. -/
theorem permData_alg_ne : permData.alg 0 ≠ permData.alg 1 := by
  intro h
  have h0 : NDelta.endpoint.{1} 0 ≫ permData.obj = NDelta.endpoint.{1} 1 ≫ permData.obj :=
    congrArg Subtype.val h
  have h1 : NDelta.endpoint.{1} 0 ≫ nerveMap permData.functor =
      NDelta.endpoint.{1} 1 ≫ nerveMap permData.functor := by
    rw [← permData.obj_fst, ← Category.assoc, ← Category.assoc, h0]
  have h2 : permData.functor.obj
        ((DeltaN.endpointFunctor.{1} 0).op.obj (op (DeltaN.corolla.{1} 1))) =
      permData.functor.obj ((DeltaN.endpointFunctor.{1} 1).op.obj (op (DeltaN.corolla.{1} 1))) :=
    congrArg (fun η : NDelta.{1} 1 ⟶ nerve TypeProd =>
      (η.app (op ⦋0⦌) (ComposableArrows.mk₀ (op (DeltaN.corolla.{1} 1)))).obj 0) h1
  have h3 : ∀ (Y Z : TypeProd), Y = Z → (∀ i, Subsingleton (Z.mem i)) →
      ∀ i, Subsingleton (Y.mem i) := by
    rintro Y _ rfl h'
    exact h'
  let z : Simplices := (DeltaN.endpointFunctor.{1} 0).op.obj (op (DeltaN.corolla.{1} 1))
  have h4 : Subsingleton (mem permData z (num z (0 : Fin 1))) := by
    refine h3 _ _ h2 (fun i => ⟨fun a b => Subtype.ext ?_⟩) _
    have ha := a.2
    have hb := b.2
    change (a.1 : Equiv.Perm (Fin 3)) ∈ ({1} : Set _) at ha
    change (b.1 : Equiv.Perm (Fin 3)) ∈ ({1} : Set _) at hb
    exact ha.trans hb.symm
  have : (⟨Equiv.swap 0 1, Set.mem_univ _⟩ : mem permData z (num z (0 : Fin 1))) =
      ⟨1, Set.mem_univ _⟩ := Subsingleton.elim _ _
  exact absurd (congrArg (fun e : Equiv.Perm (Fin 3) => e 0) (congrArg Subtype.val this))
    (by decide)

/-- The object of `permData` is no bimodule with the two algebras exchanged. -/
theorem permData_obj_not_mem_swap :
    homVertexEquiv _ _ permData.obj ∉
      (types.bimoduleCategory (permData.alg 1) (permData.alg 0)).obj (op ⦋0⦌) := fun h =>
  permData_alg_ne (Subtype.ext
    ((SymmetricMonoidalInfinityCategory.homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).1 h).2.1)

/-- The object of `permData` is no bimodule over the algebra of the permutations on both
sides: the end `1` counts. -/
theorem permData_obj_not_mem_left_twice :
    homVertexEquiv _ _ permData.obj ∉
      (types.bimoduleCategory (permData.alg 0) (permData.alg 0)).obj (op ⦋0⦌) := fun h =>
  permData_alg_ne (Subtype.ext
    ((SymmetricMonoidalInfinityCategory.homVertexEquiv_mem_bimoduleCategory_iff _ _ _ _).1
      h).2.2.symm)

end FoundationalLemmas.BimoduleWitness
