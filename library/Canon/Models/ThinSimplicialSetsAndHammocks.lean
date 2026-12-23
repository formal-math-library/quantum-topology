import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.CategoryTheory.Localization.Hammock
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan

universe v u

noncomputable section

namespace ThinSimplicialSets

open CategoryTheory Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits SSet SimplicialCategory

/-- The `j`-th vertex of a simplex of dimension `n`. -/
def vtx {S : SSet.{u}} {n : ℕ} (x : S _⦋n⦌) (j : Fin (n + 1)) : S _⦋0⦌ :=
  S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op x

/-- Maps of simplicial sets commute with taking the `j`-th vertex. -/
theorem vtx_app {S T : SSet.{u}} (m : S ⟶ T) {d : ℕ} (x : S _⦋d⦌) (j : Fin (d + 1)) :
    m.app _ (vtx x j) = vtx (m.app _ x) j :=
  NatTrans.naturality_apply m (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op x

/-- Applying a simplicial operator `r` to a simplex reindexes its vertices along `r`. -/
theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (x : S _⦋d⦌) (j : Fin (c + 1)) :
    vtx (S.map r.op x) j = vtx x (r.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

/-- The only vertex of a `0`-simplex is that simplex. -/
theorem vtx_zero {S : SSet.{u}} (x : S _⦋0⦌) (j : Fin 1) : vtx x j = x := by
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant edge on a vertex. -/
def degEdge {S : SSet.{u}} (x : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x

/-- Both ends of the constant edge on `x` are `x`. -/
theorem vtx_degEdge {S : SSet.{u}} (x : S _⦋0⦌) (j : Fin 2) : vtx (degEdge x) j = x :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) x j).trans (vtx_zero x _)

/-- The classifying map `Δ[d] ⟶ S` of a simplex carries the vertex `j` of `Δ[d]` to the `j`-th
vertex of that simplex. -/
theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (x : S _⦋d⦌) (j : Fin (d + 1)) :
    (yonedaEquiv.symm x).app _ (stdSimplex.obj₀Equiv.symm j) = vtx x j := rfl

/-- We call `S` *separated* when two maps into `S` that agree on vertices are equal. -/
def Sep (S : SSet.{u}) : Prop :=
  ∀ ⦃B : SSet.{u}⦄ (p q : B ⟶ S), (∀ w : B _⦋0⦌, p.app _ w = q.app _ w) → p = q

/-- Two simplices of a separated simplicial set with the same vertices coincide. -/
theorem Sep.ext {S : SSet.{u}} (hS : Sep S) {d : ℕ} {x y : S _⦋d⦌}
    (same : ∀ j, vtx x j = vtx y j) : x = y := by
  refine yonedaEquiv.symm.injective (hS _ _ fun w => ?_)
  rcases stdSimplex.obj₀Equiv.symm.surjective w with ⟨j, rfl⟩
  exact same j

/-- A *thin* structure on `S`: a transitive relation `R` on the vertices containing all edges, such
that `S` is separated and any function on vertices that sends edges into `R` comes from a map
(which is then unique). -/
structure Thin
    (S : SSet.{u}) where
  /-- The transitive relation between vertices. -/
  R : S _⦋0⦌ → S _⦋0⦌ → Prop
  sep : Sep S
  rel (edge : S _⦋1⦌) : R (vtx edge 0) (vtx edge 1)
  trans {x y z : S _⦋0⦌} : R x y → R y z → R x z
  /-- The extension of a function on vertices to a map of simplicial sets. -/
  lift {B : SSet.{u}} (val : B _⦋0⦌ → S _⦋0⦌)
    (hval : ∀ edge : B _⦋1⦌, R (val (vtx edge 0)) (val (vtx edge 1))) : B ⟶ S
  lift_app {B : SSet.{u}} (val : B _⦋0⦌ → S _⦋0⦌)
    (hval : ∀ edge : B _⦋1⦌, R (val (vtx edge 0)) (val (vtx edge 1))) (w : B _⦋0⦌) :
    (lift val hval).app _ w = val w

/-- Constant edges show that the relation of a thin simplicial set is reflexive. -/
theorem Thin.refl {S : SSet.{u}} (t : Thin S) (x : S _⦋0⦌) :
    t.R x x := by
  have loop := t.rel (degEdge x)
  rwa [vtx_degEdge, vtx_degEdge] at loop

/-- A map into a thin simplicial set takes the endpoints of any edge to related vertices. -/
theorem Thin.rel_app {B S : SSet.{u}} (t : Thin S) (m : B ⟶ S) (edge : B _⦋1⦌) :
    t.R (m.app _ (vtx edge 0)) (m.app _ (vtx edge 1)) := by
  rw [vtx_app, vtx_app]
  exact t.rel (m.app _ edge)

/-- In a nerve, the `j`-th vertex of a simplex is the `j`-th object of the chain. -/
theorem nerve_vtx {L : Type u} [Preorder L] {d : ℕ} (c : (nerve L) _⦋d⦌) (j : Fin (d + 1)) :
    nerveEquiv (vtx c j) = c.obj j := rfl

/-- For a preorder, two simplices of the nerve with the same objects are equal. -/
theorem nerve_ext {L : Type u} [Preorder L] {d : ℕ}
    {c c' : (nerve L) _⦋d⦌} (same : ∀ j, c.obj j = c'.obj j) : c = c' := by
  refine _root_.CategoryTheory.Functor.ext same ?_
  intro _ _ _
  exact Subsingleton.elim _ _

/-- The chain in `L` obtained from a `d`-simplex by applying to its vertices a function that is
monotone along edges. -/
def nerveLiftApp {L : Type u} [Preorder L]
    {B : SSet.{u}} (val : B _⦋0⦌ → L)
    (hval : ∀ edge : B _⦋1⦌, val (vtx edge 0) ≤ val (vtx edge 1)) (d : ℕ) (x : B _⦋d⦌) :
    (nerve L) _⦋d⦌ :=
  Monotone.functor (f := fun k : Fin (d + 1) => val (vtx x k)) (fun a b hab => by
    have step := hval (B.map (SimplexCategory.mkOfLe a b hab).op x)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- Nerves of preorders are thin, the relation being the order itself. -/
def thinNerve (L : Type u) [Preorder L] :
    Thin (nerve L) where
  R x y := nerveEquiv x ≤ nerveEquiv y
  sep B p q same := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, same]
  rel edge := leOfHom (edge.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {B} val hval :=
    { app k := ↾fun x => nerveLiftApp (fun w => nerveEquiv (val w)) hval k.unop.len x
      naturality := by
        rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (val (vtx (B.map r.unop.op x) j)) = nerveEquiv (val (vtx x _))
          rw [vtx_map]
          rfl }
  lift_app val hval w := by
    apply nerveEquiv.injective
    change nerveEquiv (val (vtx w 0)) = _
    rw [vtx_zero]

/-- The unique vertex of the point `Δ[0]`. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- `Δ[0]` has no vertex other than `pt`. -/
theorem eq_pt (w : (Δ[0] : SSet.{u}) _⦋0⦌) : w = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

/-- A composite map acts on simplices by applying its two factors in turn. -/
theorem comp_app_apply {S T U : SSet.{u}} (p : S ⟶ T) (q : T ⟶ U)
    {k : SimplexCategoryᵒᵖ} (x : S.obj k) :
    (p ≫ q).app _ x = q.app _ (p.app _ x) := rfl

/-- On vertices, the constant map at `t` takes the value `t`. -/
theorem const_app_zero {X T : SSet.{u}} (t : T _⦋0⦌) (s : X _⦋0⦌) :
    (const t : X ⟶ T).app _ s = t :=
  vtx_zero t 0

/-- The classifying map `Δ[0] ⟶ S` of a vertex takes that vertex as its value. -/
theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (x : S _⦋0⦌)
    (w : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm x).app _ w = x := by
  obtain rfl := eq_pt w
  exact (yonedaEquiv_symm_app_vtx x 0).trans (vtx_zero x 0)

/-- Classifying maps of simplices are compatible with postcomposition. -/
theorem yonedaEquiv_symm_comp' {S T : SSet.{u}} {d : ℕ} (x : S _⦋d⦌) (m : S ⟶ T) :
    yonedaEquiv.symm x ≫ m = yonedaEquiv.symm (m.app _ x) := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp]
  simp only [Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin, for the relation that always holds. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {B} _ _ := stdSimplex.isTerminalObj₀.from B
  lift_app val _ w := (eq_pt _).trans (eq_pt (val w)).symm

/-- The two components of a simplex of a pullback have the same image in the base. -/
theorem pullback_cond_app {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B)
    {k : SimplexCategoryᵒᵖ} (z : (pullback p q).obj k) :
    p.app _ ((pullback.fst p q).app _ z) = q.app _ ((pullback.snd p q).app _ z) := by
  rw [← comp_app_apply, ← comp_app_apply, pullback.condition]

/-- Two simplices of a pullback are equal as soon as both of their components are. -/
theorem pullback_ext' {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B} {d : ℕ}
    {z z' : (pullback p q) _⦋d⦌}
    (left : (pullback.fst p q).app _ z = (pullback.fst p q).app _ z')
    (right : (pullback.snd p q).app _ z = (pullback.snd p q).app _ z') : z = z' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', left]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', right]

/-- Vertices `s` and `t` with the same image in the base give a vertex of the pullback. -/
def pullbackVertex {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌) (hst : p.app _ s = q.app _ t) :
    (pullback p q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm s) (yonedaEquiv.symm t)
    (by rw [yonedaEquiv_symm_comp', hst, yonedaEquiv_symm_comp']))

/-- The first projection takes `pullbackVertex s t hst` to `s`. -/
theorem pullbackVertex_fst {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌) (hst : p.app _ s = q.app _ t) :
    (pullback.fst p q).app _ (pullbackVertex s t hst) = s := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

/-- The second projection takes `pullbackVertex s t hst` to `t`. -/
theorem pullbackVertex_snd {S T B : SSet.{u}} {p : S ⟶ B} {q : T ⟶ B}
    (s : S _⦋0⦌) (t : T _⦋0⦌) (hst : p.app _ s = q.app _ t) :
    (pullback.snd p q).app _ (pullbackVertex s t hst) = t := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- If `S` and `T` are thin and `B` is separated, the pullback of `S` and `T` over `B` is thin, with
the componentwise relation. -/
def thinPullback {S T B : SSet.{u}} (p : S ⟶ B) (q : T ⟶ B)
    (tS : Thin S) (tT : Thin T) (hB : Sep B) :
    Thin (pullback p q) where
  R a b :=
    tS.R ((pullback.fst p q).app _ a) ((pullback.fst p q).app _ b) ∧
      tT.R ((pullback.snd p q).app _ a) ((pullback.snd p q).app _ b)
  sep D a b same := by
    refine pullback.hom_ext (tS.sep _ _ fun w => ?_) (tT.sep _ _ fun w => ?_)
    · simp only [comp_app_apply, same]
    · simp only [comp_app_apply, same]
  rel edge := ⟨tS.rel_app (pullback.fst p q) edge, tT.rel_app (pullback.snd p q) edge⟩
  trans hab hbc := ⟨tS.trans hab.1 hbc.1, tT.trans hab.2 hbc.2⟩
  lift val hval := pullback.lift
    (tS.lift (fun w => (pullback.fst p q).app _ (val w)) fun edge => (hval edge).1)
    (tT.lift (fun w => (pullback.snd p q).app _ (val w)) fun edge => (hval edge).2)
    (hB _ _ fun w => by simp only [comp_app_apply, tS.lift_app, tT.lift_app, pullback_cond_app])
  lift_app val hval w := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, tS.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, tT.lift_app]

/-- Separatedness passes to binary products. -/
theorem sep_tensor {S T : SSet.{u}} (hS : Sep S) (hT : Sep T) : Sep (S ⊗ T) := by
  intro B p q same
  refine CartesianMonoidalCategory.hom_ext _ _ (hS _ _ fun w => ?_) (hT _ _ fun w => ?_)
  · simp only [comp_app_apply, same]
  · simp only [comp_app_apply, same]

/-- The simplex of `L ⊗ S` with components `l` and `s`. -/
abbrev pair {L S : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ⊗ S) _⦋d⦌ :=
  (l, s)

/-- Vertices in a product are computed componentwise. -/
theorem vtx_pair {L S : SSet.{u}} {d : ℕ} (l : L _⦋d⦌) (s : S _⦋d⦌)
    (j : Fin (d + 1)) : vtx (pair l s) j = pair (vtx l j) (vtx s j) :=
  rfl

/-- The map `L ◁ m` fixes the first component and applies `m` to the second. -/
theorem whiskerLeft_app_pair {L S T : SSet.{u}} (m : S ⟶ T) {d : ℕ}
    (l : L _⦋d⦌) (s : S _⦋d⦌) :
    (L ◁ m).app _ (pair l s) = pair l (m.app _ s) :=
  rfl

/-- Data exhibiting `W` as an exponential `S^L`: maps `B ⟶ W` correspond naturally to maps
`L ⊗ B ⟶ S`. -/
structure ExpData
    (W L S : SSet.{u}) where
  /-- The bijection between maps into `W` and their transposes. -/
  Φ {B : SSet.{u}} : (B ⟶ W) ≃ (L ⊗ B ⟶ S)
  nat {B C : SSet.{u}} (r : B ⟶ C) (m : C ⟶ W) :
    Φ (r ≫ m) = L ◁ r ≫ Φ m

namespace ExpData

variable {W L S : SSet.{u}} (E : ExpData W L S)

/-- The value at a vertex `l` of `L` of a vertex of `S^L`. -/
def ev (l : L _⦋0⦌) (w : W _⦋0⦌) : S _⦋0⦌ :=
  (E.Φ (yonedaEquiv.symm w)).app _ (pair l pt)

/-- On vertices, the transpose of `m` sends `(l, b)` to the value of `m b` at `l`. -/
theorem Φ_app {B : SSet.{u}} (m : B ⟶ W) (l : L _⦋0⦌) (b : B _⦋0⦌) :
    (E.Φ m).app _ (pair l b) = E.ev l (m.app _ b) := by
  unfold ev
  rw [← yonedaEquiv_symm_comp' b m, E.nat, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

/-- When `S` is separated, vertices of `S^L` with the same values at all vertices of `L` agree. -/
theorem ext₀ (hS : Sep S) {w w' : W _⦋0⦌}
    (same : ∀ l, E.ev l w = E.ev l w') : w = w' := by
  refine yonedaEquiv.symm.injective (E.Φ.injective (hS _ _ fun z => ?_))
  rw [show z = pair z.1 z.2 from rfl, E.Φ_app, E.Φ_app, yonedaEquiv_symm_app_zero,
    yonedaEquiv_symm_app_zero, same]

/-- The values of a vertex of `S^L` at the two ends of an edge of `L` are related. -/
theorem rel_ev (t : Thin S) (w : W _⦋0⦌) (edge : L _⦋1⦌) :
    t.R (E.ev (vtx edge 0) w) (E.ev (vtx edge 1) w) := by
  have related := t.rel_app (E.Φ (yonedaEquiv.symm w)) (pair edge (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at related
  exact related

/-- If `S` is thin then so is `S^L`, vertices being related when all their values are. -/
def thin (t : Thin S) :
    Thin W where
  R w w' := ∀ l, t.R (E.ev l w) (E.ev l w')
  sep B p q same := by
    refine E.Φ.injective (t.sep _ _ fun z => ?_)
    rw [show z = pair z.1 z.2 from rfl, E.Φ_app, E.Φ_app, same]
  rel edge l := by
    have related := t.rel_app (E.Φ (𝟙 W)) (pair (degEdge l) edge)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, E.Φ_app, E.Φ_app] at related
    exact related
  trans hab hbc l := t.trans (hab l) (hbc l)
  lift {B} val hval := E.Φ.symm (t.lift (fun z : (L ⊗ B) _⦋0⦌ => E.ev z.1 (val z.2)) fun edge =>
    t.trans (hval edge.2 (vtx edge.1 0)) (E.rel_ev t (val (vtx edge.2 1)) edge.1))
  lift_app val hval b := by
    refine E.ext₀ t.sep fun l => ?_
    rw [← E.Φ_app, Equiv.apply_symm_apply, t.lift_app]

/-- A map `L ⟶ S`, regarded as a vertex of `S^L`. -/
def vert (m : L ⟶ S) : W _⦋0⦌ :=
  yonedaEquiv (E.Φ.symm (fst L Δ[0] ≫ m))

/-- The value at `l` of the vertex corresponding to `m` is `m l`. -/
theorem ev_vert (m : L ⟶ S) (l : L _⦋0⦌) :
    E.ev l (E.vert m) = m.app _ l := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom L S` is an exponential `S^L`, by currying. -/
def expIhom (L S : SSet.{u}) :
    ExpData ((ihom L).obj S) L S where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat r m := uncurry_natural_left r m

/-- The simplicial hom `sHom L S` is also an exponential `S^L`. -/
def expSHom (L S : SSet.{u}) :
    ExpData (sHom L S) L S where
  Φ {B} := (Functor.functorHomEquiv L S B).trans (Functor.homObjEquiv L S B)
  nat _ _ := rfl

/-- The value at `l` of a vertex of the internal hom `ihom L S` is given by the counit `ihom.ev`. -/
theorem expIhom_ev {L S : SSet.{u}} (l : L _⦋0⦌) (w : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L S).ev l w = ((ihom.ev L).app S).app _ (pair l w) := by
  have transposed : (uncurry (yonedaEquiv.symm w)).app _ (pair l pt) =
      ((ihom.ev L).app S).app _ (pair l w) := by
    rw [uncurry_eq, comp_app_apply,
      whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]
  unfold ExpData.ev
  exact transposed

/-- On vertices, the simplicial map "evaluate at `l`" takes the value at `l`. -/
theorem lift_const_ev_app {L S : SSet.{u}} (l : L _⦋0⦌) (w : ((ihom L).obj S) _⦋0⦌) :
    (lift (const l) (𝟙 _) ≫ (ihom.ev L).app S).app _ w = (expIhom L S).ev l w := by
  rw [expIhom_ev]
  change ((ihom.ev L).app S).app _ (pair ((const l).app _ w) w) = _
  rw [const_app_zero]

/-- Related vertices `a` and `b` of a thin simplicial set are joined by an edge. -/
def edgeMap {S : SSet.{u}} (t : Thin S) {a b : S _⦋0⦌} (hab : t.R a b) : Δ[1] ⟶ S :=
  t.lift (fun w => if stdSimplex.obj₀Equiv w = 0 then a else b) fun edge => by
    have step : ∀ i j : Fin 2, i ≤ j →
        t.R (if i = 0 then a else b) (if j = 0 then a else b) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [t.refl]
    have ordered :
        stdSimplex.obj₀Equiv (vtx edge 0) ≤ stdSimplex.obj₀Equiv (vtx edge 1) :=
      stdSimplex.monotone_apply edge (Fin.zero_le 1)
    exact step (stdSimplex.obj₀Equiv (vtx edge 0))
      (stdSimplex.obj₀Equiv (vtx edge 1)) ordered

/-- The source of `edgeMap t hab` is `a`. -/
theorem edgeMap_zero {S : SSet.{u}} (t : Thin S) {a b : S _⦋0⦌} (hab : t.R a b) :
    (edgeMap t hab).app _ (stdSimplex.obj₀Equiv.symm 0) = a := by
  unfold edgeMap
  rw [t.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

/-- The target of `edgeMap t hab` is `b`. -/
theorem edgeMap_one {S : SSet.{u}} (t : Thin S) {a b : S _⦋0⦌} (hab : t.R a b) :
    (edgeMap t hab).app _ (stdSimplex.obj₀Equiv.symm 1) = b := by
  unfold edgeMap
  rw [t.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex that is related to all vertices is initial. -/
theorem isHomInitial_of_thin {S : SSet.{u}} (t : Thin S) (x : S _⦋0⦌)
    (hx : ∀ y, t.R x y) : IsHomInitial S x := fun y => by
  let D := expIhom Δ[1] S
  -- the edges from `x` to `y` form the pullback of `bdry` along `corner`
  let bdry : (ihom Δ[1]).obj S ⟶ S ⊗ S :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
  let corner : Δ[0] ⟶ S ⊗ S := lift (const x) (const y)
  change trivialFibrations (toUnit (pullback bdry corner))
  have bdry_app (w : ((ihom Δ[1]).obj S) _⦋0⦌) : bdry.app _ w =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) w) (D.ev (stdSimplex.obj₀Equiv.symm 1) w) :=
    Prod.ext (lift_const_ev_app _ w) (lift_const_ev_app _ w)
  have corner_app (s : (Δ[0] : SSet.{u}) _⦋0⦌) : corner.app _ s = pair x y :=
    Prod.ext (const_app_zero (X := Δ[0]) x s) (const_app_zero (X := Δ[0]) y s)
  have thinHom : Thin (pullback bdry corner) :=
    thinPullback _ _ (D.thin t) thinPoint (sep_tensor t.sep t.sep)
  -- the ends of such an edge are prescribed, which determines it
  have ends (a : (pullback bdry corner) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst bdry corner).app _ a) = x ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst bdry corner).app _ a) = y := by
    have both := pullback_cond_app bdry corner a
    rw [bdry_app, corner_app] at both
    exact ⟨congrArg Prod.fst both, congrArg Prod.snd both⟩
  have unique (a b : (pullback bdry corner) _⦋0⦌) : a = b := by
    refine pullback_ext' (D.ext₀ t.sep fun l => ?_) ((eq_pt _).trans (eq_pt _).symm)
    rcases stdSimplex.obj₀Equiv.symm.surjective l with ⟨e, rfl⟩
    fin_cases e
    · exact (ends a).1.trans (ends b).1.symm
    · exact (ends a).2.trans (ends b).2.symm
  -- the relation between `x` and `y` provides an edge
  let arrow := edgeMap t (hx y)
  have source : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = x := by
    rw [D.ev_vert, edgeMap_zero]
  have target : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = y := by
    rw [D.ev_vert, edgeMap_one]
  let base : (pullback bdry corner) _⦋0⦌ := pullbackVertex (D.vert arrow) pt (by
    rw [bdry_app, corner_app, source, target])
  have terminal : IsTerminal (pullback bdry corner) := IsTerminal.ofUniqueHom
    (fun B => thinHom.lift (fun _ => base) fun _ => thinHom.refl _)
    fun B r => thinHom.sep _ _ fun b => unique _ _
  have : IsIso (toUnit (pullback bdry corner)) :=
    ⟨⟨terminal.from _, terminal.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

/-- Transposing `m` and then evaluating at `l` the image of `b` gives `m (l, b)`. -/
theorem ExpData.ev_symm_app {W L S B : SSet.{u}} (D : ExpData W L S) (m : L ⊗ B ⟶ S)
    (l : L _⦋0⦌) (b : B _⦋0⦌) :
    D.ev l ((D.Φ.symm m).app _ b) = m.app _ (pair l b) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

/-- Evaluation in `ihom L -` is natural in the target. -/
theorem expIhom_ev_map {L S T : SSet.{u}} (m : S ⟶ T) (l : L _⦋0⦌)
    (w : ((ihom L).obj S) _⦋0⦌) :
    (expIhom L T).ev l (((ihom L).map m).app _ w) = m.app _ ((expIhom L S).ev l w) := by
  rw [expIhom_ev, expIhom_ev]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ihom.ev_naturality L m) _)
    (pair (S := (ihom L).obj S) l w)

/-- For a vertex of `sHom Δ[1] S`, restriction to the end `j` is evaluation at the vertex `j`. -/
theorem evS_evVertex (S : SSet.{u}) (j : Fin 2) (w : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ w) =
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm j) w := by
  have unfolded : (expSHom Δ[0] S).ev pt ((S.evVertex j).app _ w) =
      (expSHom Δ[1] S).ev
        ((const (stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]).app _ pt) w := rfl
  rw [unfolded, const_app_zero]

/-- The comparison `S ⟶ sHom Δ[0] S` followed by evaluation fixes every vertex. -/
theorem evS_toE (S : SSet.{u}) (s : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ s) = s := by
  obtain ⟨r, hr⟩ : ∃ r : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ s) = S.map r s := ⟨_, rfl⟩
  have trivialOp : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hr, trivialOp, Functor.map_id_apply]

section Cocone

variable {L S : SSet.{u}} (m : L ⟶ S)

/-- A cocone has at `l` a leg that starts at `m l` and ends at the apex. -/
theorem cocone_leg (z : (coconeSpace m) _⦋0⦌) (l : L _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom L _).ev l (coconeLegs z)) = m.app _ l ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom L _).ev l (coconeLegs z)) = coconeApex z := by
  have both := pullback_cond_app _ _ z
  have starts : ((ihom L).map (S.evVertex 0)).app _ (coconeLegs z) =
      (const (diagramVertex (m ≫ S.toEHomStdSimplexZero))).app _ (coconeApex z) :=
    congrArg Prod.fst both
  have stops : ((ihom L).map (S.evVertex 1)).app _ (coconeLegs z) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _
        (coconeApex z) :=
    congrArg Prod.snd both
  constructor
  · have diag : diagramVertex (m ≫ S.toEHomStdSimplexZero) =
        (expIhom L (sHom Δ[0] S)).vert (m ≫ S.toEHomStdSimplexZero) := rfl
    have atL := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) starts
    dsimp only at atL
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply, evS_toE] at atL
    exact atL
  · have atL := congrArg (fun w => (expSHom Δ[0] S).ev pt ((expIhom L _).ev l w)) stops
    dsimp only at atL
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at atL
    exact atL.trans (evS_toE S _)

/-- Cocones under a diagram in a thin simplicial set form a thin simplicial set. -/
def thinCocone (t : Thin S) : Thin (coconeSpace m) :=
  thinPullback _ _ ((expIhom L _).thin ((expSHom Δ[1] S).thin t)) t
    (sep_tensor ((expIhom L _).thin ((expSHom Δ[0] S).thin t)).sep
      ((expIhom L _).thin ((expSHom Δ[0] S).thin t)).sep)

/-- For cocones in a thin simplicial set, a relation between the apexes is enough to relate the
cocones themselves. -/
theorem thinCocone_rel (t : Thin S) (a b : (coconeSpace m) _⦋0⦌)
    (hab : t.R (coconeApex a) (coconeApex b)) : (thinCocone m t).R a b := by
  refine ⟨fun l v => ?_, hab⟩
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨e, rfl⟩
  change t.R ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs a)))
    ((expSHom Δ[1] S).ev _ ((expIhom L _).ev l (coconeLegs b)))
  obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  · rw [(cocone_leg m a l).1, (cocone_leg m b l).1]
    exact t.refl _
  · rw [(cocone_leg m a l).2, (cocone_leg m b l).2]
    exact hab

/-- In a thin simplicial set, a cocone whose apex is related to the apexes of all cocones is a
colimit. -/
theorem isColimitCocone_of_thin (t : Thin S) (a : (coconeSpace m) _⦋0⦌)
    (ha : ∀ b : (coconeSpace m) _⦋0⦌, t.R (coconeApex a) (coconeApex b)) :
    IsColimitCocone a := by
  refine isHomInitial_of_thin (thinCocone m t) a fun b => ?_
  exact thinCocone_rel m t a b (ha b)

variable (t : Thin S) (x : S _⦋0⦌) (hx : ∀ l : L _⦋0⦌, t.R (m.app _ l) x)

/-- When `x` is above the diagram, the edges `m l ⟶ x` assemble to a map out of `L`. -/
def legsMap : L ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin t).lift
    (fun l => (expSHom Δ[1] S).vert (edgeMap t (hx l)))
    fun edge v => by
      rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨e, rfl⟩
      rw [(expSHom Δ[1] S).ev_vert, (expSHom Δ[1] S).ev_vert]
      obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      · rw [edgeMap_zero, edgeMap_zero]
        exact t.rel_app m edge
      · rw [edgeMap_one, edgeMap_one]
        exact t.refl x

/-- At `l`, the leg given by `legsMap` goes from `m l` to `x`. -/
theorem legsMap_ev (l : L _⦋0⦌) (e : Fin 2) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm e)
      ((expIhom L _).ev l ((expIhom L _).vert (legsMap m t x hx))) =
        if e = 0 then m.app _ l else x := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

/-- The two maps defining the pullback of cocones agree on the family `legsMap` and the vertex
`x`. -/
theorem mkCocone_cond :
    (lift ((ihom L).map (S.evVertex 0)) ((ihom L).map (S.evVertex 1))).app _
      ((expIhom L _).vert (legsMap m t x hx)) =
    (lift (const (diagramVertex (m ≫ S.toEHomStdSimplexZero)))
      (curry (snd L S ≫ S.toEHomStdSimplexZero))).app _ x := by
  have diag : diagramVertex (m ≫ S.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] S)).vert (m ≫ S.toEHomStdSimplexZero) := rfl
  have starts : ((ihom L).map (S.evVertex 0)).app _ ((expIhom L _).vert (legsMap m t x hx)) =
      (const (diagramVertex (m ≫ S.toEHomStdSimplexZero))).app _ x := by
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin t).sep fun l =>
      (expSHom Δ[0] S).ext₀ t.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  have stops : ((ihom L).map (S.evVertex 1)).app _ ((expIhom L _).vert (legsMap m t x hx)) =
      ((expIhom L (sHom Δ[0] S)).Φ.symm (snd L S ≫ S.toEHomStdSimplexZero)).app _ x := by
    refine (expIhom L _).ext₀ ((expSHom Δ[0] S).thin t).sep fun l =>
      (expSHom Δ[0] S).ext₀ t.sep fun v => ?_
    rw [eq_pt v, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  refine Prod.ext ?_ ?_
  · exact starts
  · exact stops

/-- The cocone with apex `x`, for a vertex `x` above a diagram in a thin simplicial set. -/
def mkCocone : (coconeSpace m) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (legsMap m t x hx)) x (mkCocone_cond m t x hx)

/-- The apex of `mkCocone m t x hx` is `x`. -/
theorem coconeApex_mkCocone : coconeApex (mkCocone m t x hx) = x :=
  pullbackVertex_snd _ _ _

end Cocone

/-- A map `m : Δ[d] ⟶ S` sends the vertex `j` to the `j`-th vertex of the simplex it classifies. -/
theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (m : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv m) j = m.app _ (stdSimplex.obj₀Equiv.symm j) := by
  have classified := yonedaEquiv_symm_app_vtx (yonedaEquiv m) j
  rw [Equiv.symm_apply_apply] at classified
  exact classified.symm

/-- In a thin simplicial set, all values of a diagram are related to the apex of any cocone. -/
theorem rel_coconeApex {L S : SSet.{u}} {m : L ⟶ S} (t : Thin S)
    (z : (coconeSpace m) _⦋0⦌) (l : L _⦋0⦌) : t.R (m.app _ l) (coconeApex z) := by
  obtain ⟨starts, stops⟩ := cocone_leg m z l
  have related := ExpData.rel_ev (expSHom Δ[1] S) t ((expIhom L _).ev l (coconeLegs z))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at related
  erw [starts, stops] at related
  exact related

/-- Every thin simplicial set is idempotent complete. Indeed `Idem` has only one vertex, and its
image under an idempotent `m : Idem ⟶ S` is the apex of a cocone; this image is related to the apex
of every cocone. -/
theorem isIdempotentComplete_of_thin {S : SSet.{u}} (t : Thin S) :
    SSet.IsIdempotentComplete S := by
  intro m
  let star : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) _⦋0⦌ :=
    nerveEquiv.symm (SingleObj.star _)
  have only (l : (nerve (SingleObj (ULift.{u} (ZMod 2))) : SSet.{u}) _⦋0⦌) : l = star :=
    nerveEquiv.injective <|
      Subsingleton.elim (α := Unit) _ _
  refine ⟨mkCocone m t (m.app _ star) fun l => only l ▸ t.refl _,
    isColimitCocone_of_thin m t _ fun z => ?_⟩
  rw [coconeApex_mkCocone]
  exact rel_coconeApex t z star

/-- Idempotent completeness of `N(Bool)`, the nerve of the chain `false < true`. -/
theorem isIdempotentComplete_nerveBool :
    SSet.IsIdempotentComplete (nerve Bool) :=
  isIdempotentComplete_of_thin <| thinNerve Bool

end ThinSimplicialSets

end

namespace WalkingWeakEquivalence

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory Simplicial Opposite SimplicialCategory
open SSet Localization.Construction MorphismProperty

/-- A simplicial set with at most one simplex in each degree is a Kan complex. -/
theorem kanComplex_of_subsingleton (S : SSet.{u}) (hS : ∀ d, Subsingleton (S.obj d)) :
    KanComplex S := by
  rw [KanComplex.iff]
  intro d i face _
  -- a degeneracy of any face of the horn has the dimension of a filler, and so it is one
  obtain ⟨a, ha⟩ : ∃ a : Fin (d + 2), a ≠ i := by
    rcases eq_or_ne i 0 with hi | hi
    · exact ⟨1, hi ▸ by simp⟩
    · exact ⟨0, hi.symm⟩
  refine ⟨yonedaEquiv.symm
    (S.map (SimplexCategory.σ (Fin.last d)).op (yonedaEquiv (face a ha))), fun b hb => ?_⟩
  exact yonedaEquiv.injective (Subsingleton.elim _ _)

/-- If `C` is thin, then so is every full subcategory of hammock diagrams in `C`. -/
theorem hammockDiagrams_isThin {A : Type u} [Category.{v} A] [Quiver.IsThin A]
    (P : MorphismProperty A) (I : Type) [SmallCategory I] :
    Quiver.IsThin (P.hammockDiagrams I).FullSubcategory := by
  intro _ _
  constructor
  intro f g
  refine ObjectProperty.hom_ext _ (NatTrans.ext ?_)
  exact funext fun _ => Subsingleton.elim _ _

section WalkingWeq

/-- The class of all maps of `[1]`, so that `0 ⟶ 1` counts as a weak equivalence. -/
abbrev topFinTwo :
    MorphismProperty (Fin 2) :=
  ⊤

/-- Row `i` of `E ∨ r`: it is `E i` if `r i = 0`, and `1` otherwise. -/
def capRow {I : Type} (r E : I → Fin 2) (i : I) : Fin 2 :=
  if r i = 0 then E i else 1

/-- Passing from `E` to `E ∨ r` can only raise a row. -/
theorem le_capRow {I : Type} (r E : I → Fin 2) (i : I) : E i ≤ capRow r E i := by
  unfold capRow
  split_ifs
  exacts [le_rfl, Fin.le_last _]

variable {I : Type} [SmallCategory I] (r : I → Fin 2)

/-- The function `r : I → [1]` respects the order along each map of `I`. -/
abbrev CapMono : Prop :=
  ∀ ⦃k l : I⦄, (k ⟶ l) → r k ≤ r l

/-- When `r` is monotone, `E ∨ r` is monotone along any map of `I` along which `E` is. -/
theorem capRow_mono (hr : CapMono r) {E : I → Fin 2} {k l : I} (hE : E k ≤ E l)
    (g : k ⟶ l) : capRow r E k ≤ capRow r E l := by
  unfold capRow
  by_cases hl : r l = 0
  · have hk : r k = 0 := le_antisymm ((hr g).trans hl.le) (Fin.zero_le _)
    rwa [if_pos hk, if_pos hl]
  · rw [if_neg hl]
    exact Fin.le_last _

/-- `F ∨ r` as a functor `I ⥤ [1]`. -/
def capDiagram (hr : CapMono r) (F : I ⥤ Fin 2) : I ⥤ Fin 2 where
  obj := capRow r F.obj
  map f := homOfLE (capRow_mono r hr (leOfHom (F.map f)) f)

/-- The relative functor `F ↦ F ∨ r` on the `⊤`-diagrams of shape `I`. -/
def capMorphism (hr : CapMono r) :
    LocalizerMorphism (topFinTwo.hammockWeq I) (topFinTwo.hammockWeq I) where
  functor :=
    { obj F := ⟨capDiagram r hr F.obj, fun _ _ _ => trivial⟩
      map {F G} m := ObjectProperty.homMk
        { app i := homOfLE (by
            unfold capDiagram capRow
            dsimp only
            split_ifs
            exacts [leOfHom (m.hom.app i), le_rfl]) } }
  map _ _ _ _ _ := trivial

/-- The map of columns from `F` to `F ∨ r`. -/
def toCap (hr : CapMono r) (F : (topFinTwo.hammockDiagrams I).FullSubcategory) :
    F ⟶ (capMorphism r hr).functor.obj F :=
  ObjectProperty.homMk { app i := homOfLE (le_capRow r F.obj.obj i) }

/-- The category of `⊤`-diagrams of shape `I` in `[1]` is thin. -/
instance (I : Type) [SmallCategory I] :
    Quiver.IsThin (topFinTwo.hammockDiagrams I).FullSubcategory :=
  hammockDiagrams_isThin topFinTwo I

/-- The constant diagram of shape `I` at `p`, viewed as a column. -/
abbrev constCol (I : Type) [SmallCategory I] (p : Fin 2) :
    (topFinTwo.hammockDiagrams I).FullSubcategory :=
  ⟨(Functor.const I).obj p, fun _ _ _ => trivial⟩

/-- The hammock `w ∨ r` from `p` to `q`, composed of `const p ⟶ const p ∨ r`, the image of `w`
under `- ∨ r`, and the backward map `const q ∨ r ⟵ const q`. -/
def capHammock (hr : CapMono r) (p q : Fin 2)
    (w : topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q) :
    topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q :=
  (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₁ _ (toCap r hr (constCol I p))) ≫
    (capMorphism r hr).zigzags.map w ≫
      (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₂ _
        (toCap r hr (constCol I q)) fun _ => trivial)

/-- On zigzags, `- ∨ r` followed by restriction along `G` equals restriction along `G` followed
by `- ∨ (r ∘ G)`. -/
theorem restrict_capMorphism {I' : Type} [SmallCategory I'] (hr : CapMono r) (G : I' ⥤ I)
    {Z₁ Z₂ : (topFinTwo.hammockWeq I).Zigzags} (w : Z₁ ⟶ Z₂) :
    (topFinTwo.hammockRestrict G).zigzags.map ((capMorphism r hr).zigzags.map w) =
      (capMorphism (fun i => r (G.obj i)) (fun _ _ g => hr (G.map g))).zigzags.map
        ((topFinTwo.hammockRestrict G).zigzags.map w) := by
  induction w using CategoryTheory.Quotient.induction with
  | h steps => ?_
  induction steps using Paths.induction with
  | id => rfl
  | comp steps last ih =>
    rw [Functor.map_comp]
    refine Eq.trans
      (((capMorphism r hr).zigzags ⋙ (topFinTwo.hammockRestrict G).zigzags).map_comp _ _) ?_
    erw [ih, Functor.map_comp (topFinTwo.hammockRestrict G).zigzags, Functor.map_comp]
    congr 1
    rcases last with s | s <;> rfl

/-- Joining a zigzag with the zero function changes nothing. -/
theorem capMorphism_zero {Z₁ Z₂ : (topFinTwo.hammockWeq I).Zigzags} (w : Z₁ ⟶ Z₂) :
    (capMorphism (fun _ : I => 0) (fun _ _ _ => le_rfl)).zigzags.map w = w := by
  induction w using CategoryTheory.Quotient.induction with
  | h steps => ?_
  induction steps using Paths.induction with
  | id => rfl
  | comp steps last ih =>
    rw [Functor.map_comp]
    refine Functor.map_comp _ _ _ |>.trans ?_
    erw [ih]
    congr 1
    rcases last with s | s <;> rfl

/-- Joining a zigzag with the function `1` collapses it to the identity of `const 1`. -/
theorem capMorphism_one {Z₁ Z₂ : (topFinTwo.hammockWeq I).Zigzags} (w : Z₁ ⟶ Z₂) :
    (capMorphism (fun _ : I => 1) (fun _ _ _ => le_rfl)).zigzags.map w =
      (𝟙 (topFinTwo.hammockConst I 1) : _ ⟶ _) := by
  induction w using CategoryTheory.Quotient.induction with
  | h steps => ?_
  induction steps using Paths.induction with
  | id => rfl
  | comp steps last ih =>
    rw [Functor.map_comp]
    refine Functor.map_comp _ _ _ |>.trans ?_
    erw [ih, Category.id_comp]
    rcases last with s | ⟨s, hs⟩
    -- a forward step becomes an endomorphism of `const 1`, hence the identity
    · exact (congrArg (fun loop : constCol I 1 ⟶ constCol I 1 =>
        (CategoryTheory.Quotient.functor (ZigzagRel (topFinTwo.hammockWeq I))).map
          (ψ₁ (topFinTwo.hammockWeq I) loop))
        (Subsingleton.elim _ _)).trans <| CategoryTheory.Quotient.sound _ (ZigzagRel.id _)
    -- a backward step becomes the formal inverse of that identity
    · exact (congrArg (fun loop : constCol I 1 ⟶ constCol I 1 =>
        (CategoryTheory.Quotient.functor (ZigzagRel (topFinTwo.hammockWeq I))).map
          (ψ₂ (topFinTwo.hammockWeq I) loop fun _ => trivial))
        (Subsingleton.elim _ (𝟙 _))).trans <| CategoryTheory.Quotient.sound _
          (ZigzagRel.invId _ fun _ => trivial)

/-- The hammock of shape `I` that passes through `1`, namely `p ⟶ 1 ⟵ q`. -/
def oneHammock (I : Type) [SmallCategory I] (p q : Fin 2) :
    topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q :=
  (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₁ _
      (ObjectProperty.homMk { app _ := homOfLE (Fin.le_last p) } :
        constCol I p ⟶ constCol I 1)) ≫
    (CategoryTheory.Quotient.functor (ZigzagRel _)).map (ψ₂ _
      (ObjectProperty.homMk { app _ := homOfLE (Fin.le_last q) } :
        constCol I q ⟶ constCol I 1) fun _ => trivial)

/-- For hammocks, `w ∨ 0 = w`. -/
theorem capHammock_zero (p q : Fin 2)
    (w : topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q) :
    capHammock (fun _ : I => 0) (fun _ _ _ => le_rfl) p q w = w := by
  have trivialCap (s : Fin 2) :
      toCap (fun _ : I => 0) (fun _ _ _ => le_rfl) (constCol I s) = 𝟙 (constCol I s) :=
    Subsingleton.elim _ _
  unfold capHammock
  erw [capMorphism_zero]
  erw [trivialCap p, trivialCap q, CategoryTheory.Quotient.sound _ (ZigzagRel.id _),
    CategoryTheory.Quotient.sound _
      (ZigzagRel.invId _ fun _ => trivial)]
  exact Category.id_comp _ |>.trans (Category.comp_id _)

/-- For hammocks, `w ∨ 1` is always `p ⟶ 1 ⟵ q`, whatever `w` is. -/
theorem capHammock_one (p q : Fin 2)
    (w : topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q) :
    capHammock (fun _ : I => 1) (fun _ _ _ => le_rfl) p q w = oneHammock I p q := by
  unfold capHammock
  erw [capMorphism_one]
  erw [Category.id_comp]
  rfl

/-- The hammock `w ∨ r` restricts along `G` to the join of the restricted `w` with `r ∘ G`. -/
theorem restrict_capHammock {I' : Type} [SmallCategory I'] (hr : CapMono r) (G : I' ⥤ I)
    (p q : Fin 2) (w : topFinTwo.hammockConst I p ⟶ topFinTwo.hammockConst I q) :
    (topFinTwo.hammockRestrict G).zigzags.map (capHammock r hr p q w) =
      capHammock (fun i => r (G.obj i)) (fun _ _ g => hr (G.map g)) p q
        ((topFinTwo.hammockRestrict G).zigzags.map w) := by
  unfold capHammock
  refine Functor.map_comp _ _ _ |>.trans ?_
  erw [Functor.map_comp]
  erw [restrict_capMorphism]
  rfl

/-- The hammocks `p ⟶ 1 ⟵ q` of different shapes correspond under restriction. -/
theorem restrict_oneHammock {I' : Type} [SmallCategory I'] (G : I' ⥤ I) (p q : Fin 2) :
    (topFinTwo.hammockRestrict G).zigzags.map (oneHammock I p q) = oneHammock I' p q := by
  unfold oneHammock
  exact Functor.map_comp _ _ _

end WalkingWeq

section Contraction

/-- The simplicial set `L^H([1], ⊤)(p, q)` of hammocks from `p` to `q`. -/
abbrev homSpace (p q : Fin 2) : SSet.{0} :=
  topFinTwo.hammockLocalization p q

/-- An `n`-simplex of `Δ[1]`, read as a function `[n] ⟶ [1]` on rows. -/
def rowOf {n : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{0}).obj n) :
    SimplexCategory.toCat.obj n.unop → Fin 2 :=
  fun j => (stdSimplex.asOrderHom c).toFun j

/-- Simplices of `Δ[1]` have monotone row functions. -/
theorem rowOf_mono {n : SimplexCategoryᵒᵖ} (c : (Δ[1] : SSet.{0}).obj n) :
    CapMono (rowOf c) := by
  intro _ _ step
  exact (stdSimplex.asOrderHom c).monotone (leOfHom step)

/-- The contraction in simplicial degree `n`, which sends `(w, c)` to `w ∨ c`. -/
def contractionApp (p q : Fin 2) {n : SimplexCategoryᵒᵖ} (w : (homSpace p q).obj n)
    (c : (Δ[1] : SSet.{0}).obj n) : (homSpace p q).obj n :=
  capHammock (rowOf c) (rowOf_mono c) p q w

/-- Applying a simplicial operator to a simplex of `Δ[1]` precomposes its row function. -/
theorem rowOf_map {n n' : SimplexCategoryᵒᵖ} (g : n ⟶ n') (c : (Δ[1] : SSet.{0}).obj n)
    (i : SimplexCategory.toCat.obj n'.unop) :
    rowOf ((Δ[1] : SSet.{0}).map g c) i =
      rowOf c ((SimplexCategory.toCat.map g.unop).toFunctor.obj i) :=
  rfl

/-- The degreewise contraction is compatible with all simplicial operators. -/
theorem contractionApp_naturality (p q : Fin 2) {n n' : SimplexCategoryᵒᵖ} (g : n ⟶ n')
    (w : (homSpace p q).obj n) (c : (Δ[1] : SSet.{0}).obj n) :
    (homSpace p q).map g (contractionApp p q w c) =
      contractionApp p q ((homSpace p q).map g w) ((Δ[1] : SSet.{0}).map g c) := by
  have restricted := restrict_capHammock (rowOf c) (rowOf_mono c)
    (SimplexCategory.toCat.map g.unop).toFunctor p q w
  have rows : rowOf ((Δ[1] : SSet.{0}).map g c) =
      fun j => rowOf c ((SimplexCategory.toCat.map g.unop).toFunctor.obj j) :=
    funext (rowOf_map g c)
  unfold contractionApp
  generalize rowOf_mono ((Δ[1] : SSet.{0}).map g c) = increasing
  revert increasing
  rw [rows]
  intro increasing
  exact restricted

/-- The map `L^H([1], ⊤)(p, q) ⊗ Δ[1] ⟶ L^H([1], ⊤)(p, q)` given by `(w, c) ↦ w ∨ c`. -/
noncomputable def contraction (p q : Fin 2) : homSpace p q ⊗ Δ[1] ⟶ homSpace p q where
  app n := TypeCat.ofHom fun wc => contractionApp p q wc.1 wc.2
  naturality n n' g := by
    ext wc
    exact (contractionApp_naturality p q g wc.1 wc.2).symm

/-- The map from the terminal simplicial set that picks out `p ⟶ 1 ⟵ q` in
`L^H([1], ⊤)(p, q)`. -/
def oneMap (p q : Fin 2) : 𝟙_ SSet.{0} ⟶ homSpace p q where
  app n := TypeCat.ofHom fun _ => oneHammock (SimplexCategory.toCat.obj n.unop) p q
  naturality n n' g := by
    ext
    exact (restrict_oneHammock (SimplexCategory.toCat.map g.unop).toFunctor p q).symm

/-- The contraction, as a homotopy: it starts at the identity and ends at the constant map with
value `p ⟶ 1 ⟵ q`. -/
noncomputable def contractionHomotopy (p q : Fin 2) :
    SSet.Homotopy (𝟙 (homSpace p q)) (toUnit _ ≫ oneMap p q) where
  h := contraction p q
  h₀ := by
    ext n w
    exact capHammock_zero p q w
  h₁ := by
    ext n w
    exact capHammock_one p q w
  rel := by
    ext n ⟨⟨_, absurdMem⟩, _⟩
    simp at absurdMem

end Contraction

/-- A homotopy `f ∼ f'` gives a homotopy `j ≫ f ∼ j ≫ f'`. -/
noncomputable def homotopyPrecomp {A B Z : SSet.{u}} (j : B ⟶ A) {f f' : A ⟶ Z}
    (F : SSet.Homotopy f f') : SSet.Homotopy (j ≫ f) (j ≫ f') where
  h := j ▷ _ ≫ F.h
  h₀ := by
    change ι₀ ≫ j ▷ _ ≫ F.h = j ≫ f
    rw [ι₀_comp_assoc]
    rw [SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ j ▷ _ ≫ F.h = j ≫ f'
    rw [ι₁_comp_assoc]
    rw [SSet.Homotopy.h₁]
  rel := by
    ext n ⟨⟨_, absurdMem⟩, _⟩
    simp at absurdMem

/-- A homotopy `f ∼ f'` gives a homotopy `f ≫ j ∼ f' ≫ j`. -/
noncomputable def homotopyPostcomp {A Z Z' : SSet.{u}} {f f' : A ⟶ Z}
    (F : SSet.Homotopy f f') (j : Z ⟶ Z') : SSet.Homotopy (f ≫ j) (f' ≫ j) where
  h := F.h ≫ j
  h₀ := by
    change ι₀ ≫ F.h ≫ j = f ≫ j
    rw [← Category.assoc]
    rw [SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ F.h ≫ j = f' ≫ j
    rw [← Category.assoc]
    rw [SSet.Homotopy.h₁]
  rel := by
    ext n ⟨⟨_, absurdMem⟩, _⟩
    simp at absurdMem

/-- Maps joined by a chain of homotopies remain so after precomposing with `j`. -/
theorem eqvGen_precomp {A B Z : SSet.{u}} (j : B ⟶ A) {f f' : A ⟶ Z}
    (chain : Relation.EqvGen (fun s t : A ⟶ Z => Nonempty (SSet.Homotopy s t)) f f') :
    Relation.EqvGen (fun s t : B ⟶ Z => Nonempty (SSet.Homotopy s t)) (j ≫ f) (j ≫ f') := by
  induction chain with
  | refl => exact .refl _
  | rel _ _ single =>
    rcases single with ⟨F⟩
    exact .rel _ _ ⟨homotopyPrecomp j F⟩
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- The mapping spaces `L^H([1], ⊤)(p, q)` are contractible: the map to the point is a weak
equivalence. -/
theorem isWeakEquivalence_toUnit_homSpace (p q : Fin 2) :
    SSet.IsWeakEquivalence (toUnit (homSpace p q)) := by
  intro Z _
  have retract : oneMap p q ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
  refine ⟨fun f => ⟨oneMap p q ≫ f, ?_⟩, fun s t hst => ?_⟩
  · refine .symm _ _ (.rel _ _ ⟨?_⟩)
    have F := homotopyPostcomp (contractionHomotopy p q) f
    rw [Category.id_comp, Category.assoc] at F
    exact F
  · have chain := eqvGen_precomp (oneMap p q) hst
    rw [← Category.assoc, retract, Category.id_comp, ← Category.assoc, retract,
      Category.id_comp] at chain
    exact chain

/-- The type of objects of the chaotic simplicial category `E{0, 1}`: a copy of `{0, 1}`. -/
structure ChaoticPair : Type where
  /-- The element of `{0, 1}` that the object stands for. -/
  pt : Fin 2

/-- The category structure of `E{0, 1}`, in which every hom-set is a single point. -/
instance : Category.{0, 0} ChaoticPair where
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- The simplicial category structure on `E{0, 1}`, all of whose mapping spaces are terminal. -/
noncomputable instance :
    SimplicialCategory ChaoticPair where
  Hom _ _ := 𝟙_ SSet.{0}
  id _ := 𝟙 _
  comp _ _ _ := toUnit _
  -- Every axiom compares two maps into the terminal simplicial set.
  id_comp := fun _ _ => toUnit_unique _ _
  comp_id := fun _ _ => toUnit_unique _ _
  assoc := fun _ _ _ _ => toUnit_unique _ _
  homEquiv :=
    { toFun := fun _ => 𝟙 _
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => rfl
      right_inv := fun _ => toUnit_unique _ _ }
  homEquiv_id := fun _ => toUnit_unique _ _
  homEquiv_comp := fun _ _ => toUnit_unique _ _

/-- Any two simplices of the same degree in the terminal simplicial set agree. -/
theorem unit_subsingleton (k : SimplexCategoryᵒᵖ) : Subsingleton ((𝟙_ SSet.{0}).obj k) := by
  refine ⟨fun s t => ?_⟩
  -- Compare the classifying maps out of the standard simplex.
  refine SSet.yonedaEquiv.symm.injective ?_
  exact toUnit_unique _ _

end WalkingWeakEquivalence
