import Canon.AlgebraicTopology.SimplicialSet.Smooth

/-!
# The simplices of a Čech nerve

An `m`-simplex over `W` of the Čech nerve of a family of maps to `V` is a tuple of `m + 1` maps
from `W` to the sources with one composite to `V`, which is its image under the augmentation; a
simplicial operator acts on the vertices by reindexing.

## Main results

* `CategoryTheory.Presheaf.cechNerve.simplex_bijective`.
* `CategoryTheory.Presheaf.cechNerve.cechNerveAugmentation_simplex`.
* `CategoryTheory.Presheaf.cechNerve.vertex_map`.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Presheaf.cechNerve

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- the points over `W` of a coproduct of presheaves are the pairs of a summand and a
point of it over `W`. -/
theorem sigma_ι_app_bijective {J : Type v} (G : J → Cᵒᵖ ⥤ Type v) (W : Cᵒᵖ) :
    Function.Bijective fun p : Σ j, (G j).obj W => (Sigma.ι G p.1).app W p.2 := by
  let hc := isColimitOfPreserves ((evaluation Cᵒᵖ (Type v)).obj W)
    (colimit.isColimit (Discrete.functor G))
  refine ⟨fun p q h => ?_, fun x => ?_⟩
  · let s : Cocone (Discrete.functor G ⋙ (evaluation Cᵒᵖ (Type v)).obj W) :=
      { pt := Σ j, (G j).obj W
        ι := Discrete.natTrans fun j => ↾fun y => ⟨j.as, y⟩ }
    have e : ∀ p : Σ j, (G j).obj W, hc.desc s ((Sigma.ι G p.1).app W p.2) = p :=
      fun p => ConcreteCategory.congr_hom (hc.fac s ⟨p.1⟩) p.2
    rw [← e p, ← e q]
    exact congrArg _ h
  · obtain ⟨⟨j⟩, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    exact ⟨⟨j, y⟩, rfl⟩

/-- The `(m + 1)`-tuples of an index `α k` and a map `g k : W ⟶ U (α k)` whose composites
`g k ≫ f (α k) : W ⟶ V` all agree. -/
abbrev Tuple (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) : Type v :=
  {p : Fin (m + 1) → Σ i, (W ⟶ U i) // ∀ k l, (p k).2 ≫ f (p k).1 = (p l).2 ≫ f (p l).1}

/-- The `k`-th vertex of a simplex of the Čech nerve over `W`: a point over `W` of `∐ᵢ Y(Uᵢ)`. -/
def vertex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌))
    (k : Fin (m + 1)) : (∐ fun i => yoneda.obj (U i)).obj (op W) :=
  (WidePullback.π (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) k).app (op W) x

/-- the vertices of a compatible tuple lie over its common composite. -/
theorem tuple_comp_hom (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) (k : Fin (m + 1)) :
    (yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1) ≫
      (cechNerveArrow f).hom = yoneda.map ((p.1 0).2 ≫ f (p.1 0).1) := by
  simp only [cechNerveArrow, Arrow.mk_right, Arrow.mk_hom, Category.assoc,
    colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, ← Functor.map_comp]
  rw [p.2 k 0]

/-- The simplex over `W` of the Čech nerve with vertices `p 0, …, p m`. -/
def simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) :
    ((cechNerve f).obj (op W)).obj (op ⦋m⦌) :=
  (WidePullback.lift (arrows := fun _ : Fin (m + 1) => (cechNerveArrow f).hom)
    (yoneda.map ((p.1 0).2 ≫ f (p.1 0).1))
    (fun k => yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1)
    (tuple_comp_hom f p)).app (op W) (𝟙 W)

/-- The vertices of `simplex f p` are the entries of `p`. -/
theorem vertex_simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) (k : Fin (m + 1)) :
    vertex f (simplex f p) k =
      (Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1).app (op W) (p.1 k).2 := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (WidePullback.lift_π
    (arrows := fun _ : Fin (m + 1) => (cechNerveArrow f).hom)
    (yoneda.map ((p.1 0).2 ≫ f (p.1 0).1))
    (fun k => yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1)
    (tuple_comp_hom f p) k) (op W)) (𝟙 W)).trans ?_
  exact congrArg ((Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1).app (op W))
    (Category.id_comp (p.1 k).2)

/-- a point of a wide pullback of presheaves is determined by its components. -/
theorem widePullback_app_ext {J : Type} {B : Cᵒᵖ ⥤ Type v} {F : J → Cᵒᵖ ⥤ Type v}
    (g : ∀ j, F j ⟶ B) [HasWidePullback B F g] (j₀ : J) {W : C}
    {x y : (widePullback B F g).obj (op W)}
    (h : ∀ j, (WidePullback.π g j).app (op W) x = (WidePullback.π g j).app (op W) y) : x = y := by
  have hπ : ∀ j, yonedaEquiv.symm x ≫ WidePullback.π g j =
      yonedaEquiv.symm y ≫ WidePullback.π g j := by
    intro j
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h j]
  apply yonedaEquiv.symm.injective
  refine WidePullback.hom_ext g _ _ hπ ?_
  rw [← WidePullback.π_arrow g j₀, ← Category.assoc, ← Category.assoc, hπ j₀]

/-- A simplex of the Čech nerve is determined by its vertices. -/
theorem simplex_ext (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    {x y : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)} (h : ∀ k, vertex f x k = vertex f y k) :
    x = y :=
  widePullback_app_ext (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) 0 h

/-- The map `∐ᵢ Y(Uᵢ) ⟶ Y(V)` whose Čech nerve is taken sends the point `g : W ⟶ U i` of the
`i`-th summand to `g ≫ f i`. -/
theorem cechNerveArrow_hom_app_ι (f : ∀ i, U i ⟶ V) (i : I) {W : C} (g : W ⟶ U i) :
    (cechNerveArrow f).hom.app (op W) ((Sigma.ι (fun i => yoneda.obj (U i)) i).app (op W) g) =
      g ≫ f i :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc (fun i => yoneda.map (f i)) i) (op W)) g

/-- The augmentation sends a simplex over `W` to the image in `Y(V)` of any of its vertices. -/
theorem cechNerveAugmentation_app_eq (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) (k : Fin (m + 1)) :
    ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x =
      (cechNerveArrow f).hom.app (op W) (vertex f x k) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (WidePullback.π_arrow (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) k) (op W)) x).symm

/-- The augmentation `c_U ⟶ Y_V` sends the simplex with vertices `(α k, g k)` to the common
composite `g k ≫ f (α k) : W ⟶ V`: on the summand of `α` it is induced by
`U_{α 0} ×_V ⋯ ×_V U_{α m} ⟶ V`. -/
theorem cechNerveAugmentation_simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m)
    (k : Fin (m + 1)) :
    ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) (simplex f p) =
      (p.1 k).2 ≫ f (p.1 k).1 := by
  rw [cechNerveAugmentation_app_eq f _ k, vertex_simplex, cechNerveArrow_hom_app_ι]

/-- The simplices over `W` in degree `m` are exactly the compatible `(m + 1)`-tuples: the
presheaf of `m`-simplices is `∐_α Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`. -/
theorem simplex_bijective (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) :
    Function.Bijective (simplex f : Tuple f W m → ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) := by
  constructor
  · intro p q hpq
    refine Subtype.ext (funext fun k => ?_)
    refine (sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).1 ?_
    exact (vertex_simplex f p k).symm.trans ((congrArg (vertex f · k) hpq).trans
      (vertex_simplex f q k))
  · intro x
    choose q hq using fun k => (sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).2
      (vertex f x k)
    have hc : ∀ k, (q k).2 ≫ f (q k).1 =
        ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x := fun k => by
      rw [cechNerveAugmentation_app_eq f x k, ← hq k]
      exact (cechNerveArrow_hom_app_ι f (q k).1 (q k).2).symm
    refine ⟨⟨q, fun k l => (hc k).trans (hc l).symm⟩, simplex_ext f fun k => ?_⟩
    rw [vertex_simplex]
    exact hq k

/-- The simplicial operator of `θ : [n] ⟶ [m]` reindexes the vertices along `θ`. -/
theorem vertex_map (f : ∀ i, U i ⟶ V) {W : C} {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) (j : Fin (n + 1)) :
    vertex f (((cechNerve f).obj (op W)).map θ.op x) j = vertex f x (θ.toOrderHom j) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (WidePullback.lift_π
    (arrows := fun _ : Fin (n + 1) => (cechNerveArrow f).hom) _ _ _ j) (op W)) x

end CategoryTheory.Presheaf.cechNerve
