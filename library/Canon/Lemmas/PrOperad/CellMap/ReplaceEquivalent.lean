/-
Data with replaced edges give naturally equivalent maps.
-/
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.PrOperad.CellMap.Cylinder
import Canon.Lemmas.PrOperad.CellMap.Comap
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The natural equivalence of a replacement of edges

The data on a cylinder that are the given ones at the edges ending in the lower end and the
replaced ones at the edges ending in the upper end are again a replacement.  They give a natural
equivalence over pointed finite sets between the two maps.

* `CellMap.toHom_replace_proj`: a replacement does not change the map to pointed finite sets.
* `CellMap.areNaturallyEquivalentOver_replace`: the natural equivalence.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge.CellMap

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A morphism for an edge with an isomorphism to the morphism of the edge. -/
abbrev Replacement {K : SSet.{w + 2}} (D : CellMap k K) {a b : K _⦋0⦌} (e : SSet.Edge a b) : Type (w + 1) :=
  Σ' g : D.obj a ⟶ D.obj b, g ⟶ D.map e

/-- The replacement changes nothing. -/
def Replacement.IsTrivial {K : SSet.{w + 2}} {D : CellMap k K} {a b : K _⦋0⦌} {e : SSet.Edge a b}
    (r : D.Replacement e) : Prop :=
  ∃ h, r.2 = eqToHom h

theorem Replacement.IsTrivial.of_heq {K : SSet.{w + 2}} {D : CellMap k K} {a b : K _⦋0⦌} {e e' : SSet.Edge a b}
    (he : e = e') {r : D.Replacement e} {r' : D.Replacement e'} (h : r ≍ r')
    (hr : r'.IsTrivial) : r.IsTrivial := by
  subst he
  exact eq_of_heq h ▸ hr

/-- A triangle with replaced edges is the given one when the three isomorphisms are transports. -/
theorem tri_trivial_aux {A B C : PrOp.Fam.{w} k} {f f' : A ⟶ B} {g g' : B ⟶ C} {e e' : A ⟶ C}
    (a : e ⟶ f ≫ g) {η₀₁ : f' ⟶ f} {η₁₂ : g' ⟶ g} {η₀₂ : e' ⟶ e}
    (h₀₁ : ∃ h, η₀₁ = eqToHom h) (h₁₂ : ∃ h, η₁₂ = eqToHom h) (h₀₂ : ∃ h, η₀₂ = eqToHom h) :
    (⟨A, B, C, f', g', e', η₀₂ ≫ a ≫ hcomp (Groupoid.inv η₀₁) (Groupoid.inv η₁₂)⟩ : Tri k) =
      ⟨A, B, C, f, g, e, a⟩ := by
  obtain ⟨rfl, rfl⟩ := h₀₁
  obtain ⟨rfl, rfl⟩ := h₁₂
  obtain ⟨rfl, rfl⟩ := h₀₂
  refine congrArg (fun q => Tri.mk A B C f' g' e' q) ?_
  rw [inv_eqToHom, inv_eqToHom]
  exact (Category.id_comp _).trans
    ((congrArg (a ≫ ·) (hcomp_id f' g')).trans (Category.comp_id _))

variable {K : SSet.{w + 2}} (D : CellMap k K)
  (g : ∀ {a b : K _⦋0⦌}, SSet.Edge a b → (D.obj a ⟶ D.obj b))
  (η : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b), g e ⟶ D.map e)
  (g_id : ∀ a : K _⦋0⦌, g (SSet.Edge.id a) = 𝟙 (D.obj a))
  (η_id : ∀ a : K _⦋0⦌, η (SSet.Edge.id a) = eqToHom ((g_id a).trans (D.map_id a).symm))

/-- A replacement does not change the map to pointed finite sets. -/
theorem toHom_replace_proj :
    (D.replace g η g_id η_id).toHom ≫ PrOp.proj k = D.toHom ≫ PrOp.proj k := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i i' f => ?_
  refine Eq.trans ?_ (Eq.trans (Category.id_comp _) (Category.comp_id _)).symm
  exact congr_indexFunctor_map
    (CellMap.underlying_toFunctor_map ((D.replace g η g_id η_id).simplexData (n := d.unop.len) σ)
      (i := ULift.up i) (j := ULift.up i') (show i ≤ i' from leOfHom f))
    (CellMap.underlying_toFunctor_map (D.simplexData (n := d.unop.len) σ)
      (i := ULift.up i) (j := ULift.up i') (show i ≤ i' from leOfHom f))
    (η (edgeAt (n := d.unop.len) σ (show i ≤ i' from leOfHom f)))
where
  congr_indexFunctor_map {X Y : PrOp.Fam.{w} k} {u u' v v' : X ⟶ Y} (hu : u = u') (hv : v = v')
      (a : u' ⟶ v') : (PrOp.Fam.indexFunctor k).map u = (PrOp.Fam.indexFunctor k).map v := by
    subst hu hv
    exact funext fun x => congrFun a.2 (some x)

/-- The morphism at an edge of the cylinder by the position of its target. -/
def cylinderRead (ε : Fin 2) {a b : K _⦋0⦌} (e : SSet.Edge a b) : D.Replacement e :=
  match ε with
  | 0 => ⟨D.map e, eqToHom rfl⟩
  | 1 => ⟨g e, η e⟩

include g_id η_id in
theorem isTrivial_cylinderRead_id (ε : Fin 2) {a : K _⦋0⦌} {e : SSet.Edge a a}
    (he : e = SSet.Edge.id a) : (D.cylinderRead g η ε e).IsTrivial := by
  subst he
  rcases fin_two_cases ε with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨_, η_id a⟩

include g_id η_id in
theorem cylinderRead_id (v : (K ⊗ Δ[1]) _⦋0⦌) :
    (D.cylinderRead g η (pos v) ((SSet.Edge.id v).map (fst K Δ[1]))).1 =
      𝟙 ((D.comap (fst K Δ[1])).obj v) :=
  let ⟨h, _⟩ := D.isTrivial_cylinderRead_id g η g_id η_id (pos v) (SSet.Edge.map_id v _)
  h.trans ((D.comap (fst K Δ[1])).map_id v)

/-- The data on the cylinder. -/
def replaceCylinder : CellMap k (K ⊗ Δ[1]) :=
  (D.comap (fst K Δ[1])).replace
    (fun {_ v'} e => (D.cylinderRead g η (pos v') (e.map (fst K Δ[1]))).1)
    (fun {_ v'} e => (D.cylinderRead g η (pos v') (e.map (fst K Δ[1]))).2)
    (D.cylinderRead_id g η g_id η_id) fun v =>
      (D.isTrivial_cylinderRead_id g η g_id η_id (pos v) (SSet.Edge.map_id v _)).choose_spec

theorem comap_endAt_zero :
    (D.replaceCylinder g η g_id η_id).comap (endAt K 0) = D :=
  ext_of_tri fun _ => tri_trivial_aux _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

theorem comap_endAt_one :
    (D.replaceCylinder g η g_id η_id).comap (endAt K 1) = D.replace g η g_id η_id :=
  ext_of_tri fun _ => rfl

/-- The maps of data and of the data with replaced edges are naturally equivalent over pointed
finite sets. -/
theorem areNaturallyEquivalentOver_replace :
    AreNaturallyEquivalentOver (PrOp.proj.{w} k) D.toHom (D.replace g η g_id η_id).toHom := by
  have := PrOp.innerFibration_proj.{w} (k := k)
  refine areNaturallyEquivalentOver_of_transformation (D.replaceCylinder g η g_id η_id).toHom
    ?_ ?_ ?_ fun v => ?_
  · refine Eq.trans ?_ (congrArg CellMap.toHom (D.comap_endAt_zero g η g_id η_id))
    exact (toHom_comap _ (endAt K 0)).symm
  · refine Eq.trans ?_ (congrArg CellMap.toHom (D.comap_endAt_one g η g_id η_id))
    exact (toHom_comap _ (endAt K 1)).symm
  · exact ((D.comap (fst K Δ[1])).toHom_replace_proj _ _ _ _).trans
      ((congrArg (· ≫ PrOp.proj k) (toHom_comap D (fst K Δ[1]))).trans (Category.assoc _ _ _))
  · refine isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (PrOp.vertex (D.obj v))) ?_
      (isInvertibleEdge_id _)
    refine (PrOp.σ_zero_vertex _).trans (Eq.symm ?_)
    refine Eq.trans ?_ (((D.replaceCylinder g η g_id η_id).toHom_app_edge
      (cylEdge (show (0 : Fin 2) ≤ 1 by decide) (SSet.Edge.id v))).trans
        (congrArg (PrOp.edge (X := D.obj v) (Y := D.obj v)) (g_id v)))
    refine congrArg ((D.replaceCylinder g η g_id η_id).toHom.app (op ⦋1⦌)) (Prod.ext ?_ ?_)
    · exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => K.map q.op v)
        (SimplexCategory.isTerminalZero.hom_ext _ _)
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

end FactorizationHomology.Bridge.CellMap

end
