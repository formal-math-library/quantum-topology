/-
Restriction of data of maps to the simplicial set of locally presentable linear categories, and
the data of the maps into its part over the one-point set.
-/
import Canon.Lemmas.PrOperad.CellMap.Cells
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.PrOperad.Cells

/-!
# Restriction of data and one-member families

* `CellMap.comap`: the data restricted along a map, with `CellMap.toHom_comap` and
  `CellMap.ofHom_comp`;
* `CellMap.IsUnary`: every family has one member and no morphism discards it; these are the
  data of the maps into `InfinityCat.underlying (PrOp.proj k)`.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

/-- A chain of pointed sets with one point, along which no point is discarded, is constant. -/
theorem nFin_eq_const {n : ℕ} (G : ComposableArrows FinPtd.{w + 2} n)
    (h₁ : ∀ i, (G.obj i).card = 1) (h₂ : ∀ {i j} (f : i ⟶ j) (x), G.map f x ≠ none) :
    G = (CategoryTheory.Functor.const _).obj (FinPtd.of 1) := by
  have key : ∀ {X Y : FinPtd.{w + 2}} (hX : X = FinPtd.of 1) (hY : Y = FinPtd.of 1) (f : X ⟶ Y),
      (∀ x, f x ≠ none) → f = eqToHom hX ≫ 𝟙 _ ≫ eqToHom hY.symm := by
    intro X Y hX hY f hf
    subst hX hY
    funext x
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hf x)
    rw [hy, eqToHom_refl, Category.id_comp, Category.id_comp]
    exact congrArg some (Subsingleton.elim (α := Fin 1) y x)
  exact CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (h₁ i))
    fun i j f => key (ULift.ext _ _ (h₁ i)) (ULift.ext _ _ (h₁ j)) _ (h₂ f)

theorem map_ne_none_of_eq_const {n : ℕ} {G : ComposableArrows FinPtd.{w + 2} n}
    (h : G = (CategoryTheory.Functor.const _).obj (FinPtd.of 1)) {i j : Fin (n + 1)} (f : i ⟶ j)
    (x : Fin (G.obj i).card) : G.map f x ≠ none := by
  subst h
  exact Option.some_ne_none _

namespace CellMap

variable {K L : SSet.{w + 2}}

/-- The data restricted along a map of simplicial sets. -/
@[implicit_reducible] def comap (D : CellMap k K) (f : L ⟶ K) : CellMap k L where
  obj a := D.obj (f.app _ a)
  map e := D.map (e.map f)
  cell t := D.cell (t.map f)
  map_id a := D.map_eq_id _ (congrArg SSet.Edge.edge (SSet.Edge.map_id a f))
  cell_idComp e := D.cell_eq_eqToHom_of_simplex ((SSet.Edge.CompStruct.idComp e).map f)
    (SSet.Edge.CompStruct.idComp (e.map f))
    (SSet.σ_naturality_apply f 0 e.edge) ((Tri.isUnit_mk_iff _).2 (D.cell_idComp _)) _
  cell_compId e := D.cell_eq_eqToHom_of_simplex ((SSet.Edge.CompStruct.compId e).map f)
    (SSet.Edge.CompStruct.compId (e.map f))
    (SSet.σ_naturality_apply f 1 e.edge) ((Tri.isUnit_mk_iff _).2 (D.cell_compId _)) _
  cocycle h₃ h₀ h₁ h₂ τ t₀ t₁ t₂ t₃ x :=
    D.cocycle (h₃.map f) (h₀.map f) (h₁.map f) (h₂.map f) (f.app _ τ)
      ((SSet.δ_naturality_apply f 0 τ).symm.trans (congrArg (fun s => f.app _ s) t₀))
      ((SSet.δ_naturality_apply f 1 τ).symm.trans (congrArg (fun s => f.app _ s) t₁))
      ((SSet.δ_naturality_apply f 2 τ).symm.trans (congrArg (fun s => f.app _ s) t₂))
      ((SSet.δ_naturality_apply f 3 τ).symm.trans (congrArg (fun s => f.app _ s) t₃)) x

theorem tri_comap (D : CellMap k K) (f : L ⟶ K) {a b c : L _⦋0⦌} {e₀₁ : SSet.Edge a b}
    {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    (D.comap f).tri t = D.tri (t.map f) :=
  rfl

/-- Restricting data restricts their map. -/
theorem toHom_comap (D : CellMap k K) (f : L ⟶ K) : (D.comap f).toHom = f ≫ D.toHom := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine congrArg OrderData.toFunctor (OrderData.ext_of_tri (D := (D.comap f).simplexData
    (n := d.unop.len) σ) (D' := D.simplexData (n := d.unop.len) (f.app d σ))
    fun i j l h h' => D.tri_congr ?_)
  exact NatTrans.naturality_apply f (SimplexCategory.mkOfLeComp i.down j.down l.down h h').op σ

/-- The data of a composite map are the restricted data. -/
theorem ofHom_comp (F : K ⟶ PrOp.{w} k) (f : L ⟶ K) : ofHom (f ≫ F) = (ofHom F).comap f :=
  calc ofHom (f ≫ F) = ofHom ((ofHom F).comap f).toHom :=
        congrArg ofHom ((congrArg (f ≫ ·) (toHom_ofHom F)).symm.trans (toHom_comap _ f).symm)
    _ = (ofHom F).comap f := ofHom_toHom _

theorem toHom_injective {D D' : CellMap k K} (h : D.toHom = D'.toHom) : D = D' :=
  (ofHom_toHom D).symm.trans ((congrArg ofHom h).trans (ofHom_toHom D'))

/-! ### One-member families -/

/-- Every family has one member and no morphism discards it. -/
structure IsUnary (D : CellMap k K) : Prop where
  card_obj : ∀ a, (D.obj a).1 = 1
  index_map : ∀ {a b : K _⦋0⦌} (e : SSet.Edge a b) (i : Fin (D.obj a).1),
    (D.map e).1.1 (some i) ≠ none

theorem IsUnary.comap {D : CellMap k K} (h : D.IsUnary) (f : L ⟶ K) : (D.comap f).IsUnary :=
  ⟨fun _ => h.card_obj _, fun e i => h.index_map (e.map f) i⟩

theorem underlying_toFunctor_map {n : ℕ} (D : OrderData k (ULift.{w + 1} (Fin (n + 1))))
    {i j : ULift.{w + 1} (Fin (n + 1))} (h : i ≤ j) :
    (CoherentNerve.underlying (OrderData.toFunctor D)).map (CoherentNerve.edgePath i j h) =
      D.map h :=
  (OrderData.homFunctor_obj_eq_underlying _ _).symm.trans
    (Arr.hom_eq_of_eq (congrArg (fun D' : OrderData k (ULift.{w + 1} (Fin (n + 1))) =>
      D'.arr h) (OrderData.ofFunctor_toFunctor D)))

/-- Unary data give a map over the one-point set. -/
theorem IsUnary.toHom_proj {D : CellMap k K} (hD : D.IsUnary) :
    D.toHom ≫ PrOp.proj k = SSet.const (NFin.pt 1) := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
  refine nFin_eq_const (n := d.unop.len) _ (fun i => hD.card_obj _) fun {i j} f x => ?_
  change ((CoherentNerve.underlying (OrderData.toFunctor (D.simplexData (n := d.unop.len) σ))).map
    (CoherentNerve.edgePath (ULift.up i) (ULift.up j) _)).1.1 (some x) ≠ none
  exact fun he => hD.index_map (edgeAt (n := d.unop.len) σ (leOfHom f)) x
    ((congrArg (fun φ => φ.1.1 (some x)) (underlying_toFunctor_map
      (D.simplexData (n := d.unop.len) σ) (i := ULift.up i) (j := ULift.up j)
        (show i ≤ j from leOfHom f)).symm).trans he)

/-- The data of a map over the one-point set are unary. -/
theorem isUnary_ofHom (F : K ⟶ PrOp.{w} k) (hF : F ≫ PrOp.proj k = SSet.const (NFin.pt 1)) :
    (ofHom F).IsUnary := by
  constructor
  · intro a
    have h : (PrOp.proj k).app (op ⦋0⦌) (F.app _ a) = NFin.pt 1 :=
      (congrArg (fun φ : K ⟶ NFin => φ.app (op ⦋0⦌) a) hF).trans
        (InfinityCat.const_app_vertex (X := K) (NFin.pt 1) a)
    exact congrArg (fun G : ComposableArrows FinPtd.{w + 2} 0 => (G.obj 0).card) h
  · intro a b e i
    have h : (PrOp.proj k).app (op ⦋1⦌) ((ofHom F).toHom.app _ e.edge) =
        (SSet.const (NFin.pt 1) : K ⟶ NFin.{w + 2}).app (op ⦋1⦌) e.edge := by
      rw [toHom_ofHom]
      exact congrArg (fun φ : K ⟶ NFin => φ.app (op ⦋1⦌) e.edge) hF
    rw [toHom_app_edge, PrOp.proj_app_edge] at h
    exact map_ne_none_of_eq_const (n := 1) h (homOfLE (Fin.zero_le (1 : Fin 2))) i

theorem isUnary_ofHom_ι (F : K ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2})) :
    (ofHom (F ≫ (underlying (PrOp.proj k)).ι)).IsUnary :=
  isUnary_ofHom _ (by
    rw [Category.assoc, fibre_ι_comp]
    exact SSet.comp_const F _)

/-- The map of unary data into the part over the one-point set. -/
def IsUnary.hom {D : CellMap k K} (hD : D.IsUnary) :
    K ⟶ (underlying (PrOp.proj.{w} k) : SSet.{w + 2}) :=
  SSet.Subcomplex.lift D.toHom (range_le_fibre _ _ _ hD.toHom_proj)

theorem IsUnary.hom_ι {D : CellMap k K} (hD : D.IsUnary) :
    hD.hom ≫ (underlying (PrOp.proj k)).ι = D.toHom :=
  SSet.Subcomplex.lift_ι _ _

end CellMap

end FactorizationHomology.Bridge

end
