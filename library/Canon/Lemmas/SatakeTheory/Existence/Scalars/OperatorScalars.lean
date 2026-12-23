import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.InfinityCat.Operators.Basic
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Scaling

/-!
# Tensor products of multiplications by scalars

In a symmetric monoidal infinity-category with multiplication by scalars the tensor product of the
multiplications of some objects by scalars is multiplication of their tensor product by the product
of the scalars.

## Main results

* `SatakeTheory.Scaling.homMk_push`
* `SatakeTheory.Scaling.homMk_tensor`
-/

universe v w

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open DerivedGeometry.Koszul (fibre mem_fibre)

noncomputable section

namespace SatakeTheory

variable {K : Type v} [CommMonoid K]

/-- Products of scalars along an arrow are those along the pointed map that it lifts. -/
theorem pushScalars_of_isHomLift {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FinPtd.{w}} {x y : 𝒳}
    {f : x ⟶ y} {R S : FinPtd.{w}} {α : R ⟶ S} (h : P.IsHomLift α f) (c : Fin R.card → K) :
    (pushScalars (P.map f) fun i => extendScalars c i) =
      fun j : Fin (P.obj y).card => extendScalars (pushScalars α c) j := by
  have e : (⟨_, _, P.map f⟩ : Σ p q : ℕ, (Fin p → Option (Fin q))) = ⟨_, _, α⟩ := by
    subst_hom_lift P α f
    rfl
  exact pushScalars_extendScalars e c

/-- The scalar along the projection to one position. -/
theorem pushScalars_rho {n : ℕ} (i : Fin n) (c : Fin n → K) :
    pushScalars (FinPtd.rho.{w} n i) c = fun _ => c i := by
  funext j
  have : fibre (FinPtd.rho.{w} n i) j = {i} := Finset.ext fun a => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [mem_fibre, FinPtd.rho]
  rw [pushScalars, this, Finset.prod_singleton]

/-- The product of all scalars. -/
theorem pushScalars_fold {n : ℕ} (c : Fin n → K) :
    pushScalars (FinPtd.fold.{w} n) c = fun _ => ∏ i, c i := by
  funext j
  have : fibre (FinPtd.fold.{w} n) j = Finset.univ := Finset.ext fun a => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simp [mem_fibre, FinPtd.fold]
  rw [pushScalars, this]

/-- A scalar at a single position. -/
theorem extendScalars_const {p : ℕ} (h : p = 1) (c : K) (j : Fin p) :
    extendScalars (fun _ : Fin 1 => c) j = c := by
  subst h
  exact extendScalars_val _ j

section Transformations

variable {E L : SSet.{w}} {q : E ⟶ nerve FinPtd.{w}} {x y : L ⟶ E} {R T : FinPtd.{w}} {α : R ⟶ T}
  {H : L ⊗ Δ[1] ⟶ E} (h₀ : ι₀ ≫ H = x) (h₁ : ι₁ ≫ H = y)

/-- The components of a coCartesian transformation are universal arrows. -/
theorem isStronglyCocartesian_component [Quasicategory E]
    (hH : IsCoCartesianTransformation q (ComposableArrows.mk₁ α) H) (l : L _⦋0⦌) :
    (indexFunctor q).IsStronglyCocartesian α
      (HomotopyCategory.homMk (MapEdge.component H h₀ h₁ l).toTruncated) := by
  refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := MapEdge.component H h₀ h₁ l) (hH.2 l) α
    ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hH.1, lift_snd_assoc, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

end Transformations

namespace Scaling

variable {E L : SSet.{w}} [Quasicategory E] {q : E ⟶ nerve FinPtd.{w}} (S : Scaling K q)
  (hP : IsOperatorCategory (indexFunctor q)) {n : ℕ} {a : Fin n → (L ⟶ (underlying q : SSet.{w}))}
  {x : L ⟶ E} {r : Fin n → (L ⊗ Δ[1] ⟶ E)} {b : L ⟶ (underlying q : SSet.{w})} {u : L ⊗ Δ[1] ⟶ E}

include hP in
/-- **A product of multiplications by scalars** over a map to a single position is multiplication by
the product of those that go there. -/
theorem homMk_push (h : IsTupleOf q a x r) {α : FinPtd.of.{w} n ⟶ FinPtd.of 1} (h₀ : ι₀ ≫ u = x)
    (h₁ : ι₁ ≫ u = b ≫ (underlying q).ι)
    (hu : IsCoCartesianTransformation q (ComposableArrows.mk₁ α) u) {l : L _⦋0⦌} (e : Edge l l)
    (c : Fin n → K) (hc : ∀ i, HomotopyCategory.homMk (e.map (a i ≫ (underlying q).ι)).toTruncated =
      S.scalarMap (HomotopyCategory.mk _) fun _ => c i) :
    HomotopyCategory.homMk (e.map (b ≫ (underlying q).ι)).toTruncated =
      S.scalarMap (HomotopyCategory.mk _) fun _ => pushScalars α c (0 : Fin 1) := by
  let π (i : Fin n) : HomotopyCategory.mk (V := (truncation 2).obj E) (x.app _ l) ⟶
      HomotopyCategory.mk ((a i ≫ (underlying q).ι).app _ l) :=
    HomotopyCategory.homMk (MapEdge.component (r i) (h.ι₀_proj i) (h.ι₁_proj i) l).toTruncated
  let m : HomotopyCategory.mk (V := (truncation 2).obj E) (x.app _ l) ⟶
      HomotopyCategory.mk ((b ≫ (underlying q).ι).app _ l) :=
    HomotopyCategory.homMk (MapEdge.component u h₀ h₁ l).toTruncated
  have hπ : IsOperatorTuple (indexFunctor q) π := fun i =>
    isStronglyCocartesian_component _ _ (h.isCoCartesian i) l
  have hm := isStronglyCocartesian_component h₀ h₁ hu l
  have ha : (indexFunctor q).obj (HomotopyCategory.mk (x.app _ l)) = FinPtd.of n :=
    congrArg (fun f : L ⟶ nerve FinPtd.{w} => nerveEquiv (f.app (op ⦋0⦌) l)) h.over
  have push : ∀ {y : ((truncation 2).obj E).HomotopyCategory}
      {f : HomotopyCategory.mk (V := (truncation 2).obj E) (x.app _ l) ⟶ y}
      {α : FinPtd.of.{w} n ⟶ FinPtd.of 1} {d : K}, (indexFunctor q).IsStronglyCocartesian α f →
      (pushScalars α c = fun _ => d) → S.scalarMap _ (fun i => extendScalars c i) ≫ f =
        f ≫ S.scalarMap y fun _ => d := fun {y f α d} hf hd => by
    have := hf.toIsHomLift
    refine (S.scalarMap_comp f _).trans (congrArg (fun c => f ≫ S.scalarMap y c) ?_)
    refine (pushScalars_of_isHomLift hf.toIsHomLift c).trans (funext fun j => ?_)
    rw [hd]
    exact extendScalars_const
      (congrArg FinPtd.card (IsHomLift.codomain_eq (indexFunctor q) α f)) d j
  have hs : HomotopyCategory.homMk (e.map x).toTruncated =
      S.scalarMap (HomotopyCategory.mk (x.app _ l)) fun i => extendScalars c i :=
    hπ.hom_ext hP ha fun i => by
      refine (homMk_component_square (r i) (h.ι₀_proj i) (h.ι₁_proj i) e).symm.trans ?_
      rw [hc i]
      exact (push (hπ i) (pushScalars_rho i c)).symm
  refine (isUniversalArrow_of_isStronglyCocartesian hm).hom_ext ?_ ?_
  · refine Eq.trans ?_ (S.indexFunctor_map_scalarMap q (S.app_scale · · ·) _ _).symm
    obtain ⟨_, hb⟩ := arrowBelow_eq_eqToHom (p := q) (e := e.map (b ≫ (underlying q).ι))
      (s := NFin.pt 1) (Eq.trans (congrArg (fun f : L ⟶ nerve FinPtd.{w} => f.app (op ⦋1⦌) e.edge)
        ((Category.assoc _ _ _).trans ((congrArg (b ≫ ·) (fibre_ι_comp q (NFin.pt 1))).trans
          (SSet.comp_const _ _)))) (const_app_one _ _))
    exact (indexFunctor_map q _).trans hb
  · refine (homMk_component_square u h₀ h₁ e).trans ?_
    rw [hs]
    exact push hm (funext fun j => congrArg (pushScalars α c) (Subsingleton.elim (α := Fin 1) j 0))

include hP in
/-- **The tensor product of multiplications by scalars** is multiplication by their product. -/
theorem homMk_tensor (h : IsPointwiseTensorOf q a x r b u) {l : L _⦋0⦌} (e : Edge l l)
    (c : Fin n → K) (hc : ∀ i, HomotopyCategory.homMk (e.map (a i ≫ (underlying q).ι)).toTruncated =
      S.scalarMap (HomotopyCategory.mk _) fun _ => c i) :
    HomotopyCategory.homMk (e.map (b ≫ (underlying q).ι)).toTruncated =
      S.scalarMap (HomotopyCategory.mk _) fun _ => ∏ i, c i :=
  (S.homMk_push hP h.1 h.2.1.ι₀_eq h.2.1.ι₁_eq h.2.2 e c hc).trans
    (congrArg (fun d => S.scalarMap (HomotopyCategory.mk _) fun _ => d)
      (congrFun (pushScalars_fold c) (0 : Fin 1)))

end Scaling

end SatakeTheory

end
