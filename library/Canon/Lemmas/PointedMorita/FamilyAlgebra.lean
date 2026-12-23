import Canon.Lemmas.PointedMorita.GridAlgebra

/-!
# Algebras on families of cells

An algebra on families of cells sends the maps that only forget cells to coCartesian edges.  If the
unit is initial, it sends the inclusions of cells to Cartesian edges.

## Main definitions and results

* `FactorizationHomology.CellFamily.IsAlgebra`: algebras on the families of cells with a property.
* `FactorizationHomology.CellFamily.IsAlgebra.isCoCartesianEdge`: maps that undo others go to
  coCartesian edges.
* `FactorizationHomology.CellFamily.IsAlgebra.isCartesianEdge`: inclusions of cells go to Cartesian
  edges.
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat

noncomputable section

namespace FactorizationHomology.CellFamily

variable {n : ℕ} {K : Fin n → SimplexCategory} {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  {T : ObjectProperty (CellFamily.{u} K)} {N : nerve T.FullSubcategory ⟶ V}

/-- The families with the property `T` can be restricted to some of their cells. -/
def HasParts (T : ObjectProperty (CellFamily.{u} K)) : Prop :=
  ∀ p, T p → ∀ {m : ℕ} (i : Fin m ↪ Fin p.card), T (p.restrict i)

/-- A map on the families of cells with the property `T` is an *algebra* if it sends the maps that
only forget cells to coCartesian edges. -/
structure IsAlgebra (q : V ⟶ NFin.{u}) (N : nerve T.FullSubcategory ⟶ V) : Prop where
  comp_eq : N ≫ q = nerveMap (T.ι ⋙ index K)
  isCoCartesianEdge_proj (x : T.FullSubcategory) {m : ℕ} (i : Fin m ↪ Fin x.obj.card)
    (h : T (x.obj.restrict i)) : IsCoCartesianEdge q
      ((nerve.edgeMk (ObjectProperty.homMk (x.obj.proj i) : x ⟶ ⟨_, h⟩)).map N).edge

/-- The index of the value of a map. -/
theorem app_map (hN : N ≫ q = nerveMap (T.ι ⋙ index K)) {x y : T.FullSubcategory} (f : x ⟶ y) :
    q.app _ ((nerve.edgeMk f).map N).edge = (nerve.edgeMk ((index K).map f.hom)).edge :=
  (congrArg (fun φ => φ.app _ (nerve.edgeMk f).edge) hN).trans
    (InfinityCat.nerveMap_app_mk₁ (T.ι ⋙ index K) f)

namespace IsAlgebra

variable (hN : IsAlgebra q N) (hq : IsSymmetricMonoidal q) (hT : HasParts T)
  {x y : T.FullSubcategory} {f : x ⟶ y} {s : y ⟶ x} (h : Undoes f.hom s.hom)

include hN hq hT h

/-- **The maps that only forget cells go to coCartesian edges.** -/
theorem isCoCartesianEdge : IsCoCartesianEdge q ((nerve.edgeMk f).map N).edge := by
  have hi : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let i : Fin y.obj.card ↪ Fin x.obj.card := ⟨toFun s.hom h.1, fun b b' hb => h.injective
    ((apply_eq_some _ h.1 b).trans ((congrArg some hb).trans (apply_eq_some _ h.1 b').symm))⟩
  have hp {a} {b : Fin y.obj.card} : (x.obj.proj i).1 a = some b ↔ f.hom.1 a = some b :=
    (x.obj.proj_apply i a b).trans (Option.some_inj.symm.trans
      ((Eq.congr_left (apply_eq_some s.hom h.1 b).symm).trans (h.2 a b).symm))
  have hu (b : Fin y.obj.card) : (x.obj.incl i ≫ f.hom).1 b = some b := h.apply_toFun b
  have hv (b : Fin y.obj.card) : (s.hom ≫ x.obj.proj i).1 b = some b :=
    (congrArg (Option.bind · (x.obj.proj i).1) (apply_eq_some s.hom h.1 b)).trans
      (hp.2 (h.apply_toFun b))
  have hz := hT _ x.property i
  let u : (⟨x.obj.restrict i, hz⟩ : T.FullSubcategory) ≅ y := ObjectProperty.isoMk _
    { hom := x.obj.incl i ≫ f.hom
      inv := s.hom ≫ x.obj.proj i
      hom_inv_id := hom_ext (funext fun b => (congrArg (Option.bind · _) (hu b)).trans (hv b))
      inv_hom_id := hom_ext (funext fun b => (congrArg (Option.bind · _) (hv b)).trans (hu b)) }
  have hf : (ObjectProperty.homMk (x.obj.proj i) : x ⟶ ⟨_, hz⟩) ≫ u.hom = f :=
    ObjectProperty.hom_ext _ (hom_ext (funext fun a => Option.ext fun b => by
      refine Option.bind_eq_some_iff.trans ⟨fun ⟨c, hc, hb⟩ => ?_, fun hb => ⟨b, hp.2 hb, hu b⟩⟩
      obtain rfl := Option.some_injective _ ((hu c).symm.trans hb)
      exact hp.1 hc))
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff _ _ _).2 hf
  refine (t.map N).d₁ ▸ IsCoCartesianEdge.long_of_triangle hi (t.map N).simplex
    ((t.map N).d₂.symm ▸ ?_) ((t.map N).d₀.symm ▸ ?_)
  · exact hN.isCoCartesianEdge_proj x i hz
  · exact isCoCartesianEdge_of_isInvertibleEdge hi _ ((isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_edgeMk_of_isIso u.hom).map N))

/-- **The inclusions of cells go to Cartesian edges.** -/
theorem isCartesianEdge (hu : HasInitialUnit q) :
    SSet.IsCartesianEdge q ((nerve.edgeMk s).map N).edge := by
  refine hu.isCartesianEdge_of_components hq (f := (index K).map s.hom) (fun b => ?_)
    (fun b b' hb => ?_) (app_map hN.comp_eq s) fun b a hb => ?_
  · exact Option.isSome_iff_ne_none.1 (h.1 b)
  · exact h.injective hb
  · let i : Fin 1 ↪ Fin y.obj.card := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
    let c : T.FullSubcategory := ⟨_, hT _ y.property i⟩
    let r : y ⟶ c := ObjectProperty.homMk (y.obj.proj i)
    let t : c ⟶ y := ObjectProperty.homMk (y.obj.incl i)
    have hr : Undoes r.hom t.hom := y.obj.undoes_proj i
    have hfr : Undoes (f ≫ r).hom (t ≫ s).hom := h.comp hr
    refine ⟨_, _, _, ⟨((nerve.nonempty_compStruct_iff s (f ≫ r) r).2 ?_).some.map N⟩, ?_,
      hN.isCoCartesianEdge hq hT hfr, hN.isCoCartesianEdge hq hT hr⟩
    · refine ObjectProperty.hom_ext _ ?_
      exact (Category.assoc s.hom f.hom r.hom).symm.trans
        ((congrArg (· ≫ r.hom) h.comp_eq_id).trans (Category.id_comp _))
    · refine (app_map hN.comp_eq _).trans
        (NFin.mk₁_eq_rho rfl _ _ fun c z => (hfr.2 c z).trans ?_)
      exact (Eq.congr_left hb).trans (Option.some_inj.trans eq_comm)

end IsAlgebra

end FactorizationHomology.CellFamily
