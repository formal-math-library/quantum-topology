import Canon.Lemmas.Supplements.CobordismAction.PointEndomorphisms
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftInvariance

/-!
# Maps to the 2-endomorphisms of an object

A map to the 2-endomorphisms of an object over the point is a natural family of transformations out
of cells that is the object on their looped parts.  It is an equivalence when each transformation
that is the object there up to homotopy comes from a member of the family.

## Main definition

* `Supplements.toObjectEndomorphisms`: the map of such a family.

## Main results

* `Supplements.IsConstantOn.isWeakEquivalence_toLiftSpace`: the criterion for an equivalence.
* `Supplements.isWeakEquivalence_objectEndomorphisms_map`: homotopy invariance.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace Supplements

variable {E E' : NUpleSimplicialSpace.{u} 3} {x : pointUple ⟶ E} {x' : pointUple ⟶ E'}

/-- The 2-endomorphisms of an object depend on the diagram of Kan complexes up to equivalence. -/
theorem isWeakEquivalence_objectEndomorphisms_map (hE : ∀ K, SSet.KanComplex (E.obj K))
    (hE' : ∀ K, SSet.KanComplex (E'.obj K)) {f : E ⟶ E'} (hf : ∀ K, IsWeakEquivalence (f.app K))
    (h : x ≫ f = x') (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((objectEndomorphisms.map f h).app K) :=
  isWeakEquivalence_liftSpace_postcomp hE (fun _ => kanComplex_stdSimplex_zero) hE'
    (fun _ => kanComplex_stdSimplex_zero) hf (fun _ => isWeakEquivalence_id _) _ _ _
      (objectEndomorphisms.postcomp_object f h)

section Maps

variable {S A : NUpleSimplicialSpace.{u} 3} {W : SSet.{u}}

/-- Families of transformations to the point agree. -/
theorem hom_coherentNat_pointUple_ext (f g : W ⟶ coherentNat A pointUple) : f = g :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext (funext fun _ =>
    funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A family of transformations is *constant on a part* of its source if it is a given object
there. -/
def IsConstantOn (x : pointUple ⟶ E) (i : S ⟶ A) (c : W ⟶ coherentNat A E) : Prop :=
  c ≫ coherentNat.precomp i E = SSet.const (coherentNat.ofNatTrans (toPointUple S ≫ x))

variable {i : S ⟶ A} (r : A ⟶ pointUple) {c : W ⟶ coherentNat A E}

/-- The restriction of an object along two maps. -/
theorem precomp_object : (coherentNat.precomp r E ≫ coherentNat.precomp i E).app _
    (coherentNat.ofNatTrans x) = coherentNat.ofNatTrans (toPointUple S ≫ x) :=
  (congrArg ((coherentNat.precomp i E).app _) (coherentNat.precomp_ofNatTrans r x)).trans
    ((coherentNat.precomp_ofNatTrans i (r ≫ x)).trans (congrArg coherentNat.ofNatTrans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x) (hom_pointUple_ext _ _)))))

/-- Over the point the data of a transformation are its restriction. -/
theorem IsConstantOn.comp_liftData (h : IsConstantOn x i c) :
    c ≫ liftData (toPointUple E) i = SSet.stdSimplex.isTerminalObj₀.from W ≫
      SSet.const ((coherentNat.precomp r E ≫ liftData (toPointUple E) i).app _
        (coherentNat.ofNatTrans x)) := by
  refine (hoPullback.comp_lift _ c).trans (Eq.trans ?_ ((congrArg (_ ≫ ·) ((SSet.const_comp
    (coherentNat.ofNatTrans x) _).symm.trans ((Category.assoc _ _ _).symm.trans
      (hoPullback.comp_lift _ (SSet.const (coherentNat.ofNatTrans x) ≫
        coherentNat.precomp r E))))).trans (hoPullback.comp_lift _ _)).symm)
  refine hoPullback.lift_congr _ (h.trans ?_) (hom_coherentNat_pointUple_ext _ _)
  rw [Category.assoc, SSet.const_comp, SSet.comp_const, precomp_object]

/-- A family of transformations that is constant on a part, as lifts. -/
def IsConstantOn.toLiftSpace (h : IsConstantOn x i c) :
    W ⟶ liftSpace (toPointUple E) i r (coherentNat.ofNatTrans x) :=
  hoPullback.lift (h.comp_liftData r)

/-- The lifts are all lifts when the family is a homotopy fibre of the restriction to the part. -/
theorem IsConstantOn.isWeakEquivalence_toLiftSpace (hE : ∀ K, SSet.KanComplex (E.obj K))
    (h : IsConstantOn x i c) (hc : IsHomotopyPullback c (SSet.stdSimplex.isTerminalObj₀.from W)
      (coherentNat.precomp i E) (SSet.const (coherentNat.ofNatTrans (toPointUple S ≫ x)))) :
    IsWeakEquivalence (h.toLiftSpace r) := by
  have hΔ : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have (F : NUpleSimplicialSpace.{u} 3) : SSet.KanComplex (coherentNat F E) :=
    coherentNat.kanComplex_of_kanComplex hE
  have (F : NUpleSimplicialSpace.{u} 3) : SSet.KanComplex (coherentNat F pointUple) :=
    coherentNat.kanComplex_of_kanComplex fun _ => hΔ
  have := kanComplex_hoPullback (coherentNat.postcomp S (toPointUple E))
    (coherentNat.precomp i pointUple)
  have : IsIso (coherentNat.precomp i pointUple.{u}) :=
    ⟨SSet.const (coherentNat.ofNatTrans (toPointUple A)), hom_coherentNat_pointUple_ext _ _,
      hom_coherentNat_pointUple_ext _ _⟩
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (f' := coherentNat.precomp i E)
    (g' := SSet.const (coherentNat.ofNatTrans (toPointUple S ≫ x)))
    (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
      (coherentNat.postcomp S (toPointUple E)) (isWeakEquivalence_of_isIso
        (coherentNat.precomp i pointUple.{u}))) ?_ ?_) ?_
  · exact (hoPullback.lift_fst _).trans (Category.id_comp _).symm
  · rw [SSet.const_comp, Category.id_comp, ← NatTrans.comp_app_apply, Category.assoc, liftData,
      hoPullback.lift_fst, precomp_object]
  · refine cast (congrArg IsWeakEquivalence ?_) ((isHomotopyPullback_iff hc.w).1 hc)
    exact ((hoPullback.lift_map _ _ _ _ _ _).trans
      (hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _))).symm

variable {W' : SSet.{u}} {k : W ⟶ W'} {r}

/-- Families of lifts restrict as transformations. -/
theorem IsConstantOn.comp_toLiftSpace_restrict {S' A' : NUpleSimplicialSpace.{u} 3} {i' : S' ⟶ A'}
    {r' : A' ⟶ pointUple} {c' : W' ⟶ coherentNat A' E} (h : IsConstantOn x i c)
    (h' : IsConstantOn x i' c') {s : S' ⟶ S} {a : A' ⟶ A} {b : pointUple.{u} ⟶ pointUple}
    (e : k ≫ c' = c ≫ coherentNat.precomp a E) (l : i' ≫ a = s ≫ i) (l' : r' ≫ b = a ≫ r)
    (hz : (coherentNat.precomp b E).app _ (coherentNat.ofNatTrans x) = coherentNat.ofNatTrans x) :
    k ≫ h'.toLiftSpace r' = h.toLiftSpace r ≫ liftSpace.restrict _ s a b l l' hz :=
  (hoPullback.comp_lift _ k).trans ((hoPullback.lift_congr _ e
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (hoPullback.lift_map _ _ _ _ _ _).symm)

/-- Families of lifts compose as transformations. -/
theorem IsConstantOn.comp_toLiftSpace_postcomp {c' : W' ⟶ coherentNat A E'} (h : IsConstantOn x i c)
    (h' : IsConstantOn x' i c') {f : E ⟶ E'} {d : pointUple.{u} ⟶ pointUple}
    (e : k ≫ c' = c ≫ coherentNat.postcomp A f) (l : toPointUple E ≫ d = f ≫ toPointUple E')
    (hz : (coherentNat.postcomp pointUple f).app _ (coherentNat.ofNatTrans x) =
      coherentNat.ofNatTrans x') :
    k ≫ h'.toLiftSpace r = h.toLiftSpace r ≫ liftSpace.postcomp f d l i r hz :=
  (hoPullback.comp_lift _ k).trans ((hoPullback.lift_congr _ e
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans (hoPullback.lift_map _ _ _ _ _ _).symm)

end Maps

section Natural

variable {W W' : NUpleSimplicialSpace.{u} 3}
  (c : ∀ K, W.obj K ⟶ coherentNat (cellDiscrete.obj K.unop) E)

/-- The map to the 2-endomorphisms of an object given by a natural family of transformations out of
cells that is the object on their looped parts. -/
def toObjectEndomorphisms
    (h : ∀ ⦃K L⦄ (g : K ⟶ L), W.map g ≫ c L = c K ≫ coherentNat.precomp (cellDiscrete.map g.unop) E)
    (hc : ∀ K : (Fin 3 → SimplexCategory)ᵒᵖ, IsConstantOn x (loopedDiscrete.ι.app K.unop) (c K)) :
    W ⟶ objectEndomorphisms x where
  app K := (hc K).toLiftSpace (cellDiscrete.toPoint.app K.unop)
  naturality K L g := (hc K).comp_toLiftSpace_restrict (b := 𝟙 pointUple)
    (r := cellDiscrete.toPoint.app K.unop) (r' := cellDiscrete.toPoint.app L.unop) (hc L) (h g)
    (loopedDiscrete.ι.naturality _).symm (cellDiscrete.toPoint.naturality _).symm
    ((objectPoints x).map g).2

/-- These maps are natural in the object. -/
theorem comp_toObjectEndomorphisms
    (h : ∀ ⦃K L⦄ (g : K ⟶ L), W.map g ≫ c L = c K ≫ coherentNat.precomp (cellDiscrete.map g.unop) E)
    (hc : ∀ K : (Fin 3 → SimplexCategory)ᵒᵖ, IsConstantOn x (loopedDiscrete.ι.app K.unop) (c K))
    (c' : ∀ K, W'.obj K ⟶ coherentNat (cellDiscrete.obj K.unop) E') (h' : ∀ ⦃K L⦄ (g : K ⟶ L),
      W'.map g ≫ c' L = c' K ≫ coherentNat.precomp (cellDiscrete.map g.unop) E')
    (hc' : ∀ K : (Fin 3 → SimplexCategory)ᵒᵖ, IsConstantOn x' (loopedDiscrete.ι.app K.unop) (c' K))
    (t : W ⟶ W') (f : E ⟶ E') (hf : x ≫ f = x')
    (ht : ∀ K, t.app K ≫ c' K = c K ≫ coherentNat.postcomp _ f) :
    t ≫ toObjectEndomorphisms c' h' hc' =
      toObjectEndomorphisms c h hc ≫ objectEndomorphisms.map f hf :=
  NatTrans.ext (funext fun K => (hc K).comp_toLiftSpace_postcomp (d := 𝟙 pointUple)
    (r := cellDiscrete.toPoint.app K.unop) (hc' K) (ht K) (hom_pointUple_ext _ _)
      (objectEndomorphisms.postcomp_object f hf))

end Natural

end Supplements
