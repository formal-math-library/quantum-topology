import Canon.Lemmas.DerivedGeometry.DG.ConnectionFibres
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionResolution
import Canon.Lemmas.SatakeTheory.GroundLinear.UnderlyingMap

/-!
# The module with connection of one complex of modules

The functor from complexes with an action to modules with connection, on single complexes of
`A`-modules.

## Main definitions and results

* `SatakeTheory.singleResolution ht hxy`, with `SatakeTheory.singleResolution_comp_single`;
* `SatakeTheory.fst_singleResolution_map`: its maps on the first part.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}
  {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1) {K L M : ChainComplex (ModuleCat.{u} A) ℤ}

variable (k K) in
/-- The module with connection of a complex of `A`-modules. -/
abbrev resolvedComplex : ConnectionModule δ :=
  ActionEntry.resolved (k := k) ht hxy (.inr K)

/-- A map of tuples over the identity of one position is a map of modules with connection. -/
theorem exists_singleMap (f : K ⟶ L) :
    ∃ g : resolvedComplex k ht hxy K ⟶ resolvedComplex k ht hxy L,
      (ConnectionModule.single δ).map g =
        (ActionTuple.resolution ht hxy).map ((ActionTuple.single k A).map f) := by
  obtain ⟨g, hg⟩ := ConnectionTuples.exists_eq_tupleMap
    (M := fun _ : Fin 1 => resolvedComplex k ht hxy K)
    (N := fun _ : Fin 1 => resolvedComplex k ht hxy L)
    ((ActionTuple.resolution ht hxy).map ((ActionTuple.single k A).map f))
    ((ActionTuple.isConeMap_resolution ht hxy _).indexHom.trans
      ((ActionTuple.extension_map_indexHom δ _).trans (ActionTuple.toComplexes_map_indexHom _)))
  refine ⟨g 0, Eq.trans ?_ hg.symm⟩
  refine Subtype.ext (Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun j z => ?_))
  obtain rfl : j = (0 : Fin 1) := Fin.fin_one_eq_zero j
  rfl

theorem single_map_injective {P Q : ConnectionModule δ} {f g : P ⟶ Q}
    (h : (ConnectionModule.single δ).map f = (ConnectionModule.single δ).map g) : f = g :=
  congrFun (ConnectionTuples.tupleMap_injective (M := fun _ : Fin 1 => P) (N := fun _ => Q)
    (a₁ := fun _ => f) (a₂ := fun _ => g) h) 0

variable (k) in
/-- The module with connection of a complex of `A`-modules, as a functor. -/
def singleResolution : ChainComplex (ModuleCat.{u} A) ℤ ⥤ ConnectionModule δ where
  obj := resolvedComplex k ht hxy
  map f := (exists_singleMap ht hxy f).choose
  map_id K := single_map_injective ((exists_singleMap ht hxy (𝟙 K)).choose_spec.trans
    ((ActionTuple.single k A ⋙ ActionTuple.resolution ht hxy).map_id K))
  map_comp f g := single_map_injective ((exists_singleMap ht hxy (f ≫ g)).choose_spec.trans
    (((ActionTuple.single k A ⋙ ActionTuple.resolution ht hxy).map_comp f g).trans
      ((congrArg₂ (· ≫ ·) (exists_singleMap ht hxy f).choose_spec.symm
        (exists_singleMap ht hxy g).choose_spec.symm).trans
          ((ConnectionModule.single δ).map_comp _ _).symm)))

theorem single_map_singleResolution (f : K ⟶ L) :
    (ConnectionModule.single δ).map ((singleResolution k ht hxy).map f) =
      (ActionTuple.resolution ht hxy).map ((ActionTuple.single k A).map f) :=
  (exists_singleMap ht hxy f).choose_spec

theorem singleResolution_comp_single :
    singleResolution k ht hxy ⋙ ConnectionModule.single δ =
      ActionTuple.single k A ⋙ ActionTuple.resolution ht hxy :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (single_map_singleResolution ht hxy f)

/-- The base change of a chain map of single complexes. -/
theorem extension_map_single (f : K ⟶ L) (j : Fin 1)
    (z : ∀ _ : Fin 1, (ConnectionModule.extended R
      (ActionEntry.underlying (k := k) (.inr K))).Homog) :
    (((ActionTuple.extension δ).map ((ActionTuple.single k A).map f)).1.maps j).toFun z =
      (ConnectionModule.extendedHom R (underlyingMap (k := k) f)).toLinearMap (z j).val := by
  let F := (ActionTuple.single k A).map f
  let N := ActionEntry.underlying (k := k) (.inr K)
  have hfib : fibre ((ActionTuple.extension δ).map F).1.indexHom j = {j} :=
    (congrArg (fun α : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 => fibre α j)
      ((ActionTuple.extension_map_indexHom δ F).trans
        (ActionTuple.toComplexes_map_indexHom F))).trans
          (ModuleTuple.fibre_id (n := FinPtd.of.{u} 1) j)
  obtain ⟨g, hmem, hsmul, hd, hg⟩ :=
    (((ActionTuple.extension δ).map F).1.maps j).exists_eq_ofSemilinear hfib
  have hval : ∀ z : ∀ _ : Fin 1, (ConnectionModule.extended R N).Homog,
      (((ActionTuple.extension δ).map F).1.maps j).toFun z = g (z j).val := fun z =>
    congrArg (fun G => G.toFun z) hg
  refine (hval z).trans (DFunLike.congr_fun (SemifreeModule.addHom_ext_gen (f := g)
    (g := (ConnectionModule.extendedHom R (underlyingMap (k := k) f)).toLinearMap.toAddMonoidHom)
    fun i r => ?_) (z j).val)
  have hφ : ((ActionTuple.extension δ).map F).1.algHom.hom.toAlgHom r = r :=
    congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom r) ((ActionTuple.extension δ).map F).2
  have hi : g ((N.baseChange (unitMap R).hom).gen i).val =
      (ConnectionModule.extendedHom R (underlyingMap (k := k) f)).toLinearMap
        ((N.baseChange (unitMap R).hom).gen i).val := by
    refine Eq.trans ?_ (SemifreeModule.baseChangeHom_gen (unitMap R).hom _ i).symm
    refine (congrArg g (SemifreeModule.toBaseChange_gen (unitMap R).hom i)).symm.trans ?_
    refine (hval (baseChangeElements (fun _ => N) (unitMap R).hom fun _ => N.gen i)).symm.trans ?_
    refine (ActionTuple.extension_map_maps δ F j _).trans (congrArg _ ?_)
    exact ActionTuple.toComplexes_map_maps F j _
  refine (hsmul r _).trans (Eq.trans ?_ ((ConnectionModule.extendedHom R
    (underlyingMap (k := k) f)).toLinearMap.map_smul r _).symm)
  exact congrArg₂ (fun (s : R.obj.carrier) (w : (ConnectionModule.extended R
    (ActionEntry.underlying (k := k) (.inr L))).carrier) => s • w) hφ hi

/-- **The maps on the first part** of the modules with connection. -/
theorem fst_singleResolution_map (f : K ⟶ L)
    (u : (resolvedComplex k ht hxy K).toSemifree.toDGModule.carrier) :
    (ActionEntry.layers (k := k) ht hxy (.inr L)).fst
        (((singleResolution k ht hxy).map f).toLinearMap u) =
      (ConnectionModule.extendedHom R (underlyingMap (k := k) f)).toLinearMap
        ((ActionEntry.layers (k := k) ht hxy (.inr K)).fst u) := by
  let L' := ActionEntry.layers (k := k) ht hxy (.inr L)
  let p : (resolvedComplex k ht hxy K).toSemifree.toDGModule.carrier →+
      (ConnectionModule.extended R (ActionEntry.underlying (k := k) (.inr L))).carrier :=
    L'.fst.comp ((singleResolution k ht hxy).map f).toLinearMap.toAddMonoidHom
  let q : (resolvedComplex k ht hxy K).toSemifree.toDGModule.carrier →+
      (ConnectionModule.extended R (ActionEntry.underlying (k := k) (.inr L))).carrier :=
    (ConnectionModule.extendedHom R (underlyingMap (k := k) f)).toLinearMap.toAddMonoidHom.comp
      (ActionEntry.layers (k := k) ht hxy (.inr K)).fst
  change p u = q u
  induction u using (resolvedComplex k ht hxy K).toSemifree.toDGModule.induction_deg with
  | zero => rw [map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | homog n u hu =>
    let z : ∀ _ : Fin 1, ((resolvedComplex k ht hxy K).toSemifree.toDGModule).Homog :=
      fun _ => ⟨n, u, hu⟩
    have h : ((singleResolution k ht hxy).map f).toLinearMap u = _ :=
      (congrArg (fun G : (ConnectionModule.single δ).obj (resolvedComplex k ht hxy K) ⟶
        (ConnectionModule.single δ).obj (resolvedComplex k ht hxy L) =>
          (G.1.1.maps (0 : Fin 1)).toFun z) (single_map_singleResolution ht hxy f)).trans
        ((ActionTuple.isConeMap_resolution ht hxy ((ActionTuple.single k A).map f)).maps
          (0 : Fin 1) z)
    refine (congrArg L'.fst h).trans ((map_add L'.fst _ _).trans ?_)
    refine (congrArg₂ (· + ·) (L'.fst_inl _) (L'.fst_inr _)).trans ((add_zero _).trans ?_)
    exact extension_map_single f 0 _

end SatakeTheory
