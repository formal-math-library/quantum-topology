import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.RestrictBoxes
import Canon.Lemmas.Checks.FactorizationHomology.CubesAndDisks.Isofibration
import Canon.Lemmas.InfinityCat.CartesianBaseChange
import Canon.Lemmas.PointedMorita.BoxLabels
import Canon.Lemmas.PointedMorita.FamilyAlgebra
import Canon.Lemmas.PointedMorita.Proofs.AlignedLocalization

/-!
# The values of constructible algebras on families of cells

Let `ℝⁿ` be cut by hyperplanes perpendicular to the axes, and let an algebra of open subsets invert
the inclusions of boxes with the same labels.  Then its values on aligned families of boxes depend
on the families of cells only, and they form an algebra on the families of cells.

## Main results

* `FactorizationHomology.isInvertibleEdge_of_isIso_cells`: such an algebra inverts the maps of
  aligned families that are isomorphisms of families of cells.
* `FactorizationHomology.exists_isAlgebra_cells`: its values on aligned families of boxes are those
  of an algebra on the families of cells.
-/

universe u

open CategoryTheory Opposite SSet Simplicial TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {s : ∀ d, Fin (K d).len → ℝ}

/-- An isomorphism of families of cells is a bijection of the cells that keeps the labels. -/
theorem CellFamily.exists_equiv_of_isIso {p q : CellFamily.{u} K} (f : p ⟶ q) [IsIso f] :
    ∃ e : Fin p.card ≃ Fin q.card, (∀ a, f.1 a = some (e a)) ∧
      ∀ a d, p.lo a d = q.lo (e a) d ∧ p.hi a d = q.hi (e a) d := by
  have : IsIso (X := FinPtd.of p.card) (Y := FinPtd.of q.card) f.1 :=
    inferInstanceAs (IsIso ((index K).map f))
  obtain ⟨e, he⟩ := Checks.CubesAndDisks.exists_equiv_of_isIso (k := p.card) (l := q.card) f.1
  refine ⟨e, he, fun a d => ?_⟩
  have h := f.2.1 a _ (he a) d
  have h' := (inv f).2.1 (e a) a ((congrArg (Option.bind · (inv f).1) (he a)).symm.trans
    (congrFun (congrArg Subtype.val (IsIso.hom_inv_id f)) a)) d
  exact ⟨h'.1.antisymm h.1, h.2.antisymm h'.2⟩

section Values

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total}
  (hF : IsOperadMap (OpenFam.proj _) C.proj F) (hFs : InvertsSameLabels s F)

include hF hFs

/-- An algebra that inverts the inclusions of boxes with the same labels inverts the maps of aligned
families that are isomorphisms of families of cells. -/
theorem isInvertibleEdge_of_isIso_cells
    {e : (nerve (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory) _⦋1⦌}
    (he : nerveEdges ((MorphismProperty.isomorphisms _).inverseImage (cellsOfOpens s)) e) :
    C.total.IsInvertibleEdge
      ((nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F).app _ e) := by
  obtain ⟨U, V, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have : IsIso ((cellsOfOpens.{u} s).map f) := he
  obtain ⟨e, he, hl⟩ := CellFamily.exists_equiv_of_isIso ((cellsOfOpens.{u} s).map f)
  refine cast (congrArg (fun e => C.total.IsInvertibleEdge (F.app _ e))
    (InfinityCat.nerveMap_app_mk₁ (BoxTuple.opensWith BoxTuple.IsAligned).ι f).symm)
      ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_app_of_members hF f.hom e he fun a => ?_))
  have key {W W' : Opens (ULift.{u} (Fin n → ℝ))} (h : W ≤ W') {b c : RnBox n} (hb : b.openSet = W)
      (hc : c.openSet = W') (hbc : b.SameLabels s c) : IsInvertibleEdge (Edge.mk' (F.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) := by
    subst hb hc
    exact hFs h hbc
  exact key _ (U.property.choose_spec.1 a) (V.property.choose_spec.1 (e a)) (hl a)

omit hF hFs in
/-- Every family of cells is the family of cells of an aligned family of open boxes. -/
theorem essSurj_cellsOfOpens (hs : ∀ d, StrictMono (s d)) : (cellsOfOpens.{u} s).EssSurj := by
  have : (BoxTuple.toCellFamily.{u} s).EssSurj := ⟨fun p => by
    let y : (BoxTuple.IsAligned (n := n)).FullSubcategory :=
      ⟨.of (k := 0) Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
    obtain ⟨x, rfl, -⟩ := CellFamily.Realization.exists_lift hs (.ofAligned s y) (T := p)
      ⟨fun _ => none, nofun, nofun⟩
    exact ⟨_, ⟨(CellFamily.Realization.toAlignedCompIso s).app x⟩⟩⟩
  exact Functor.essSurj_comp _ _

omit hFs in
/-- A map on the families of cells whose values on aligned families are those of an algebra sends
the maps that only forget cells to coCartesian edges. -/
theorem isCoCartesianEdge_proj_of_cellsOfOpens (hs : ∀ d, StrictMono (s d))
    {N : nerve (CellFamily.{u} K) ⟶ C.total} (hN : AreNaturallyEquivalent
      (nerveMap (cellsOfOpens s) ≫ N) (nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F))
    (x : CellFamily.{u} K) {m : ℕ} (i : Fin m ↪ Fin x.card) :
    IsCoCartesianEdge C.proj ((nerve.edgeMk (x.proj i)).map N).edge := by
  have hi : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨U, ⟨u⟩⟩ := (essSurj_cellsOfOpens hs).mem_essImage x
  obtain ⟨e, he, -⟩ := CellFamily.exists_equiv_of_isIso u.hom
  have he' (b) : u.inv.1 b = some (e.symm b) := by
    have h : (u.hom.1 (e.symm b)).bind u.inv.1 = some (e.symm b) :=
      congrFun (congrArg Subtype.val u.hom_inv_id) (e.symm b)
    rwa [he, e.apply_symm_apply] at h
  let j : Fin m ↪ Fin U.obj.card := i.trans e.symm.toEmbedding
  let V : (BoxTuple.opensWith.{u} (BoxTuple.IsAligned (n := n))).FullSubcategory :=
    ⟨⟨m, fun b => U.obj.mem (j b)⟩, fun b => U.property.choose (j b),
      fun b => U.property.choose_spec.1 (j b), U.property.choose_spec.2.1.comp j.injective,
      fun b b' => U.property.choose_spec.2.2 (j b) (j b')⟩
  have hj (a b) : Function.partialInv j a = some b ↔ j b = a := j.injective.isPartialInv b a
  let r : U ⟶ V := ObjectProperty.homMk ⟨Function.partialInv j, fun a b h => by
    obtain rfl := (hj a b).1 h
    exact le_rfl, fun a a' b h h' hne => absurd (((hj a b).1 h).symm.trans ((hj a' b).1 h')) hne⟩
  let ι : V ⟶ U := ObjectProperty.homMk ⟨fun b => some (j b), fun b a h => by
    obtain rfl := Option.some_injective _ h
    exact le_rfl, fun b b' a h h' hne =>
      absurd (j.injective (Option.some_injective _ (h.trans h'.symm))) hne⟩
  have hr : IsCoCartesianEdge C.proj (F.app _ (ComposableArrows.mk₁ r.hom)) :=
    (hF.2 _ (OpenFam.isInertEdgeOver_of_keeps r.hom
      (fun b => ⟨j b, (hj _ b).2 rfl, fun a h => ((hj a b).1 h).symm⟩)
        fun a b h => congrArg U.obj.mem ((hj a b).1 h))).2
  have hNr : IsCoCartesianEdge C.proj (N.app _ (ComposableArrows.mk₁ ((cellsOfOpens s).map r))) :=
    cast (congrArg (fun e => IsCoCartesianEdge C.proj (N.app _ e))
      (InfinityCat.nerveMap_app_mk₁ _ _)) (IsCoCartesianEdge.of_areNaturallyEquivalent hi hN.symm
        (e := ComposableArrows.mk₁ r) (cast (congrArg (fun e => IsCoCartesianEdge C.proj
          (F.app _ e)) (InfinityCat.nerveMap_app_mk₁ _ _).symm) hr))
  let f : (cellsOfOpens s).obj V ⟶ x.restrict i := (cellsOfOpens s).map ι ≫ u.hom ≫ x.proj i
  let g : x.restrict i ⟶ (cellsOfOpens s).obj V := x.incl i ≫ u.inv ≫ (cellsOfOpens s).map r
  have hf : f.1 = some := funext fun b : Fin m =>
    (congrArg (Option.bind · (x.proj i).1) (he (j b))).trans
      ((x.proj_apply i _ b).2 (e.apply_symm_apply (i b)).symm)
  have hg : g.1 = some := funext fun b : Fin m =>
    (congrArg (Option.bind · (Function.partialInv j)) (he' (i b))).trans ((hj _ b).2 rfl)
  let w : (cellsOfOpens s).obj V ≅ x.restrict i :=
    { hom := f
      inv := g
      hom_inv_id := CellFamily.hom_ext (funext fun b =>
        (congrArg (Option.bind · g.1) (congrFun hf b)).trans (congrFun hg b))
      inv_hom_id := CellFamily.hom_ext (funext fun b =>
        (congrArg (Option.bind · f.1) (congrFun hg b)).trans (congrFun hf b)) }
  have hw : u.inv ≫ (cellsOfOpens s).map r ≫ w.hom = x.proj i :=
    CellFamily.hom_ext (funext fun b => (congrArg (Option.bind · _) (he' b)).trans
      (Option.ext fun c => (Eq.congr_left ((congrArg (Option.bind _) hf).trans
        (Option.bind_fun_some _))).trans ((hj _ c).trans (e.symm.injective.eq_iff.trans
          (x.proj_apply i b c).symm))))
  have hcomp {a b c : CellFamily.{u} K} (f : a ⟶ b) (g : b ⟶ c)
      (hf : IsCoCartesianEdge C.proj ((nerve.edgeMk f).map N).edge)
      (hg : IsCoCartesianEdge C.proj ((nerve.edgeMk g).map N).edge) :
      IsCoCartesianEdge C.proj ((nerve.edgeMk (f ≫ g)).map N).edge := by
    obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff f g _).2 rfl
    exact (t.map N).d₁ ▸ IsCoCartesianEdge.long_of_triangle hi (t.map N).simplex
      ((t.map N).d₂.symm ▸ hf) ((t.map N).d₀.symm ▸ hg)
  have hiso {a b : CellFamily.{u} K} (f : a ≅ b) :
      IsCoCartesianEdge C.proj ((nerve.edgeMk f.hom).map N).edge :=
    have := f.isIso_hom
    isCoCartesianEdge_of_isInvertibleEdge hi _ ((isInvertibleEdge_iff_edge _).1
      ((isInvertibleEdge_edgeMk_of_isIso f.hom).map N))
  exact hw ▸ hcomp _ _ (hiso u.symm) (hcomp _ _ hNr (hiso w))

/-- **The values on aligned families of boxes come from an algebra on the families of cells.** -/
theorem exists_isAlgebra_cells (hs : ∀ d, StrictMono (s d)) :
    ∃ N : nerve (CellFamily.{u} K) ⟶ C.total,
      (∀ T : ObjectProperty (CellFamily.{u} K), CellFamily.IsAlgebra C.proj (nerveMap T.ι ≫ N)) ∧
        AreNaturallyEquivalentOver C.proj (nerveMap (cellsOfOpens s) ≫ N)
          (nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F) := by
  have hq := C.isSymmetricMonoidal.isCoCartesianFibration
  have hi : InnerFibration C.proj := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨N, hNq, hN⟩ := exists_extension_over_of_isLocalizationAt
    (q := nerveMap (CellFamily.index K))
    (L' := nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ F) hq
    (isLocalizationAt_cellsOfOpens hs) (fun _ => isInvertibleEdge_of_isIso_cells hF hFs)
    ((congrArg (nerveMap (BoxTuple.opensWith BoxTuple.IsAligned).ι ≫ ·) hF.1.symm).trans
      (Category.assoc _ _ _).symm)
  refine ⟨N, fun T => ⟨(Category.assoc _ _ _).trans (congrArg (nerveMap T.ι ≫ ·) hNq),
    fun x m i h => ?_⟩, hN⟩
  exact cast (congrArg (fun e => IsCoCartesianEdge C.proj (N.app _ e))
    (InfinityCat.nerveMap_app_mk₁ T.ι _).symm) (isCoCartesianEdge_proj_of_cellsOfOpens hF hs
      hN.areNaturallyEquivalent x.obj i)

end Values

end FactorizationHomology
