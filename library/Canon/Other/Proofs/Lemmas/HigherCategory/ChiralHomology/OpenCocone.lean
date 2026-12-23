import Canon.Other.Proofs.HigherCategory.FactorizationHomology.FactorizationExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.EquivalenceEdge

/-!
# The cocone of an open subset

A section over the discs and open subsets of a framed manifold which agrees with an algebra on
discs gives, at each open subset, a cocone under the diagram of the discs in it: its values on the
simplices ending at that open subset, pushed to one point.

## Main definitions

* `Canon.DiscsAndOpens.pushedValue`: the value of a section at a simplex, tensored together.
* `Canon.DiscAlgebra.openCocone`: the cocone at an open subset.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.of_openCocone`: such a section is the chiral homology
  on all open subsets as soon as these cocones are colimits and inert maps go to coCartesian edges.

See more: Lurie, *Higher algebra*, Section 3.1.2; Lurie, *On the classification of topological
field theories*, Section 4.1.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S : SymmetricMonoidalQuasicategory.{u}} {M : FramedSubmanifold n E}
  {U : TopologicalSpace.Opens M.carrier}

namespace DiscsAndOpens

/-- A map in the cone over the discs in an open subset forgets no disc. -/
theorem indexMap_ofConeHom_ne_none {X Y : Option SegalGamma} {l : ℕ}
    (f : DiscConeHom (M.restrictOpen U) X Y l) (i : Fin (index (ofConeObj U X)).card) :
    (indexMap (ofConeHom f)).toFun i ≠ none := by
  cases f with
  | discs f hf => exact hf i
  | embedding j => exact Option.some_ne_none _
  | apex => exact Option.some_ne_none _

/-- The pointed maps under a simplex over the discs in an open subset forget no point. -/
theorem chain_map_coneSimplex_ne_none {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) (t : (Δ[1] : SSet.{0}).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ⟶ j) (a : Fin _) :
    ((NerveSection.chain (toGamma M).toNerve (coneSimplex M U σ t)).map h).toFun a ≠ none :=
  indexMap_ofConeHom_ne_none _ a

/-- Restricting a simplex ending at an open subset restricts both of its parts. -/
theorem map_coneSimplex {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (discsOver (M.restrictOpen U)).obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    coneSimplex M U ((discsOver (M.restrictOpen U)).map g σ) ((Δ[1] : SSet.{0}).map g t) =
      (nerve M).map g (coneSimplex M U σ t) := by
  show (nerve M).map _ ((ofCone M U).app _ ((DiscCone.nerve (M.restrictOpen U)).map _ σ.1)) =
    (nerve M).map g ((nerve M).map _ ((ofCone M U).app _ σ.1))
  rw [NatTrans.naturality_apply (ofCone M U) (DiscCone.extendLast g.unop).op σ.1,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine congrArg (fun k ↦ (nerve M).map k _) (Quiver.Hom.unop_inj ?_)
  ext i : 3
  show (DiscCone.extendLast g.unop).toOrderHom
      (if SSet.stdSimplex.asOrderHom t (g.unop.toOrderHom i) = 0 then i.castSucc else Fin.last _) =
    if SSet.stdSimplex.asOrderHom t (g.unop.toOrderHom i) = 0 then
      (g.unop.toOrderHom i).castSucc else Fin.last _
  split_ifs
  · exact DiscCone.extendLast_castSucc g.unop i
  · exact DiscCone.extendLast_last g.unop

/-- A simplex all of whose vertices are families of discs lies among little discs. -/
theorem ofCone_eq_inclDiscs {m : SimplexCategoryᵒᵖ}
    (τ : (DiscCone.nerve (M.restrictOpen U)).obj m)
    (h : ∀ i, (DiscCone.vertexObj (m := m.unop.len) τ i).isSome) :
    (ofCone M U).app m τ = (inclDiscs M).app m (DiscCone.toLittleDiscs τ h) := by
  obtain ⟨o, f, _, _⟩ := τ
  obtain ⟨X, rfl⟩ : ∃ X : _ → SegalGamma,
      o = fun x ↦ ForgetEnrichment.of SSet.{0}
        (DiscCone.of (M := M.restrictOpen U) (some (X x))) :=
    ⟨fun x ↦ (ForgetEnrichment.to SSet.{0} (o x)).obj.get (h x.as.down), funext fun x ↦
      (congrArg (fun o' ↦ ForgetEnrichment.of SSet.{0} (DiscCone.of (M := M.restrictOpen U) o'))
        (Option.some_get (h x.as.down))).symm⟩
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  refine NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  show ofConeHom ((f x y).app L p) =
    DiscsAndOpensHom.discs ((DiscCone.discsPart _ _ _ _).app L ((f x y).app L p))
  generalize (f x y).app L p = q
  cases q
  rfl

/-- The value of a section at a simplex, tensored together over the last vertex. -/
noncomputable def pushedValue (H : NerveSection (toGamma M).toNerve S.diagram)
    {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m) : S.underlying.obj m :=
  (S.diagram.map (SegalGamma.sumMap _)).app m (H.app x)

/-- Along pointed maps forgetting no point, tensoring together commutes with restriction. -/
theorem pushedValue_map (H : NerveSection (toGamma M).toNerve S.diagram)
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (x : (nerve M).obj m)
    (hx : ∀ {i j : Fin (m.unop.len + 1)} (h : i ⟶ j) (a : Fin _),
      ((NerveSection.chain (toGamma M).toNerve x).map h).toFun a ≠ none) :
    pushedValue H ((nerve M).map g x) = S.underlying.map g (pushedValue H x) := by
  have e : SegalGamma.sumMap _ =
      NerveSection.lastHom (toGamma M).toNerve g x ≫ SegalGamma.sumMap _ :=
    (SegalGamma.comp_sumMap _ fun a h ↦ by
      rcases hb : (eqToHom (NerveSection.right_chain_map (toGamma M).toNerve g x)).toFun a
        with - | b
      · exact SegalGamma.eqToHom_ne_none _ a hb
      · change ((eqToHom (NerveSection.right_chain_map (toGamma M).toNerve g x)).toFun a).bind _ =
          none at h
        rw [hb] at h
        exact hx (homOfLE (Fin.le_last _)) b h).symm
  refine Eq.trans ?_ ((congrArg ((S.diagram.map (SegalGamma.sumMap _)).app m')
    (H.compat g x)).trans (NatTrans.naturality_apply (S.diagram.map (SegalGamma.sumMap _)) g _))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg S.diagram.map e).trans (S.diagram.map_comp _ _)) m') _

/-- At an open subset alone the pushed value is the value of the section. -/
theorem pushedValue_one (H : NerveSection (toGamma M).toNerve S.diagram)
    (U : TopologicalSpace.Opens M.carrier) :
    pushedValue H (m := op ⦋0⦌)
        ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U))) =
      H.app (m := op ⦋0⦌) ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U))) := by
  have h : SegalGamma.sumMap 1 = 𝟙 (SegalGamma.mk 1) :=
    SegalGamma.hom_ext fun i ↦ congrArg some (Subsingleton.elim (α := Fin 1) 0 i)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((congrArg S.diagram.map h).trans (S.diagram.map_id _)) _) _

end DiscsAndOpens

namespace DiscAlgebra

open DiscsAndOpens

variable {A : DiscAlgebra n S} {H : NerveSection (toGamma M).toNerve S.diagram}

/-- The simplices below the end `0` of the cocone are those of the algebra. -/
theorem pushedValue_coneSimplex_zero
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    {m : SimplexCategoryᵒᵖ} (σ : (discsOver (M.restrictOpen U)).obj m)
    (t : (Δ[1] : SSet.{0}).obj m) (ht : ∀ i, SSet.stdSimplex.asOrderHom t i = 0) :
    pushedValue H (coneSimplex M U σ t) =
      (A.discsDiagram (M.restrictOpen U)).app m ⟨σ⟩ := by
  have e : coneSimplex M U σ t =
      (inclDiscs M).app m ((discsOverForget (M.restrictOpen U)).app m σ).1 := by
    refine Eq.trans ?_ (ofCone_eq_inclDiscs _ (DiscCone.isSome_vertexObj_lastFace σ.2))
    show (nerve M).map _ _ = _
    rw [NatTrans.naturality_apply (ofCone M U) (DiscCone.lastFace m.unop).op σ.1]
    refine congrArg (fun k ↦ (nerve M).map k _) (congrArg Quiver.Hom.op ?_)
    ext i : 3
    exact if_pos (ht i)
  rw [e]
  exact congrArg ((S.diagram.map (SegalGamma.sumMap _)).app m) (hr _)

/-- The simplices below the end `1` of the cocone are degenerate at the open subset. -/
theorem pushedValue_coneSimplex_one {m : SimplexCategoryᵒᵖ}
    (σ : (discsOver (M.restrictOpen U)).obj m) (t : (Δ[1] : SSet.{0}).obj m)
    (ht : ∀ i, SSet.stdSimplex.asOrderHom t i ≠ 0) :
    pushedValue H (coneSimplex M U σ t) =
      S.underlying.map (SimplexCategory.const m.unop ⦋0⦌ 0).op
        (H.app (m := op ⦋0⦌)
          ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U)))) := by
  have last : (nerve M).map (SimplexCategory.const ⦋0⦌ _ (Fin.last (m.unop.len + 1))).op
      ((ofCone M U).app _ σ.1) =
      (ofOpens M).ofNerve.app (op ⦋0⦌) (ComposableArrows.mk₀ (OpenTuple.one U)) :=
    coherentNerve.vertex_ext
      (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0}
        (DiscsAndOpens.of (ofConeObj U o) : DiscsAndOpens M)) σ.2.1)
  have e : coneSimplex M U σ t = (nerve M).map (SimplexCategory.const m.unop ⦋0⦌ 0).op
      ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U))) := by
    rw [← last, ← Functor.map_comp_apply]
    refine congrArg (fun k ↦ (nerve M).map k _) (congrArg Quiver.Hom.op ?_)
    ext i : 3
    exact if_neg (ht i)
  rw [e]
  refine (pushedValue_map H _ _ fun {i j} h a ↦ ?_).trans
    (congrArg (S.underlying.map _) (pushedValue_one H U))
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  rw [Subsingleton.elim h (𝟙 i), CategoryTheory.Functor.map_id]
  exact Option.some_ne_none a

/-- The values over the discs in an open subset are natural. -/
theorem pushedValue_coneSimplex_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    (σ : (discsOver (M.restrictOpen U)).obj m) (t : (Δ[1] : SSet.{0}).obj m) :
    pushedValue H (coneSimplex M U ((discsOver (M.restrictOpen U)).map g σ)
        ((Δ[1] : SSet.{0}).map g t)) =
      S.underlying.map g (pushedValue H (coneSimplex M U σ t)) :=
  (congrArg (pushedValue H) (map_coneSimplex g σ t)).trans
    (pushedValue_map H g _ fun h a ↦ chain_map_coneSimplex_ne_none σ t h a)

/-- The cylinder of values over the discs in an open subset. -/
noncomputable def openCylinder (H : NerveSection (toGamma M).toNerve S.diagram)
    (U : TopologicalSpace.Opens M.carrier) :
    (SSet.uliftFunctor.{u, 0}.obj (discsOver (M.restrictOpen U)) ⊗ Δ[0]) ⊗ Δ[1] ⟶ S.underlying where
  app m := ↾fun p ↦ pushedValue H (coneSimplex M U p.1.1.down
    (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv p.2)))
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun p ↦ by
    obtain ⟨⟨⟨σ⟩, w⟩, t⟩ := p
    exact pushedValue_coneSimplex_map g σ
      (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv t))

/-- The cylinder is the diagram of the discs at the end `0`. -/
theorem openCylinder_zero
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ) :
    SSet.ι₀ ≫ openCylinder H U = fst _ _ ≫ A.discsDiagram (M.restrictOpen U) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  show pushedValue H (coneSimplex M U p.1.down _) =
    (A.discsDiagram (M.restrictOpen U)).app m p.1
  exact pushedValue_coneSimplex_zero hr p.1.down _ fun _ ↦ rfl

/-- The cylinder is constant at the open subset at the end `1`. -/
theorem openCylinder_one :
    SSet.ι₁ ≫ openCylinder H U = snd _ _ ≫ SSet.yonedaEquiv.symm
      (H.app (m := op ⦋0⦌)
        ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U)))) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  show pushedValue H (coneSimplex M U p.1.down _) =
    S.underlying.map (SSet.stdSimplex.objEquiv p.2).op _
  rw [pushedValue_coneSimplex_one p.1.down _ fun _ ↦ one_ne_zero]
  exact congrArg (fun k ↦ S.underlying.map (Quiver.Hom.op k) _) (Subsingleton.elim _ _)

/-- The cocone at an open subset of a section which agrees with the algebra on discs. -/
noncomputable def openCocone (A : DiscAlgebra n S)
    (H : NerveSection (toGamma M).toNerve S.diagram)
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    (U : TopologicalSpace.Opens M.carrier) :
    (SSet.coconeSpace_o (A.discsDiagram (M.restrictOpen U))) _⦋0⦌ where
  apex := H.app (m := op ⦋0⦌) ((ofOpens M).ofNerve.app _ (ComposableArrows.mk₀ (OpenTuple.one U)))
  hom := openCylinder H U
  hom_zero := openCylinder_zero hr
  hom_one := openCylinder_one

/-- A section which agrees with the algebra on discs, sends inert maps of open subsets to
coCartesian edges and has colimit cocones at open subsets is the chiral homology on all open
subsets. -/
theorem IsChiralHomologyExtension.of_openCocone
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      H.app ((inclDiscs M).app m σ) = A.toSection.app σ)
    (hi : ∀ e : ComposableArrows (OpenTuple M.carrier) 1, SegalGamma.IsInert e.hom.1 →
      (∀ i j, e.hom.1.toFun i = some j → e.left.member i = e.right.member j) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
          (H.app (m := op ⦋1⦌) ((ofOpens M).ofNerve.app _ e))))
    (hc : ∀ U, SSet.IsColimitCocone_o (A.openCocone H hr U)) :
    A.IsChiralHomologyExtension M H where
  restrict := hr
  inert := hi
  colimit U := ⟨A.openCocone H hr U, hc U, rfl, fun σ t _ ↦
    congrArg (fun t ↦ pushedValue H (coneSimplex M U σ t))
      ((congrArg SSet.stdSimplex.objEquiv.symm (Equiv.apply_symm_apply
        SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv t))).trans
          (Equiv.symm_apply_apply _ t))⟩

end DiscAlgebra

end Canon
