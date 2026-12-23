import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Restriction
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollageBase
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.InertSection
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.UnitPointing
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.MappingSimplexFinalUlift
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.FibreNaturality

/-!
# Algebras over little discs from maps out of the collage

A map from the collage of partial grids and little discs into the opposite relative nerve is, on
little discs, a section, and an algebra if the arrows from partial grids over inert maps go to
coCartesian edges: over each point of the target an edge of discs is a side of a triangle whose
other sides are such arrows. The two levels of the collage over partial grids join this algebra to
the section on partial grids.

## Main results

* `Canon.DiscAlgebra.exists_restrictsTo_of_collageMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon

/-- A map to the opposite of `W` out of the coherent nerve of an opposite category, reversed. -/
noncomputable def coherentNerve.unrevMap {C : Type} [EnrichedCategory SSet.{0} C] {W : SSet.{u}}
    (U : SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} Cᵒᵖ)) ⟶ W.op) :
    SSet.uliftFunctor.{u, 0}.obj (SimplicialNerve (ForgetEnrichment SSet.{0} C)) ⟶ W where
  app m := ↾fun σ ↦ SSet.opObjEquiv (U.app m ⟨coherentNerve.reverse σ.down⟩)
  naturality m m' g := ConcreteCategory.hom_ext _ _ fun σ ↦ by
    let g' : m ⟶ m' := (SimplexCategory.rev.map g.unop).op
    have hg : SimplexCategory.rev.map g'.unop = g.unop := SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ (Fin.rev_rev _).trans
        (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
    have h := congrArg SSet.opObjEquiv
      (NatTrans.naturality_apply U g' ⟨coherentNerve.reverse σ.down⟩)
    rw [SSet.op_map, Equiv.apply_symm_apply, hg] at h
    refine Eq.trans ?_ h
    show SSet.opObjEquiv (U.app m' ⟨coherentNerve.reverse _⟩) = _
    refine congrArg (fun x ↦ SSet.opObjEquiv (U.app m' x)) (congrArg ULift.up ?_)
    have e := NatTrans.naturality_apply (coherentNerve.opIso C).inv g'
      (SSet.opObjEquiv.symm σ.down)
    rw [SSet.op_map, Equiv.apply_symm_apply, hg] at e
    exact e

/-- A vertex of a coherent nerve is that of its object. -/
theorem coherentNerve.eq_objVertexOf {C : Type} [EnrichedCategory SSet.{0} C]
    (x : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋0⦌)) :
    x = objVertexOf (ForgetEnrichment.to SSet.{0} (x.obj ⟨⟨0⟩⟩)) := by
  have ha : ∀ a : SimplicialThickening (ULift.{0} (Fin (⦋0⦌.len + 1))), a = ⟨⟨0⟩⟩ := fun a ↦ by
    obtain ⟨⟨a⟩⟩ := a
    rw [Subsingleton.elim (α := Fin 1) a 0]
  refine simplex_hext (fun a ↦ by rw [ha a]; rfl) fun a b L p ↦ ?_
  obtain rfl := ha a
  obtain rfl := ha b
  refine heq_of_eq (Eq.trans ?_ (congr_arg (fun F ↦ F.app L PUnit.unit) (x.map_id ⟨⟨0⟩⟩)))
  exact congrArg ((x.map _ _).app L) (CategoryTheory.Functor.ext
    (fun j ↦ SimplicialThickening.hom_ext _ _ _ _ fun t ↦ by
      obtain ⟨t⟩ := t
      rw [Subsingleton.elim (α := Fin 1) t 0]
      exact ⟨fun _ ↦ rfl, fun _ ↦ (p.obj j).left⟩)
    fun _ _ _ ↦ (subsingleton_pathHom _ _).elim _ _)

/-- A chain read backwards is read backwards in the coherent nerve. -/
theorem CoherentInclusion.reverse_ofNerve {C : Type} [EnrichedCategory SSet.{0} C] {D : Type}
    [Category.{0} D] (G : CoherentInclusion C D) {m : SimplexCategoryᵒᵖ}
    (c : ComposableArrows D m.unop.len) :
    coherentNerve.reverse (G.ofNerve.app m c) = G.op.ofNerve.app m (opChain c) :=
  coherentNerve.simplex_hext (fun _ ↦ rfl) fun _ _ _ _ ↦ HEq.rfl

/-- The projection of a reversed simplex is the chain read backwards. -/
theorem CoherentProjection.toNerve_reverse {C : Type} [EnrichedCategory SSet.{0} C] {D : Type}
    [SmallCategory D] (P : CoherentProjection C D) {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj m) :
    P.op.toNerve.app m (coherentNerve.reverse σ) = opChain (P.toNerve.app m σ) := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun i j f ↦ heq_of_eq ?_
  show (P.map ((σ.map _ _).app _ _)).op = (P.map ((σ.map _ _).app _ _)).op
  refine congrArg (fun c ↦ (P.map ((σ.map _ _).app (Opposite.op ⦋0⦌) c)).op)
    (ComposableArrows.ext₀ (SimplicialThickening.hom_ext _ _ _ _ fun t ↦ ?_))
  show t ∈ coherentNerve.revIndex '' ({⟨i⟩, ⟨j⟩} : Set _) ↔ t ∈ ({_, _} : Set _)
  rw [Set.image_pair, Set.pair_comm]
  rfl

theorem SegalGamma.isInert_id (X : SegalGamma) : SegalGamma.IsInert (𝟙 X) :=
  fun j ↦ ⟨j, rfl, fun _ h ↦ Option.some.inj h⟩

/-- Equivalence of sections depends only on their values. -/
theorem NerveSection.IsEquivalentTo.congr {I : Type} [SmallCategory I] {X : SSet.{0}}
    {p q : X ⟶ nerve I} {F : I ⥤ SSet.{u}} (e : p = q) {s : NerveSection p F}
    {s' : NerveSection q F}
    {t : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain p x).right).obj m}
    {t' : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), (F.obj (NerveSection.chain q x).right).obj m}
    (hs : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), s.app x ≍ s'.app x)
    (ht : ∀ {m : SimplexCategoryᵒᵖ} (x : X.obj m), t x ≍ t' x) (h : s.IsEquivalentTo t) :
    s'.IsEquivalentTo t' := by
  subst e
  obtain rfl : s = s' := NerveSection.ext (funext fun m ↦ funext fun x ↦ eq_of_heq (hs x))
  obtain rfl : @t = @t' := funext fun m ↦ funext fun x ↦ eq_of_heq (ht x)
  exact h

theorem SegalGamma.op_heq {m a b : SegalGamma} (h : a = b) {f : m ⟶ a} {g : m ⟶ b} (e : f ≍ g) :
    f.op ≍ g.op := by
  subst h
  rw [eq_of_heq e]

namespace PartialGrid

open RelativeExtension

variable {n : ℕ} {m : SegalGamma}

/-- Some arrow of little discs into the unit disc lies over each inert map to one point. -/
theorem exists_arrow_to_unitDisc {f : m ⟶ SegalGamma.mk 1} (hf : SegalGamma.IsInert f) :
    ∃ x : (gridSlice n m : SSet.{0}) _⦋0⦌,
      (x.1.2.obj 0).unop.size = SegalGamma.mk 1 ∧ pointedMap x 0 ≍ f := by
  let z : (LittleDiscs.homSpace n m (unitDisc n).size).obj (op ⦋0⦌) :=
    RectilinearFamily.whole n f hf 0
  let v := (toFibre (unitDisc n)).app _ z
  obtain ⟨y, hy⟩ := v.2
  exact ⟨v.1, congrArg (fun c : Fin 1 ⥤ (PartialGrid n)ᵒᵖ ↦ (c.obj 0).unop.size)
    (hy.symm.trans (yonedaEquiv_symm_app_eq_const _ y)), pointedMap_toFibre _ z 0⟩

/-- Composites of inert legs and inert maps of discs are inert legs. -/
theorem isInertLeg_δ_one {t : (collage n : SSet.{0}) _⦋2⦌}
    (h₂ : IsInertLeg ((collage n : SSet.{0}).δ 2 t))
    (hstar : (t.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 2).obj 2 =
      WithTerminal.star)
    (h₀ : SegalGamma.IsInert ((collageBase n).app _ ((collage n : SSet.{0}).δ 0 t) :
      ComposableArrows SegalGammaᵒᵖ 1).hom.unop) :
    IsInertLeg ((collage n : SSet.{0}).δ 1 t) := by
  refine ⟨h₂.1, hstar, ?_⟩
  have hi := h₂.2.2
  erw [NatTrans.naturality_apply (collageBase n)] at h₀ hi ⊢
  let c : ComposableArrows SegalGammaᵒᵖ 2 := (collageBase n).app _ t
  change SegalGamma.IsInert (c.map (homOfLE (by decide : (1 : Fin 3) ≤ 2))).unop at h₀
  change SegalGamma.IsInert (c.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).unop at hi
  show SegalGamma.IsInert (c.map (homOfLE (by decide : (0 : Fin 3) ≤ 2))).unop
  rw [show homOfLE (by decide : (0 : Fin 3) ≤ 2) = homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫
    homOfLE (by decide : (1 : Fin 3) ≤ 2) from rfl, c.map_comp]
  exact SegalGamma.IsInert.comp h₀ hi

end PartialGrid

namespace DiscAlgebra

open PartialGrid RelativeExtension RelativeJoin

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}
  (Φ : SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0}) ⟶ (relativeNerve S.diagram).op)

/-- The map on little discs of a map out of the collage. -/
noncomputable def collageDiscs :
    SSet.uliftFunctor.{u, 0}.obj (LittleDiscs.nerve n) ⟶ relativeNerve S.diagram :=
  coherentNerve.unrevMap (SSet.uliftFunctor.{u, 0}.map (discsIncl n) ≫ Φ)

variable (hΦ : Φ ≫ RelativeNerve.reversedBase S.diagram =
  SSet.uliftFunctor.{u, 0}.map (collageBase n))

include hΦ in
theorem opChain_base {k : SimplexCategoryᵒᵖ} (x : (collage n : SSet.{0}).obj k) :
    opChain (SSet.opObjEquiv (X := relativeNerve S.diagram) (Φ.app k ⟨x⟩)).base =
      (collageBase n).app k x :=
  congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ k) ⟨x⟩)

include hΦ in
theorem collageDiscs_base {k : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{u, 0}.obj (LittleDiscs.nerve n)).obj k) :
    ((collageDiscs Φ).app k x).base = NerveSection.chain (LittleDiscs.toGamma n) x.down := by
  have h := (opChain_base Φ hΦ ((discsIncl n).app k (coherentNerve.reverse x.down))).trans
    (CoherentProjection.toNerve_reverse (LittleDiscs.projection n) x.down)
  exact (reverseChain_opChain _).symm.trans ((congrArg reverseChain h).trans
      (reverseChain_opChain _))

/-- The section on little discs of a map out of the collage. -/
noncomputable def collageSection : NerveSection (LittleDiscs.toGamma n) S.diagram :=
  RelativeNerve.sectionEquiv.symm ⟨collageDiscs Φ, fun _ x ↦ collageDiscs_base Φ hΦ x⟩

variable (hleg : ∀ e, IsInertLeg e →
  RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Φ.app (op ⦋1⦌) ⟨e⟩)))

include hΦ hleg in
/-- Inert maps of discs go to coCartesian edges. -/
theorem isEquivalenceEdge_collageSection (e : (LittleDiscs.nerve n).obj (op ⦋1⦌))
    (he : SegalGamma.IsInert (NerveSection.chain (LittleDiscs.toGamma n) e).hom) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((collageSection Φ hΦ).app e)) := by
  have := fun X ↦ S.isQuasicategory X
  let ρ : (SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})) _⦋1⦌ :=
    ⟨(discsIncl n).app _ (coherentNerve.reverse e)⟩
  let Z : SegalGamma := LittleDiscs.vertexIndex e 1
  let P : (SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})) _⦋0⦌ → Prop :=
    fun v ↦ IsGrid v.down
  have hbase : (collageBase n).app _ ρ.down =
      opChain (NerveSection.chain (LittleDiscs.toGamma n) e) :=
    CoherentProjection.toNerve_reverse (LittleDiscs.projection n) e
  have hfirst : firstVertex ρ = discsPoint.{u} n Z := by
    refine (NatTrans.naturality_apply (SSet.uliftFunctor.{u, 0}.map (discsIncl n))
      (vertexMap (0 : Fin 2)).op ⟨coherentNerve.reverse e⟩).symm.trans ?_
    exact congrArg (fun y ↦ (⟨(discsIncl n).app _ y⟩ :
      (SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0})) _⦋0⦌))
        (coherentNerve.eq_objVertexOf _)
  let w : (relativeNerve S.diagram) _⦋1⦌ := (collageDiscs Φ).app _ ⟨e⟩
  show SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
    (RelativeNerve.lastValue w (Functor.congr_obj (collageDiscs_base Φ hΦ _) _)))
  refine S.isEquivalenceEdge_of_proj Z _ fun j ↦ ?_
  have hproj : SegalGamma.IsInert (SegalGamma.proj Z.card j) := fun i ↦
    ⟨j, by simp [SegalGamma.proj, Subsingleton.elim (α := Fin 1) i 0], fun i' hi' ↦ by
      by_contra hne
      simp [SegalGamma.proj, hne] at hi'⟩
  obtain ⟨x, hU, hx⟩ := exists_arrow_to_unitDisc (n := n) hproj
  obtain ⟨y, hy⟩ := SSet.exists_app_eq_of_rlp (rlp_toFirst P ρ)
    (⟨((fromGridSlice.{u} n Z).app _ ⟨x⟩).1, by
      rw [hfirst]
      exact ((fromGridSlice.{u} n Z).app _ ⟨x⟩).2⟩ :
      (overSimplex P (firstVertex ρ) : SSet.{u}) _⦋0⦌)
  let t : (collage n : SSet.{0}) _⦋2⦌ := y.1.down
  have key : ∀ {A A' B B' : SegalGammaᵒᵖ} (_ : A = A') (_ : B = B') (a : A ⟶ B) (a' : A' ⟶ B'),
      a ≍ a' → SegalGamma.IsInert a'.unop → SegalGamma.IsInert a.unop := by
    rintro A _ B _ rfl rfl a a' h h'
    rwa [eq_of_heq h]
  have ht₂ : (collage n : SSet.{0}).δ 2 t = joinSimplex n Z x := by
    refine Eq.trans (congrArg (fun g ↦ (collage n : SSet.{0}).map g t) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))))
      (congrArg (fun z ↦ z.1.down) hy)
    fin_cases i <;> rfl
  have ht₀ : (collage n : SSet.{0}).δ 0 t = ρ.down := by
    refine Eq.trans (congrArg (fun g ↦ (collage n : SSet.{0}).map g t) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))))
      (congrArg ULift.down y.2.1)
    fin_cases i <;> rfl
  have hleg₂ : IsInertLeg ((collage n : SSet.{0}).δ 2 t) := by
    rw [ht₂]
    refine ⟨isGrid_joinSimplex x 0, appendStar_obj_last x.1.2, ?_⟩
    show SegalGamma.IsInert ((gammaChain x).map (homOfLE (Fin.le_last _))).unop
    exact key ((gammaChain_castSucc x 0).trans (congrArg Opposite.op hU)) (gammaChain_last x) _
      (SegalGamma.proj Z.card j).op
      (((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm.trans
          (SegalGamma.op_heq hU hx)) hproj
  have hleg₁ : IsInertLeg ((collage n : SSet.{0}).δ 1 t) := by
    refine isInertLeg_δ_one hleg₂ ?_ ?_
    · exact congrArg (fun r : (collage n : SSet.{0}) _⦋1⦌ ↦
        (r.1.2 : ComposableArrows (WithTerminal (PartialGrid n)ᵒᵖ) 1).obj 1) ht₀
    · rw [ht₀, hbase]
      exact he
  let s : (relativeNerve S.diagram) _⦋2⦌ := SSet.opObjEquiv (Φ.app _ ⟨t⟩)
  have hface : ∀ i : Fin 3, (relativeNerve S.diagram).δ i.rev s =
      SSet.opObjEquiv (Φ.app _ ⟨(collage n : SSet.{0}).δ i t⟩) := fun i ↦ by
    refine Eq.trans ?_ (congrArg SSet.opObjEquiv
      (NatTrans.naturality_apply Φ (SimplexCategory.δ i).op ⟨t⟩)).symm
    rw [SSet.op_map, Equiv.apply_symm_apply]
    refine congrArg (fun g ↦ (relativeNerve S.diagram).map g s) (congrArg Quiver.Hom.op
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k ↦ ?_))))
    fin_cases i <;> fin_cases k <;> rfl
  have h₀ : RelativeNerve.IsCocartesianEdge ((relativeNerve S.diagram).δ (Fin.rev 2) s) := by
    rw [hface]
    exact hleg _ hleg₂
  have h₁ : RelativeNerve.IsCocartesianEdge ((relativeNerve S.diagram).δ (Fin.rev 1) s) := by
    rw [hface]
    exact hleg _ hleg₁
  have hw : (relativeNerve S.diagram).δ (Fin.rev 0) s = w := by
    rw [hface, ht₀]
    rfl
  have h := (isEquivalenceEdge_triangle _
    ((RelativeNerve.isCocartesianEdge_δ_zero_iff s).1 h₀)).2
      ((RelativeNerve.isCocartesianEdge_δ_one_iff s).1 h₁)
  rw [RelativeNerve.δ_two_triangle s] at h
  have hB : s.base = reverseChain ((collageBase n).app _ t) :=
    (reverseChain_opChain _).symm.trans (congrArg reverseChain (opChain_base Φ hΦ t))
  let c : ComposableArrows SegalGammaᵒᵖ 2 := (collageBase n).app _ t
  have hc : gammaChain x = (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor ⋙ c :=
    (congrArg ((collageBase n).app _) ht₂).symm.trans
      (NatTrans.naturality_apply (collageBase n) (SimplexCategory.δ (2 : Fin 3)).op t)
  have h₀' : c.obj 0 = Opposite.op (SegalGamma.mk 1) :=
    (Functor.congr_obj hc (0 : Fin 2)).symm.trans
      ((gammaChain_castSucc x 0).trans (congrArg Opposite.op hU))
  have h₁' : c.obj 1 = Opposite.op Z :=
    (Functor.congr_obj hc (1 : Fin 2)).symm.trans (gammaChain_last x)
  have unop_heq : ∀ {A A' B B' : SegalGammaᵒᵖ} (_ : A = A') (_ : B = B') (a : A ⟶ B)
      (a' : A' ⟶ B'), a ≍ a' → a.unop ≍ a'.unop := by
    rintro A _ B _ rfl rfl a a' h
    rw [eq_of_heq h]
  have h₁₂ : s.base.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≍ SegalGamma.proj Z.card j := by
    rw [Functor.congr_hom hB]
    refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
    show (c.map (homOfLE (by decide : (0 : Fin 3) ≤ 1))).unop ≍ _
    refine unop_heq h₀' h₁' _ (SegalGamma.proj Z.card j).op ?_
    refine (Functor.hcongr_hom hc (homOfLE (Fin.le_last (Fin.castSucc (0 : Fin 1))))).symm.trans ?_
    exact ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm.trans (SegalGamma.op_heq hU hx)
  have : ∀ {c d : SegalGamma} (hc : s.base.obj 1 = c) (hd : s.base.obj 2 = d) (ψ : c ⟶ d)
      (hw' : w.base.obj (Fin.last 1) = c),
      s.base.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) ≍ ψ →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map ψ).app _
          (RelativeNerve.lastValue w hw'))) := by
    rintro _ _ rfl rfl ψ hw' h'
    obtain rfl := eq_of_heq h'
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h
    refine congrArg ((S.diagram.map _).app _) ?_
    rw [RelativeNerve.lastValue_congr hw.symm hw' rfl]
    show _ = (S.diagram.map (𝟙 _)).app _ _
    rw [CategoryTheory.Functor.map_id]
    refine ((S.diagram.obj (s.base.obj 1)).map_id_apply _ (s.fibre 1)).symm.trans ?_
    exact congrArg (fun g ↦ (S.diagram.obj (s.base.obj 1)).map g (s.fibre 1))
      (congrArg Quiver.Hom.op (show 𝟙 ⦋1⦌ =
        RelativeNerve.initialRestrict (SimplexCategory.δ (2 : Fin 3)) 1 from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun i ↦ by fin_cases i <;> rfl))))
  exact this ((Functor.congr_obj hB 1).trans (congrArg Opposite.unop h₁'))
    ((Functor.congr_obj hB 2).trans (congrArg Opposite.unop h₀')) _ _ h₁₂

/-- The grids of discs in little discs through partial grids. -/
theorem ofGrid_toLittleDiscs {k : SimplexCategoryᵒᵖ}
    (c : ComposableArrows (GridDiscs n) k.unop.len) :
    (PartialGrid.toLittleDiscs n).ofNerve.app k (c ⋙ ofGrid n) =
      (GridDiscs.toLittleDiscs n).ofNerve.app k c := by
  refine coherentNerve.simplex_hext (fun _ ↦ rfl) fun _ _ L p ↦ ?_
  exact heq_of_eq (family_ofGrid (c.map (homOfLE (CoherentInclusion.down_le (p.obj 0)))) L.unop.len)

/-- The little discs of partial grids lie over their occupied cells. -/
theorem ofNerve_toGamma :
    (PartialGrid.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n = nerveMap (occupied n) :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
    CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Partial grids at two levels, reversed: little discs at the start and grids at the end. -/
def reverseLevels (n : ℕ) :
    (PartialGrid n × Fin 2)ᵒᵖ ⥤ (PartialGrid n)ᵒᵖ × Fin 2 where
  obj x := (Opposite.op x.unop.1, x.unop.2.rev)
  map f := (f.unop.1.op, homOfLE (Fin.rev_le_rev.2 f.unop.2.le))
  map_id _ := Prod.ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := Prod.ext rfl (Subsingleton.elim _ _)

/-- Chains in a category at times in the interval. -/
def withTimes (D : Type) [SmallCategory D] :
    nerve D ⊗ (Δ[1] : SSet.{0}) ⟶ nerve (D × Fin 2) where
  app k := ↾fun z ↦ Functor.prod' (z.1 : ComposableArrows D k.unop.len)
    (SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor
  naturality _ _ _ := rfl

/-- The map on partial grids over the interval of a map out of the collage. -/
noncomputable def collageCylinder :
    SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n × Fin 2)) ⟶ relativeNerve S.diagram :=
  Canon.unrevMap
    (SSet.uliftFunctor.{u, 0}.map (nerveMap (reverseLevels n) ≫ levelsIncl n) ≫ Φ)

include hΦ in
theorem collageCylinder_baseNerve : collageCylinder Φ ≫ RelativeNerve.baseNerve S.diagram =
    SSet.uliftFunctor.{u, 0}.map
      (nerveMap (CategoryTheory.Prod.fst _ _ ⋙ occupied n)) := by
  refine RelativeNerve.unrevMap_baseNerve _ _ ?_
  rw [Category.assoc, hΦ, ← Functor.map_comp, Category.assoc, levelsIncl_collageBase]
  rfl

include hΦ in
theorem collageCylinder_base {k : SimplexCategoryᵒᵖ}
    (x : (nerve (PartialGrid n × Fin 2)).obj k) :
    ((collageCylinder Φ).app k ⟨x⟩).base =
      (x : ComposableArrows (PartialGrid n × Fin 2) k.unop.len) ⋙
        CategoryTheory.Prod.fst _ _ ⋙ occupied n := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (collageCylinder_baseNerve Φ hΦ) k) (⟨x⟩ : ULift.{u} _)
  exact congrArg ULift.down h

/-- The section on partial grids over the interval of a map out of the collage. -/
noncomputable def collageHomotopy :
    NerveSection (fst (nerve (PartialGrid n)) (Δ[1] : SSet.{0}) ≫ nerveMap (occupied n))
      S.diagram :=
  RelativeNerve.sectionEquiv.symm
    ⟨SSet.uliftFunctor.{u, 0}.map (withTimes (PartialGrid n)) ≫ collageCylinder Φ, fun k x ↦
      collageCylinder_base Φ hΦ ((withTimes (PartialGrid n)).app k x.down)⟩

/-- At the start the cylinder is the map on little discs. -/
theorem levelsIncl_start {k : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj k) :
    (levelsIncl n).app k (opChain (C := PartialGrid n × Fin 2)
      ((withTimes (PartialGrid n)).app k (c, SSet.stdSimplex.const 1 0 k)) ⋙ reverseLevels n) =
      (discsIncl n).app k (coherentNerve.reverse ((toLittleDiscs n).ofNerve.app k c)) := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact ((PartialGrid.toLittleDiscs n).reverse_ofNerve
      (c : ComposableArrows (PartialGrid n) k.unop.len)).symm
  · exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      WithTerminal.starTerminal.hom_ext _ _

/-- At the end the cylinder is the map on partial grids. -/
theorem levelsIncl_end {k : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj k) :
    (levelsIncl n).app k (opChain (C := PartialGrid n × Fin 2)
      ((withTimes (PartialGrid n)).app k (c, SSet.stdSimplex.const 1 1 k)) ⋙ reverseLevels n) =
      (gridsIncl n).app k (opChain (c : ComposableArrows (PartialGrid n) k.unop.len)) := by
  refine Subtype.ext (Prod.ext rfl (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ f ↦ ?_))
  exact heq_of_eq (Category.comp_id _)

variable (B : NerveSection (nerveMap (occupied n)) S.diagram)
  (hgrids : SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φ =
    revMap (RelativeNerve.sectionEquiv B).1)

include hΦ hgrids in
theorem collageHomotopy_end {k : SimplexCategoryᵒᵖ} (c : (nerve (PartialGrid n)).obj k) :
    (collageHomotopy Φ hΦ).app (m := k) (c, SSet.stdSimplex.const 1 1 k) = B.app c := by
  refine Eq.trans ?_
    (congrArg (fun s ↦ s.app c) (RelativeNerve.sectionEquiv.symm_apply_apply B))
  refine RelativeNerve.lastValue_congr ?_ _ _
  show SSet.opObjEquiv (Φ.app k ⟨(levelsIncl n).app k _⟩) = _
  refine (congrArg (fun y ↦ SSet.opObjEquiv (Φ.app k ⟨y⟩)) (levelsIncl_end c)).trans ?_
  refine (congrArg SSet.opObjEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hgrids k)
    ⟨opChain (c : ComposableArrows (PartialGrid n) k.unop.len)⟩)).trans ?_
  refine (Equiv.apply_symm_apply _ _).trans ?_
  exact congrArg (fun y ↦ (RelativeNerve.sectionEquiv B).1.app k ⟨y⟩)
    (reverseChain_opChain (c : ComposableArrows (PartialGrid n) k.unop.len))

include hΦ hleg in
theorem isEquivalenceEdge_collageHomotopy (X : (nerve (PartialGrid n)) _⦋0⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((collageHomotopy Φ hΦ).app (m := op ⦋1⦌)
      ((nerve (PartialGrid n)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op X,
        SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) := by
  let z : (nerve ((PartialGrid n)ᵒᵖ × Fin 2)) _⦋1⦌ := opChain (C := PartialGrid n × Fin 2)
    ((withTimes (PartialGrid n)).app _ (((nerve (PartialGrid n)).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op X), SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) ⋙
        reverseLevels n
  refine (RelativeNerve.isCocartesianEdge_iff_lastValue _ _).1
    (hleg ((levelsIncl n).app _ z) ⟨fun h ↦ (nomatch (show WithTerminal.of
      (Opposite.op ((X : ComposableArrows (PartialGrid n) 0).obj 0)) = WithTerminal.star from h)),
      rfl, ?_⟩)
  erw [ConcreteCategory.congr_hom (NatTrans.congr_app (levelsIncl_collageBase n) (op ⦋1⦌)) z]
  let X' : ComposableArrows (PartialGrid n) 0 := X
  have key : ∀ {i j : Fin 1} (f : i ⟶ j),
      SegalGamma.IsInert ((occupied n).map (X'.map f)) := fun {i j} f ↦ by
    obtain rfl := Subsingleton.elim i j
    rw [Subsingleton.elim f (𝟙 i), X'.map_id, CategoryTheory.Functor.map_id]
    exact SegalGamma.isInert_id _
  exact key _

include hΦ hleg hgrids in
/-- **A map out of the collage gives an algebra over little discs restricting to the algebra
which its section on partial grids extends.** -/
theorem exists_restrictsTo_of_collageMap (A : EnAlgebra ((S.gridDiagram n).obj (SegalGamma.mk 1)))
    (hres : (B.pullback (nerveMap (ofGrid n))).IsEquivalentTo fun {k} c ↦
      (S.diagram.map (SegalGamma.oneSmash _)).app k
        (A.1.app (m := k) (c ⋙ GridDiscs.toBase n))) :
    ∃ D : DiscAlgebra n S, D.RestrictsTo A := by
  refine ⟨⟨collageSection Φ hΦ, isEquivalenceEdge_collageSection Φ hΦ hleg⟩, ?_⟩
  let H := collageHomotopy Φ hΦ
  let D₀ := H.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hDB : D₀.IsEquivalentTo B.app :=
    ⟨H, fun _ ↦ rfl, fun c ↦ collageHomotopy_end Φ hΦ B hgrids c,
      fun X ↦ isEquivalenceEdge_collageHomotopy Φ hΦ hleg X⟩
  have hG := NerveSection.IsEquivalentTo.trans S.isQuasicategory
    (t := B.pullback (nerveMap (ofGrid n))) (hDB.pullback (nerveMap (ofGrid n))) hres
  have hbase : nerveMap (ofGrid n) ≫ nerveMap (occupied n) =
      (GridDiscs.toLittleDiscs n).ofNerve ≫ LittleDiscs.toGamma n := by
    refine (congrArg (nerveMap (ofGrid n) ≫ ·) ofNerve_toGamma.symm).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ LittleDiscs.toGamma n)
      (SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ofGrid_toLittleDiscs c)
  show ((collageSection Φ hΦ).pullback (GridDiscs.toLittleDiscs n).ofNerve).IsEquivalentTo _
  refine hG.congr hbase (fun {k} c ↦ ?_) fun c ↦ HEq.rfl
  have hy : (levelsIncl n).app k (opChain (C := PartialGrid n × Fin 2)
      ((withTimes (PartialGrid n)).app k ((nerveMap (ofGrid n)).app k c,
        SSet.stdSimplex.const 1 0 k)) ⋙ reverseLevels n) =
      (discsIncl n).app k (coherentNerve.reverse ((GridDiscs.toLittleDiscs n).ofNerve.app k c)) :=
    (levelsIncl_start ((nerveMap (ofGrid n)).app k c)).trans
      (congrArg (fun y ↦ (discsIncl n).app k (coherentNerve.reverse y)) (ofGrid_toLittleDiscs c))
  exact heq_of_eq (RelativeNerve.lastValue_congr
    (congrArg (fun y ↦ SSet.opObjEquiv (Φ.app k ⟨y⟩)) hy) _ _)

end DiscAlgebra

end Canon
