import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.CoherentPrecompSlice
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOverColimit
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalArrow
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.SliceFamily
import Canon.Lemmas.SSet.UliftUniverse

/-!
# A strict cocone that corepresents the cocones is a colimit

Let `C` be a simplicial category with Kan mapping objects and `U` a strict cocone with apex `a`
under a diagram in its coherent nerve. If for every object `b` the maps from `a` to `b` give a weak
equivalence to the cocones with vertex `b`, then the cylinder of `U` is a colimit cocone. For the
diagram of shape a point this holds when `U` consists of identities.

See more: Lurie, *Higher topos theory*, Theorem 4.2.4.1.

## Main definitions and results

* `SatakeTheory.AnimatedEquivalence.postcompFibre U b`: the maps from `a` to `b`, as cocones.
* `SatakeTheory.AnimatedEquivalence.isColimitCocone_cylinder`: the criterion.
* `SatakeTheory.AnimatedEquivalence.isWeakEquivalence_postcompFibre_point`: the point.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  InfinityCat CoherentNerve FurtherTheory.AnimatedEquivalence
open CartesianMonoidalCategory (fst snd lift)

namespace SatakeTheory.AnimatedEquivalence

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The family of edges of the coherent nerve given by the maps from `a` to `b`. -/
noncomputable def homCylinder (a b : C) : liftedHom a b ⊗ Δ[1] ⟶ SimplicialNerve C :=
  BottomAction.nerveMap (fst (liftedHom a b) Δ[1])
    (isConstantAtZero_const b (snd (liftedHom a b) Δ[1]))

theorem ι₀_homCylinder (a b : C) : ι₀ ≫ homCylinder a b = SSet.const (vertexOf a) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    BottomAction.nerveMap_app_of_zero _ (isConstantAtZero_const b (snd (liftedHom a b) Δ[1]))
      ((ι₀ : liftedHom a b ⟶ _).app d x) fun _ => rfl

theorem ι₁_homCylinder (a b : C) : ι₁ ≫ homCylinder a b = SSet.const (vertexOf b) :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    BottomAction.nerveMap_app_of_one _ (isConstantAtZero_const b (snd (liftedHom a b) Δ[1]))
      ((ι₁ : liftedHom a b ⟶ _).app d x) fun _ => rfl

/-- The maps from `a` to `b`, as cocones under the point at `a` with vertex `b`. -/
noncomputable def sliceUnit (a b : C) : liftedHom a b ⟶
    sliceOver (SSet.const (vertexOf b) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)
      (SSet.const (vertexOf a) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) :=
  sliceOver.hom (snd Δ[0] (liftedHom a b) ▷ Δ[1] ≫ homCylinder a b)
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [ι₀_comp_assoc, ι₀_homCylinder, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, ι₁_homCylinder, comp_const, comp_const, comp_const])

/-- The maps from `a` to `b` are the cocones under the point at `a`. -/
theorem isWeakEquivalence_sliceUnit [∀ X Y : C, KanComplex (sHom X Y)] (a b : C) :
    HigherCat.IsWeakEquivalence (sliceUnit a b) := by
  obtain ⟨ν, hν, hw⟩ := exists_mappingUnit a b
  have hi := isIso_mapSpaceSlice (i := 𝟙 (SimplicialNerve C)) (SSet.isFullInclusion_id _)
    (vertexOf a) (vertexOf b)
  have e : ν ≫ mapSpaceSlice (𝟙 (SimplicialNerve C)) (vertexOf a) (vertexOf b) =
      sliceUnit a b := by
    refine (sliceOver.comp_hom _ _ _ _ _).trans (sliceOver_hom_congr ?_)
    rw [Category.comp_id, ← comp_whiskerRight_assoc,
      CartesianMonoidalCategory.whiskerLeft_snd, comp_whiskerRight_assoc, homCylinder, ← hν]
    rfl
  exact e ▸ hw.comp (@HigherCat.isWeakEquivalence_of_isIso _ _ _ hi)

/-- The greatest elements of a chain cut at a marking, read in the upper part. -/
theorem lastIndex_cut {J : Type v} [LinearOrder J] [Finite J] (t : J →o Fin 2) {i j : J}
    (hi : t i = 0) {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    Chains.lastIndex (Chains.cut t hi s) = BottomAction.lastZeros t hi s := by
  refine OrderHom.ext _ _ (funext fun k => (Chains.isGreatest_lastIndex _ k).unique ?_)
  obtain ⟨h₁, h₂⟩ := BottomAction.isGreatest_lastZero t hi (s.obj k)
  refine ⟨Or.inl ⟨_, h₁, rfl⟩, ?_⟩
  rintro x (⟨y, hy, hyx⟩ | hx)
  · obtain rfl : y = x := WithTop.coe_injective hyx
    exact h₂ hy
  · exact absurd hx WithTop.coe_ne_top

variable {K : SSet.{v}} {p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C} {a : C}

/-- The maps out of the apex of a strict cocone, as cocones with their target as vertex. -/
noncomputable def postcompFibre (U : StrictCocone p a) (b : C) : liftedHom a b ⟶
    sliceOver (SSet.const (vertexOf b) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) p :=
  pullback.lift (U.postcompSlice b) (stdSimplex.isTerminalObj₀.from _)
    (by rw [StrictCocone.postcompSlice_forget, comp_const])

/-- The cylinder of a simplex of maps, glued to the strict cocone. -/
theorem precompCylinder_homCylinder (U : StrictCocone p a) {b : C} {m : SimplexCategory}
    (f : (liftedHom a b).obj (op m))
    (hG : ι₀ ≫ ((Δ[0] : SSet.{max u v}) ◁ (yonedaEquiv (n := m)).symm f) ▷ Δ[1] ≫
      snd Δ[0] (liftedHom a b) ▷ Δ[1] ≫ homCylinder a b = fst _ _ ≫ SSet.const (vertexOf a)) :
    U.precompCylinder hG = StrictCocone.prismCylinder (U.postcompPrism f.down) := by
  refine congrArg (StrictCocone.lowerPrism K m ▷ Δ[1] ≫
    StrictCocone.lowerCylinder (K ⊗ stdSimplex.obj m) ≫ ·) ?_
  let q : SSet.uliftFunctor.{u, v}.obj ((K ⊗ stdSimplex.{v}.obj m) ⊗ Δ[1]) ⟶
      liftedHom a b ⊗ Δ[1] :=
    StrictCocone.pointPrism K m ≫ (snd _ _ ▷ Δ[1]) ≫ (yonedaEquiv (n := m)).symm f ▷ Δ[1]
  have e : StrictCocone.pointPrism K m ≫
      ((Δ[0] : SSet.{max u v}) ◁ (yonedaEquiv (n := m)).symm f) ▷ Δ[1] ≫
        snd Δ[0] (liftedHom a b) ▷ Δ[1] ≫ homCylinder a b = q ≫ homCylinder a b := rfl
  refine (StrictCocone.glue_eq_glue_postcomp _ _ (fst _ Δ[1] ≫ snd K (stdSimplex.obj m)) f.down
    (fun e' σ i j d s hi => ?_) fun e' σ i j d s hi hj => ?_).trans rfl
  · have hij := (thr.{v, v} (snd (K ⊗ stdSimplex.{v}.obj m) Δ[1]) σ).monotone
      (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
    rw [e]
    refine (BottomAction.functor_sigma _ _ i j hij s).trans ?_
    refine ((BottomTransfer.self a).sigma_bottomApp_one hi
      (le_antisymm (Fin.le_last _) (hi ▸ hij)) hij _ _).trans ?_
    exact vertexOf_sigma b _ _ (Chains.push
      (SimplexCategory.const e'.unop ⦋0⦌ 0).toOrderHom.uliftMap s)
  · have hij := (thr.{v, v} (snd (K ⊗ stdSimplex.{v}.obj m) Δ[1]) σ).monotone
      (SimplicialThickening.Path.le ((s : ComposableArrows _ _).obj 0))
    rw [e]
    refine (BottomAction.functor_sigma _ _ i j hij s).trans ?_
    refine ((BottomTransfer.self a).sigma_bottomApp_zero_one hi hj hij _ _).trans ?_
    refine congrArg (fun w => (⟨a, b, w⟩ : Σ A B : C, (sHom A B).obj d)) ?_
    dsimp only [BottomTransfer.self]
    refine (congrArg (sComp _) ((sCast_eq_of_sigma_eq _ _ rfl rfl _ (sId b d) (vertexOf_sigma b _ _
      (Chains.push (SimplexCategory.const e'.unop ⦋0⦌ 0).toOrderHom.uliftMap s))).trans rfl)).trans
        ?_
    refine (sComp_id _).trans ?_
    unfold StrictCocone.lastMap
    rw [lastIndex_cut]
    exact (Functor.map_comp_apply (sHom a b) _ _ f.down).symm.trans rfl

/-- Gluing to a strict cocone takes the maps out of the apex to their composites with it. -/
theorem sliceUnit_comp_precompSlice (U : StrictCocone p a) (b : C) :
    sliceUnit a b ≫ SSet.leftFibrations.onFibre U.precompSlice U.precompSlice_forget _ =
      postcompFibre U b := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, SSet.leftFibrations.onFibre_fst, postcompFibre, pullback.lift_fst,
    ← Category.assoc, sliceUnit, sliceOver.hom, pullback.lift_fst]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  exact altSlice.obj_ext (precompCylinder_homCylinder U f (by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_homCylinder, comp_const, comp_const, comp_const]))
    (comp_const _ _)

variable [∀ X Y : C, KanComplex (sHom X Y)]

/-- **A strict cocone is a colimit if the maps out of its apex are the cocones with their targets
as vertices.** -/
theorem isColimitCocone_cylinder (U : StrictCocone p a)
    (hU : ∀ b, HigherCat.IsWeakEquivalence (postcompFibre U b)) :
    IsColimitCocone U.cylinder (vertexOf a) := by
  have hWE : ∀ s, HigherCat.IsWeakEquivalence
      (SSet.leftFibrations.onFibre U.precompSlice U.precompSlice_forget s) := by
    intro s
    obtain ⟨b, rfl⟩ : ∃ b : C, s = SSet.const (vertexOf b) := by
      obtain ⟨b, hb⟩ := exists_eq_vertexOf (SSet.yonedaEquiv s)
      exact ⟨b, SSet.yonedaEquiv.injective (hb.trans (yonedaEquiv_const _).symm)⟩
    exact (isWeakEquivalence_sliceUnit a b).of_comp_left
      (sliceUnit_comp_precompSlice U b ▸ hU b)
  let pa : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (vertexOf a)
  let a₀ : (altSlice pa) _⦋0⦌ := altSlice.coconeVertexOf (p := pa) (SSet.const (vertexOf a))
    (vertexOf a) (comp_const _ _) (comp_const _ _)
  have key : U.precompSlice.app (op ⦋0⦌) a₀ =
      altSlice.coconeVertexOf U.cylinder (vertexOf a) U.ι₀_cylinder U.ι₁_cylinder :=
    altSlice.obj_ext rfl rfl
  have hi := (SSet.leftFibrations.isStronglyInitial_app_iff (altSlice.leftFibrations_forget pa)
    (altSlice.leftFibrations_forget _) U.precompSlice U.precompSlice_forget hWE a₀).2
      (HomInitial.isStronglyInitial_identity _)
  rw [key] at hi
  exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ U.ι₀_cylinder U.ι₁_cylinder).2 hi

/-- **The maps out of the apex of a strict cocone of identities on the point are its cocones.** -/
theorem isWeakEquivalence_postcompFibre_point
    {p : SSet.uliftFunctor.{u, v}.obj (Δ[0] : SSet.{v}) ⟶ SimplicialNerve C} (U : StrictCocone p a)
    (hp : p = SSet.const (vertexOf a))
    (hU : ∀ (e : SimplexCategoryᵒᵖ) (σ : (Δ[0] : SSet.{v}).obj e)
      (j : ULift.{v} (Fin (e.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d),
      (⟨_, U.app σ j s⟩ : Σ x : C, (sHom x a).obj d) = ⟨a, sId a d⟩) (b : C) :
    HigherCat.IsWeakEquivalence (postcompFibre U b) := by
  let i := (Ulift.simplexIso.{u, v} ⦋0⦌).hom
  have h : i ≫ (SSet.const (vertexOf a) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) = p :=
    (comp_const _ _).trans hp.symm
  have := sliceOver.isIso_restrict
    (π := (SSet.const (vertexOf b) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) i h
  suffices e : sliceUnit a b ≫ sliceOver.restrict _ i h = postcompFibre U b by
    rw [← e]
    exact (isWeakEquivalence_sliceUnit a b).comp (HigherCat.isWeakEquivalence_of_isIso _)
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  subst h
  rw [sliceUnit, sliceOver.hom_restrict, sliceOver.hom, pullback.lift_fst, postcompFibre,
    pullback.lift_fst]
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun f => ?_)
  refine altSlice.obj_ext ?_ (comp_const _ _)
  refine Eq.trans ?_ (precompCylinder_homCylinder U (m := n.unop) f (by
    rw [ι₀_comp_assoc, ι₀_comp_assoc, ι₀_homCylinder, comp_const, comp_const, comp_const]))
  refine Eq.trans ?_ (congrArg (fun g => StrictCocone.lowerPrism _ n.unop ▷ Δ[1] ≫
    StrictCocone.lowerCylinder ((Δ[0] : SSet.{v}) ⊗ _) ≫ g) (StrictCocone.glue_eq_self
      ((U.comap (fst (Δ[0] : SSet.{v}) (stdSimplex.obj n.unop))).comap (fst _ Δ[1]))
        (by simp only [comp_const]) (fun e σ => hU e _) _).symm)
  rfl

end SatakeTheory.AnimatedEquivalence
