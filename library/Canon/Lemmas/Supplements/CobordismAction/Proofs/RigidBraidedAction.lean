import Canon.Lemmas.Bordism.Higher.FramedLoopComponents
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedTheories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SmallComponents
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SmallObjects
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SmallTheories

/-!
# The action of the rotations on rigid braided categories

The group `SO(3)` acts on the ∞-groupoid `Brd` of rigid braided monoidal (∞,1)-categories by
rotation of pictures.  This is the restriction of the action of `O(3)` that the cobordism hypothesis
gives on them as objects of a symmetric monoidal (∞,3)-category.

## Main results

* `Supplements.exists_areEquivalentOver_components`
* `Supplements.exists_areEquivalentOver_brd`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismGeneral.FirstVertex (firstObject)
open HigherBord HigherCat HigherFusion CobordismLurie CobordismLurie.AnyUniverse

noncomputable section

namespace Supplements

/-- **On each path component small categories suffice.**  If the categories of a class `K` are
objects of `E` over `D`, then those of a path component of `K` are, up to equivalence, those of a
small category `R` and objects of a small symmetric monoidal (∞,3)-category `Z` over `W`. -/
theorem AreObjectsOver.exists_small {E D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {π : E ⟶ D}
    {K : SSet.{1}} {i : K ⟶ nerve RigidBraided} {θ : K ⟶ (E.obj (1 : ℕ)).core}
    (hθ : AreObjectsOver π i θ) (c : SSet.π₀ K) :
    ∃ (R : Type) (_ : SmallCategory R) (r : R ⥤ RigidBraided) (l : liftSSet.{1} (nerve R) ⟶ K)
      (Z W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (ρ : Z ⟶ W) (g : liftGamma.{1} Z ⟶ E)
      (v : nerve R ⟶ (Z.obj (1 : ℕ)).core),
      (IsSymmetricMonoidalComplete Z ∧ HasDuals Z) ∧ (IsSymmetricMonoidalComplete W ∧ HasDuals W) ∧
      Set.range (SSet.mapπ₀ l) = {c} ∧ IsComponentEquivalence l ∧ l ≫ i = liftedNerveMap r ∧
      IsComponentEquivalence v ∧ liftSSet.map.{1} v ≫ coreMap g = l ≫ θ ∧
      AreEquivalent (Functor.uncurry.obj (firstObject R ⋙ r ⋙ EquivalenceCategory.forget _))
        (Functor.uncurry.obj (CategoryOfElements.map v ⋙
          twoEndomorphismFamilies (ρ.app (1 : ℕ)))) := by
  obtain ⟨k, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨R, _, r, c, ⟨e⟩, _, hr⟩ := exists_small_nerve (nerveEquiv (i.app _ k))
  have hi : IsComponentwiseMono i := isPathComponentInclusion_iff.1 hθ.isPathComponentInclusion
  have hk (x : (liftSSet.{1} (nerve R)) _⦋0⦌) :
      SSet.π₀.mk ((liftedNerveMap r).app _ x) = SSet.π₀.mk (i.app _ k) :=
    (mk_liftedNerveMap_eq r c x).trans ((SSet.π₀.sound (nerve.edgeMk e.hom)).trans
      (congrArg SSet.π₀.mk (nerveEquiv.symm_apply_apply _)))
  obtain ⟨l, hl⟩ := hi.exists_lift (liftedNerveMap r) fun x =>
    (hi.mem_range_of_π₀_mk_eq (hk x)).2 ⟨k, rfl⟩
  have hl' : IsComponentEquivalence l := isComponentEquivalence_iff_toMetComponents.2
    ((isWeakEquivalence_toMetComponents_comp_iff hi.isWeakEquivalence_toMetComponents).1
      (isComponentEquivalence_iff_toMetComponents.1 (hl ▸ hr)))
  have hlk (x) : SSet.mapπ₀ l x = SSet.π₀.mk k := by
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    refine hi.injective_mapπ₀ ?_
    rw [← SSet.mapπ₀_comp_apply, hl, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact hk x
  let o : firstObject R ⋙ r ≅ liftElements (nerve R) ⋙ CategoryOfElements.map l ⋙
      CategoryOfElements.map i ⋙ firstObject RigidBraided :=
    liftedFirstObject r ≪≫ eqToIso (congrArg (fun t => liftElements (nerve R) ⋙
      CategoryOfElements.map t ⋙ firstObject RigidBraided) hl.symm)
  obtain ⟨M, a, b, ha, hb⟩ := hθ.exists_equivalence
  obtain ⟨Z, W, ρ, g, v, hZ, hW, hdZ, hdW, hv, hv', hT⟩ := exists_small_objects hθ.source.1
    hθ.target.1 hθ.source.2 hθ.target.2 π (l ≫ θ)
    (isComponentEquivalence_iff_toMetComponents.2 ((isWeakEquivalence_toMetComponents_comp_iff
      (isComponentEquivalence_iff_toMetComponents.1 hθ.isComponentEquivalence)).2
        (isComponentEquivalence_iff_toMetComponents.1 hl')))
    (firstObject R ⋙ r ⋙ EquivalenceCategory.forget _)
    (M := liftElements (nerve R) ⋙ CategoryOfElements.map l ⋙ M)
    (Functor.whiskerRight o.hom liftedDiagram ≫
      Functor.whiskerLeft (liftElements (nerve R) ⋙ CategoryOfElements.map l) a)
    (fun x k => IsWeakEquivalence.comp (isWeakEquivalence_of_isIso
      ((liftedDiagram.map (o.hom.app x)).app k)) (ha _ k))
    (Functor.whiskerLeft (liftElements (nerve R) ⋙ CategoryOfElements.map l) b) fun _ => hb _
  exact ⟨R, _, r, l, Z, W, ρ, g, v, ⟨hZ, hdZ⟩, ⟨hW, hdW⟩,
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨SSet.π₀.mk (ULift.up (nerveEquiv.symm c)), hlk _⟩,
      fun _ ⟨x, hx⟩ => hx.symm.trans (hlk x)⟩, hl', hl, hv', hv, hT⟩

/-- **The rotations act on rigid braided categories as the cobordism hypothesis says.**  Let the
categories of a class `K` be objects of `E` over `D`: these are symmetric monoidal (∞,3)-categories
with duals, two categories are equivalent in `E` by their own equivalences, and each of them, seen
as a pointed (∞,3)-category with adjoints, is that of the 2-endomorphisms of its object over the
identity.  Let `A`, with `e` to the fully dualisable objects of `E`, carry the action of `O(3)` that
the cobordism hypothesis gives on them.

Then some path components `U` of `A`, with the restricted action of `SO(3)`, are equivalent to the
path components `B` of `Brd` that belong to `K`, as spaces with an action and over the objects of
`E`.  Here `f` takes each rigid braided category to its graphical calculus, and the map `t` to the
objects of `E` takes it to its object. -/
theorem exists_areEquivalentOver_components {E D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3}
    {π : E ⟶ D} {K : SSet.{1}} {i : K ⟶ nerve RigidBraided} {θ : K ⟶ (E.obj (1 : ℕ)).core}
    (hθ : AreObjectsOver π i θ)
    {A : Mod SSet.{1} (liftSSet.{1}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)))}
    {e : A.X ⟶ (fullyDualizableCore E hθ.source.1 : SSet.{1})}
    (h : IsFullyDualizableAction E hθ.source.1 A e) :
    ∃ (f : nerve RigidBraided ⟶ Brd) (U B : Mod SSet.{1} rotations)
      (j : U ⟶ (Mod.comap rotationsToOrthogonal).obj A)
      (b : B ⟶ @CategoryTheory.Mod.mk _ _ _ _ _ _ rotations _ Brd Brd.rotationAction)
      (w : K ⟶ B.X) (t : B.X ⟶ (E.obj (1 : ℕ)).core),
      IsWeakEquivalence f ∧
      (∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1)) ∧
      IsPathComponentInclusion j.hom ∧ IsPathComponentInclusion b.hom ∧ IsWeakEquivalence w ∧
      w ≫ b.hom = i ≫ f ∧ Nonempty (SSet.Homotopy (w ≫ t) θ) ∧
      AreEquivalentOver ⟨U, j.hom ≫ e ≫ (fullyDualizableCore E hθ.source.1).ι⟩ ⟨B, t⟩ := by
  obtain ⟨f, hf, hf', H⟩ := exists_map_brd_of_small
  have : SSet.KanComplex (E.obj (1 : ℕ)).core := hasKanLevels_of_complete hθ.source.1 _ _
  let M : Mod SSet.{1} rotations := @CategoryTheory.Mod.mk _ _ _ _ _ _ rotations _ Brd
    Brd.rotationAction
  have : SSet.KanComplex M.X := kanComplex_brd
  obtain ⟨P, q, Φ, s, hs, h₁, h₂⟩ := exists_map_of_components exists_edge_from_one_rotations
    (M := M) (F := (Mod.comap rotationsToOrthogonal).obj (framedTheoriesMod 3 E)) (κ := i ≫ f)
    (θ := θ) (ev := liftedEvalPoint 3 E) fun c => by
      obtain ⟨R, _, r, l, Z, W, ρ, g, v, ⟨hZ, hdZ⟩, ⟨hW, hdW⟩, hc, hl, hli, hv, hvg, hT⟩ :=
        hθ.exists_small c
      obtain ⟨Φ, hΦ, h⟩ := H hZ hW hdZ hdW ρ
      obtain ⟨s, hs, hs'⟩ := h R r v hT
      have : SSet.KanComplex (framedTheories Z) :=
        kanComplex_symmMonoidalFun_obj_of_hasKanLevels _ (hasKanLevels_of_complete hZ) _
      refine ⟨⟨liftSSet.{1} (framedTheories Z)⟩, theoriesMap g,
        { hom := Φ, isModHom := (isModHom_iff_smulApp rotations _ _ _).2 fun _ g x => hΦ g x },
        liftSSet.{1} (nerve R), l, liftSSet.map s,
        CobordismGeneral.Localisation.kanComplex_ulift.{1} (framedTheories Z), hc,
        isComponentEquivalence_iff_toMetComponents.1 hl, ?_, ?_, ?_⟩
      · exact isWeakEquivalence_toMetComponents_lift ((isWeakEquivalence_toMetComponents_comp_iff
          ((cobordism_hypothesis_framed_proved 3 Z hZ).2 hdZ).2.toMetComponents).1
            (isWeakEquivalence_toMetComponents_of_mk_eq hs
              (isComponentEquivalence_iff_toMetComponents.1 hv)))
      · rw [theoriesMap_evalPoint, ← hvg]
        exact HomotopyClass.mk_comp_congr_left ((homotopyClass_mk_map_eq_iff _ _).2 hs) (coreMap g)
      · rw [← Category.assoc, hli]
        exact hs'
  have hκ : IsWeakEquivalence (toMetComponents (i ≫ f)) :=
    (isWeakEquivalence_toMetComponents_comp_iff hf.toMetComponents).2
      (isPathComponentInclusion_iff.1 hθ.isPathComponentInclusion).isWeakEquivalence_toMetComponents
  obtain ⟨U, B, j, b, w, t, hj, hb, hw, hwb, ht, hU⟩ :=
    exists_areEquivalentOver_of_map exists_edge_from_one_rotations
      (h.2.2.comap rotationsToOrthogonal) (h.2.2.isWeakEquivalence_iff.1
        (isWeakEquivalence_liftedEvalPoint hθ.source.1 hθ.source.2)) hκ
      (isComponentEquivalence_iff_toMetComponents.1 hθ.isComponentEquivalence) q Φ hs h₁ h₂
  exact ⟨f, U, B, j, b, w, t, hf, hf', hj, hb, hw, hwb, ht, hU⟩

/-- **`Brd` with the action of the rotations** is equivalent, as a space with an action of `SO(3)`,
to the rigid braided categories as objects of `E` with the restriction of the action of `O(3)` that
the cobordism hypothesis gives, if all of them are objects of `E` over `D`. -/
theorem exists_areEquivalentOver_brd {E D : SegalGamma ⥤ NUpleSimplicialSpace.{1} 3} {π : E ⟶ D}
    {θ : nerve RigidBraided ⟶ (E.obj (1 : ℕ)).core} (hθ : AreObjectsOver π (𝟙 _) θ)
    {A : Mod SSet.{1} (liftSSet.{1}
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 3) ℝ)))}
    {e : A.X ⟶ (fullyDualizableCore E hθ.source.1 : SSet.{1})}
    (h : IsFullyDualizableAction E hθ.source.1 A e) :
    ∃ (f : nerve RigidBraided ⟶ Brd) (U : Mod SSet.{1} rotations)
      (j : U ⟶ (Mod.comap rotationsToOrthogonal).obj A) (t : Brd ⟶ (E.obj (1 : ℕ)).core),
      IsWeakEquivalence f ∧
      (∀ C, ∃ Γ : FramedPictureKanExtension C.diagram,
        Nonempty (Γ.G ≅ solidFramings.atVertex 0 1 ⋙ (f.app (op ⦋0⦌) (.mk₀ C)).1)) ∧
      IsPathComponentInclusion j.hom ∧ Nonempty (SSet.Homotopy (f ≫ t) θ) ∧
      AreEquivalentOver ⟨U, j.hom ≫ e ≫ (fullyDualizableCore E hθ.source.1).ι⟩
        ⟨@CategoryTheory.Mod.mk _ _ _ _ _ _ rotations _ Brd Brd.rotationAction, t⟩ := by
  obtain ⟨f, U, B, j, b, w, t, hf, hf', hj, hb, hw, hwb, ⟨ht⟩, hU⟩ :=
    exists_areEquivalentOver_components hθ h
  have hb' : IsComponentwiseMono b.hom := isPathComponentInclusion_iff.1 hb
  have hwf : w ≫ b.hom = f := hwb.trans (Category.id_comp f)
  obtain ⟨l, hl⟩ := hb'.exists_lift (𝟙 Brd) fun y => by
    obtain ⟨c, hc⟩ := hf.bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    refine (hb'.mem_range_of_π₀_mk_eq hc).1 ⟨w.app _ x, ?_⟩
    exact congrArg (fun g : nerve RigidBraided ⟶ Brd => g.app _ x) hwf
  have hl' : b.hom ≫ l = 𝟙 _ := hb'.eq_of_comp (by
    rw [Category.assoc, hl, Category.id_comp]
    exact Category.comp_id _)
  have : IsIso b.hom := ⟨l, hl', hl⟩
  refine ⟨f, U, j, l ≫ t, hf, hf', hj, ?_, .trans _ _ _ hU (.rel _ _ ⟨b, ?_, ?_⟩)⟩
  · have e : f ≫ l ≫ t = w ≫ t := by
      rw [← hwf, Category.assoc, reassoc_of% hl']
    exact ⟨e ▸ ht⟩
  · exact isWeakEquivalence_of_isIso b.hom
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) hl').trans (Category.id_comp t))

end Supplements

end
