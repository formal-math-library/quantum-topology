import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.SatakeTheory.GroundLinear.LinearOrbits
import Canon.Lemmas.SatakeTheory.GroundLinear.VectorHomology
import Canon.Models.SatakeTheory.GroundLinear.ConstantSheaves
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Linear functors keep the multiplication by scalars

Let `E` be a linear functor from modules over an algebra over a field to the sheaves on the point.
The homology in degree zero of its values is a functor on fibrant complexes.  It carries the
multiple `c f` of a chain map to the multiple by `c` of its value at `f`.

## Main results

* `SatakeTheory.IsGroundLinear.map_eq_smul`
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack Simplicial SSet
  MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory

/-- An isomorphism of dg modules is a quasi-isomorphism. -/
theorem quasiIsomorphisms_iso_hom {k : Type u} [CommRing k] {R : DGAlgCat.{u} k} {M N : DGModule R}
    (e : M ≅ N) : DGModule.quasiIsomorphisms R e.hom := fun n => by
  have h₁ : ∀ x, e.inv.toLinearMap (e.hom.toLinearMap x) = x := fun x =>
    congrArg (fun h : M ⟶ M => h.toLinearMap x) e.hom_inv_id
  have h₂ : ∀ y, e.hom.toLinearMap (e.inv.toLinearMap y) = y := fun y =>
    congrArg (fun h : N ⟶ N => h.toLinearMap y) e.inv_hom_id
  refine ⟨fun y hy => ⟨_, DGModule.map_mem_cycles e.inv hy, ?_⟩, fun x _ hx => ?_⟩
  · rw [h₂, sub_self]
    exact zero_mem _
  · rw [← h₁ x]
    exact DGModule.map_mem_boundaries e.inv hx

/-- The nerve of a constant functor, followed by a map. -/
theorem nerveMap_const_comp {J C : Type (u + 1)} [Category.{u} J] [Category.{u} C]
    {X : SSet.{u + 1}} (φ : nerve C ⟶ X) (M : C) :
    nerveMap ((Functor.const J).obj M) ≫ φ = SSet.const (φ.app _ (nerveEquiv.symm M)) :=
  (congrArg (· ≫ φ) (nerveMap_const M)).trans (const_comp _ _)

variable {k : Type u} [Field k] [CharZero k]

/-- A complex of modules over an algebra, as a complex of vector spaces and so as a sheaf on the
point: a linear functor. -/
theorem exists_isGroundLinear_vectorModule {A : Type u} [Ring A] [Algebra k A] :
    ∃ E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh (point k) : SSet.{u + 1}),
      IsGroundLinear E ∧ AreNaturallyEquivalent
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} A)).ι ⋙ vectorComplex k A) ≫
          semifreeModule (groundSemifree k))
        (derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫
          underlyingEvaluation (point k) (groundPoint k)) := by
  obtain ⟨V, -, hV⟩ := DeRhamLine.exists_complexesOnPoint (k := k)
  obtain ⟨E, hE, hc⟩ := exists_isGroundLinear_constant hV A (point k)
  rw [show toPoint (point k) = 𝟙 _ from by ext1; ext1; rfl, pullback_id, Category.comp_id] at hc
  have hm := DerivedGeometry.DeRhamLine.isCoCartesianFibration_modProj (k := k)
    (algebraVertex (groundSemifree k))
  have : InnerFibration (modProj ((dgPoints.algebra (point k)).app _ (groundPoint k))) := hm.1
  have h := CatTransfer.areNaturallyEquivalentOver_comp_right
    (evaluation (point k) (groundPoint k)) (evaluation_proj _ _) hc
  rw [Category.assoc, Category.assoc] at h
  have hV' := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap ((IsFibrantComplex
    (ModuleCat.{u} A)).ι ⋙ ActionTuple.single k A ⋙ ActionTuple.toComplexes k A)) hV
  have h' := CatTransfer.areNaturallyEquivalentOver_trans hm
    (CatTransfer.areNaturallyEquivalentOver_symm hm hV') h
  rw [← vectorComplex_semifreeSingle] at h'
  exact ⟨E, hE, areNaturallyEquivalent_of_fibre_ι h'⟩

attribute [local instance] groundModule in
/-- Each complex of vector spaces is equivalent to that beneath a fibrant complex. -/
theorem exists_isInvertibleEdge_vectorComplex (x : (moduleCategory (groundSemifree k)) _⦋0⦌) :
    ∃ (M : (IsFibrantComplex (ModuleCat.{u} k)).FullSubcategory)
      (e : SSet.Edge x (moduleObject _ ((vectorComplex k k).obj M.obj))), IsInvertibleEdge e := by
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject x
  obtain ⟨K, i, -⟩ := exists_total_iso P.toDGModule (groundScale P.toDGModule)
    (ActionTuple.groundScale_one _) (ActionTuple.groundScale_mul _)
    (fun b c => DGModule.hom_ext fun x => add_smul b c x) (fun c x => rfl)
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{u} (ModuleCat.{u} k)
  have : QuasiIso (η.app K) := (hη K).2
  exact ⟨R.obj K, _, isInvertibleEdge_chainMapEdge (R := groundSemifree k)
    ((DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_iso_hom i.symm)
      ((DGModule.quasiIsomorphisms _).comp_mem _ _ (quasiIsomorphisms_totalHom (η.app K))
        (quasiIsomorphisms_iso_hom (ActionEntry.underlyingIso (k := k) (.inr (R.obj K).obj)))))⟩

/-- Maps to the sheaves on the point are naturally equivalent if they are so after evaluation. -/
theorem areNaturallyEquivalent_of_comp_underlyingEvaluation {K : SSet.{u + 1}}
    {a b : K ⟶ (QCoh (point k) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (a ≫ underlyingEvaluation (point k) (groundPoint k))
      (b ≫ underlyingEvaluation (point k) (groundPoint k))) : AreNaturallyEquivalent a b := by
  have := quasicategory_dgAlgebra k
  have := innerFibration_fst (DGAlgebra k) InfinityCat.NFin.{u + 1}
  have : Quasicategory (DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (fst (DGAlgebra k) InfinityCat.NFin.{u + 1})
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have hp : IsCoCartesianFibration (qcohProj (point k)) := hq.isCoCartesianFibration_familiesProj
  have hm : IsCoCartesianFibration (vectProj k) := hq.of_isPullback (isPullback_mod _)
  have : InnerFibration (modProj ((dgPoints.algebra (point k)).app _ (groundPoint k))) := hm.1
  exact areNaturallyEquivalent_of_fibre_ι (CatTransfer.areNaturallyEquivalentOver_of_comp hp hm
    ((isVectAtGround hq).isEquivalenceOver hp hm (evaluation_proj _ _)) h.comp_fibre_ι)

open ActionTuple in
attribute [local instance] uliftCategory in
/-- **A linear functor keeps the multiplication by scalars**, on the homology of its values. -/
theorem IsGroundLinear.map_eq_smul {A : Type u} [Ring A] [Algebra k A]
    {E : derivedInfinityCategory (ModuleCat.{u} A) ⟶ (QCoh (point k) : SSet.{u + 1})}
    (hE : IsGroundLinear E) {F : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory ⥤
      ModuleCat.{u} (CommDGAlgCat.zeroHomology (groundAlgebra k))}
    (hF : nerveMap F = derivedOfFibrant (ModuleCat.{u} A) ≫ E ≫
      underlyingEvaluation (point k) (groundPoint k) ≫ moduleHomology (groundSemifree k))
    {M N : (IsFibrantComplex (ModuleCat.{u} A)).FullSubcategory} (f g : M ⟶ N) (c : k)
    (hg : ∀ n x, g.hom.f n x = algebraMap k A c • f.hom.f n x) :
    F.map g = algebraMap k (CommDGAlgCat.zeroHomology (groundAlgebra k)) c • F.map f := by
  let ev : (QCoh (point k) : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
    underlyingEvaluation (point k) (groundPoint k)
  let G : (QCoh (point k) : SSet.{u + 1}) ⟶ nerve (ModuleCat.{u} _) :=
    ev ≫ moduleHomology (groundSemifree k)
  obtain ⟨E₀, hE₀, hv⟩ := exists_isGroundLinear_vectorModule (k := k) (A := k)
  obtain ⟨M₀, e, he⟩ := exists_isInvertibleEdge_vectorComplex (ev.app _ (E.app _
    ((derivedOfFibrant (ModuleCat.{u} A)).app _ (nerveEquiv.symm M))))
  have h₁ : AreNaturallyEquivalent
      ((nerveMap ((Functor.const (ULift.{u + 1} (SingleObj k))).obj M) ≫
        derivedOfFibrant (ModuleCat.{u} A) ≫ E) ≫ ev)
      ((nerveMap ((Functor.const (ULift.{u + 1} (SingleObj k))).obj M₀) ≫
        derivedOfFibrant (ModuleCat.{u} k) ≫ E₀) ≫ ev) := by
    have h := hv.comp_left (nerveMap ((Functor.const (ULift.{u + 1} (SingleObj k))).obj M₀))
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, nerveMap_const_comp]
    have := quasicategory_moduleCategory (groundSemifree k)
    refine AreNaturallyEquivalent.trans (X := moduleCategory (groundSemifree k)) ?_ h
    rw [nerveMap_const_comp]
    have hx : moduleObject (groundSemifree k) ((vectorComplex k k).obj M₀.obj) =
        (nerveMap ((IsFibrantComplex (ModuleCat.{u} k)).ι ⋙ vectorComplex k k) ≫
          semifreeModule (groundSemifree k)).app (Opposite.op ⦋0⦌) (nerveEquiv.symm M₀) :=
      Subtype.ext (Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
        (ComposableArrows.ext₀ rfl)))
    exact (congrArg (fun y => AreNaturallyEquivalent (SSet.const _) (SSet.const y)) hx).mp
      (areNaturallyEquivalent_const_of_edge e he)
  let H := (IsFibrantComplex (ModuleCat.{u} k)).ι ⋙ vectorComplex k k ⋙
    semifreeHomology (groundSemifree k)
  have h₂ := (areNaturallyEquivalent_scalars hE hE₀ M M₀
    (areNaturallyEquivalent_of_comp_underlyingEvaluation h₁)).comp_right G
  have h₃ := (hv.comp_left (nerveMap (orbit (fibrantScalars (k := k) M₀)))).comp_right
    (moduleHomology (groundSemifree k))
  simp only [Category.assoc] at h₂ h₃
  rw [semifreeModule_moduleHomology] at h₃
  have h₄ : AreNaturallyEquivalent (nerveMap (orbit (fibrantScalars (k := k) M)) ≫ nerveMap F)
      (nerveMap (orbit (fibrantScalars (k := k) M₀)) ≫ nerveMap H) := by
    rw [hF]
    exact h₂.trans h₃.symm
  obtain ⟨θ⟩ := nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (A := orbit (fibrantScalars (k := k) M) ⋙ F) (A' := orbit (fibrantScalars (k := k) M₀) ⋙ H) h₄
  let s : ULift.{u + 1} (SingleObj k) := ⟨SingleObj.star k⟩
  have hH : H.map (fibrantScalars M₀ c) = groundScalars k c • 𝟙 (H.obj M₀) :=
    (congrArg (semifreeHomology (groundSemifree k)).map (vectorComplex_complexScalars c)).trans
      (ModuleCat.hom_ext (LinearMap.ext (semifreeHomology_groundScale _ c)))
  have key : ∀ {X Y : ModuleCat.{u} (CommDGAlgCat.zeroHomology (groundAlgebra k))} (φ : X ≅ Y)
      {a : X ⟶ X} {b : Y ⟶ Y}, a ≫ φ.hom = φ.hom ≫ b → b = groundScalars k c • 𝟙 Y →
        a = groundScalars k c • 𝟙 X := by
    rintro X Y φ a _ h rfl
    rw [← cancel_mono φ.hom, h, Linear.comp_smul, Linear.smul_comp, Category.id_comp,
      Category.comp_id]
  have hM : F.map (fibrantScalars M c) = groundScalars k c • 𝟙 (F.obj M) :=
    key (θ.app s) (θ.hom.naturality (X := s) (Y := s) c) hH
  have hfg : g = fibrantScalars M c ≫ f :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext
      (LinearMap.ext fun x => (hg n x).trans (map_smul (f.hom.f n).hom _ x).symm))
  rw [hfg, F.map_comp, hM, Linear.smul_comp, Category.id_comp]
  rfl

end SatakeTheory
