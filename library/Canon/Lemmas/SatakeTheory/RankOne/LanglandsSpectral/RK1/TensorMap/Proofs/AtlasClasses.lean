import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.AtlasTransformation
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.JacobianPieces
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Classes along families of line bundles with the same fibres

Two families of line bundles on a curve with a point `x` over a reduced scheme, with the same
classes at the points over reduced algebras, the second trivial along `x`, are isomorphic naturally
on these points.  So every class on a product with the de Rham prestack of the Picard stack has the
same inverse image along both.

Original citation: Mumford, Picard groups of moduli problems.
See more: Stacks Project, Tags 0B9K and 0B9N (after Mumford, 1965).

## Main results

* `LanglandsSpectral.RK1.exists_natural_of_classAt_eq`;
* `LanglandsSpectral.RK1.pullbackClass_eq_of_classAt_eq`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open Simplicial SSet DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open SatakeTheory.RankOne.DerivedGeometry.Prestack (pullbackClass SheafClasses exists_sheafClass_eq)
open AlgebraicGeometry.Scheme.LineClass (along)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

section Grothendieck

variable {k : Type u} [CommRing k] {F F' : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  (α : Pseudofunctor.StrongTrans F F') {a b : Pseudofunctor.Grothendieck F}

/-- The map of Grothendieck constructions is faithful if the transformation is so on the fibres
between isomorphic objects. -/
theorem eq_of_grothendieckMap_eq (hα : ∀ {L L' : F.obj ⟨b.base⟩} (_ : L ⟶ L'),
      Function.Injective ((α.app ⟨b.base⟩).toFunctor.map : (L ⟶ L') → _)) {φ ψ : a ⟶ b}
    (e : (Pseudofunctor.Grothendieck.map α).map φ = (Pseudofunctor.Grothendieck.map α).map ψ) :
    φ = ψ := by
  obtain ⟨f, φ⟩ := φ
  obtain ⟨g, ψ⟩ := ψ
  obtain rfl : f = g := congrArg (·.base) e
  have e' := Pseudofunctor.Grothendieck.Hom.congr e
  simp only [Pseudofunctor.Grothendieck.map] at e'
  exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans
    (hα φ ((cancel_epi _).1 (e'.trans (Category.id_comp _)))))

/-- A morphism of prestacks that is the map of a transformation, surjective on the fibres between
isomorphic objects, reaches the morphisms over an identification of the algebras of two objects with
a morphism over it. -/
theorem exists_map_eq_of_heq {A B : ClassicalPrestack k} {hF : ∀ R, IsGroupoid (F.obj R)}
    {hF' : ∀ R, IsGroupoid (F'.obj R)} (hA : A = ClassicalPrestack.ofPseudofunctor F hF)
    (hB : B = ClassicalPrestack.ofPseudofunctor F' hF')
    {E : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hE : HEq E (ClassicalPrestack.ofPseudofunctorMap (hF := hF) (hG := hF') α))
    (hα : ∀ {R} {L L' : F.obj R} (_ : L ⟶ L'),
      Function.Surjective ((α.app R).toFunctor.map : (L ⟶ L') → _)) {a b : A.obj} {χ : a ⟶ b}
    {h : A.p.obj a = A.p.obj b} (hχ : A.p.map χ = eqToHom h) {μ : E.obj a ⟶ E.obj b}
    {h' : B.p.obj (E.obj a) = B.p.obj (E.obj b)} (hμ : B.p.map μ = eqToHom h') :
    ∃ m : a ⟶ b, A.p.map m = eqToHom h ∧ E.map m = μ := by
  subst hA hB
  cases hE
  obtain ⟨f, φ⟩ := χ
  obtain ⟨g, μ⟩ := μ
  obtain rfl : g = f := hμ.trans hχ.symm
  obtain ⟨t, ht⟩ := hα φ ((α.naturality g.toLoc).hom.toNatTrans.app a.fiber ≫ μ)
  refine ⟨⟨g, t⟩, hχ, Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_⟩
  simp only [ClassicalPrestack.ofPseudofunctorMap, Pseudofunctor.Grothendieck.map, ht]
  exact (Category.id_comp _).trans
    ((Cat.Hom.toNatIso (α.naturality g.toLoc)).inv_hom_id_app_assoc a.fiber μ)

end Grothendieck

/-- A square of two composed morphisms of prestacks comes from one of their first morphisms. -/
theorem map_comp_eq_of_square {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}
    {G G' : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {E : B.toBasedCategory ⥤ᵇ C.toBasedCategory} {z w : A.obj} (f : z ⟶ w)
    {i : G.obj z ⟶ G'.obj z} {j : G.obj w ⟶ G'.obj w} {s : (G.comp E).obj z ⟶ (G'.comp E).obj z}
    {t : (G.comp E).obj w ⟶ (G'.comp E).obj w} (hi : E.map i = s) (hj : E.map j = t)
    (h : (G.comp E).map f ≫ t = s ≫ (G'.comp E).map f) :
    E.map (G.map f ≫ j) = E.map (i ≫ G'.map f) := by
  subst hi hj
  exact (E.toFunctor.map_comp _ _).trans (h.trans (E.toFunctor.map_comp _ _).symm)

/-- A morphism of prestacks preserves morphisms over an identification of algebras. -/
theorem p_map_map_eq_eqToHom {k : Type u} [CommRing k] {A B C : ClassicalPrestack k}
    {G G' : A.toBasedCategory ⥤ᵇ B.toBasedCategory} (E : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    {z : A.obj} {f : G.obj z ⟶ G'.obj z}
    (hf : B.p.map f = eqToHom ((G.w_obj z).trans (G'.w_obj z).symm)) :
    C.p.map (E.map f) = eqToHom (((G.comp E).w_obj z).trans ((G'.comp E).w_obj z).symm) := by
  refine (CategoryTheory.Functor.congr_hom E.w f).trans ?_
  refine (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) hf).trans ?_
  simp only [eqToHom_trans]
  rfl

/-- **Pointwise isomorphisms to a family with trivial values can be made natural** on the
reduced points of a reduced scheme. -/
theorem exists_natural_of_trivialised {k : Type u} [Field k] [IsAlgClosed k]
    {V : Over (Spec (CommRingCat.of k))} [IsSeparated V.hom] [CompactSpace V.left]
    [AlgebraicGeometry.IsReduced V.left]
    {F F' : (schemePrestack V).toBasedCategory ⥤ᵇ
      (classifyingGm (CommRingCat.of k)).toBasedCategory}
    (φ : ∀ z, _root_.IsReduced z.1 → (F.obj z ⟶ F'.obj z))
    (hφ : ∀ z hz, (classifyingGm (CommRingCat.of k)).p.map (φ z hz) =
      eqToHom ((F.w_obj z).trans (F'.w_obj z).symm))
    (htr : ∀ z, IsTrivialised (F'.obj z)) :
    ∃ θ : ∀ z, _root_.IsReduced z.1 → (F.obj z ⟶ F'.obj z),
      (∀ z hz, (classifyingGm (CommRingCat.of k)).p.map (θ z hz) =
        eqToHom ((F.w_obj z).trans (F'.w_obj z).symm)) ∧
      ∀ {p q : (schemePrestack V).obj} (hp : _root_.IsReduced p.1) (hq : _root_.IsReduced q.1)
        (f : p ⟶ q), F.map f ≫ θ q hq = θ p hp ≫ F'.map f := by
  let A : Unit → (schemePrestack V).toBasedCategory ⥤ᵇ (schemePrestack V).toBasedCategory :=
    fun _ => BasedFunctor.id _
  obtain ⟨u, hu⟩ := exists_atlasUnit_eq φ hφ A (fun _ z => htr z) ()
  exact exists_natural_of_coboundary φ hφ
    (Q := fun z => _root_.IsReduced z.1) (fun _ hz => hz) (fun z _ => htr z)
    (fun z hz => valueUnit (F' := F') A () z (u z hz)) fun {p q} hp hq f => by
      refine (unitMap_eqToHom_symm
        ((F'.w_obj q).trans ((A ()).w_obj q)) _).symm.trans ?_
      refine (congrArg (unitMap _) (hu hp hq f)).trans ?_
      rw [map_mul, map_inv]
      refine congrArg (fun t => t⁻¹ * valueUnit (F' := F') A () q (u q hq)) ?_
      refine unitMap_eqToHom_comm ((F'.w_obj _).trans ((A ()).w_obj p)).symm
        ((F'.w_obj _).trans ((A ()).w_obj q)).symm ?_ _
      rw [baseOf_map]
      simp only [A, BasedFunctor.id]
      have key : ∀ {a b a₁ b₁ : CommAlgCat.{u} k} (g : a ⟶ b) (e₁ : a = a₁) (e₂ : a₁ = a)
          (e₃ : b = b₁) (e₄ : b₁ = b),
          g = eqToHom e₁ ≫ (eqToHom e₂ ≫ g ≫ eqToHom e₃) ≫ eqToHom e₄ := by
        intro a b a₁ b₁ g e₁ e₂ e₃ e₄
        subst e₁ e₃
        simp
      exact key f.val _ _ _ _

section Evaluation

variable {k : CommRingCat.{u}} {X : Over (Spec k)} (x : 𝟙_ (Over (Spec k)) ⟶ X)
  (hS : ∀ (S : Over (Spec k)) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))

include hS

/-- Restriction along `x` of the isomorphisms of two isomorphic line bundles is bijective. -/
theorem bijective_lineBundleStackPullback_map (c : LocallyDiscrete (Over (Spec k))ᵒᵖ)
    {L L' : (picardStack X).obj c} (φ : L ⟶ L') :
    Function.Bijective (((lineBundleStackPullback (sectionAlongTrans x)).app c).toFunctor.map :
      (L ⟶ L') → _) := by
  refine ⟨fun φ₁ φ₂ h => ?_, fun t => ?_⟩
  · apply Core.hom_ext
    apply ObjectProperty.hom_ext
    refine (bijective_pullback_sectionAlong_map x hS L.of.2 L'.of.2
      (.of_iso ((ObjectProperty.ι _).mapIso φ.iso))).1 ?_
    exact congrArg (fun t => t.iso.hom.hom) h
  · obtain ⟨e, he⟩ := exists_iso_map_eq x hS L.of.2 L'.of.2
      (.of_iso ((ObjectProperty.ι _).mapIso φ.iso)) ((ObjectProperty.ι _).mapIso t.iso)
    refine ⟨⟨ObjectProperty.isoMk _ e⟩, ?_⟩
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact he

/-- **Evaluation at a point is faithful over a map of algebras.** -/
theorem eq_of_evaluationAt_map_eq {a b : (picardPrestack X).obj} {φ ψ : a ⟶ b}
    (e : (evaluationAt x).map φ = (evaluationAt x).map ψ) : φ = ψ :=
  eq_of_grothendieckMap_eq (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
    (lineBundleStackPullback (sectionAlongTrans x)))
    (fun φ => (bijective_lineBundleStackPullback_map x hS _ φ).1) e

/-- **Evaluation at a point reaches every morphism over an identification of the algebras** of two
line bundles with a morphism over it. -/
theorem exists_evaluationAt_map_eq {a b : (picardPrestack X).obj} {χ : a ⟶ b}
    {h : (picardPrestack X).p.obj a = (picardPrestack X).p.obj b}
    (hχ : (picardPrestack X).p.map χ = eqToHom h)
    {μ : (evaluationAt x).obj a ⟶ (evaluationAt x).obj b}
    {h' : (classifyingGm k).p.obj ((evaluationAt x).obj a) =
      (classifyingGm k).p.obj ((evaluationAt x).obj b)}
    (hμ : (classifyingGm k).p.map μ = eqToHom h') :
    ∃ m : a ⟶ b, (picardPrestack X).p.map m = eqToHom h ∧ (evaluationAt x).map m = μ :=
  exists_map_eq_of_heq (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
    (lineBundleStackPullback (sectionAlongTrans x))) rfl rfl HEq.rfl
    (fun φ => (bijective_lineBundleStackPullback_map x hS _ φ).2) hχ hμ

end Evaluation

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {V : Over (Spec (CommRingCat.of k))}
  {G G' : (schemePrestack V).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

omit [IsAlgClosed k] in
/-- Equal classes give a morphism over the identification of the algebras. -/
theorem exists_hom_of_classAt_eq {z : (schemePrestack V).obj} (h : classAt G z = classAt G' z) :
    ∃ m : G.obj z ⟶ G'.obj z,
      (picardPrestack X).p.map m = eqToHom ((G.w_obj z).trans (G'.w_obj z).symm) := by
  let t := eqToHom ((G.w_obj z).trans (G'.w_obj z).symm)
  have h₁ : along (X ◁ (algSpec (CommRingCat.of k)).map t.op) (pointClass (G.obj z)) =
      pointClass (G'.obj z) := by
    have h₂ := congrArg
      (along (X ◁ (algSpec (CommRingCat.of k)).map (eqToHom (G'.w_obj z).symm).op)) h
    rw [classAt, classAt, along_algSpec_along, along_algSpec_along, eqToHom_trans, eqToHom_trans,
      eqToHom_refl, op_id, CategoryTheory.Functor.map_id, MonoidalCategory.whiskerLeft_id] at h₂
    exact h₂.trans (Scheme.LineClass.pullback_id _)
  obtain ⟨e⟩ := Scheme.LineClass.mk_eq_mk_iff.1 h₁
  exact ⟨⟨t, ⟨ObjectProperty.isoMk _ e⟩⟩, rfl⟩

variable [IsSmoothProjectiveCurve X.hom] [IsSeparated V.hom] [CompactSpace V.left]
  [AlgebraicGeometry.IsReduced V.left] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X}
  (h : ∀ z, _root_.IsReduced z.1 → classAt G z = classAt G' z)
  (htr : ∀ z, IsTrivialised ((evaluationAt x).obj (G'.obj z)))

include h htr

/-- **Equal classes give an isomorphism natural on the reduced points.** -/
theorem exists_natural_of_classAt_eq :
    ∃ η : ∀ z, _root_.IsReduced z.1 → (G.obj z ⟶ G'.obj z),
      (∀ z hz, (picardPrestack X).p.map (η z hz) =
        eqToHom ((G.w_obj z).trans (G'.w_obj z).symm)) ∧
      ∀ {z w : (schemePrestack V).obj} (hz : _root_.IsReduced z.1) (hw : _root_.IsReduced w.1)
        (f : z ⟶ w), G.map f ≫ η w hw = η z hz ≫ G'.map f := by
  choose ψ hψ using fun (z : (schemePrestack V).obj) hz => exists_hom_of_classAt_eq (h z hz)
  let φ : ∀ z, _root_.IsReduced z.1 →
      ((G.comp (evaluationAt x)).obj z ⟶ (G'.comp (evaluationAt x)).obj z) :=
    fun z hz => (evaluationAt x).map (ψ z hz)
  have hφ : ∀ z hz, (classifyingGm (CommRingCat.of k)).p.map (φ z hz) =
      eqToHom (((G.comp (evaluationAt x)).w_obj z).trans
        ((G'.comp (evaluationAt x)).w_obj z).symm) := fun z hz =>
    p_map_map_eq_eqToHom (evaluationAt x) (hψ z hz)
  obtain ⟨θ, hθ, hθn⟩ := exists_natural_of_trivialised φ hφ htr
  have hex : ∀ z hz, ∃ m : G.obj z ⟶ G'.obj z, (picardPrestack X).p.map m =
      eqToHom ((G.w_obj z).trans (G'.w_obj z).symm) ∧ (evaluationAt x).map m = θ z hz :=
    fun z hz => exists_evaluationAt_map_eq x (surjective_app_snd_left x) (hψ z hz) (hθ z hz)
  choose η hη hηe using hex
  refine ⟨η, hη, fun {z w} hz hw f =>
    eq_of_evaluationAt_map_eq x (surjective_app_snd_left x) ?_⟩
  exact map_comp_eq_of_square f (hηe z hz) (hηe w hw) (hθn hz hw f)

/-- **Classes have the same inverse image along families with the same classes.** -/
theorem pullbackClass_eq_of_classAt_eq [CharZero k] {S : Prestack k}
    (c : SheafClasses (Prestack.prod S (picardPrestack X).deRham)) :
    pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G)) c =
      pullbackClass (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap G')) c := by
  obtain ⟨η, hη, hnat⟩ := exists_natural_of_classAt_eq h htr
  obtain ⟨H, hH, H₀, H₁⟩ :=
    exists_deRhamHomotopy_of_reduced η hη fun {a b} => hnat (z := a) (w := b)
  let W := Prestack.prod S (schemePrestack V).deRham
  let T := Prestack.prod.snd S (schemePrestack V).deRham
  let H' := Prestack.Hom.points T ▷ Δ[1] ≫ H
  have hH' : H' ≫ (picardPrestack X).deRham.proj = fst _ _ ≫ W.proj := by
    rw [Category.assoc, hH, whiskerRight_fst_assoc, Prestack.Hom.points_proj]
  let p := Prestack.prod.fst S (schemePrestack V).deRham
  have hl : (fst W.points Δ[1] ≫ Prestack.Hom.points p) ≫ S.proj =
      H' ≫ (picardPrestack X).deRham.proj :=
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Prestack.Hom.points_proj p))).trans hH'.symm
  have key : ∀ (e : W.points ⟶ W.points ⊗ Δ[1]) (_ : e ≫ fst _ _ = 𝟙 _)
      (q : (schemePrestack V).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory)
      (_ : e ≫ H' = Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap q)),
      e ≫ pullback.lift (fst _ _ ≫ Prestack.Hom.points p) H' hl =
        Prestack.Hom.points (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap q)) := by
    intro e he q hq
    refine pullback.hom_ext ?_ ?_
    · refine ((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
      rw [reassoc_of% he]
      exact ((congrArg Prestack.Hom.points (Category.comp_id p)).symm).trans
        (congrArg Prestack.Hom.points (Prestack.prod.lift_fst _ _).symm)
    · exact (((Category.assoc _ _ _).trans (congrArg (e ≫ ·) (pullback.lift_snd _ _ _))).trans
        hq).trans (congrArg Prestack.Hom.points (Prestack.prod.lift_snd _ _).symm)
  have e₀ : ι₀ ≫ H' = Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap G) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H)
      (ι₀_comp (Prestack.Hom.points T)))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) H₀))
  have e₁ : ι₁ ≫ H' = Prestack.Hom.points (T ≫ ClassicalPrestack.deRhamMap G') :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H)
      (ι₁_comp (Prestack.Hom.points T)))).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) H₁))
  obtain ⟨M, rfl⟩ := exists_sheafClass_eq c
  rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass]
  exact Prestack.sheafClass_eq_iff.2 (Prestack.nonempty_iso_underlyingPullback_of_homotopy
    (pullback.lift (fst _ _ ≫ Prestack.Hom.points p) H' hl)
    ((pullback.lift_snd_assoc _ _ _ _).trans hH') (key ι₀ (by simp) _ e₀) (key ι₁ (by simp) _ e₁)
    M)

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
