import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushSupport
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.ComponentSections
import Canon.Lemmas.MainEquivalence.AffineMaps.ClopenPoints
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointsAbove
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.Edges
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ComponentArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.CouniversalSquares
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Direct images from open and closed points

Let a point of a prestack over a field be affine, étale and a closed immersion on `π₀`.  It is then
open and closed: the direct image of the structure sheaf has the value `k` at this point, and it
vanishes at the points that are not equivalent to it.

## Main results

* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_of_clopen`: points above an open and closed
  point.
* `SatakeTheory.MainEquivalence.exists_diagonal_of_clopen`: the fibre product of the point with
  itself.
* `SatakeTheory.MainEquivalence.isIso_and_isZero_of_clopen`: the direct image.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack SatakeTheory.CoarseFunctor LanglandsSpectral

namespace SatakeTheory.MainEquivalence

/-- Couniversal arrows for a functor followed by an equivalence. -/
theorem exists_couniversal_of_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {P : C ⥤ D} {J : D ⥤ E} [J.IsEquivalence] {T : C ⥤ E} (h : P ⋙ J = T) {N : C} {B : E}
    {w : T.obj N ⟶ B} (hw : ∀ V, Function.Bijective fun a : V ⟶ N => T.map a ≫ w) :
    ∃ (W : D) (θ : P.obj N ⟶ W), (∀ V, Function.Bijective fun a : V ⟶ N => P.map a ≫ θ) ∧
      (IsIso (J.map θ) → IsIso w) := by
  subst h
  obtain ⟨θ, hθ⟩ := J.map_surjective (w ≫ (J.objObjPreimageIso B).inv)
  refine ⟨J.objPreimage B, θ, fun V => ?_, fun _ => ?_⟩
  · refine (Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.ofFullyFaithful J).homEquiv.bijective _).1 ?_
    refine (congrArg Function.Bijective (funext fun a => ?_)).mp
      ((J.objObjPreimageIso B).symm.homToEquiv.bijective.comp (hw V))
    simp [hθ]
  · rw [← Category.comp_id w, ← (J.objObjPreimageIso B).inv_hom_id, ← Category.assoc, ← hθ]
    infer_instance

variable {k : Type u} [Field k]

/-- A point of the path replacement of a map has an edge to the image of its end. -/
theorem nonempty_edge_proj_pathReplacement {U V : Prestack k} (g : U ⟶ V)
    (q : (pathReplacement g).points _⦋0⦌) :
    Nonempty (SSet.Edge ((Hom.points (pathReplacement.proj g)).app _ q)
      ((Hom.points g).app _ ((Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q))) := by
  let u₀ := (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q
  let q' := (Hom.points (pathReplacement.incl g)).app _ u₀
  have hw : g ≫ 𝟙 V = 𝟙 U ≫ g := (Category.comp_id g).trans (Category.id_comp g).symm
  have hq' : (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q' =
      (Hom.points (fibreProduct.snd (𝟙 V) g)).app _ q :=
    congrArg (fun φ : U ⟶ U => (Hom.points φ).app _ u₀) (fibreProduct.lift_snd g (𝟙 U) hw)
  obtain ⟨e, -⟩ := exists_edge_lift_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id g.hom V.property) (a := q) (b := q')
    ((SSet.Edge.id _).ofEq rfl hq'.symm)
  exact ⟨(e.map (Hom.points (pathReplacement.proj g))).ofEq rfl
    (congrArg (fun φ : U ⟶ V => (Hom.points φ).app _ u₀) (fibreProduct.lift_fst g (𝟙 U) hw))⟩

section

variable {F : Prestack k} {t : point k ⟶ F}
  (ht : IsAffineMorphismWith F.proj (clopenMaps k) (Hom.points t))

include ht

/-- **Points that meet an open and closed point** are equivalent to it. -/
theorem areNaturallyEquivalentOver_of_clopen {y : point k ⟶ F} {D : Prestack k} {a : D ⟶ point k}
    {b : D ⟶ pathReplacement t} (h : a ≫ y = b ≫ pathReplacement.proj t) {x : D.points _⦋0⦌}
    (hx : Nontrivial (piZeroObj (D.proj.app _ x))) :
    AreNaturallyEquivalentOver F.proj y.hom.left t.hom.left := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base F
  let o : (animatedAlgebras k) _⦋0⦌ :=
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (algebraNerveVertex (.of k k))
  have ho : IsStronglyInitial o := isStronglyInitial_ofAlgebraFunctor_ground k
  have hy : IsStronglyInitial (F.proj.app _ ((Hom.points y).app _ o)) :=
    (congrArg IsStronglyInitial (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Hom.points_proj y) _) o)).mpr ho
  obtain ⟨α⟩ := ho.nonempty_edge ((Hom.points a).app _ x)
  let q := (Hom.points b).app _ x
  let c : (animatedAlgebras k) _⦋0⦌ := (Hom.points (fibreProduct.snd (𝟙 F) t)).app _ q
  have hc : c = D.proj.app _ x := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Hom.points_proj (b ≫ fibreProduct.snd (𝟙 F) t)) _) x
  obtain ⟨β⟩ := nonempty_edge_proj_pathReplacement t q
  obtain ⟨ε⟩ := nonempty_edge_trans ((SSet.Edge.map (X := (point k).points) α (Hom.points y)).ofEq
    rfl (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points h) _) x)) β
  obtain ⟨e⟩ := nonempty_edge_of_clopen ht hy (c := c) (hc ▸ hx) ε o
  exact LineBundleMaps.areNaturallyEquivalentOver_of_mem_componentSet (X := F.obj)
    (T := (point k).obj) F.property hy ho y.hom t.hom ⟨SSet.Edge.id _⟩ ⟨e⟩

/-- **An open and closed point** is its fibre product with itself. -/
theorem exists_diagonal_of_clopen : ∃ c : point k ⟶ strictPullback t (pathReplacement.proj t)
      (pathReplacement.leftFibrations_points t), IsPointwiseEquivalence c ∧
    c ≫ strictPullback.fst _ _ _ = 𝟙 _ ∧ c ≫ strictPullback.snd _ _ _ = pathReplacement.incl t := by
  let p := pathReplacement.proj t
  have hp := pathReplacement.leftFibrations_points t
  have sq := strictPullback.isPullback_points t p hp
  obtain ⟨c, hc₁, hc₂⟩ := exists_hom_of_isPullback sq (𝟙 (point k)) (pathReplacement.incl t)
    ((Category.id_comp t).trans (pathReplacement.incl_proj t).symm)
  let o : (animatedAlgebras k) _⦋0⦌ :=
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (algebraNerveVertex (.of k k))
  have ho : IsStronglyInitial o := isStronglyInitial_ofAlgebraFunctor_ground k
  have hn : Nontrivial (piZeroObj o) :=
    (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso (.of k k)).symm).injective.nontrivial
  have hs : IsStronglyInitial ((Hom.points (pathReplacement.incl t)).app _ o) :=
    (leftFibrations.isStronglyInitial_app_iff_of_rlp
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id t.hom F.property) _).1
        ((congrArg IsStronglyInitial (ConcreteCategory.congr_hom (NatTrans.congr_app
          (congrArg Hom.points (pathReplacement.incl_snd t)) _) o)).mpr ho)
  obtain ⟨v, hv, h⟩ := exists_isStronglyInitial_of_clopen ht sq.flip hp hs
    ((congrArg IsStronglyInitial (ConcreteCategory.congr_hom (NatTrans.congr_app
      (Hom.points_proj (pathReplacement.incl t ≫ p)) _) o)).mpr ho)
  obtain ⟨e⟩ := hv.nonempty_edge ((Hom.points c).app _ o)
  have hv' := h (by
    obtain ⟨f⟩ := nonempty_hom_piZero (B := o)
      ((e.map (Hom.points (strictPullback.fst t p hp))).ofEq rfl
        (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Hom.points hc₁) _) o))
    exact f.hom.toRingHom.domain_nontrivial)
  refine ⟨c, isPointwiseEquivalence_of_section hc₁ (trivialFibrations_of_isStronglyInitial
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) sq.flip hp) hv hv'),
      hc₁, hc₂⟩

end

variable [CharZero k]

/-- **The direct image from an open and closed point** has the value `k` at this point and `0` at
the other points. -/
theorem isIso_and_isZero_of_clopen {F : Prestack k} {t : point k ⟶ F}
    (ht : IsAffineMorphismWith F.proj
      {e | Function.Surjective (animatedAlgebras.piZeroMap e) ∧
        (IsNoetherianRing ((animatedAlgebras.piZeroChain e).obj (0 : Fin 2)) →
          animatedAlgebras.IsEtale e)} (Hom.points t))
    {N : StableHomotopy (isStableCategory_qcoh F)}
    {w : (inverseImage t).obj N ⟶ hoObj (structureSheaf (point k))}
    (hw : ∀ V, Function.Bijective fun a : V ⟶ N => (inverseImage t).map a ≫ w) :
    IsIso w ∧ ∀ y : point k ⟶ F, ¬ AreNaturallyEquivalentOver F.proj y.hom.left t.hom.left →
      IsZero ((inverseImage y).obj N) := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base F
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have hT := AnimatedEquivalence.isEquivalence_toAnimated k
  replace ht : IsAffineMorphismWith F.proj (clopenMaps k) (Hom.points t) := { ht with
    exists_initial := fun y => (ht.exists_initial y).imp fun _ h => ⟨h.1, fun hi hn =>
      isStronglyInitial_of_isEtale hi (SSet.Edge.mk' _) h.2.1 h.2.2 hn⟩ }
  let p := pathReplacement.proj t
  have hp := pathReplacement.leftFibrations_points t
  have ha : IsAffineMorphism (Hom.points p) := isAffineMorphism_points_of_dgPointsMap _
    ((isAffineMorphism_pathReplacement_iff t).2 fun y => (ht.exists_initial y).imp fun _ h => h.1)
  obtain ⟨G, adjG, -, hP, -⟩ := exists_affinePushforward p (leftFibrations_dgPointsMap p hp)
    (isAffineMorphism_dgPointsMap p hp hT ha) (isStableCategory_qcoh F).quasicategory
    (isStableCategory_qcoh (pathReplacement t)).quasicategory
  let adj : hoPull p ⊣ _ := adjG.homotopyCategoryAdjunction
  have : (hoPull (pathReplacement.incl t)).IsEquivalence := isEquivalence_qcohHo_map_incl t
  obtain ⟨W, θ, hθ, hi⟩ := exists_couniversal_of_comp (P := hoPull p)
    (J := hoPull (pathReplacement.incl t)) (T := inverseImage t)
    ((sheafPullback_comp _ _).symm.trans (congrArg _ (pathReplacement.incl_proj t))) hw
  refine ⟨hi ?_, fun y hy => ?_⟩
  · obtain ⟨c, hc, hc₁, hc₂⟩ := exists_diagonal_of_clopen ht
    have : (sheafPullback (𝟙 (point k))).IsEquivalence :=
      (isPointwiseEquivalence_id _).isEquivalence_qcohHo_map
    have h := (isColocal_map_of_couniversal hp hP (strictPullback.isPullback_points t p hp) hc hc₁
      hc₂ inferInstance inferInstance θ hθ).isIso
    exact h
  · let i := @asIso _ _ _ _ _ ((LanglandsTheory.isIso_homEquiv_iff_bijective adj θ).2 hθ)
    refine (isZero_hoPull_obj hp ha (strictPullback.condition y p hp).symm
      (strictPullback.isPullback_points y p hp).flip adj (M := W) ?_).of_iso ((hoPull y).mapIso i)
    by_contra h
    obtain ⟨x, hx⟩ := exists_fieldPoint_of_sheaf h
    refine hy (areNaturallyEquivalentOver_of_clopen ht (strictPullback.condition y p hp)
      (x := x.pt) ?_)
    have := hx.nontrivial
    rw [x.over]
    exact (CommAlgCat.algEquivOfIso (piZeroOfAlgebraIso x.R).symm).injective.nontrivial

end SatakeTheory.MainEquivalence

end
