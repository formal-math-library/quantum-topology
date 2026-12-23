import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple
import Canon.Lemmas.SatakeTheory.GivenTransport.PullbackEquivalence
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ChangedTransports

/-!
# Universal values along equivalences of spaces of parts

Let the points over the parts of one chain of operators lie over those of another.  A section pulled
back along this map has a universal value at a map of parts when the section has one at its image
and either both parts have equivalent sections before and after the change or both transports are
equivalences of sections.

## Main results

* `SatakeTheory.isUniversalArrow_of_isUniversalOver`: universality over the identity suffices.
* `SatakeTheory.exists_changeIso`: the square of pullbacks commutes up to isomorphism.
* `SatakeTheory.isUniversalValue_of_isEquivalence_partChange`
* `SatakeTheory.isUniversalValue_of_isEquivalence_pullFunctor`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- Along an equivalence over pointed sets an arrow that is universal over the identity is
universal. -/
theorem isUniversalArrow_of_isUniversalOver {C C' : Type*} [Category* C] [Category* C']
    {P : C ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
    (hP' : IsOperatorCategory P') {T : C' ⥤ C} [T.IsEquivalence] (hT : T ⋙ P = P')
    {a b : FinPtd.{w}} {φ : a ⟶ b} {x : C} {y : C'} {θ : x ⟶ T.obj y} (hφ : P.IsHomLift φ θ)
    (hθ : IsUniversalOver P P' T φ (𝟙 b) θ) : IsUniversalArrow P θ := by
  obtain ⟨w, u, hu⟩ := hP.exists_lift x (P.map θ)
  obtain ⟨W, i, e, he⟩ := exists_iso_obj hP' T hT w
  subst hT
  subst_hom_lift P φ θ
  have hul := hu.toIsHomLift
  have hw : P.obj w = P.obj (T.obj y) := IsHomLift.codomain_eq P (P.map θ) u
  have hi : P.IsHomLift (𝟙 (P.obj (T.obj y))) i.hom :=
    IsHomLift.of_fac' P _ _ (e.trans hw) hw (by simp [he])
  have hi' : P.IsHomLift (𝟙 (P.obj (T.obj y))) i.inv := IsHomLift.lift_id_inv P _ i
  obtain ⟨f, ⟨hf, hfu⟩, -⟩ := hθ (u ≫ i.inv) inferInstance
  obtain ⟨g, ⟨hg, hgu⟩, -⟩ := hu.universal_property P (P.map θ) u (𝟙 _) (P.map θ)
    (Category.comp_id _).symm θ
  have hf' : P.IsHomLift (𝟙 (P.obj (T.obj y))) (T.map f) := isHomLift_map_of_comp T P _ f
  obtain ⟨k, hk⟩ := T.map_surjective ((T.map f ≫ i.hom) ≫ g)
  have : IsIso g := by
    refine ⟨T.map f ≫ i.hom, ?_, ?_⟩
    · refine (hu.universal_property P (P.map θ) u (𝟙 _) (P.map θ)
        (Category.comp_id _).symm u).unique ⟨?_, ?_⟩ ⟨?_, Category.comp_id u⟩
      · rw [← Category.comp_id (𝟙 _), ← Category.comp_id (𝟙 _)]
        infer_instance
      · rw [reassoc_of% hgu, reassoc_of% hfu, i.inv_hom_id, Category.comp_id]
      · exact IsHomLift.id hw
    · rw [← hk, ← T.map_id]
      refine congrArg T.map ((hθ θ (by rw [Category.comp_id]; infer_instance)).unique
        ⟨isHomLift_of_map rfl (P := P) ?_, ?_⟩ ⟨IsHomLift.id rfl, by simp⟩)
      · rw [hk, ← Category.comp_id (𝟙 _), ← Category.comp_id (𝟙 _)]
        infer_instance
      · rw [hk, Category.assoc, reassoc_of% hfu, i.inv_hom_id_assoc, hgu]
  rw [← hgu]
  exact (isUniversalArrow_of_isStronglyCocartesian hu).comp (isUniversalArrow_of_isIso g)

variable {B E : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}} {O O' : Type w} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {n m : ℕ}
  {σ : ComposableArrows O n} {σ' : ComposableArrows O' m} {W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints ω σ ⟶ partPoints ω' σ') (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints ω σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (hs' : IsCorrespondenceSection ω' β' p σ' s')
  (hss : Φ ≫ s' = s) {x y : SubOperation π σ} {f : x ⟶ y}

section Transports

variable (h : PartTransport ω β f) (h' : PartTransport ω' β' (F.map f))

include hF hss in
/-- **The square of pullbacks over a map of parts and its image commutes** up to an isomorphism over
identities that carries the arrows of a section to each other. -/
theorem exists_changeIso (hp : IsCoCartesianFibration p) (hW' : leftFibrations (lift ω' β')) :
    ∃ τ : h'.pullFunctor p ⋙
          sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x) ≅
        sectionsFunctor p (partChange Φ F hΦ y) (partChange_base Φ F hΦ hΦβ y) ⋙ h.pullFunctor p,
      (∀ Z, ∃ e, (PartSections.index ω β p x).map (τ.hom.app Z) = eqToHom e) ∧
        h.valueHom hs ≍
          (sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).map
            (h'.valueHom hs') ≫ τ.hom.app (valueObj hs' (F.obj y)) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨r, hr, e, r₀, r₁, e₀, e₁⟩ := exists_changeEdge Φ F hΦ hΦβ h h' hF hs hs' hss hW'
  have := isEquivalence_sectionsFunctor_fst hp (partSpace.base ω β x)
  let U := sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)
  let V := sectionsFunctor p (partChange Φ F hΦ y) (partChange_base Φ F hΦ hΦβ y)
  have h₀ : sectionsFunctor p r hr ⋙ sectionsFunctor p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _) =
      h'.pullFunctor p ⋙ U := by
    rw [sectionsFunctor_comp, sectionsFunctor_comp]
    exact sectionsFunctor_congr p r₀ _ _
  have h₁ : sectionsFunctor p r hr ⋙ sectionsFunctor p ι₁ (ι₁_fst_assoc (X := partSpace ω x) _) =
      V ⋙ h.pullFunctor p := by
    rw [sectionsFunctor_comp, sectionsFunctor_comp]
    exact sectionsFunctor_congr p r₁ _ _
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
    (sectionsFunctor p r hr) (sectionsFunctor_fst_ends p _) h₀ h₁ := ⟨_, rfl⟩
  refine ⟨τ, ?_, ?_⟩
  · exact map_factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsFunctor p r hr) (sectionsFunctor_fst_ends p _) h₀ h₁ (PartSections.index ω β p x)
      ((sectionsFunctor_index p _ _).trans (sectionsFunctor_index p _ _).symm) τ hτ
  have hX : U.obj (valueObj hs' (F.obj x)) = valueObj hs x :=
    congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p x))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x)
  have hY : valueObj hs y = V.obj (valueObj hs' (F.obj y)) :=
    congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p y))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm
  let Θ : (sectionsFunctor p (fst (partSpace ω x) Δ[1])
      (rfl : fst _ _ ≫ partSpace.base ω β x = _)).obj (valueObj hs x) ⟶
        (sectionsFunctor p r hr).obj (valueObj hs' (F.obj y)) :=
    HomotopyCategory.homMk e.toTruncated
  have hx : (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _)).app _
      ((sectionsPullback p (fst (partSpace ω x) Δ[1]) rfl).app _
        (SSet.yonedaEquiv (partValue x hs))) =
      (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).app _
        (SSet.yonedaEquiv (partValue (F.obj x) hs')) :=
    app_src_eq (sectionsPullback p ι₀ _) e ((h'.valueEdge hs').map (sectionsPullback p
      (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x))) e₀
  let v := eqToHom hX ≫ h.valueHom hs ≫ eqToHom (congrArg (h.pullFunctor p).obj hY)
  have hv : v ≍ h.valueHom hs :=
    (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
  refine hv.symm.trans (heq_of_eq (Eq.symm ?_))
  refine comp_factorsIso (sectionsFunctor p (fst (partSpace ω x) Δ[1]) rfl)
    (sectionsFunctor p r hr) (sectionsFunctor_fst_ends p _) h₀ h₁ τ hτ Θ ?_ ?_ ?_
  · exact mapHomotopyCategory_obj_obj_mk (sectionsPullback p (fst (partSpace ω x) Δ[1]) rfl)
      (sectionsPullback p ι₀ (ι₀_fst_assoc (X := partSpace ω x) _))
      hx
  · exact homMk_heq_of_edge_eq (sectionsPullback p ι₀ _) e ((h'.valueEdge hs').map
      (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x))) e₀
  · exact hv.trans (homMk_heq_of_edge_eq (sectionsPullback p ι₁ _) e (h.valueEdge hs) e₁)

end Transports

include hF hss in
/-- **Universality pulls back** when the changes of both parts are equivalences of sections. -/
theorem isUniversalValue_of_isEquivalence_partChange (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hW' : leftFibrations (lift ω' β'))
    [(sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).IsEquivalence]
    [(sectionsFunctor p (partChange Φ F hΦ y) (partChange_base Φ F hΦ hΦβ y)).IsEquivalence]
    {c : FinPtd.{w}} (ψ : (SubOperation.toFinPtd σ).obj y ⟶ c)
    (hu : IsUniversalValue hs' (F.map f)
      (eqToHom (CategoryTheory.Functor.congr_obj hF y) ≫ ψ)) : IsUniversalValue hs f ψ := by
  obtain ⟨h⟩ := exists_partTransport hW f
  obtain ⟨h', hh'⟩ := hu
  obtain ⟨τ, hτ, hv⟩ := exists_changeIso Φ F hΦ hΦβ hF hs hs' hss h h' hq.1 hW'
  have hx : valueObj hs x = (sectionsFunctor p (partChange Φ F hΦ x)
      (partChange_base Φ F hΦ hΦβ x)).obj (valueObj hs' (F.obj x)) :=
    congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p x))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x).symm
  refine ⟨h, isUniversalOver_map_congr hF.symm f ψ ?_⟩
  exact isUniversalOver_of_iso_square (isOperatorCategory_sectionsIndex hq _)
    (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _) rfl
    rfl τ hτ hh' hx (congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p y))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm) (eqToHom_comp_heq _ hx)
    (hv.trans ((eqToHom_comp_heq _ hx).symm.trans (heq_of_eq (Category.assoc _ _ _).symm)))

include hΦ hΦβ hF hss in
/-- **Universality pulls back** when a transport and one of its image are equivalences of
sections. -/
theorem isUniversalValue_of_isEquivalence_pullFunctor (hq : IsCoCartesianFamily p)
    (hW' : leftFibrations (lift ω' β')) (h : PartTransport ω β f)
    [(h.pullFunctor p).IsEquivalence] (h' : PartTransport ω' β' (F.map f))
    [(h'.pullFunctor p).IsEquivalence] {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd σ).obj y ⟶ c) (hu : IsUniversalValue hs' (F.map f) (𝟙 _)) :
    IsUniversalValue hs f ψ := by
  have := quasicategory_tensor_NFin B
  obtain ⟨τ, -, hv⟩ := exists_changeIso Φ F hΦ hΦβ hF hs hs' hss h h' hq.1 hW'
  have hθ : IsUniversalArrow (PartSections.index ω' β' p (F.obj x)) (h'.valueHom hs') :=
    isUniversalArrow_of_isUniversalOver (isOperatorCategory_sectionsIndex hq _)
      (isOperatorCategory_sectionsIndex hq _) (sectionsFunctor_index p _ _)
      (h'.isHomLift_valueHom hs') (hu.forall_transport hs' hq.1 hW' h')
  have hθ₁ := ((sectionsOperatorMap hq (partChange Φ F hΦ x)
    (partChange_base Φ F hΦ hΦβ x)).preservesUniversal _ hθ).comp
      (isUniversalArrow_of_isIso (τ.hom.app (valueObj hs' (F.obj y))))
  refine ⟨h, isUniversalOver_of_full_faithful (sectionsFunctor_index p _ _)
    (h.isHomLift_valueHom hs) ?_⟩
  have key : ∀ {a a' b b' : PartSections ω β p x} (_ : a = a') (_ : b = b') {u : a ⟶ b}
      {v : a' ⟶ b'} (_ : u ≍ v), IsUniversalArrow (PartSections.index ω β p x) v →
      IsUniversalArrow (PartSections.index ω β p x) u := by
    rintro a _ b _ rfl rfl u v e hv
    exact eq_of_heq e ▸ hv
  exact key (congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p x))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x).symm)
    (congrArg (fun u => (h.pullFunctor p).obj (HomotopyCategory.mk u : PartSections ω β p y))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm) hv hθ₁

end SatakeTheory
