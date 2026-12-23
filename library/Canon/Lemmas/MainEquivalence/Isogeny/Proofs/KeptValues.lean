import Canon.Lemmas.LanglandsTheory.Family.KeptPositions
import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ChangedValues

/-!
# Universal values of restrictions to kept positions

A family on correspondences restricts to the kept positions of a tuple.  When the points over each
operation with kept output are those over the operation between kept positions, a section whose
restriction has a universal value at an output has one at that output itself.

## Main results

* `MainEquivalence.isUniversalValue_of_change`: universality passes along equivalences of parts.
* `MainEquivalence.isUniversalValue_of_keep`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral LanglandsTheory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace MainEquivalence

section Square

variable {C C' C₁ C₁' D : Type*} [Category* C] [Category* C'] [Category* C₁] [Category* C₁']
  [Category* D] {P : C ⥤ D} {P' : C' ⥤ D} {P₁ : C₁ ⥤ D} {P₁' : C₁' ⥤ D} {G : C₁' ⥤ C₁} {J : C₁ ⥤ C}
  [J.Full] [J.Faithful] {F : C₁' ⥤ C'} [F.Full] [F.Faithful] {R : C' ⥤ C}

/-- Universality over a square of fully faithful functors is reflected. -/
theorem isUniversalOver_of_comp_square (hJ : J ⋙ P = P₁) (hF : F ⋙ P' = P₁') (τ : G ⋙ J ≅ F ⋙ R)
    (hτ : ∀ Z, ∃ e, P.map (τ.hom.app Z) = eqToHom e) {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c}
    {x : C₁} {z : C₁'} {θ : x ⟶ G.obj z} {x' : C} {y : C'} (hx : x' = J.obj x) (hy : y = F.obj z)
    {θ' : x' ⟶ R.obj y} (h' : θ' ≍ J.map θ ≫ τ.hom.app z) (hθ : IsUniversalOver P P' R φ ψ θ') :
    IsUniversalOver P₁ P₁' G φ ψ θ := by
  subst hx hy
  obtain rfl := eq_of_heq h'
  refine (IsUniversalOver.map_iff hJ).1 ?_
  have := isUniversalOver_comp_natIso τ.symm (fun Z => ?_) (isUniversalOver_precomp F hF hθ)
  · simpa using this
  · obtain ⟨e, he⟩ := hτ Z
    refine ⟨e.symm, ?_⟩
    rw [← cancel_epi (P.map (τ.hom.app Z)), ← P.map_comp, Iso.symm_hom, Iso.hom_inv_id_app,
      P.map_id, he]
    simp

end Square

section Change

variable {B E : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}} {O O' : Type w} [Category.{0} O]
  [Category.{0} O'] {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {n m : ℕ}
  {σ : ComposableArrows O n} {σ' : ComposableArrows O' m} {W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}

/-- **Universality passes to the image of a map of parts** when the changes of both parts are
equivalences of sections. -/
theorem isUniversalValue_of_change (Φ : partPoints ω σ ⟶ partPoints ω' σ')
    (F : SubOperation π σ ⥤ SubOperation π' σ')
    (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
    (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β)
    (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
    {s : partPoints ω σ ⟶ E} {s' : partPoints ω' σ' ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    (hs' : IsCorrespondenceSection ω' β' p σ' s') (hss : Φ ≫ s' = s) {x y : SubOperation π σ}
    {f : x ⟶ y} (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β))
    (hW' : leftFibrations (lift ω' β'))
    [(sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).IsEquivalence]
    [(sectionsFunctor p (partChange Φ F hΦ y) (partChange_base Φ F hΦ hΦβ y)).IsEquivalence]
    {c : FinPtd.{w}} {ψ : (SubOperation.toFinPtd σ).obj y ⟶ c} (hu : IsUniversalValue hs f ψ) :
    IsUniversalValue hs' (F.map f) (eqToHom (CategoryTheory.Functor.congr_obj hF y) ≫ ψ) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨h⟩ := exists_partTransport hW f
  obtain ⟨h'⟩ := exists_partTransport hW' (F.map f)
  obtain ⟨τ, hτ, hv⟩ := SatakeTheory.exists_changeIso Φ F hΦ hΦβ hF hs hs' hss h h' hp hW'
  refine ⟨h', isUniversalOver_map_congr hF f _ ?_⟩
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact isUniversalOver_of_comp_square (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _) τ
    hτ (congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p x))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x).symm)
    (congrArg (fun u => (HomotopyCategory.mk u : PartSections ω β p y))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm) hv
    (hu.forall_transport hs hp hW h)

end Change

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') {p : E ⟶ B ⊗ NFin.{w}}

/-- The change of a part of the kept positions. -/
theorem partChange_keep {n : ℕ} (σ : ComposableArrows O n) (z : SubOperation π' (σ ⋙ Φ)) :
    partChange (partPoints.keep ι α hω σ) (SubOperation.keep ι σ) (partPoints.keep_fst ι α hω σ) z =
      keptPointsAt ι α hω ((SubOperation.toKeptOperation ι σ).obj z) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (pullback.lift_snd _ _ _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
  refine (toPoints ω' (σ ⋙ Φ) z ≫= partPoints.keep_snd ι α hω σ).trans
    ((Category.assoc _ _ _).symm.trans (pullback.hom_ext ?_ ?_ =≫ α))
  · refine (Category.assoc _ _ _).trans ((toPoints ω' (σ ⋙ Φ) z ≫= pullback.lift_fst _ _ _).trans
      ((Category.assoc _ _ _).symm.trans ((pullback.lift_fst _ _ _ =≫ _).trans ?_)))
    refine (SSet.const_comp _ _).trans (Eq.trans ?_
      ((pullback.lift_fst _ _ _).trans (SSet.comp_const _ _)).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · exact (Category.assoc _ _ _).trans ((toPoints ω' (σ ⋙ Φ) z ≫= pullback.lift_snd _ _ _).trans
      ((toPoints_snd z).trans (pullback.lift_snd _ _ _).symm))

/-- **Universal values of a restriction to kept positions are universal values of the whole** when
the points over the operations with kept output are those over the operations between kept
positions. -/
theorem isUniversalValue_of_keep [Quasicategory B] (hq : IsCoCartesianFamily p)
    (hW : leftFibrations (lift ω β)) (hW' : leftFibrations (lift ω' β'))
    (hκ : ∀ κ : KeptOperation ι, IsIso (keptPointsAt ι α hω κ))
    {e : (correspondenceFamily ω β p) _⦋1⦌} {c : Fin (π'.obj (Φ.obj (e.1.obj 1))).card}
    (h : IsUniversalValue ((correspondenceFamily.keep ι p α hω hβ).app _ e).2.2 (pushHom c) (𝟙 _)) :
    IsUniversalValue e.2.2 (pushHom (ι.toFun _ c)) (𝟙 _) := by
  have hb : partPoints.keep ι α hω e.1 ≫ pullback.snd _ _ ≫ β = pullback.snd _ _ ≫ β' :=
    (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((_ ≫= hβ).trans (pullback.lift_snd_assoc _ _ _ _)))
  have key : ∀ z : SubOperation π' (e.1 ⋙ Φ),
      (sectionsFunctor p (partChange (partPoints.keep ι α hω e.1) (SubOperation.keep ι e.1)
        (partPoints.keep_fst ι α hω e.1) z) (partChange_base _ _ _ hb z)).IsEquivalence := by
    intro z
    have := (congrArg (fun u => IsIso u) (partChange_keep ι α hω e.1 z)).mpr (hκ _)
    exact isEquivalence_sectionsFunctor_of_isIso _ _
  have := key (startPart c)
  have := key (endPart c)
  have h' : IsUniversalValue (e.2.2.comp_keep ι p α hω hβ) (pushHom (σ := e.1 ⋙ Φ) c) (𝟙 _) := h
  have hu := isUniversalValue_of_change (partPoints.keep ι α hω e.1) (SubOperation.keep ι e.1)
    (partPoints.keep_fst ι α hω e.1) hb (SubOperation.keep_toFinPtd ι e.1)
    (e.2.2.comp_keep ι p α hω hβ) e.2.2 rfl hq.1 hW' hW h'
  rw [Category.comp_id] at hu
  have hid : ∀ {b : FinPtd.{w}} (i : (SubOperation.toFinPtd e.1).obj _ = b),
      IsUniversalValue e.2.2 ((SubOperation.keep ι e.1).map (pushHom c)) (eqToHom i) →
        IsUniversalValue e.2.2 (pushHom (ι.toFun _ c)) (𝟙 _) := by
    rintro _ rfl h
    exact h
  exact hid _ hu

end MainEquivalence
