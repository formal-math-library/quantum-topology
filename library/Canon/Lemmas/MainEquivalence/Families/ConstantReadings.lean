import Canon.Lemmas.MainEquivalence.Families.ConstantValues

/-!
# Universal values, read over one space

If points over a space `Z` lie over the parts of a chain of operations and sections do not see the
difference, then a universal value of the chain gives an arrow of sections over `Z` that is
universal for the pullback of sections (`isUniversalOver_constantValues`).
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral LanglandsTheory SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The image of an arrow over an identity under a functor over the base lies over an identity. -/
theorem exists_map_eqToHom {C C' D : Type*} [Category* C] [Category* C'] [Category* D] {P : C ⥤ D}
    {P' : C' ⥤ D} {I : C' ⥤ C} (h : I ⋙ P = P') {x y : C'} {f : x ⟶ y}
    (hf : ∃ e, P'.map f = eqToHom e) : ∃ e, P.map (I.map f) = eqToHom e := by
  subst h
  exact hf

/-- Functors keep equality of arrows with equal ends. -/
theorem heq_map {C D : Type*} [Category* C] [Category* D] (I : C ⥤ D) {x x' y y' : C} (hx : x = x')
    (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'} (h : f ≍ f') : I.map f ≍ I.map f' := by
  subst hx hy
  rw [eq_of_heq h]

/-- **Universality in a square of functors** that commutes up to an isomorphism over identities,
carried along one more functor. -/
theorem isUniversalOver_of_iso_whisker {C C' C'' C₁ C₂ : Type*} [Category* C] [Category* C']
    [Category* C''] [Category* C₁] [Category* C₂] {P : C ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}}
    {P'' : C'' ⥤ FinPtd.{w}} {P₁ : C₁ ⥤ FinPtd.{w}} {P₂ : C₂ ⥤ FinPtd.{w}}
    (hP'' : IsOperatorCategory P'') {G : C'' ⥤ C₁} {U : C₁ ⥤ C₂} {I : C₂ ⥤ C} {J : C₁ ⥤ C}
    [J.Full] [J.Faithful] (hUI : U ⋙ I = J) (hJ : J ⋙ P = P₁) (hI : I ⋙ P = P₂) {F : C'' ⥤ C'}
    [F.IsEquivalence] {R : C' ⥤ C} {H : C'' ⥤ C₂} (hF : F ⋙ P' = P'') (hR : R ⋙ P = P')
    (hH : F ⋙ R = H ⋙ I) (τ : G ⋙ U ≅ H) (hτ : ∀ Z, ∃ e, P₂.map (τ.hom.app Z) = eqToHom e)
    {a b c : FinPtd.{w}} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C₁} {z : C''} {θ : x ⟶ G.obj z}
    (hθ : IsUniversalOver P₁ P'' G φ ψ θ) {x' : C} {y : C'} (hx : x' = I.obj (U.obj x))
    (hy : y = F.obj z) {θ' : x' ⟶ R.obj y} (h' : θ' ≍ I.map (U.map θ ≫ τ.hom.app z)) :
    IsUniversalOver P P' R φ ψ θ' := by
  subst hUI hx hy
  refine isUniversalOver_of_iso_square hP'' hJ hF hR (S := (G ⋙ U) ⋙ I) rfl hH
    (Functor.isoWhiskerRight τ I) (fun Z => exists_map_eqToHom hI (hτ Z)) hθ rfl rfl
    (θ₁ := I.map (U.map θ)) HEq.rfl ?_
  rw [I.map_comp] at h'
  exact h'

variable {B E Z Z' W' : SSet.{w}} {b : Z ⟶ B} {b' : Z' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {O' : Type w}
  [Category.{0} O'] {π' : O' ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows FinPtd.{w} n}
  {σ' : ComposableArrows O' m} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints (constantOperations Z) σ ⟶ partPoints ω' σ')
  (F : SubOperation (𝟭 FinPtd.{w}) σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ snd _ _ ≫ b)
  (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints (constantOperations Z) σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection (constantOperations Z) (snd _ _ ≫ b) p σ s)
  (hs' : IsCorrespondenceSection ω' β' p σ' s') (hss : Φ ≫ s' = s)
  {x y : SubOperation (𝟭 FinPtd.{w}) σ} {f : x ⟶ y}

/-- The points of the space over a part of the other chain. -/
abbrev constantPointsAt (x : SubOperation (𝟭 FinPtd.{w}) σ) : Z ⟶ partSpace ω' (F.obj x) :=
  constantPartPoint Z x ≫ partChange Φ F hΦ x

include hΦβ in
theorem constantPointsAt_base (x : SubOperation (𝟭 FinPtd.{w}) σ) :
    constantPointsAt Φ F hΦ x ≫ partSpace.base ω' β' (F.obj x) = b := by
  rw [Category.assoc, partChange_base Φ F hΦ hΦβ, constantPartPoint_base]

variable [Quasicategory B]

include hss in
/-- **The value of a universal part over one space** is universal for the pullback of sections. -/
theorem isUniversalOver_constantValues (hq : IsCoCartesianFamily p)
    (hW' : leftFibrations (lift ω' β'))
    [(sectionsFunctor p (constantPointsAt Φ F hΦ x)
      (constantPointsAt_base Φ F hΦ hΦβ x)).IsEquivalence]
    (j : Z' ⟶ partSpace ω' (F.obj y)) (hj : j ≫ partSpace.base ω' β' (F.obj y) = b')
    [(sectionsFunctor p j hj).IsEquivalence] (q : Z ⟶ Z') (hqb : q ≫ b' = b)
    (hqj : q ≫ j = constantPointsAt Φ F hΦ y) {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd σ).obj y ⟶ c)
    (hu : IsUniversalValue hs' (F.map f)
      (eqToHom (CategoryTheory.Functor.congr_obj hF y) ≫ ψ))
    (g : Edge ((constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm x))
      ((sectionsPullback p q hqb).app _ ((sectionsPullback p j hj).app _
        (SSet.yonedaEquiv (partValue (F.obj y) hs')))))
    (hg : g.edge = (constantValues hs).app (op ⦋1⦌) (nerve.edgeMk f).edge) :
    IsUniversalOver (sectionsIndex p b) (sectionsIndex p b') (sectionsFunctor p q hqb)
      (y := HomotopyCategory.mk ((sectionsPullback p j hj).app _
        (SSet.yonedaEquiv (partValue (F.obj y) hs'))))
      ((SubOperation.toFinPtd σ).map f) ψ (HomotopyCategory.homMk g.toTruncated) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨h', hh'⟩ := hu
  let h := constantTransport f b
  obtain ⟨τ, hτ, hv⟩ := exists_changeIso Φ F hΦ hΦβ hF hs hs' hss h h' hq.1 hW'
  let I := sectionsFunctor p (constantPartPoint Z x) (constantPartPoint_base (b := b) x)
  let U := sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)
  let V := sectionsFunctor p (partChange Φ F hΦ y) (partChange_base Φ F hΦ hΦβ y)
  have hU : U ⋙ I = sectionsFunctor p (constantPointsAt Φ F hΦ x)
      (constantPointsAt_base Φ F hΦ hΦβ x) := sectionsFunctor_comp p _ _ _ _
  have hV : sectionsFunctor p j hj ⋙ sectionsFunctor p q hqb = (V ⋙ h.pullFunctor p) ⋙ I := by
    rw [sectionsFunctor_comp, sectionsFunctor_comp, sectionsFunctor_comp]
    refine sectionsFunctor_congr p ?_ _ _
    rw [hqj]
    have e : constantPartPoint Z x ≫ h.target = constantPartPoint Z y :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constantPartPoint Z y)
        (constantPartPoint_snd Z x)).trans (Category.id_comp _))
    exact (congrArg (· ≫ partChange Φ F hΦ y) e).symm.trans (Category.assoc _ _ _)
  have hX : valueObj hs x = U.obj (valueObj hs' (F.obj x)) :=
    congrArg (fun u => (HomotopyCategory.mk u : PartSections _ (snd _ _ ≫ b) p x))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x).symm
  have hY : valueObj hs y = V.obj (valueObj hs' (F.obj y)) :=
    congrArg (fun u => (HomotopyCategory.mk u : PartSections _ (snd _ _ ≫ b) p y))
      (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm
  have hx : HomotopyCategory.mk ((constantValues hs).app (op ⦋0⦌) (nerveEquiv.symm x)) =
      (sectionsFunctor p (constantPointsAt Φ F hΦ x) (constantPointsAt_base Φ F hΦ hΦβ x)).obj
        (valueObj hs' (F.obj x)) := by
    rw [← hU]
    refine Eq.trans ?_ (congrArg I.obj hX)
    exact (congrArg (fun u => (HomotopyCategory.mk u : SectionsHo p b))
      (sectionsPullback_partValue hs x)).symm
  refine isUniversalOver_map_congr hF.symm f ψ ?_
  refine isUniversalOver_of_iso_whisker (isOperatorCategory_sectionsIndex hq _) hU
    (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _) (sectionsFunctor_index p _ _)
    (sectionsFunctor_index p _ _) hV τ hτ hh' (hx.trans ?_) rfl ?_
  · rw [← hU]
    rfl
  · exact (homMk_heq_of_edge_eq
      (sectionsPullback p (constantPartPoint Z x) (constantPartPoint_base x)) (h.valueEdge hs) g
        ((sectionsPullback_valueEdge hs f).trans hg.symm)).trans
        (heq_map I hX (congrArg (h.pullFunctor p).obj hY) hv)

end SatakeTheory.MainEquivalence
