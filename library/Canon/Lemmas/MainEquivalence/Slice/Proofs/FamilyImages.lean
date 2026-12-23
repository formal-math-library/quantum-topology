import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.ProductImages
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.UnitBijective
import Canon.Lemmas.MainEquivalence.Slice.Proofs.PointImages
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SummandImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.GraphPerfect
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure

/-!
# Summands of localised families

Let `e` be left adjoint to a functor that preserves colimits, from a stable category to the sheaves
on a perfect stack `Y`, and let `A` be a member of a family of points of `Y`, over an algebra under
a noetherian ring `R`.  Let an automorphism `φ` of `A` over `R` fix a retract `P` of the
localisation of `A` at a function `t` of `R`.  Then `e` is bijective, up to torsion, on the maps
from the structure sheaf to the direct image of the functions on `P`, if it is bijective for the
cone of `t` on `A` and the maps to the cone of `φ - 1` are finite over `R`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.memberPoint`: the point of a member of a family.
* `SatakeTheory.MainEquivalence.isBijectiveUpToTorsion_of_family`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Triangulated Limits Pretriangulated Simplicial Opposite
  MonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours linearColours
  monoidalLinearColours linear_pullbackColourMap commShiftToColours isTriangulated_toColours

/-- Inverse images of sheaves on an affine have a right adjoint. -/
theorem isLeftAdjoint_hoPull {S V : Prestack k} (hV : HasAffineDiagonal V.proj) (f : S ⟶ V)
    {x : S.points _⦋0⦌} (hx : IsStronglyInitial x) : (hoPull f).IsLeftAdjoint := by
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := isLeftAdjoint_pullbackColourMap_of_isStronglyInitial (hm := hm) hV f hx
  rw [← Functor.isLeftAdjoint_comp_iff_left (hoPull f) (toColours hm S)]
  exact Functor.isLeftAdjoint_of_iso (toColoursPull hm f).symm

/-- The point of a member of a family over algebras. -/
abbrev memberPoint {J : Type (u + 1)} [Category.{u} J] {Φ : J ⥤ CommAlgCat.{u} k} {Y : Prestack k}
    (f : Over.mk (nerveMap Φ ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj) (A : J) :
    DiscretePoint Y.proj :=
  ⟨pointOf f.left A, Φ.obj A,
    (congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm A)) (Over.w f)).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (show (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm A) = nerveEquiv.symm (Φ.obj A) from
          ComposableArrows.ext₀ rfl))⟩

variable {S Y : Prestack k} (hY : IsPerfectArtinStack Y) {x : DiscretePoint S.proj}
  (hx : IsStronglyInitial x.pt) {P : ClassicalPrestack k} {f : P.animatedPoints ⟶ Y.obj}
  {g : Over.mk (nerveMap (StructuredArrow.proj x.R P.p ⋙ P.p) ≫
    animatedAlgebras.ofAlgebraFunctor k) ⟶ (Prestack.prod S Y).obj}
  (hg : g.left ≫ Hom.points (Prestack.prod.snd S Y) =
    (nerveMap (StructuredArrow.proj x.R P.p) : _ ⟶ (nerve P.obj : SSet.{u + 1})) ≫ f.left)
  (ha : ∀ A : StructuredArrow x.R P.p, ∃ a : Edge x.pt ((Hom.points (Prestack.prod.fst S Y)).app _
    (memberPoint g A).pt), S.proj.app _ a.edge = (discreteEdge A.hom).edge)

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
include hg in
/-- The member of the family of points of the second factor. -/
theorem snd_memberPoint (A : StructuredArrow x.R P.p) :
    (Hom.points (Prestack.prod.snd S Y)).app _ (memberPoint g A).pt = imagePoint f A.right :=
  (congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm A)) hg).trans
    (congrArg (f.left.app (op ⦋0⦌)) (show (nerveMap (StructuredArrow.proj x.R P.p)).app (op ⦋0⦌)
      (nerveEquiv.symm A) = nerveEquiv.symm A.right from ComposableArrows.ext₀ rfl))

variable {G : ∀ A, ColoursQCoh hm (pointSlice _ (memberPoint g A).pt) ⥤
    ColoursQCoh hm (Prestack.prod S Y)}
  (adj : ∀ A, pullbackColourMap hm (pointSlice.toBase _ (memberPoint g A).pt) ⊣ G A)
  [∀ A, ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (G A)]
  {F : ColoursQCoh hm (Prestack.prod S Y) ⥤ ColoursQCoh hm Y}
  (adjF : pullbackColourMap hm (Prestack.prod.snd S Y) ⊣ F)
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
  {C : SSet.{u + 1}} {hC : IsStableCategory C} (hC' : SSet.IsCocomplete.{u} C)
  {c : C ⟶ QCoh Y} (hc : SSet.PreservesSmallColimits.{u} c)
  {e : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy hC}
  (adje : e ⊣ StableHomotopy.map hC (isStableCategory_qcoh Y) c)

include hY hg ha adj adjF hC' hc adje

/-- **Families of points over an affine base.** -/
theorem isBijectiveUpToTorsion_of_family [IsNoetherianRing x.R] {A A' B : StructuredArrow x.R P.p}
    {φ : A ⟶ A} {l : A ⟶ A'} {γ : A' ⟶ A'} {i : B ⟶ A'} {r : A' ⟶ B} (hl : φ ≫ l = l ≫ γ)
    (hr : i ≫ r = 𝟙 B) (hi : i ≫ γ = i) {t : x.R} {m : Ideal x.R} (hm' : m.IsMaximal) (ht : t ∈ m)
    (hB : ∀ r, B.hom.hom r = 0 → r ∈ m)
    (hφ : ∀ b, (P.p.map φ.right).hom b = b → ∃ r, A.hom.hom r = b)
    (hφ' : ∀ b, ∃ r z, A.hom.hom r + ((P.p.map φ.right).hom z - z) = b)
    (hl' : ∀ b, (P.p.map l.right).hom b = 0 → ∃ n : ℕ, A.hom.hom t ^ n * b = 0)
    (hl'' : ∀ b', ∃ (n : ℕ) (b : _), (P.p.map l.right).hom b = A'.hom.hom t ^ n * b')
    (ht' : IsUnit (A'.hom.hom t))
    (hu : ∀ {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y (imagePoint f A.right))) ⥤
        StableHomotopy (isStableCategory_qcoh Y)}
      (_ : hoPull (pointSlice.toBase Y (imagePoint f A.right)) ⊣ Q)
      (a : End (CoarseFunctor.unitObject _))
      (_ : pointFunctions (initialPoint f A.right) a = A.hom.hom t)
      {M : StableHomotopy (isStableCategory_qcoh Y)} {p : Q.obj (CoarseFunctor.unitObject _) ⟶ M}
      {d : M ⟶ (Q.obj (CoarseFunctor.unitObject _))⟦(1 : ℤ)⟧}
      (_ : Triangle.mk (Q.map a) p d ∈ distTriang _),
        e.homBijectiveFrom (hoObj (structureSheaf Y)) M)
    (hF : ∀ {h} (w : h ≫ pointSlice.toBase _ (memberPoint g A).pt =
        pointSlice.toBase _ (memberPoint g A).pt)
      (_ : (Hom.points h).app _ (pointSlice.identityPoint _ _) =
        altSlice.edgeVertex _ ((nerve.edgeMk φ).map g.left))
      {N : ColoursQCoh hm (Prestack.prod S Y)} {p : (G A).obj (𝟙_ _) ⟶ N}
      {d : N ⟶ ((G A).obj (𝟙_ _))⟦(1 : ℤ)⟧}
      (_ : Triangle.mk (directImageMap (adj A) (adj A) h w - 𝟙 _) p d ∈ distTriang _) (i : ℤ),
      ∃ s : Finset ((e.obj (hoObj (structureSheaf Y)))⟦i⟧ ⟶
          e.obj ((toColours hm Y).inv.obj (F.obj N))),
        AddSubgroup.closure {g | ∃ f ∈ s, ∃ r, g = f ≫ e.map ((toColours hm Y).inv.map
          (F.map (unitScalar (baseFunctions hm Y hx r) N)))} = ⊤)
    {Q : StableHomotopy (isStableCategory_qcoh (pointSlice Y (imagePoint f B.right))) ⥤
      StableHomotopy (isStableCategory_qcoh Y)}
    (adjQ : hoPull (pointSlice.toBase Y (imagePoint f B.right)) ⊣ Q) :
    IsBijectiveUpToTorsion e (hoObj (structureSheaf Y)) Q (CoarseFunctor.unitObject _) := by
  choose a ha using ha
  -- the linear structure
  let := linearOfUnit (baseFunctions hm Y hx)
  have (n : ℤ) : (shiftFunctor (ColoursQCoh hm (Prestack.prod S Y)) n).Linear x.R :=
    ⟨fun {M N} f r => by
      change (unitScalar (baseFunctions hm Y hx r) M ≫ f)⟦n⟧' =
        unitScalar (baseFunctions hm Y hx r) (M⟦n⟧) ≫ f⟦n⟧'
      rw [Functor.map_comp, map_unitScalar_shift]⟩
  have hsmul (r : x.R) (M : ColoursQCoh hm (Prestack.prod S Y)) :
      r • 𝟙 M = unitScalar (baseFunctions hm Y hx r) M := Category.comp_id _
  -- the functors are exact and preserve coproducts
  let aE : toColours hm Y ⊣ (toColours hm Y).inv := (toColours hm Y).asEquivalence.toAdjunction
  let := aE.rightAdjointCommShift ℤ
  have := aE.commShift_of_leftAdjoint ℤ
  have := aE.isTriangulated_rightAdjoint
  let := adjF.rightAdjointCommShift ℤ
  have := adjF.commShift_of_leftAdjoint ℤ
  have := adjF.isTriangulated_rightAdjoint
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hC) hC'
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh Y)
    hY.2.1.2.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hC)
    (hD := isStableCategory_qcoh Y) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hC)
    (hD := isStableCategory_qcoh Y) hC' hc
  let := adje.leftAdjointCommShift ℤ
  have := adje.commShift_of_rightAdjoint ℤ
  have := adje.isTriangulated_leftAdjoint
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) e :=
    adje.leftAdjoint_preservesColimits.1
  have hO := factorsFiniteSums_structureSheaf hY
  let p := F ⋙ (toColours hm Y).inv
  -- the direct images of functions are a functor
  obtain ⟨D, iD, hD⟩ := exists_imageFunctor g.left adj
  let T := D.copyObj (fun A => (G A).obj (𝟙_ _)) iD
  have hT {A A' : StructuredArrow x.R P.p} (m : A ⟶ A')
      {h : pointSlice _ (memberPoint g A').pt ⟶ pointSlice _ (memberPoint g A).pt}
      (w : h ≫ pointSlice.toBase _ (memberPoint g A).pt = pointSlice.toBase _ (memberPoint g A').pt)
      (hh : (Hom.points h).app _ (pointSlice.identityPoint _ _) =
        altSlice.edgeVertex _ ((nerve.edgeMk m).map g.left)) :
      T.map m = directImageMap (adj A) (adj A') h w :=
    (Iso.inv_comp_eq (iD A)).2 (hD m h w hh)
  obtain ⟨h, w, hh⟩ := exists_sliceMap ((nerve.edgeMk φ).map g.left)
  obtain ⟨h', w', hh'⟩ := exists_sliceMap ((nerve.edgeMk l).map g.left)
  obtain ⟨N, q, d, hN⟩ := distinguished_cocone_triangle (T.map φ - 𝟙 (T.obj A))
  obtain ⟨M, b, b', hM⟩ := distinguished_cocone_triangle (t • 𝟙 (T.obj A))
  obtain ⟨L, l', l'', hL⟩ := distinguished_cocone_triangle (T.map l)
  let ρ : x.R →ₐ[k] End (𝟙_ (ColoursQCoh hm S)) := functionsAt hm x hx
  have hρ (r) : (functionsAt hm x hx).symm (ρ r) = r := (functionsAt hm x hx).symm_apply_apply r
  let ψ (A : P.obj) := functionValues (initialPoint f A) (isStronglyInitial_initialPoint f A)
  obtain ⟨κ, hκ⟩ := exists_image_iso_of_edge hx f (snd_memberPoint hg B) (ha B) (adj B) adjF adjQ ρ
  have h₁ : p.map (t • 𝟙 (T.obj A)) = p.map (unitScalar (baseFunctions hm Y hx t) _) :=
    congrArg p.map (hsmul t _)
  have hM' : e.homBijectiveFrom (hoObj (structureSheaf Y)) (p.obj M) := by
    obtain ⟨Q₀, ⟨adj₀⟩⟩ := (isLeftAdjoint_hoPull hY.1.2.1
      (pointSlice.toBase Y (imagePoint f A.right))
        (HomInitial.isStronglyInitial_identity _)).exists_rightAdjoint
    obtain ⟨κ, hκ⟩ := exists_image_iso_of_edge hx f (snd_memberPoint hg A) (ha A) (adj A) adjF
      adj₀ ρ
    obtain ⟨M₀, q₀, d₀, hM₀⟩ := Pretriangulated.distinguished_cocone_triangle
      (Q₀.map ((ψ A.right).symm (A.hom.hom t)))
    have h₂ (x : p.obj ((G A).obj (𝟙_ _)) ⟶ p.obj ((G A).obj (𝟙_ _)))
        (hx : x ≫ κ.hom = κ.hom ≫ Q₀.map ((ψ A.right).symm (A.hom.hom t))) :
        Q₀.map ((ψ A.right).symm (A.hom.hom t)) ≫ κ.inv = κ.inv ≫ x := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hx, Category.assoc, κ.hom_inv_id]
      exact Category.comp_id x
    have h₃ := hκ t
    rw [hρ] at h₃
    exact (e.homBijectiveFrom _).prop_of_iso (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ hM₀
      (p.map_distinguished _ hM) κ.symm κ.symm (h₂ _ ((congrArg (· ≫ κ.hom) h₁).trans h₃))))
        (hu adj₀ _ ((ψ A.right).apply_symm_apply _) hM₀)
  rw [hT φ w hh] at hN
  have hN' (i : ℤ) :
      Module.Finite x.R ((homFunctor x.R p (hoObj (structureSheaf Y))).obj (N⟦i⟧)) := by
    obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hm Y
    let a : toColours hm Y ⋙ pullbackColourMap hm (Prestack.prod.snd S Y) ⊣ p := aE.comp adjF
    let u : (toColours hm Y ⋙ pullbackColourMap hm (Prestack.prod.snd S Y)).obj
        (hoObj (structureSheaf Y)) ≅ 𝟙_ _ :=
      (pullbackColourMap hm (Prestack.prod.snd S Y)).mapIso j ≪≫ (Functor.Monoidal.εIso _).symm
    have := finite_sections_of_point hm hx (ha A) (adj A) (hom_app_edgeMk g φ) hh w hφ hφ' hN i
    exact finite_homFunctor_of_adjunction a u _
  refine isBijectiveUpToTorsion_of_isBijectiveAt (p := p) (P := T.obj B) (fun i' =>
    isBijectiveAt_of_images.{u, u + 1} hO (factorsFiniteSums_obj adje hO) hm' ht hN hM hM' hN'
      (fun i => ?_) hL ?_ ?_ (φ' := T.map γ - 𝟙 _) ?_ (a := T.map i) (r := T.map r) ?_ ?_ i')
    κ (fun r => (ψ B.right).symm (B.hom.hom r)) ?_ ?_
  · obtain ⟨s, hs⟩ := hF w hh hN i
    refine ⟨s, Eq.trans ?_ hs⟩
    congr 1
    ext x
    exact exists_congr fun f => and_congr_right fun _ => exists_congr fun r => by rw [hsmul]; rfl
  · intro H _ _ y
    obtain ⟨n, hn⟩ := exists_pow_eq_zero_of_point hm hx (ha A) (adj A) (ha A') (adj A')
      (hom_app_edgeMk g l) hh' w' hl' hl'' (hT l w' hh' ▸ hL) H y
    exact ⟨n, by rwa [hsmul]⟩
  · rw [hsmul]
    exact isIso_unitScalar_of_point hm hx (ha A') (adj A') ht'
  · rw [← hT φ w hh, Preadditive.sub_comp, Preadditive.comp_sub, ← T.map_comp, hl, T.map_comp,
      Category.id_comp, Category.comp_id]
  · rw [← T.map_comp, hr, T.map_id]
  · rw [Preadditive.comp_sub, ← T.map_comp, hi, Category.comp_id, sub_self]
  · intro r hr h₀
    exact hr (hB r ((ψ B.right).symm.injective (h₀.trans (map_zero _).symm)))
  · intro r
    have h₃ := hκ r
    rw [hρ] at h₃
    exact (congrArg (p.map · ≫ κ.hom) (hsmul r _)).trans h₃

end SatakeTheory.MainEquivalence
