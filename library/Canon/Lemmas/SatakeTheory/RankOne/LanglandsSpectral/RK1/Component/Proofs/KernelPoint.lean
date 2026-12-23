import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Component.Proofs.SliceValues

/-!
# A kernel at a point of a derived point

Let `W = U × O` and let a kernel functor to the sheaves on `A` take the pushforward of the unit
along `j : O ⟶ W` at a point `σ` of `U` to the sum of its value at the skyscraper at the closed
point and a shift of it.  Then the kernel on the slice `O × A` comes from `A`: pushforward to `A`
of that restriction is then split.

See more: Ben-Zvi, Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RankOne.DerivedPoint.exists_iso_pullback_of_split`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  MonoidalCategory CartesianMonoidalCategory InfinityCat InfinityCat.Operators InfinityFoundations
  DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DerivedGeometry.Prestack
  SatakeTheory.RankOne.DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RankOne

open _root_.LanglandsSpectral.RankOne

attribute [local instance] DivisionRing.toRatAlgebra RK1.quasicategory_hoSheaves
  RK1.preadditive_hoSheaves RK1.hasShift_hoSheaves RK1.hasZeroObject_hoSheaves
  RK1.additive_shift_hoSheaves RK1.pretriangulated_hoSheaves
  preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap

/-- An invertible object has the endomorphisms of the unit and no more maps from its shift. -/
theorem invertible_hom_conditions {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasShift C ℤ] [∀ X : C, (MonoidalCategory.tensorRight X).CommShift ℤ]
    {V N : C}
    (i : V ⊗ N ≅ 𝟙_ C) (i' : N ⊗ V ≅ 𝟙_ C) (hneg : ∀ f : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ 𝟙_ C, f = 0)
    (hend : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≠ 0 → IsIso f) (h₀ : ¬IsZero (𝟙_ C)) :
    (∀ f : V⟦(1 : ℤ)⟧ ⟶ V, f = 0) ∧ (∀ f : V ⟶ V, f ≠ 0 → IsIso f) ∧ ¬IsZero V := by
  let F := MonoidalCategory.tensorRight V
  have : F.IsEquivalence := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso i i'
  let e : V⟦(1 : ℤ)⟧ ≅ F.obj ((𝟙_ C)⟦(1 : ℤ)⟧) :=
    (shiftFunctor C (1 : ℤ)).mapIso (λ_ V).symm ≪≫ ((F.commShiftIso (1 : ℤ)).app _).symm
  refine ⟨fun f => ?_, fun f hf => ?_, fun h => h₀ ?_⟩
  · obtain ⟨g, hg⟩ := F.map_surjective (e.inv ≫ f ≫ (λ_ V).inv)
    rw [hneg g, F.map_zero] at hg
    rw [← cancel_epi e.inv, ← cancel_mono (λ_ V).inv, Category.assoc, ← hg, comp_zero, zero_comp]
  · obtain ⟨g, hg⟩ := F.map_surjective ((λ_ V).hom ≫ f ≫ (λ_ V).inv)
    have hg₀ : g ≠ 0 := fun h => hf (by
      rw [h, F.map_zero] at hg
      rw [← cancel_epi (λ_ V).hom, ← cancel_mono (λ_ V).inv, Category.assoc, ← hg, comp_zero,
        zero_comp])
    have := hend g hg₀
    have : IsIso ((λ_ V).hom ≫ f ≫ (λ_ V).inv) := hg ▸ inferInstance
    have := IsIso.of_isIso_comp_left (λ_ V).hom (f ≫ (λ_ V).inv)
    exact IsIso.of_isIso_comp_right f (λ_ V).inv
  · have h' : IsZero (F.obj (𝟙_ C)) := h.of_iso (λ_ V)
    rw [IsZero.iff_id_eq_zero]
    exact F.map_injective (h'.eq_of_src _ _)

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The first component of a map into a product, followed by a map. -/
theorem prodLift_fst_comp {W X Y Z : Prestack k} (a : W ⟶ X) (b : W ⟶ Y) (h : X ⟶ Z) :
    Prestack.prod.lift a b ≫ Prestack.prod.fst X Y ≫ h = a ≫ h := by
  rw [← Category.assoc, Prestack.prod.lift_fst]

omit [CharZero k] in
/-- The second component of a map into a product, followed by a map. -/
theorem prodLift_snd_comp {W X Y Z : Prestack k} (a : W ⟶ X) (b : W ⟶ Y) (h : Y ⟶ Z) :
    Prestack.prod.lift a b ≫ Prestack.prod.snd X Y ≫ h = b ≫ h := by
  rw [← Category.assoc, Prestack.prod.lift_snd]

variable [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {O : Prestack k} (D : DerivedPoint hm O)

/-- **A kernel with split value at a point comes from the second factor** on the slice at the
point. -/
theorem DerivedPoint.exists_iso_pullback_of_split {U A : Prestack k}
    (hU : HasAffineDiagonal U.proj) (hUp : InfinityCat.IsPresentable.{u} (QCoh U : SSet.{u + 1}))
    (hO : IsPerfectArtinStack O) (hWd : HasAffineDiagonal (Prestack.prod U O).proj)
    (hWp : InfinityCat.IsPresentable.{u} (QCoh (Prestack.prod U O) : SSet.{u + 1}))
    (σ : Prestack.point k ⟶ U) {s : Prestack.point k ⟶ D.base}
    {z : hoFunctor.obj (QCoh U : SSet.{u + 1})}
    (ez : ((hoPullback σ).op ⋙ yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy z)
    {x₂ x₃ : hoFunctor.obj (QCoh (Prestack.prod U O) : SSet.{u + 1})}
    (e₂ : ((hoPullback (Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O))).op ⋙
      yoneda.obj (unitSheaf O)).RepresentableBy x₂)
    (e₃ : ((hoPullback (s ≫ D.baseIncl ≫ Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O))).op ⋙
      yoneda.obj (unitSheaf (Prestack.point k))).RepresentableBy x₃)
    {S : underlyingQCat (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)) ⟶
      underlyingQCat (qcohMonoidal hm A)}
    (adjS : InfinityCat.Adjunction (underlyingFunctor (C := qcohMonoidal hm A)
      (D := qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A))
      (isSymMonFunctor_pullback hm (Prestack.prod.snd (Prestack.prod U O) A))) S)
    {T : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⊗
       (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) ⟶
      (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1})}
    (hT : (qcohMonoidal hm (Prestack.prod (Prestack.prod U O) A)).IsTensorProduct T)
    (K : (QCoh (Prestack.prod (Prestack.prod U O) A) : SSet.{u + 1}) _⦋0⦌)
    {N : ColoursQCoh hm (Prestack.prod (Prestack.prod U O) A)}
    (hKN : (hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj (hoObj K) ⊗ N ≅ 𝟙_ _)
    (hneg : ∀ f : (𝟙_ (ColoursQCoh hm A))⟦(1 : ℤ)⟧ ⟶ 𝟙_ _, f = 0)
    (hend : ∀ f : 𝟙_ (ColoursQCoh hm A) ⟶ 𝟙_ _, f ≠ 0 → IsIso f)
    (h₀ : ¬IsZero (𝟙_ (ColoursQCoh hm A)))
    (hsplit : let l :=
      (hoFunctor.map (underlyingPullback (Prestack.prod.fst (Prestack.prod U O) A) ≫
        (lift (𝟙 _) (SSet.const K) ≫ T) ≫ S.hom)).toFunctor
      Nonempty (l.obj x₂ ≅ (l.obj x₃)⟦(1 : ℤ)⟧ ⊞ l.obj x₃)) :
    ∃ Y, Nonempty ((pullbackColourMap hm (Prestack.prod.snd O A)).obj Y ≅
      (pullbackColourMap hm (Prestack.prod.lift (Prestack.prod.fst O A ≫
        Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O))
        (Prestack.prod.snd O A))).obj ((hoToColours hm (Prestack.prod (Prestack.prod U O) A)).obj
        (hoObj K))) := by
  let W := Prestack.prod U O
  let j : O ⟶ W := Prestack.prod.lift (toPoint O ≫ σ) (𝟙 O)
  let σ₀ : Prestack.point k ⟶ W := s ≫ D.baseIncl ≫ j
  let f : Prestack.prod O A ⟶ Prestack.prod W A :=
    Prestack.prod.lift (Prestack.prod.fst O A ≫ j) (Prestack.prod.snd O A)
  let f₀ : A ⟶ Prestack.prod W A := Prestack.prod.lift (toPoint A ≫ σ₀) (𝟙 A)
  let L : hoFunctor.obj (QCoh A : SSet.{u + 1}) ⥤ ColoursQCoh hm A := hoToColours hm A
  let R := hoToColours hm (Prestack.prod W A)
  let K' := R.obj (hoObj K)
  let i' : N ⊗ K' ≅ 𝟙_ _ := β_ N K' ≪≫ hKN
  obtain ⟨Γ, adjΓ, hΓ⟩ := nonempty_kernel_value_iso hm adjS hT K
  -- the skyscraper at the closed point
  obtain ⟨r₃⟩ := exists_representableBy_prod_unitSheaf hWd hWp e₃ A
  obtain ⟨c₃⟩ := nonempty_representableBy_colours hm f₀ r₃
  obtain ⟨idA⟩ := nonempty_pullbackColourMap_id_iso hm A
  obtain ⟨v₃⟩ := nonempty_pushforward_tensor_iso adjΓ c₃ hKN i'
    (pullbackColourMapComp hm f₀ (Prestack.prod.snd W A) ≪≫
      eqToIso (congrArg (pullbackColourMap hm) (Prestack.prod.lift_snd _ _)) ≪≫ idA) Adjunction.id
  -- the pushforward of the unit
  obtain ⟨r⟩ := exists_representableBy_prod_unitSheaf hU hUp ez O
  let x' := r.uniqueUpToIso e₂
  let Φ : Prestack.prod W A ⟶ Prestack.prod U (Prestack.prod O A) :=
    Prestack.prod.lift (Prestack.prod.fst W A ≫ Prestack.prod.fst U O)
    (Prestack.prod.lift (Prestack.prod.fst W A ≫ Prestack.prod.snd U O) (Prestack.prod.snd W A))
  have hΦ : IsIso Φ := by
    refine ⟨Prestack.prod.lift (Prestack.prod.lift (Prestack.prod.fst U (Prestack.prod O A))
      (Prestack.prod.snd U (Prestack.prod O A) ≫ Prestack.prod.fst O A))
      (Prestack.prod.snd U (Prestack.prod O A) ≫ Prestack.prod.snd O A), ?_, ?_⟩
    all_goals
      simp only [Φ, W]
      repeat' apply Prestack.prod.hom_ext
      all_goals simp only [Category.assoc, Category.id_comp, Prestack.prod.lift_fst,
          Prestack.prod.lift_snd, prodLift_fst_comp, prodLift_snd_comp]
  have : InfinityCat.IsEquivalence (underlyingPullback Φ) := by
    have : IsIso (underlyingPullback Φ) := ⟨underlyingPullback (inv Φ),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
    exact isEquivalence_of_isIso _
  have := isEquivalence_hoFunctor_map this
  obtain ⟨r'⟩ := exists_representableBy_prod_unitSheaf hU hUp ez (Prestack.prod O A)
  have hf : f ≫ Φ = Prestack.prod.lift (toPoint (Prestack.prod O A) ≫ σ) (𝟙 _) := by
    simp only [f, Φ, j]
    repeat' apply Prestack.prod.hom_ext
    all_goals simp only [Category.assoc, Category.id_comp, Category.comp_id,
      Prestack.prod.lift_fst, Prestack.prod.lift_snd, prodLift_fst_comp]
    all_goals rw [← Category.assoc, toPoint_ext (Prestack.prod.fst O A ≫ toPoint O)
      (toPoint (Prestack.prod O A))]
  obtain ⟨r''⟩ := Functor.RepresentableBy.nonempty_of_square (A := hoPullback Φ)
    (B := 𝟭 (hoFunctor.obj (QCoh (Prestack.prod O A) : SSet.{u + 1}))) (G' := hoPullback f)
    (eqToIso (by rw [← hoPullback_comp, hf]) ≪≫ (Functor.rightUnitor _).symm) r'
  let r₂ := r''.ofIsoObj (show (hoPullback (Prestack.prod.fst W A)).obj x₂ ≅
      (hoPullback Φ).obj ((hoPullback (Prestack.prod.fst U (Prestack.prod O A))).obj z) from
    (hoPullback (Prestack.prod.fst W A)).mapIso x'.symm ≪≫
      (eqToIso (show hoPullback (Prestack.prod.fst U O) ⋙ hoPullback (Prestack.prod.fst W A) =
        hoPullback (Prestack.prod.fst U (Prestack.prod O A)) ⋙ hoPullback Φ by
          rw [← hoPullback_comp, ← hoPullback_comp, Prestack.prod.lift_fst])).app z)
  obtain ⟨c₂⟩ := nonempty_representableBy_colours hm f r₂
  obtain ⟨P', adjP', -⟩ := exists_cocontinuous_pushforward_prodSnd hm hO A
  obtain ⟨Q, adjQ, -⟩ := RK1.exists_colourAdjunction (C := qcohMonoidal hm A)
    (D := qcohMonoidal hm (Prestack.prod O A)) (isSymMonFunctor_pullback hm (Prestack.prod.snd O A))
    adjP'
  obtain ⟨v₂⟩ := nonempty_pushforward_tensor_iso adjΓ c₂ hKN i'
    (pullbackColourMapComp hm f (Prestack.prod.snd W A) ≪≫
      eqToIso (congrArg (pullbackColourMap hm) (Prestack.prod.lift_snd _ _))) adjQ
  -- the two values
  obtain ⟨e₂'⟩ := hΓ x₂
  obtain ⟨e₃'⟩ := hΓ x₃
  let M := (pullbackColourMap hm f).obj K'
  let V := (pullbackColourMap hm f₀).obj K'
  let : L.CommShift ℤ := (chosenColours hm A).commShift
  have : L.IsTriangulated := (chosenColours hm A).isTriangulated
  obtain ⟨es⟩ := hsplit
  have : L.IsEquivalence := isEquivalence_underlyingToColours _
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  let eV : L.obj _ ≅ V := e₃' ≪≫ v₃
  let eM : Q.obj M ≅ V⟦(1 : ℤ)⟧ ⊞ V :=
    (e₂' ≪≫ v₂).symm ≪≫ L.mapIso es ≪≫ L.mapBiprod _ _ ≪≫
      biprod.mapIso ((L.commShiftIso (1 : ℤ)).app _ ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso eV) eV
  -- the closed point
  let v := Prestack.prod.fst O A
  let e' : D.closedPoint v ⟶ A := D.incl v ≫ Prestack.prod.snd O A
  let F' := pullbackColourMap hm e'
  have hF' : F'.IsEquivalence := by
    have := isEquivalence_hoFunctor_map (D.isEquivalence_closedPoint_prodFst A)
    let Lc : hoFunctor.obj (QCoh (D.closedPoint v) : SSet.{u + 1}) ⥤ _ :=
      hoToColours hm (D.closedPoint v)
    have : Lc.IsEquivalence := isEquivalence_underlyingToColours _
    have : L.IsEquivalence := isEquivalence_underlyingToColours _
    have : (hoPullback e' ⋙ Lc).IsEquivalence := inferInstance
    have : (L ⋙ F').IsEquivalence := @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (underlyingToColoursIso (C := qcohMonoidal hm A) (D := qcohMonoidal hm (D.closedPoint v))
        (isSymMonFunctor_pullback hm e')).symm this
    exact Functor.isEquivalence_of_comp_left L F'
  let g₀ : A ⟶ Prestack.prod O A := Prestack.prod.lift (toPoint A ≫ s ≫ D.baseIncl) (𝟙 A)
  have hg₀ : Hom.points g₀ ≫ Hom.points v = Hom.points (toPoint A ≫ s) ≫ Hom.points D.baseIncl :=
    congrArg Hom.points (show g₀ ≫ v = (toPoint A ≫ s) ≫ D.baseIncl from
      (Prestack.prod.lift_fst _ _).trans (Category.assoc _ _ _).symm)
  let g : A ⟶ D.closedPoint v := ObjectProperty.homMk (Over.homMk
    (Limits.pullback.lift (Hom.points g₀) (Hom.points (toPoint A ≫ s)) hg₀)
    (by
      change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst _ _ ≫ (Prestack.prod O A).proj =
        A.proj
      rw [pullback.lift_fst_assoc, Hom.points_proj]))
  have hg : g ≫ D.incl v = g₀ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pullback.lift_fst _ _ _))
  let G' := pullbackColourMap hm g
  have hge : g ≫ e' = 𝟙 A := by
    rw [← Category.assoc, hg]
    exact Prestack.prod.lift_snd _ _
  let γ : F' ⋙ G' ≅ 𝟭 _ := pullbackColourMapComp hm g e' ≪≫
    eqToIso (congrArg (pullbackColourMap hm) hge) ≪≫ idA
  have : (F' ⋙ G').IsEquivalence := Functor.isEquivalence_of_iso γ.symm
  have : G'.IsEquivalence := Functor.isEquivalence_of_comp_left F' G'
  have hgf : g₀ ≫ f = f₀ := by
    simp only [g₀, f, f₀, σ₀]
    repeat' apply Prestack.prod.hom_ext
    all_goals simp only [Category.assoc, Prestack.prod.lift_fst, Prestack.prod.lift_snd,
      prodLift_fst_comp]
  let I := pullbackColourMap hm (D.incl v)
  let eI : I.obj M ≅ F'.obj V := G'.preimageIso
    ((pullbackColourMapComp hm g (D.incl v)).app M ≪≫
      eqToIso (congrArg (fun φ => (pullbackColourMap hm φ).obj M) hg) ≪≫
      (pullbackColourMapComp hm g₀ f).app K' ≪≫
      eqToIso (congrArg (fun φ => (pullbackColourMap hm φ).obj K') hgf) ≪≫ (γ.app V).symm)
  let P := pullbackColourMap hm (Prestack.prod.snd O A)
  let δ : P ⋙ I ≅ F' := pullbackColourMapComp hm (D.incl v) (Prestack.prod.snd O A)
  have : (P ⋙ I).IsEquivalence := Functor.isEquivalence_of_iso δ.symm
  let := adjQ.rightAdjointCommShift ℤ
  have := adjQ.commShift_of_leftAdjoint ℤ
  have : Q.IsTriangulated := adjQ.isTriangulated_rightAdjoint
  let aPI := adjQ.comp (D.adj v)
  let vV : Q.obj ((D.push v).obj (I.obj M)) ≅ V :=
    (D.push v ⋙ Q).mapIso (eI ≪≫ (δ.app V).symm) ≪≫ (asIso (aPI.unit.app V)).symm
  obtain ⟨hn, he, hz⟩ := invertible_hom_conditions (C := ColoursQCoh hm A) (V := V)
    (N := (pullbackColourMap hm f₀).obj N)
    (Functor.Monoidal.μIso _ _ _ ≪≫ (pullbackColourMap hm f₀).mapIso hKN ≪≫
      (Functor.Monoidal.εIso _).symm)
    (Functor.Monoidal.μIso _ _ _ ≪≫ (pullbackColourMap hm f₀).mapIso i' ≪≫
      (Functor.Monoidal.εIso _).symm) hneg hend h₀
  obtain ⟨δ₂⟩ := D.nonempty_degree_iso
  exact (D.triangle v).exists_iso_of_biprod adjQ
    ((D.degreeIso v).symm ≪≫ (pullbackColourMap hm (D.toBase v)).mapIso δ₂ ≪≫
      ((pullbackColourMap hm (D.toBase v)).commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso (Functor.Monoidal.εIso _).symm)
    (D.isIso_projectionMap v) M vV eM hn he hz

end SatakeTheory.RankOne.LanglandsSpectral.RankOne

end
