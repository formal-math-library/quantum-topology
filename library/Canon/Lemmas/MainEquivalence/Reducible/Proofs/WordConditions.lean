import Canon.Lemmas.MainEquivalence.HighestParts.DegreeParts
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ColourWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LeviCharacters
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordColours
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordContractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ExteriorClasses

/-!
# Weights of words

Let `P` be a parabolic subgroup of `G` with the Levi subgroup `M`, and let `g` be a character of
`P`. Words of graded representations of `G`, times a power of `g` of the opposite weight, have
weights at most zero on the reduced local systems of `P`. The projections to their highest parts
become isomorphisms modulo the sheaves of negative weights on the local systems of `M`.

## Main results

* `SatakeTheory.MainEquivalence.weightsLE_labelWords`: the weights of words.
* `SatakeTheory.MainEquivalence.weightsLE_sheavesWith`: words with a fixed factor.
* `SatakeTheory.MainEquivalence.prop_map_projectWith`: their projections.
-/

universe u

open CategoryTheory MonoidalCategory HopfAlgebra DerivedGeometry DerivedGeometry.Prestack SSet
  InfinityCat LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
  SatakeTheory.CoarseFunctor SatakeTheory.DerivedFoundations _root_.MainEquivalence AlgebraicGeometry
  LanglandsTheory SatakeTheory.MainEquivalence Functor.OplaxMonoidal

noncomputable section

namespace MainEquivalence

/-- Products of two projections, in the other order. -/
private theorem prop_whiskerLeft_swap {C W : Type*} [Category* C] [MonoidalCategory C]
    [BraidedCategory C] [Category* W] [MonoidalCategory W] [BraidedCategory W] {q : C ⥤ W}
    [q.Braided] {L A B : C} {l G G' : W} {m : L ⊗ A ≅ B} {θ : q.obj L ⟶ l} {φ : q.obj A ⟶ G}
    {φ' : q.obj B ⟶ G'} {m' : l ⊗ G ≅ G'}
    (h : q.map m.hom ≫ φ' = δ q _ _ ≫ (θ ⊗ₘ φ) ≫ m'.hom) {P : MorphismProperty W} [P.RespectsIso]
    {K K' : W} (i : K ≅ K') (hP : P (K' ◁ φ')) : P (K ◁ (δ q _ _ ≫ (φ ⊗ₘ θ))) := by
  have h₁ : δ q _ _ ≫ (φ ⊗ₘ θ) =
      q.map ((β_ A L).hom ≫ m.hom) ≫ φ' ≫ m'.inv ≫ (β_ G l).inv := by
    rw [Functor.map_comp, Category.assoc, reassoc_of% h, Iso.hom_inv_id_assoc,
      Functor.map_braiding]
    simp
  have h₂ : K ◁ (δ q _ _ ≫ (φ ⊗ₘ θ)) = (i ⊗ᵢ q.mapIso (β_ A L ≪≫ m)).hom ≫ K' ◁ φ' ≫
      (i ⊗ᵢ (β_ G l ≪≫ m')).inv := by
    rw [h₁]
    simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, tensorIso_hom, tensorIso_inv,
      Functor.map_comp, MonoidalCategory.tensorHom_def, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      hom_inv_whiskerRight_assoc]
  rw [h₂]
  exact (P.cancel_left_of_respectsIso _ _).2 ((P.cancel_right_of_respectsIso _ _).2 hP)

namespace LabelWord

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {x : point k ⟶ schemeDeRham X} {BG BM : Prestack k} {b : BM ⟶ BG} {𝒱 : Type*} [Category* 𝒱]
  [MonoidalCategory 𝒱] {V : 𝒱 ⥤ sheafColours BG} [V.Monoidal] {V' : 𝒱 ⥤ sheafColours BM}
  [V'.Monoidal] {τ : V ⋙ colourPullback b ⟶ V'} {Φ : ∀ a : LabelWord x 𝒱,
    (colourPullback (localSystemsMap X b)).obj (a.sheaf V) ⟶ a.sheaf V'} {N : 𝒱} {a : LabelWord x 𝒱}

/-- Projections of words with a fixed factor are those of longer words. -/
theorem prop_whiskerLeft_projectWith
    (h : (colourPullback (localSystemsMap X b)).map (multiplyWord x V (𝟭 _) N _ _ _).hom ≫
      Φ ((mul N).obj a) = δ (colourPullback (localSystemsMap X b)) _ _ ≫
        (projectValue x τ N ⊗ₘ Φ a) ≫ (multiplyWord x V' (𝟭 _) N _ _ _).hom)
    {P : MorphismProperty (sheafColours (localSystems X BM))} [P.RespectsIso]
    {A A' : sheafColours (localSystems X BM)} (i : A ≅ A') (hP : P (A' ◁ Φ ((mul N).obj a))) :
    P (A ◁ a.projectWith τ Φ N) :=
  prop_whiskerLeft_swap h i hP

end LabelWord

end MainEquivalence

namespace SatakeTheory.MainEquivalence

/-- Products of colours with an inverse image, as sheaves. -/
theorem nonempty_inv_tensor_iso {k : Type u} [Field k] [CharZero k]
    [SSet.Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {Z Z' : Prestack k} (A : ColoursQCoh hm Z) (q : Z ⟶ Z') (Y : ColoursQCoh hm Z') :
    Nonempty ((toColours hm Z).inv.obj (A ⊗ (pullbackColourMap hm q).obj Y) ≅
      (tensorClass (toSkeleton A)).obj ((inverseImage q).obj ((toColours hm Z').inv.obj Y))) := by
  obtain ⟨i⟩ := nonempty_tensorClass_comp_toColours_iso A rfl
  exact ⟨(toColours hm Z).inv.mapIso (whiskerLeftIso A ((pullbackColourMap hm q).mapIso
    ((toColours hm Z').asEquivalence.counitIso.app Y).symm ≪≫ (toColoursPull hm q).symm.app _) ≪≫
      (i.app _).symm) ≪≫ ((toColours hm Z).asEquivalence.unitIso.app _).symm⟩

variable {k : Type u} [Field k] {H Λ A B : Type u} [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]

/-- **Labels of one degree** have weights at most this degree. -/
theorem hasWeightsLE_of_degree {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℤ}
    {V : (levelRepresentations ψ).FullSubcategory}
    (hV : HasWeight (degreeCocharacter k H) w V.obj) : HasWeightsLE ψ w
      ((FDComod.corestrict (graphHom (.id k H) 1).toCoalgHom).obj V.obj).toComod := fun n hn v => by
  have h := act_levelCocharacter (BialgHom.comp_id ψ) hV (n - w) v
  have h' := FDComod.act_weightFunctional_mem (levelCocharacter ψ) V.obj (n - w) v
  rw [V.property _ (sub_pos.2 hn), Submodule.mem_bot] at h'
  rw [h', sub_add_cancel] at h
  exact (TensorProduct.rid k _).injective (h.symm.trans (map_zero _).symm)

variable [CharZero k] [Algebra.FiniteType k A] {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
  {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  (hD : IsLeviDatum φ l π ι ρ ζ) {BG BM BL : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηM : classifyingPoints k B ⟶ BM.obj} (hηM : IsClassifyingStack k B ηM)
  {ηL : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ BL.obj} (D : ParabolicStack π ι ρ η ηM)
  {g : GroupLike k A} {r : D.stack ⟶ BL}
  (hr : IsInducedClassifyingMap (groupLikeHom g⁻¹) D.toStack ηL r)
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (x : point k ⟶ schemeDeRham X)

section Words

variable {G : _} (hG : IsRealisation η G)

include hD hηM

/-- **Words of labels of one degree** on the local systems of a parabolic subgroup have weights at
most the sum of the degrees. -/
theorem weightsLE_labelWords {n : ℕ} {b : ℤ} {a : Fin n → ℤ} {U : (levelRepresentations
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory} {W : Fin n → _}
    (hU : HasWeight (degreeCocharacter k H) b U.obj)
    (hW : ∀ j, HasWeight (degreeCocharacter k H) (a j) (W j).obj) {d : ℤ}
    {K : FDComod.{u, u} k B} [Simple K] (hK : HasWeight ζ d K) {c : SheafClasses BM}
    (hc : IsRepresentationClass ηM (degreeZero K) c) (P : sheafColours (pointTuples X n)) :
    let V := (levelRepresentations _).ι ⋙
      FDComod.corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    D.weightsLE x ζ (b + ∑ j, a j + d) ((tensorClass (pullbackClass (D.toLeviSystems X x ≫
      evaluationAt x BM) c)).obj ((inverseImage (D.toWholeSystems X x)).obj ((ofSheafColours _).obj
        ((labelWords x V (𝟭 _) n).obj ((U, W), P))))) := by
  intro V
  obtain ⟨N, E, hE, ⟨j⟩⟩ := exists_isColour_labelWords x V (𝟭 _) (U, W) P
  let e : Option (ULift.{u} (Fin n)) ≃ RanTuples.Labels.{u} n :=
    (Equiv.optionCongr Equiv.ulift).trans ((finSuccEquiv n).symm.trans Equiv.ulift.symm)
  obtain ⟨N', h'⟩ := hE.exists_tensor_value (c := toSkeleton (V.obj U)) x e
  rw [lift_comp_universalMap] at h'
  let R := FDComod.corestrict (k := k) (graphHom (.id k H) 1).toCoalgHom
  have h₁ : ∀ o : Option (ULift.{u} (Fin n)), IsRepresentationClass η
        (degreeZero (o.elim (R.obj U.obj) fun i => R.obj (W i.down).obj))
        (o.elim (toSkeleton (V.obj U)) fun i => toSkeleton (V.obj (W i.down))) ∧
      HasWeightsLE (ζ.comp (ι.comp π)) (o.elim b fun i => a i.down)
        (o.elim (R.obj U.obj) fun i => R.obj (W i.down).obj).toComod := by
    rw [hD.comp_comp_eq]
    exact Option.forall.2 ⟨⟨hG.isRepresentationClass_sheaves _, hasWeightsLE_of_degree hU⟩,
      fun i => ⟨hG.isRepresentationClass_sheaves _, hasWeightsLE_of_degree (hW i.down)⟩⟩
  have h := h'.weightsLE hD hηM D (fun i => (h₁ (e.symm i)).1) (fun i => (h₁ (e.symm i)).2) x hK hc
  rw [e.symm.sum_comp fun o => o.elim b fun i => a i.down, Fintype.sum_option] at h
  have h₂ : ∑ i : ULift.{u} (Fin n), a i.down = ∑ j, a j := Equiv.ulift.sum_comp a
  rw [show ∑ i : ULift.{u} (Fin n), (some i).elim b (fun i => a i.down) = ∑ j, a j from h₂] at h
  intro 𝒬 h𝒬 hS
  exact 𝒬.prop_of_iso (Functor.mapIso _ (Functor.mapIso _ j.symm)) (h 𝒬 h𝒬 hS)

variable {x} {n w : ℤ} {hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))}
  {χ : sheafColours BL}
  (hχ : IsRepresentationClass ηL (degreeZero (characterComodule _ hn)) (toSkeleton χ))
  (hw : ζ (ι g.1) = AddMonoidAlgebra.single w 1)
  {N : (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory}
  {a : LabelWord x (levelRepresentations
    ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).FullSubcategory} {b d : ℤ}
  {c : Fin a.length → ℤ} (hN : HasWeight (degreeCocharacter k H) d N.obj)
  (hb : HasWeight (degreeCocharacter k H) b a.labels.1.obj)
  (hc : ∀ j, HasWeight (degreeCocharacter k H) (c j) (a.labels.2 j).obj)
  (h : d + (b + ∑ j, c j) = n * w)

include hr hχ hw hN hb hc h

/-- **Words with a fixed factor** of degree `n w`, times a character of weight `- n w`, have weights
at most zero. -/
theorem weightsLE_sheavesWith :
    let V := (levelRepresentations ((AddMonoidAlgebra.mapDomainBialgHom k l).comp φ)).ι ⋙
      FDComod.corestrict (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves
    D.weightsLE x ζ 0 ((ofSheafColours _).obj ((colourPullback (fibreProduct.fst _ _ ≫
      localSystemsMap X r)).obj ((colourPullback (evaluationAt x BL)).obj χ) ⊗
        (colourPullback (D.toWholeSystems X x)).obj ((LabelWord.sheavesWith V N).obj a))) := by
  intro V
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  have := simple_characterComodule ((g ^ (-n) : GroupLike k A).2.map ι)
  obtain ⟨s, hs, -⟩ := exists_isRepresentationClass hηM
  let K := degreeZero (characterComodule _ ((g ^ (-n) : GroupLike k A).2.map ι))
  have h₁ := weightsLE_labelWords hD hηM D x hG (U := N ⊗ a.labels.1) (W := a.labels.2)
    (hN.tensor hb) hc (hasWeight_character_zpow hw (-n)) (hs K) a.crystal
  rw [show d + b + ∑ j, c j + -n * w = 0 by linear_combination h] at h₁
  obtain ⟨i⟩ := nonempty_inv_tensor_iso (hm := hm) ((colourPullback (fibreProduct.fst _ _ ≫
    localSystemsMap X r)).obj ((colourPullback (evaluationAt x BL)).obj χ)) (D.toWholeSystems X x)
      ((LabelWord.sheavesWith V N).obj a)
  have h₂ : toSkeleton ((colourPullback (fibreProduct.fst (evaluationAt x D.stack) D.ofLevi ≫
      localSystemsMap X r)).obj ((colourPullback (evaluationAt x BL)).obj χ)) =
        pullbackClass (D.toLeviSystems X x ≫ evaluationAt x BM) (s K) := by
    have h₃ {Z : Prestack k} (F : D.stack ⟶ Z) (c) : pullbackClass
        (fibreProduct.fst (evaluationAt x D.stack) D.ofLevi ≫ localSystemsMap X F)
          (pullbackClass (evaluationAt x Z) c) = pullbackClass (fibreProduct.fst
            (evaluationAt x D.stack) D.ofLevi ≫ evaluationAt x D.stack) (pullbackClass F c) := by
      rw [pullbackClass_pullbackClass, pullbackClass_pullbackClass, Category.assoc, Category.assoc,
        localSystemsMap_comp_evaluationAt]
    exact (toSkeleton_pullbackColourMap hm _ _).trans
      ((congrArg _ (toSkeleton_pullbackColourMap hm _ _)).trans
        ((h₃ r _).trans ((congrArg _ (pullbackClass_toLevi_eq hD D hr hχ (hs K)).symm).trans
          ((h₃ D.toLevi _).symm.trans (pullbackClass_pullbackClass _ _ _)))))
  let j : (LabelWord.sheavesWith V N).obj a ≅ (labelWords x V (𝟭 _) a.length).obj
      ((N ⊗ a.labels.1, a.labels.2), a.crystal) :=
    β_ _ _ ≪≫ multiplyWord x V (𝟭 _) N a.labels.1 a.labels.2 a.crystal
  intro 𝒬 h𝒬 hS
  have h₄ := 𝒬.prop_of_iso ((tensorClass _).mapIso ((inverseImage (D.toWholeSystems X x)).mapIso
    ((ofSheafColours _).mapIso j.symm))) (h₁ 𝒬 h𝒬 hS)
  rw [← h₂] at h₄
  exact 𝒬.prop_of_iso i.symm h₄

end Words

section Projections

variable {G' : _} (hG' : IsRealisation ηM G') [Algebra.FiniteType k B] {n w : ℤ}
  {hn : IsGroupLikeElem k (AddMonoidAlgebra.single n (1 : k))} {χ : sheafColours BL}
  (hχ : IsRepresentationClass ηL (degreeZero (characterComodule _ hn)) (toSkeleton χ))

include hηM hr hχ

omit [IsProper X.hom] in
/-- The value of a character on the local systems of the Levi subgroup. -/
theorem nonempty_value_iso_character : Nonempty ((colourPullback (localSystemsMap X
      (D.ofLevi ≫ r))).obj ((colourPullback (evaluationAt x BL)).obj χ) ≅
    (colourPullback (evaluationAt x BM)).obj (hG'.sheaves.obj (characterComodule _
      ((g ^ (-n) : GroupLike k A).2.map ι)))) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  refine CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 ((toSkeleton_pullbackColourMap hm _ _).trans
    ((congrArg _ (toSkeleton_pullbackColourMap hm _ _)).trans
      (Eq.trans ?_ (toSkeleton_pullbackColourMap hm _ _).symm)))
  rw [← pullbackClass_ofLevi_eq hηM D hr hχ (hG'.isRepresentationClass_sheaves _),
    pullbackClass_pullbackClass, pullbackClass_pullbackClass, localSystemsMap_comp_evaluationAt]

variable {x} {b : BM ⟶ BG} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱 ⥤ sheafColours BG} [V.Monoidal] {V' : 𝒱 ⥤ sheafColours BM} [V'.Monoidal]
  {τ : V ⋙ colourPullback b ⟶ V'} {Φ : ∀ a : LabelWord x 𝒱,
    (colourPullback (localSystemsMap X b)).obj (a.sheaf V) ⟶ a.sheaf V'} {N : 𝒱} {a : LabelWord x 𝒱}
  (h : (colourPullback (localSystemsMap X b)).map (multiplyWord x V (𝟭 _) N _ _ _).hom ≫
    Φ ((LabelWord.mul N).obj a) = δ (colourPullback (localSystemsMap X b)) _ _ ≫
      (projectValue x τ N ⊗ₘ Φ a) ≫ (multiplyWord x V' (𝟭 _) N _ _ _).hom)

include h in
/-- **Projections of words with a fixed factor**, times a character of weight `- n w`. -/
theorem prop_map_projectWith (hw : ζ (ι g.1) = AddMonoidAlgebra.single w 1)
    {P : MorphismProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BM)))}
    [P.RespectsIso] (hP : ∀ {K : FDComod.{u, u} k B}, HasWeight ζ (-(n * w)) K →
      Module.finrank k K = 1 → P ((ofSheafColours _).map ((colourPullback (evaluationAt x BM)).obj
        (hG'.sheaves.obj K) ◁ Φ ((LabelWord.mul N).obj a)))) :
    P ((ofSheafColours _).map (pulledValue x (D.ofLevi ≫ r) χ ◁ a.projectWith τ Φ N)) := by
  obtain ⟨i⟩ := nonempty_value_iso_character hηM D hr x hG' hχ
  exact LabelWord.prop_whiskerLeft_projectWith (P := P.inverseImage (ofSheafColours _)) h i
    (hP (neg_mul n w ▸ hasWeight_character_zpow hw (-n)) (Module.finrank_self k))

end Projections

end SatakeTheory.MainEquivalence

end
