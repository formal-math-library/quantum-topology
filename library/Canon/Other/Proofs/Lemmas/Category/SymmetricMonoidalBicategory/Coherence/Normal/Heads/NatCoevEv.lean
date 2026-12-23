import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.CircleScalar
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.CircleCoev
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.NatCoevLift
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Heads.OutsideFar

/-!
# An insertion interchanges compatibly with a removal

Where the removed letters belong to one pair, the interchange is the passage of a circle past the
inserted pair, once the unit passes a product as it passes its factors. Otherwise it follows from
the straightening of a zigzag, the partner of the second letter being brought next to the pair.

## Main results

* `PairNormal.compatible_natCoev_ev`: the interchange is compatible with reduction.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {e : tensorObj (obj a) (obj b) ⟶ unit}
  {c : unit ⟶ tensorObj (obj a) (obj b)}
  {φ' : zigzagFst e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj a)}
  {φ : zigzagSnd e (c ≫ braiding (obj a) (obj b)) ≅ 𝟙 (obj b)} {L L' L'' : List O}

/-- The slides of a circle past both letters of a pair are one cell between paths. -/
theorem eval_circleSlide_pair (K : List O) :
    (ElbowMove.trans (.lift a (.circleSlide b K)) (.circleSlide a (b :: K))).eval
        (ElbowIsos.ofCusps φ' φ) =
      ((Layers.cons (.of (.coev K)) (.single (.of (.ev (a := a) (b := b) K)))).lift b).evalLift
          obj (ElbowLayer.eval obj e c) a ≪≫
        tensorIso (Iso.refl _)
          ((Layers.cons (.of (.coev K)) (.single (.of (.ev (a := a) (b := b) K)))).evalLift
            obj (ElbowLayer.eval obj e c) b ≪≫
            tensorIso (Iso.refl _) (whiskerLeftIso _ (ρ_ _))) ≪≫
        circleSlideTwice e c (obj a) (obj b) (nest obj K) ≪≫ whiskerLeftIso _ (ρ_ _).symm := by
  have hT : ∀ {x : M} {y y' : M} {g g' g'' : y ⟶ y'} (θ : g ≅ g') (θ' : g' ≅ g''),
      tensorIso (Iso.refl (𝟙 x)) (θ ≪≫ θ') =
        tensorIso (Iso.refl (𝟙 x)) θ ≪≫ tensorIso (Iso.refl (𝟙 x)) θ' := fun θ θ' => by
    ext
    change tensorHom₂ (𝟙 _) (θ.hom ≫ θ'.hom) = tensorHom₂ (𝟙 _) _ ≫ tensorHom₂ (𝟙 _) _
    rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have key : ∀ {x y y' y'' : M} {f : y ⟶ y'} {g : y' ⟶ y''} {h : y ⟶ y''}
      {k : tensorObj x y ⟶ tensorObj x y''} (κ : h ≅ f ≫ g) (F : tensorHom (𝟙 x) (f ≫ g) ≅ k),
      tensorIso (Iso.refl (𝟙 x)) (κ ≪≫ whiskerLeftIso f (ρ_ g).symm) ≪≫
          (whiskerLeftIso (tensorHom (𝟙 x) f) (ρ_ (tensorHom (𝟙 x) g)) ≪≫ compTensorLeft x f g ≪≫
            tensorIso (Iso.refl _) (whiskerLeftIso f (ρ_ g)).symm).symm ≪≫
            whiskerLeftIso (tensorHom (𝟙 x) f) (ρ_ (tensorHom (𝟙 x) g)) ≪≫ compTensorLeft x f g ≪≫
              F =
        tensorIso (Iso.refl (𝟙 x)) κ ≪≫ F := fun {x y y' y'' f g h k} κ F => by
    have hW : tensorIso (Iso.refl (𝟙 x)) (whiskerLeftIso f (ρ_ g).symm) ≪≫
        tensorIso (Iso.refl (𝟙 x)) (whiskerLeftIso f (ρ_ g)) = Iso.refl _ := by
      rw [← hT]
      convert tensorIso_refl (𝟙 x) (f ≫ g) using 2
      ext
      simp
    generalize compTensorLeft x f g = C
    ext
    have hW' := congrArg Iso.hom hW
    simp only [hT, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.refl_hom,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc,
      Bicategory.whiskerLeft_inv_hom_assoc, Iso.inv_hom_id_assoc] at hW' ⊢
    erw [reassoc_of% hW']
  simp only [ElbowMove.eval, eval_circleSlide]
  rw [Layers.evalLift_pair, Layers.evalLift_pair]
  simp only [Iso.trans_assoc]
  congr 1; congr 1; congr 1; congr 1
  have h := key (whiskerLeftIso _ (ρ_ _) ≪≫
      compTensorLeft (obj b) (coevHead c (nest obj K)) (evHead e (nest obj K)) ≪≫
        SymmetricMonoidalBicategoryData.circleSlide e c (obj b) (nest obj K))
    (SymmetricMonoidalBicategoryData.circleSlide e c (obj a) (tensorObj (obj b) (nest obj K)) ≪≫
      whiskerLeftIso _ (ρ_ _).symm)
  simp only [Iso.trans_assoc] at h
  refine h.trans ?_
  rw [Layers.evalLift_pair, circleSlideTwice]
  dsimp only [Layer.eval, ElbowLayer.eval]
  simp only [hT, Iso.trans_assoc]
  congr 3
  refine (?_ : _ = _).trans (Iso.trans_assoc _ _ _)
  rw [← hT, ← hT, Iso.symm_self_id, tensorIso_refl, tensorIso_refl, Iso.refl_trans]

/-- A circle passes an inserted pair by the slides past its letters, given the same on the level
of 2-cells. -/
theorem eval_circle_coev_slides (K : List O)
    (hI : coevHeadNat c (coevHead c (nest obj K) ≫ evHead e (nest obj K)) ≪≫
        whiskerLeftIso _ (circleSlideTwice e c (obj a) (obj b) (nest obj K)) =
      (circleHeadNat e c (coevHead c (nest obj K))).symm) :
    coevHeadPathIso obj e c (.cons (.of (.coev K)) (.single (.of (.ev K)))) ≪≫
        (ElbowMove.prepend (.of (.coev K))
          (.trans (.lift a (.circleSlide b K)) (.circleSlide a (b :: K)))).eval
          (ElbowIsos.ofCusps φ' φ) =
      ((ElbowMove.circle (.of (.coev K))).eval (ElbowIsos.ofCusps φ' φ)).symm := by
  have hn := coevHeadNat_natural c
    (whiskerLeftIso (coevHead c (nest obj K)) (ρ_ (evHead e (nest obj K)))).hom
  simp only [BicatSquare.IsNatural] at hn
  have hI' := congrArg Iso.hom hI
  have hT : ∀ {x : M} {y y' : M} {g g' g'' : y ⟶ y'} (θ : g ⟶ g') (θ' : g' ⟶ g''),
      tensorHom₂ (𝟙 (𝟙 x)) (θ ≫ θ') = tensorHom₂ (𝟙 (𝟙 x)) θ ≫ tensorHom₂ (𝟙 (𝟙 x)) θ' := by
    intros; rw [← HomFunctor.tensorHom₂_comp, Category.comp_id]
  have hp : ∀ {L L' L'' : List O} {f : Layer (ElbowLayer a b) L L'}
      {p q : Layers (ElbowLayer a b) L' L''} (m : ElbowMove a b p q),
      (ElbowMove.prepend f m).eval (ElbowIsos.ofCusps φ' φ) =
        whiskerLeftIso _ (m.eval (ElbowIsos.ofCusps φ' φ)) := fun m => rfl
  rw [hp]
  rw [eval_circleSlide_pair, eval_circle]
  ext
  simp only [coevHeadPathIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc, Bicategory.whiskerLeft_comp,
    Layers.evalAppend, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, hT]
  dsimp only [Layer.eval, ElbowLayer.eval, Layers.eval]
  erw [Bicategory.whiskerLeft_inv_hom_assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc (coevHead c (nest obj K)) (tensorIso _ _).inv]
  erw [(tensorIso (Iso.refl (𝟙 (obj a))) _).inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp,
    ← reassoc_of% hn]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at hI'
  erw [reassoc_of% hI']
  generalize (circleHeadNat e c (coevHead c (nest obj K))).inv = χ
  dsimp [nest, whiskerLeftIso]
  bicategory

namespace PairNormal

/-- The interchange with the empty path is compatible. -/
theorem compatible_coevHeadPathIso_nil (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (L : List O) : Compatible φ (coevHeadPathIso obj e c (Layers.nil (G := ElbowLayer a b) L)) := by
  rw [compatible_iff]
  intro N
  have h : Compatible φ _ :=
    compatible_refl H hφ (Layers.single (.of (.coev (a := a) (b := b) L)))
  convert Compatible.compatibleAt @h N using 1
  simp only [coevHeadPathIso, coevHeadNat_id, Layers.evalAppend, Layers.evalLift]
  generalize tensorId (obj b) (nest obj L) = τ
  generalize tensorId (obj a) (tensorObj (obj b) (nest obj L)) = τ'
  rw [show tensorIso (Iso.refl (𝟙 (obj a))) τ.symm = (tensorIso (Iso.refl (𝟙 (obj a))) τ).symm
    from Iso.ext rfl]
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.refl_hom, Category.assoc, Bicategory.whiskerLeft_comp,
    whiskerLeft_inv_hom_assoc, whiskerLeft_inv_hom]
  dsimp [Layers.eval, Layer.eval]
  bicategory

/-- The interchange with a path is compatible where those with its layers are. -/
theorem compatibleAt_coevHeadPathIso_cons (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {d : ElbowIsos obj a b e c} {N : PairNormal a b L} {K : PairNormal a b L'}
    {f : Layer (ElbowLayer a b) L L'} {p : Layers (ElbowLayer a b) L' L''}
    {η : N.eval obj e c ≫ f.eval obj (ElbowLayer.eval obj e c) ≅ K.eval obj e c}
    (hf : Steps φ N f K η) (h : CompatibleAt φ N ((ElbowMove.natCoev f).eval d))
    (h' : CompatibleAt φ K (coevHeadPathIso obj e c p)) :
    CompatibleAt φ N (coevHeadPathIso obj e c (.cons f p)) := by
  rw [coevHeadPathIso_cons d]
  exact CompatibleAt.trans hab (CompatibleAt.prepend H hφ hab hf h')
    (CompatibleAt.append H hφ hab h ((p.lift b).lift a))

/-- The interchange with a path moves along robust cells between paths, at each normal form. -/
theorem compatibleAt_coevHeadPathIso_congr (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b) {N : PairNormal a b L} {p q : Layers (ElbowLayer a b) L L'}
    {κ : p.eval obj (ElbowLayer.eval obj e c) ≅ q.eval obj (ElbowLayer.eval obj e c)}
    (hκ : IsRobust φ κ) (h : CompatibleAt φ N (coevHeadPathIso obj e c q)) :
    CompatibleAt φ N (coevHeadPathIso obj e c p) := by
  have h₁ := IsRobust.append H hφ hab hκ (.single (.of (.coev L')))
  have h₂ := IsRobust.prepend H hφ hab (.of (.coev L)) ((hκ.lift b).lift a)
  convert CompatibleAt.trans hab
    (CompatibleAt.trans hab (compatible_iff.1 (IsRobust.compatible h₁) N) h)
    (CompatibleAt.symm H (compatible_iff.1 (IsRobust.compatible h₂) N)) using 1
  have hn := coevHeadPathIso_natural κ
  simp only [Iso.trans_assoc] at hn ⊢
  rw [reassoc_of% hn]
  ext
  simp

/-- An insertion interchanges with a removal where the removed letters belong to one pair. -/
theorem compatibleAt_natCoev_ev_addPair (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    {K : List O} (N : PairNormal a b K) :
    CompatibleAt φ N.addPair
      ((ElbowMove.natCoev (.of (.ev (a := a) (b := b) K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  obtain ⟨K', η, hs, hr⟩ := stepsUpTo_coev (e := e) (c := c) (φ := φ) N
  refine CompatibleAt.of_related H hφ hab (hr.symm H) (CompatibleAt.of_prepend hs ?_)
  have hm : IsRobust φ _ := IsRobust.prepend H hφ hab (.of (.coev K))
    (IsRobust.trans hab
      ((IsRobust.trans hab
        (IsRobust.prepend H hφ hab (.cons b (.of (.coev K)))
          (IsRobust.symm H (isRobust_slideEv (φ' := φ') H hφ hab b K)))
        (IsRobust.append H hφ hab (isRobust_slideCoev (φ' := φ') H hφ hab b K)
          (.single (.of (.ev (b :: K)))))).lift a)
      (IsRobust.trans hab
        (IsRobust.prepend H hφ hab (.cons a (.of (.coev (b :: K))))
          (IsRobust.symm H (isRobust_slideEv (φ' := φ') H hφ hab a (b :: K))))
        (IsRobust.append H hφ hab (isRobust_slideCoev (φ' := φ') H hφ hab a (b :: K))
          (.single (.of (.ev (a :: b :: K)))))))
  have hc : Compatible φ _ := Compatible.symm H
    (compatible_circle_coev H hφ hab (ElbowIsos.ofCusps φ' φ) K)
  have hΨ : CompatibleAt φ N
      (coevHeadPathIso obj e c (.cons (.of (.coev K)) (.single (.of (.ev K))))) := by
    convert CompatibleAt.trans hab (Compatible.compatibleAt @hc N)
      (CompatibleAt.symm H (compatible_iff.1 hm.compatible N)) using 1
    rw [← eval_circle_coev_slides (φ' := φ') (φ := φ) K (coevHeadNat_circleSlideTwice e c hU _)]
    ext
    simp [ElbowMove.circleSlide, ElbowMove.eval, Layers.liftIso]
  rw [coevHeadPathIso_cons (ElbowIsos.ofCusps φ' φ),
    coevHeadPathIso_single (ElbowIsos.ofCusps φ' φ)] at hΨ
  have h4 : Compatible φ _ := Compatible.append H hφ hab
    (compatible_natCoev_coev H hφ hab (ElbowIsos.ofCusps φ' φ) K)
    (((Layers.single (.of (.ev (a := a) (b := b) K))).lift b).lift a)
  convert CompatibleAt.trans hab hΨ (CompatibleAt.symm H (Compatible.compatibleAt @h4 N)) using 1
  ext
  simp [ElbowMove.eval]

/-- An insertion interchanges with a removal at two crossed pairs. -/
theorem compatibleAt_natCoev_ev_crossed (H : GaugeCoherent obj c) (hφ : CancelNatural φ)
    (hab : a ≠ b)
    (hz : ∀ L : List O,
      IsRobust φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ))) :
    ∀ (j : ℕ) (K : List O) (n : ℕ) (P : List Unit) (r : SwapWord (a :: b :: pairList a b P) K),
      r.position 1 = j → K[j]? = some b →
      CompatibleAt φ (crossed n P r)
        ((ElbowMove.natCoev (.of (.ev (a := a) (b := b) K))).eval (ElbowIsos.ofCusps φ' φ))
  | 0, [], _, _, _, _, hK => by simp at hK
  | 0, y :: K, n, P, r, hr, hK => by
    obtain rfl : b = y := by simpa using hK.symm
    obtain ⟨m⟩ := SwapMove.nonempty_of_position_eq
      (p := SwapWord.comp ((SwapWord.id (() :: () :: P)).double a b)
        (.comp (.comp (.lift a (.lift b (.comp r (.id (b :: K))))) (.id _))
          (.lift a (.swap b b K))))
      (q := SwapWord.comp (pairCross a b (pairList a b P)) (.lift a (.lift b r))) (by
        have hne : ∀ i, i ≠ 1 → r.position i ≠ 0 := fun i hi h =>
          hi (r.position_bijective.1 (h.trans hr.symm))
        funext i
        match i with
        | 0 => simp [SwapWord.position, Equiv.swap_apply_def]
        | 1 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
        | 2 => simp [SwapWord.position, Equiv.swap_apply_def, hne 0]
        | 3 => simp [SwapWord.position, Equiv.swap_apply_def, hr]
        | i + 4 => simp [SwapWord.position, Equiv.swap_apply_def, hne (i + 2)])
    refine CompatibleAt.of_related H hφ hab (.mk (.refl n) (.id _) m) ?_
    have hκ := IsRobust.prepend H hφ hab (.of (.coev (b :: K))) (IsRobust.trans hab
      (IsRobust.append H hφ hab (IsRobust.symm H (isRobust_involution H hφ a b (b :: K)))
        (.cons (.cons a (.swap b b K)) (.single (.of (.ev (b :: K))))))
      (IsRobust.prepend H hφ hab (.swap a b (b :: K)) (isRobust_slideEv (φ' := φ') H hφ hab b K)))
    have h : Compatible φ _ := compatible_coevHeadPathIso_congr H hφ hab
      (IsRobust.symm H (IsRobust.trans hab hκ (hz K)))
      (compatible_coevHeadPathIso_nil H hφ (b :: K))
    have hN := Compatible.compatibleAt @h (⟨n, () :: P, r⟩ : PairNormal a b (b :: K))
    rw [coevHeadPathIso_cons (ElbowIsos.ofCusps φ' φ)] at hN
    have h4 : Compatible φ _ := Compatible.append H hφ hab
      (compatible_natCoev_coev H hφ hab (ElbowIsos.ofCusps φ' φ) (b :: K))
      (((Layers.cons (.cons a (.swap b b K))
        (.single (.of (.ev (a := a) (b := b) (b :: K))))).lift b).lift a)
    have h₁ := CompatibleAt.trans hab hN (CompatibleAt.symm H (Compatible.compatibleAt @h4 _))
    have h₂ : CompatibleAt φ
        ((⟨n, () :: () :: P, .comp (.lift a (.lift b (.comp r (.id (b :: K))))) (.id _)⟩ :
          PairNormal a b (a :: b :: b :: K)))
        (coevHeadPathIso obj e c (.cons (.cons a (.swap b b K))
          (.single (.of (.ev (a := a) (b := b) (b :: K)))))) := by
      refine CompatibleAt.of_prepend (N := (⟨n, () :: P, r⟩ : PairNormal a b (b :: K)))
        (f := Layer.of (.coev (b :: K))) (.mk (.coev _ _ _)) ?_
      convert h₁ using 1
      ext
      simp [ElbowMove.eval]
    rw [coevHeadPathIso_cons (ElbowIsos.ofCusps φ' φ),
      coevHeadPathIso_single (ElbowIsos.ofCusps φ' φ)] at h₂
    have hx : Compatible φ _ := Compatible.append H hφ hab
      (isRobust_natCoev H hφ hab
        ((IsExchangeLayer.swap (obj := obj) (e := e) (c := c) b b K).cons a)
        (ElbowIsos.ofCusps φ' φ)).compatible
      (((Layers.single (.of (.ev (a := a) (b := b) (b :: K)))).lift b).lift a)
    refine CompatibleAt.of_prepend (N := ⟨n, () :: () :: P,
        .comp (.lift a (.lift b (.comp r (.id (b :: K))))) (.id _)⟩)
      (f := Layer.cons a (Layer.swap b b K)) (.mk (.word _ _)) ?_
    convert CompatibleAt.trans hab h₂ (CompatibleAt.symm H (Compatible.compatibleAt @hx _))
      using 1
    ext
    simp [ElbowMove.eval]
  | j + 1, K, n, P, r, hr, hK => by
    obtain ⟨K', f, v, ι, g, v', ι', m, hf, hg, hm, hK', hv⟩ :=
      exists_exchange H hφ (d := ElbowIsos.ofCusps φ' φ) j K hK
    have hη := IsRobust.trans hab
      (IsRobust.prepend H hφ hab (.of (.ev (a := a) (b := b) K)) (IsRobust.symm H hm))
      (IsRobust.append H hφ hab
        (IsRobust.symm H (isRobust_natEv H hφ hab hf (ElbowIsos.ofCusps φ' φ))) (.single g))
    rw [← coevHeadPathIso_single]
    refine compatibleAt_coevHeadPathIso_congr H hφ hab hη ?_
    refine compatibleAt_coevHeadPathIso_cons (d := ElbowIsos.ofCusps φ' φ) H hφ hab
      (((hf.cons b).cons a).steps _)
      (Compatible.compatibleAt (isRobust_natCoev H hφ hab ((hf.cons b).cons a) _).compatible _) ?_
    obtain ⟨ρ, hρ⟩ := related_crossed_appendWord (e := e) (c := c) n P r v
    have ih := compatibleAt_natCoev_ev_crossed H hφ hab hz j K' n P (.comp r v)
      (by simp [SwapWord.position, hr, hv]) hK'
    obtain ⟨N₂, θ₂, hs⟩ := Steps.exists_of_ne (e := e) (c := c) (φ := φ) hab
      ((crossed n P r).appendWord (.lift a (.lift b v)))
      (Layer.of (ElbowLayer.ev (a := a) (b := b) K'))
    refine compatibleAt_coevHeadPathIso_cons H hφ hab hs
      (CompatibleAt.of_related H hφ hab hρ ih) ?_
    rw [coevHeadPathIso_single (ElbowIsos.ofCusps φ' φ)]
    exact Compatible.compatibleAt (isRobust_natCoev H hφ hab hg _).compatible _

/-- An insertion interchanges compatibly with the removal of a pair. -/
theorem compatible_natCoev_ev (H : GaugeCoherent obj c) (hφ : CancelNatural φ) (hab : a ≠ b)
    (hU : ∀ x y z : M, UnitPassSplits x y z)
    (hz : ∀ L : List O,
      IsRobust φ ((ElbowMove.zigzagSnd (a := a) (b := b) L).eval (ElbowIsos.ofCusps φ' φ)))
    (K : List O) :
    Compatible φ
      ((ElbowMove.natCoev (.of (.ev (a := a) (b := b) K))).eval (ElbowIsos.ofCusps φ' φ)) := by
  rw [compatible_iff]
  rintro ⟨n, P, w⟩
  rcases w.exists_partners hab with ⟨P', g, r, ⟨m⟩⟩ | ⟨P', g, r, ⟨m⟩⟩
  · exact CompatibleAt.of_related H hφ hab (K := (⟨n, P', r⟩ : PairNormal a b K).addPair)
      (.mk (.refl n) g m) (compatibleAt_natCoev_ev_addPair H hφ hab hU _)
  · exact CompatibleAt.of_related H hφ hab (K := crossed n P' r) (.mk (.refl n) g m)
      (compatibleAt_natCoev_ev_crossed H hφ hab hz _ K n P' r rfl
        (by simpa using r.getElem?_position 1))

end PairNormal

end Canon.SymmetricMonoidalBicategoryData
