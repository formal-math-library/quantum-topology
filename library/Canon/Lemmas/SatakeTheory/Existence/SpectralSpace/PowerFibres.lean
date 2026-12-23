import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.PowerMaps

/-!
# Maps from a power with a variable exponent to a mapping object

Maps over `S` to the power of `W` by `N` are maps over `A` out of the fibre product with `N`.  So a
map from the power to a mapping object that restricts the exponents is a weak equivalence on a fibre
as soon as restriction of the exponents is one on maps out of the arrows from its point.

## Main results

* `SatakeTheory.powerMaps`: maps to the power.
* `SatakeTheory.isWeakEquivalence_fibre_of_exponentMap`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat MonoidalCategory
  CartesianMonoidalCategory InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

variable {N S A W T : SSet.{u}} {p : N ⟶ S} {a : S ⟶ A} {q : W ⟶ A}

instance (t : T ⟶ S) (p : N ⟶ S) (B : SSet.{u}) : IsIso (cylinderPair t p B) := by
  let c := cylinderPair t p B
  let d : pullback (fst T B ≫ t) p ⟶ pullback t p := pullback.lift (pullback.fst _ _ ≫ fst _ _)
    (pullback.snd _ _) (by rw [Category.assoc, pullback.condition])
  have hd₁ : d ≫ pullback.fst t p = pullback.fst _ _ ≫ fst _ _ := pullback.lift_fst _ _ _
  have hd₂ : d ≫ pullback.snd t p = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hc₁ : c ≫ pullback.fst (fst T B ≫ t) p = pullback.fst t p ▷ B := cylinderPair_fst' t p B
  have hc₂ : c ≫ pullback.snd (fst T B ≫ t) p = fst _ _ ≫ pullback.snd t p :=
    pullback.lift_snd _ _ _
  refine ⟨lift d (pullback.fst _ _ ≫ snd _ _), ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (pullback.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc, lift_fst_assoc, hd₁, Category.id_comp]
      rw [reassoc_of% hc₁, whiskerRight_fst]
    · simp only [Category.assoc, lift_fst_assoc, hd₂, Category.id_comp]
      exact hc₂
    · simp only [Category.assoc, lift_snd, Category.id_comp]
      rw [reassoc_of% hc₁, whiskerRight_snd]
  · refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc, reassoc_of% hc₁, whiskerRight_fst, lift_fst_assoc, hd₁,
        Category.id_comp]
    · rw [Category.assoc, Category.assoc, reassoc_of% hc₁, whiskerRight_snd, lift_snd,
        Category.id_comp]
    · rw [Category.assoc, hc₂, lift_fst_assoc, hd₂, Category.id_comp]

variable (p a q) in
/-- Maps over `S` to the power, as maps over `A` out of the fibre product. -/
def powerMaps (t : T ⟶ S) :
    mapOver t (variablePower.hom p a q) ⟶ mapOver (pullback.fst t p ≫ t ≫ a) q :=
  mapOver.curry _ _ (pairsEval (Over.mk t) (Over.mk p) (Over.mk (variablePower.hom p a q)) ≫
    variablePower.ev p a q) (by
    have h : pairsEval (Over.mk t) (Over.mk p) (Over.mk (variablePower.hom p a q)) ≫
      pullback.fst _ _ = _ := pairsEval_fst _ _ _
    rw [Category.assoc, variablePower.ev_comp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ a) (mapOver.ev_comp _ _)))).trans ?_)
    rw [Category.assoc]
    exact whiskerRight_fst_assoc _ _ _)

theorem powerMaps_app (t : T ⟶ S) {n : SimplexCategoryᵒᵖ}
    (h : (mapOver t (variablePower.hom p a q)).obj n) :
    ((powerMaps p a q t).app n h).1 = cylinderPair t p (SSet.stdSimplex.obj n.unop) ≫
      variablePower.evalMap h.1 h.2 := by
  change (pullback t p ◁ SSet.yonedaEquiv.symm h) ≫ pairsEval (Over.mk t) (Over.mk p)
    (Over.mk (variablePower.hom p a q)) ≫ variablePower.ev p a q = _
  refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
  have h₁ : pairsEval (Over.mk t) (Over.mk p) (Over.mk (variablePower.hom p a q)) ≫
    pullback.fst (variablePower.hom p a q) p = _ := pairsEval_fst _ _ _
  have h₂ : pairsEval (Over.mk t) (Over.mk p) (Over.mk (variablePower.hom p a q)) ≫
    pullback.snd (variablePower.hom p a q) p = _ := pairsEval_snd _ _ _
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).symm
    refine (whisker_exchange_assoc _ _ _).trans ?_
    rw [reassoc_of% cylinderPair_fst' t p]
    exact congrArg (_ ≫ ·) (whiskerLeft_yonedaEquiv_symm_ev h)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm
    exact (whiskerLeft_fst_assoc _ _ _).trans (pullback.lift_snd _ _ _).symm

instance (t : T ⟶ S) : IsIso (powerMaps p a q t) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro h h' e
    refine Subtype.ext (variablePower.ext_of_evalMap h.2 h'.2 ?_)
    rw [← cancel_epi (cylinderPair t p (SSet.stdSimplex.obj n.unop))]
    exact (powerMaps_app t h).symm.trans ((congrArg Subtype.val e).trans (powerMaps_app t h'))
  · intro g
    let c := cylinderPair t p (SSet.stdSimplex.obj n.unop)
    have hg : (inv c ≫ g.1) ≫ q = pullback.fst _ _ ≫ (fst T _ ≫ t) ≫ a := by
      rw [Category.assoc, IsIso.inv_comp_eq, g.2, reassoc_of% cylinderPair_fst' t p, Category.assoc,
        whiskerRight_fst_assoc]
    refine ⟨⟨variablePower.lift _ (inv c ≫ g.1) hg, rfl⟩, Subtype.ext ?_⟩
    refine (powerMaps_app t _).trans ((congrArg (c ≫ ·) ((variablePower.eq_lift_iff
      (variablePower.lift_hom _ _ hg) hg).1 rfl)).trans (IsIso.hom_inv_id_assoc c g.1))


section Fibre

variable {N' : Over S} (γ : N'.left ⟶ N) (hγ : γ ≫ p = N'.hom) {V : Over A}

include hγ in
/-- The map of fibre products of a map to the exponents. -/
def exponentMap (t : T ⟶ S) : pullback t N'.hom ⟶ pullback t p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ γ)
    (by rw [Category.assoc, hγ, pullback.condition])

theorem exponentMap_hom (t : T ⟶ S) : exponentMap γ hγ t ≫ pullback.fst t p ≫ t ≫ a =
    (pullback.snd t N'.hom ≫ N'.hom) ≫ a := by
  rw [exponentMap, pullback.lift_fst_assoc, pullback.condition_assoc, Category.assoc]

variable (e : Over.mk (variablePower.hom p a V.hom) ⟶
    mappingFibration N' ((Over.pullback a).obj V))
  (he : (uncurry e).left ≫ pullback.fst V.hom a =
    exponentMap γ hγ (variablePower.hom p a V.hom) ≫ variablePower.ev p a V.hom)

include he in
/-- Composition with the evaluation of a map from the power to a mapping object, as restriction of
maps out of the exponents. -/
theorem pairsComp_uncurry (D : Over S) :
    pairsComp D (uncurry e) ≫ (mapOverIsoOfIsPullback (IsPullback.of_hasPullback V.hom a) _).hom =
      powerMaps p a V.hom D.hom ≫ mapOver.precomp (exponentMap γ hγ D.hom)
        (exponentMap_hom γ hγ D.hom) V.hom := by
  let T : Over S := Over.mk (variablePower.hom p a V.hom)
  have h₁ : exponentMap γ hγ D.hom ≫ pullback.fst D.hom p = pullback.fst _ _ :=
    pullback.lift_fst _ _ _
  have h₂ : exponentMap γ hγ D.hom ≫ pullback.snd D.hom p = pullback.snd _ _ ≫ γ :=
    pullback.lift_snd _ _ _
  have key : pairsEval D N' T ≫ exponentMap γ hγ T.hom =
      (exponentMap γ hγ D.hom ▷ _) ≫ pairsEval D (Over.mk p) T := by
    have e₁ : pairsEval D N' T ≫ pullback.fst T.hom N'.hom = _ := pairsEval_fst _ _ _
    have e₂ : pairsEval D N' T ≫ pullback.snd T.hom N'.hom = _ := pairsEval_snd _ _ _
    have e₃ : pairsEval D (Over.mk p) T ≫ pullback.fst T.hom p = pullback.fst D.hom p ▷ _ ≫ _ :=
      pairsEval_fst _ _ _
    have e₄ : pairsEval D (Over.mk p) T ≫ pullback.snd T.hom p = fst _ _ ≫ pullback.snd D.hom p :=
      pairsEval_snd _ _ _
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, e₃, ← comp_whiskerRight_assoc, h₁, ← e₁]
      exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
    · rw [Category.assoc, Category.assoc, e₄, whiskerRight_fst_assoc, h₂, ← reassoc_of% e₂]
      exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  apply mapOver.hom_ext
  have l₁ : _ ◁ pairsComp D (uncurry e) ≫ mapOver.ev (pullback.snd D.hom N'.hom ≫ N'.hom) _ =
    pairsEval D N' T ≫ (uncurry e).left := mapOver.whiskerLeft_curry_ev _ _ _ _
  have l₂ : _ ◁ powerMaps p a V.hom D.hom ≫ mapOver.ev _ V.hom = pairsEval D (Over.mk p) T ≫ _ :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  have l₃ : _ ◁ (mapOverIsoOfIsPullback (IsPullback.of_hasPullback V.hom a)
      (pullback.snd D.hom N'.hom ≫ N'.hom)).hom ≫ mapOver.ev _ V.hom =
    mapOver.ev _ _ ≫ pullback.fst V.hom a := mapOver.whiskerLeft_curry_ev _ _ _ (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, mapOver.ev_comp, Category.assoc])
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (mapOver.whiskerLeft_precomp_ev _ _ _))).symm)
  refine (congrArg (_ ≫ ·) l₃).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst V.hom a) l₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ variablePower.ev p a V.hom) key).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) l₂.symm).trans ?_)
  exact (whisker_exchange_assoc (exponentMap γ hγ D.hom) (powerMaps p a V.hom D.hom) _).symm


include he in
/-- **A map from a power to a mapping object** is a weak equivalence on the fibre at a point when
restriction of maps along the map of exponents over the arrows out of the point is one. -/
theorem isWeakEquivalence_fibre_of_exponentMap [SSet.Quasicategory S]
    (hp : IsDiscreteRightFibration p) (hV : SSet.leftFibrations V.hom) (s : S _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence
      (mapOver.precomp (exponentMap γ hγ (outArrows (SSet.const s : Δ[0] ⟶ S)).hom)
        (exponentMap_hom γ hγ (a := a) _) V.hom)) :
    HigherCat.IsWeakEquivalence
      (pullback.map (variablePower.hom p a V.hom) (SSet.const (X := Δ[0]) s)
        (mappingFibration N' ((Over.pullback a).obj V)).hom (SSet.const s) e.left (𝟙 _) (𝟙 _)
          ((Category.comp_id _).trans (Over.w e).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  have hW : SSet.leftFibrations ((Over.pullback a).obj V).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) V.hom a hV
  refine isWeakEquivalence_fibre_of_pairsComp (variablePower.leftFibrations_hom hp hV) hW e s ?_
  refine (HigherCat.isWeakEquivalence_of_isIso
    (mapOverIsoOfIsPullback (IsPullback.of_hasPullback V.hom a) _).hom).of_comp_right ?_
  rw [pairsComp_uncurry γ hγ e he]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp h

end Fibre

/-- A trivial fibration over a base is one on fibres. -/
theorem rlp_pullback_map {P Q B K : SSet.{u}} {p : P ⟶ B} {q : Q ⟶ B} {f : P ⟶ Q} (hf : f ≫ q = p)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp f) (c : K ⟶ B) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pullback.map p c q c f (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hf.symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)) := by
  intro A B i hi
  refine ⟨fun {u v} sq => ?_⟩
  let F := pullback.map p c q c f (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hf.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have h₁ : F ≫ pullback.fst q c = pullback.fst p c ≫ f := pullback.lift_fst _ _ _
  have h₂ : F ≫ pullback.snd q c = pullback.snd p c :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have := h i hi
  have sq' : CommSq (u ≫ pullback.fst p c) i f (v ≫ pullback.fst q c) :=
    ⟨by rw [Category.assoc, ← h₁, reassoc_of% sq.w]⟩
  refine ⟨⟨pullback.lift sq'.lift (v ≫ pullback.snd q c) ?_, pullback.hom_ext ?_ ?_,
    pullback.hom_ext ?_ ?_⟩⟩
  · refine (congrArg (sq'.lift ≫ ·) hf.symm).trans ?_
    rw [sq'.fac_right_assoc, Category.assoc, Category.assoc, pullback.condition]
  · rw [Category.assoc, pullback.lift_fst, sq'.fac_left]
  · rw [Category.assoc, pullback.lift_snd, ← reassoc_of% sq.w, h₂]
  · rw [Category.assoc, h₁, pullback.lift_fst_assoc, sq'.fac_right]
  · rw [Category.assoc, h₂, pullback.lift_snd]

end SatakeTheory
