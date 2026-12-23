import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.TwoSidedQuotients

/-!
# The diagonal of a classifying stack

Let `G = Spec H` be an affine group over a field and let `BG` be its classifying stack.  The pairs
of points of `BG` with a path between them form a stack over `BG × BG`, equivalent to `BG`.  Let
`G × G` act on an affine scheme `X`, and let `α : X → G` be an isomorphism that takes `(g, h) x` to
`g α(x) h⁻¹`.  Then `X / (G × G)` is this stack: a point of the quotient prestack is the same as its
first torsor, and the isomorphism with the second torsor is the path.

## Main definitions

* `MainEquivalence.twoSidedEquiv`: the two torsors of a point of the quotient are isomorphic.

## Main results

* `MainEquivalence.IsTwoSidedMap.isEquivalence_torsorFunctor`: the points of the quotient are the
  trivial torsors.
* `MainEquivalence.IsTwoSidedMap.exists_isAffineQuotient`: the diagonal of `BG` is the quotient of
  `G` by `G × G`.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack FDComod HopfAlgebra InfinityCat
  SatakeTheory SatakeTheory.DerivedFoundations SSet TensorProduct

namespace MainEquivalence

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {c : AffineCoaction k (H ⊗[k] H) R} {α : H →ₐ[k] R}

/-- The isomorphism of the second torsor with the first. -/
def twoSidedEquiv (hα : IsTwoSidedMap c α) :
    (affineAction c).torsorFunctor ⋙ (classifyingFunctor (includeRightBialgHom k H H)).toFunctor ≅
      (affineAction c).torsorFunctor ⋙
        (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor :=
  NatIso.ofComponents (fun x =>
    { hom := (twoSidedIso hα).app x
      inv := ⟨𝟙 x.base, (Points.ofAlgHom k H (x.point.hom.comp α))⁻¹, rfl⟩
      hom_inv_id := ActedFunctor.QuotientPoint.Hom.ext (Category.id_comp _) (inv_mul_cancel _)
      inv_hom_id := ActedFunctor.QuotientPoint.Hom.ext (Category.id_comp _) (mul_inv_cancel _) })
    fun f => (twoSidedIso hα).naturality f

/-- A map to the group that is a closed immersion determines the action. -/
theorem IsTwoSidedMap.translate_eq (hα : IsTwoSidedMap c α) (hs : Function.Surjective α)
    {T : CommAlgCat.{u} k} (g : Points k (H ⊗[k] H) T) {x x' : R →ₐ[k] T}
    (h : Points.ofAlgHom k H (x'.comp α) * pointsPrecomp (includeRightBialgHom k H H) T g =
      pointsPrecomp (includeLeftBialgHom k H H) T g * Points.ofAlgHom k H (x.comp α)) :
    translate c.coact (algHom g) x = x' :=
  (AlgHom.cancel_right hs).1
    (congrArg algHom ((hα T g x).trans (mul_inv_eq_iff_eq_mul.2 h.symm)))

/-- A morphism of the first torsors comes from the quotient. -/
theorem IsTwoSidedMap.full_torsorFunctor (hα : IsTwoSidedMap c α) (hs : Function.Surjective α) :
    ((affineAction c).torsorFunctor ⋙
      (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor).Full where
  map_surjective {t t'} m := by
    let n := (twoSidedEquiv hα).hom.app t ≫ m ≫ (twoSidedEquiv hα).inv.app t'
    let f : t.base ⟶ t'.base := m.base
    let m₁ : Points k H t'.base := m.elem
    let n₁ : Points k H t'.base := n.elem
    obtain ⟨g, hg⟩ := (LanglandsTheory.bijective_pointsPair_tensor H t'.base).2 (m₁, n₁)
    have h₁ : pointsPrecomp (includeLeftBialgHom k H H) t'.base g = m₁ := congrArg Prod.fst hg
    have h₂ : pointsPrecomp (includeRightBialgHom k H H) t'.base g = n₁ := congrArg Prod.snd hg
    have hn : Points.ofAlgHom k H (t'.point.hom.comp α) * n₁ =
        m₁ * Points.ofAlgHom k H ((t.point ≫ f).hom.comp α) :=
      congrArg ActedFunctor.QuotientPoint.Hom.elem (by simp [n] :
        n ≫ (twoSidedEquiv hα).hom.app t' = (twoSidedEquiv hα).hom.app t ≫ m)
    rw [← h₁, ← h₂] at hn
    exact ⟨⟨f, g, CommAlgCat.hom_ext (hα.translate_eq hs g hn)⟩,
      ActedFunctor.QuotientPoint.Hom.ext rfl h₁⟩

/-- **A point of the quotient is the same as its first torsor**, if the map to the group is an
isomorphism. -/
theorem IsTwoSidedMap.isEquivalence_torsorFunctor (hα : IsTwoSidedMap c α)
    (hbij : Function.Bijective α) :
    ((affineAction c).torsorFunctor ⋙
      (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor).IsEquivalence where
  faithful := ⟨fun {t t'} m m' h => by
    have h' := (cancel_mono ((twoSidedEquiv hα).hom.app t')).1
      (((twoSidedEquiv hα).hom.naturality m).trans ((congrArg (_ ≫ ·) h).trans
        ((twoSidedEquiv hα).hom.naturality m').symm))
    let P := ActedFunctor.point (affineGroupFunctor k H)
    have hb : m.base = m'.base := congrArg (ActedFunctor.QuotientPoint.Hom.base (A := P)) h
    exact ActedFunctor.QuotientPoint.Hom.ext hb ((LanglandsTheory.bijective_pointsPair_tensor H _).1
      (Prod.ext (congrArg (ActedFunctor.QuotientPoint.Hom.elem (A := P)) h)
        (congrArg (ActedFunctor.QuotientPoint.Hom.elem (A := P)) h')))⟩
  full := hα.full_torsorFunctor hbij.2
  essSurj := ⟨fun t => by
    let e := AlgEquiv.ofBijective α hbij
    exact ⟨⟨t.base, CommAlgCat.ofHom ((Algebra.ofId k t.base).comp
      ((Bialgebra.counitAlgHom k H).comp e.symm.toAlgHom))⟩, ⟨Iso.refl _⟩⟩⟩

variable {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- The homotopy of a natural transformation over the identity of the algebras lies over them. -/
theorem nerveHomotopy_comp_proj {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (p : D ⥤ CommAlgCat.{u} k) {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (ψ : Over.mk (nerveMap p ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ W) {F G : C ⥤ D} (α : F ⟶ G)
    {d : C ⥤ CommAlgCat.{u} k} (hF : F ⋙ p = d) (hG : G ⋙ p = d)
    (hα : Functor.whiskerRight α p = eqToHom (hF.trans hG.symm)) :
    (nerveHomotopy α ≫ ψ.left) ≫ W.hom = CartesianMonoidalCategory.fst _ _ ≫
      nerveMap d ≫ animatedAlgebras.ofAlgebraFunctor k := by
  subst hF
  refine (Category.assoc _ _ _).trans ((congrArg (nerveHomotopy α ≫ ·) (Over.w ψ)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ animatedAlgebras.ofAlgebraFunctor k) ?_).trans (Category.assoc _ _ _))
  refine (nerveHomotopy_comp_nerveMap_eq_whiskerRight α p).trans ?_
  rw [hα]
  clear hα
  generalize G ⋙ p = X at hG ⊢
  subst hG
  rw [eqToHom_refl]
  exact nerveHomotopy_id _

/-- The isomorphism of the first torsor with the second lies over the identity of the algebras. -/
theorem whiskerRight_twoSidedEquiv_inv (hα : IsTwoSidedMap c α) :
    Functor.whiskerRight (twoSidedEquiv hα).inv (ActedFunctor.QuotientPoint.forget _) =
      eqToHom ((torsorFunctor_comp_forget _).trans (torsorFunctor_comp_forget _).symm) := by
  refine NatTrans.ext (funext fun x => ?_)
  rw [eqToHom_app]
  exact (eqToHom_refl x.base rfl).symm

/-- The path between the two torsors lies over the identity of the algebras. -/
theorem twoSidedHomotopy_proj (hα : IsTwoSidedMap c α) :
    (nerveHomotopy (twoSidedEquiv hα).inv ≫ η.left) ≫ BG.proj =
      CartesianMonoidalCategory.fst _ _ ≫
        (ClassicalPrestack.quotient (affineAction c)).animatedPoints.hom :=
  nerveHomotopy_comp_proj (ActedFunctor.QuotientPoint.forget _) η (twoSidedEquiv hα).inv
    (torsorFunctor_comp_forget _) (torsorFunctor_comp_forget _) (whiskerRight_twoSidedEquiv_inv hα)

/-- **The diagonal of `BG` is the quotient of `G` by `G × G`.** -/
theorem IsTwoSidedMap.exists_isAffineQuotient [CharZero k] (hη : IsClassifyingStack k H η)
    (hα : IsTwoSidedMap c α) (hbij : Function.Bijective α) :
    ∃ ζ, IsAffineQuotient (productClassifyingMap η η) c ζ
      (prod.lift (fibreProduct.fst (𝟙 BG) (𝟙 BG)) (fibreProduct.snd (𝟙 BG) (𝟙 BG))) := by
  have := animatedAlgebras.quasicategory k
  let T := (ClassicalPrestack.quotient (affineAction c)).animatedPoints
  let x : T ⟶ BG.obj := ClassicalPrestack.animatedPointsMap ((affineAction c).projection.comp
    (classifyingFunctor (includeLeftBialgHom k H H))) ≫ η
  let y : T ⟶ BG.obj := ClassicalPrestack.animatedPointsMap ((affineAction c).projection.comp
    (classifyingFunctor (includeRightBialgHom k H H))) ≫ η
  let β := (twoSidedEquiv hα).inv
  let G := nerveHomotopy β ≫ η.left
  have hG := twoSidedHomotopy_proj (BG := BG) (η := η) hα
  let ζ : T ⟶ (fibreProduct (𝟙 BG) (𝟙 BG)).obj := pathFibreProduct.ofPath x y G hG
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) (ι₀_nerveHomotopy β)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ η.left) (ι₁_nerveHomotopy β)))
  refine ⟨ζ, ?_, ?_, ?_⟩
  · have hE : IsEquivalence (nerveMap ((affineAction c).torsorFunctor ⋙
        (classifyingFunctor (includeLeftBialgHom k H H)).toFunctor)) := by
      have := hα.isEquivalence_torsorFunctor hbij
      exact isEquivalence_nerveMap_of_isEquivalence _
    refine ⟨(fibreProduct (𝟙 BG) (𝟙 BG)).property, isDerivedStack_fibreProduct _ _ hη.2.1 hη.2.1
      hη.2.1, fun W hW hPW => ?_⟩
    have := hη.1.innerFibration
    have hp := pathFibreProduct.rlp_monomorphisms_fst_id_of_isEquivalenceOver BG.property
      BG.property (𝟙 BG.obj) (CatTransfer.isEquivalenceOver_refl BG.proj)
    have := quasicategory_of_leftFibrations (fibreProduct (𝟙 BG) (𝟙 BG)).property
    have := quasicategory_of_leftFibrations BG.property
    have hfst : IsEquivalence (fibreProduct.fst (𝟙 BG) (𝟙 BG)).hom.left :=
      isEquivalence_of_trivialFibration _ fun n => hp _
        (MorphismProperty.monomorphisms.infer_property _)
    refine IsLocalAlong.of_comp_right (isLocalAlong_of_isEquivalence
      (fibreProduct.fst (𝟙 BG) (𝟙 BG)).hom hfst hW) ?_
    have e : ζ ≫ (fibreProduct.fst (𝟙 BG) (𝟙 BG)).hom = x := pathFibreProduct.ofPath_fst _ _ _ _ _ _
    rw [e]
    exact (isLocalAlong_of_isEquivalence _ hE hW).comp (hη.2.2 W hW hPW)
  · have h : leftFibrations (Limits.pullback.fst (imagesOfPair (𝟙 BG.obj) (𝟙 BG.obj))
        (VerticalPath.ends BG.obj.hom)) :=
      MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _
        (leftFibrations.leftFibrations_ends BG.property)
    have e : Hom.points (prod.lift (fibreProduct.fst (𝟙 BG) (𝟙 BG))
        (fibreProduct.snd (𝟙 BG) (𝟙 BG))) = Limits.pullback.fst _ _ :=
      Limits.pullback.hom_ext (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
    exact e ▸ h
  · have e₁ : ζ ≫ (fibreProduct.fst (𝟙 BG) (𝟙 BG)).hom = x := pathFibreProduct.ofPath_fst ..
    have e₂ : ζ ≫ (fibreProduct.snd (𝟙 BG) (𝟙 BG)).hom = y := pathFibreProduct.ofPath_snd ..
    have h₁ : (productClassifyingMap η η).left ≫ Limits.pullback.fst BG.proj BG.proj =
        (classifyingPointsMap (includeLeftBialgHom k H H) ≫ η).left :=
      Limits.pullback.lift_fst _ _ _
    have h₂ : (productClassifyingMap η η).left ≫ Limits.pullback.snd BG.proj BG.proj =
        (classifyingPointsMap (includeRightBialgHom k H H) ≫ η).left :=
      Limits.pullback.lift_snd _ _ _
    refine Limits.pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (ζ.left ≫ ·)
        (Limits.pullback.lift_fst _ _ _)).trans ((congrArg CommaMorphism.left e₁).trans ?_))
      exact ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (affineAction c).torsorFunctor ≫ ·) h₁)).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (ζ.left ≫ ·)
        (Limits.pullback.lift_snd _ _ _)).trans ((congrArg CommaMorphism.left e₂).trans ?_))
      exact ((Category.assoc _ _ _).trans
        (congrArg (nerveMap (affineAction c).torsorFunctor ≫ ·) h₂)).symm

end MainEquivalence

end
