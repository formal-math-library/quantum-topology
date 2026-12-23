import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Whiskering.AssociatedBalance

/-!
# Reassociating composites of central algebras

For a composite `P` of `C` and `D`, a composite `T` of `P` and `G` and a composite `Q` of `D` and
`G`, the algebra `T` is a composite of `C` and `Q`, matched with the given ones by associativity.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

namespace CentralAlgebraComposition

variable {k : Type w} [CommRing k] {A B E F : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {G : CentralAlgebra E F}
  {P : CentralAlgebra A E} {Q : CentralAlgebra B F} {T : CentralAlgebra A F}
  (γP : CentralAlgebraComposition C D P) (γT : CentralAlgebraComposition P G T)
  (γQ : CentralAlgebraComposition D G Q)
  {K : C.carrier × Q.carrier ⥤ T.carrier} [K.Monoidal]
  (α : pairBox (C := C) γQ ⋙ K ≅ tripleProj γP γT) [NatTrans.IsMonoidal α.hom]
  (hK : IsCocontinuousBilinear k (Functor.curry.obj K))
  (hα : ∀ z e, K.map (whiskeredMiddle (pairBox (C := C) γQ) (pairBoxMiddle γQ) z e) ≫
      α.hom.app (z ⊗ rightE e) =
    α.hom.app (z ⊗ leftE e) ≫ whiskeredMiddle (tripleProj γP γT) (tripleMiddleE γP γT) z e)

omit [NatTrans.IsMonoidal α.hom] [K.Monoidal] in
include hα in
/-- The factorisation respects the middle isomorphisms over `E`. -/
theorem pairBoxMiddle_junction (e : E.carrier) :
    K.map (pairBoxMiddle γQ e) ≫ α.hom.app (rightE e) =
      α.hom.app (leftE e) ≫ tripleMiddleE γP γT e := by
  let box := pairBox (C := C) γQ
  let Φ := tripleProj γP γT
  have h := hα (𝟙_ _) e
  rw [whiskeredMiddle_unit, whiskeredMiddle_unit] at h
  have h₁ : K.map (box.map (λ_ (rightE e)).inv) ≫ α.hom.app (𝟙_ _ ⊗ rightE e) =
      α.hom.app (rightE e) ≫ Φ.map (λ_ (rightE e)).inv := α.hom.naturality _
  have h₂ : α.hom.app (𝟙_ _ ⊗ leftE e) ≫ Φ.map (λ_ (leftE e)).hom =
      K.map (box.map (λ_ (leftE e)).hom) ≫ α.hom.app (leftE e) := (α.hom.naturality _).symm
  rw [K.map_comp, K.map_comp, Category.assoc, Category.assoc, h₁, reassoc_of% h₂] at h
  rw [← cancel_epi (K.map (box.map (λ_ (leftE e)).hom)),
    ← cancel_mono (Φ.map (λ_ (rightE e)).inv)]
  simp only [Category.assoc]
  exact h

include hK hα in
/-- Pairs of objects of `C` and `Q` project universally to the iterated composite. -/
theorem isBalancedDeligneKellyProduct_composite :
    letI := restrictRightAction C.rightFunctor C.carrier
    letI := restrictLeftAction Q.leftFunctor Q.carrier
    letI := compositeMiddle_isMonoidal γP γT γQ α
    (middleBalancedFunctor (compositeMiddle γP γT γQ α)
      (fun c ↦ (hK.cocontinuousLinear_left c).isRightExactLinear)
      (fun q ↦ (hK.cocontinuousLinear_right q).isRightExactLinear)
      ).IsBalancedDeligneKellyProduct := by
  let := restrictRightAction C.rightFunctor C.carrier
  let := restrictLeftAction Q.leftFunctor Q.carrier
  let := restrictLeftAction D.leftFunctor D.carrier
  let := restrictRightAction D.rightFunctor D.carrier
  let := restrictLeftAction G.leftFunctor G.carrier
  let := restrictRightAction P.rightFunctor P.carrier
  let := D.bimoduleCategory
  have := compositeMiddle_isMonoidal γP γT γQ α
  let s := middleBalancedFunctor (compositeMiddle γP γT γQ α)
    (fun c ↦ (hK.cocontinuousLinear_left c).isRightExactLinear)
    (fun q ↦ (hK.cocontinuousLinear_right q).isRightExactLinear)
  let θ : BalancedFunctor.TripleComparison γP.rightComparison γQ.leftComparison
      γT.balancedProj s :=
    { iso := fun c d g ↦ (α.app (c, (d, g))).symm
      naturality_left := fun f d g ↦
        (α.inv.naturality (f ×ₘ (𝟙 d ×ₘ 𝟙 g))).trans
          (congrArg (fun t ↦ _ ≫ K.map (f ×ₘ t)) (γQ.proj.map_id (d, g)))
      naturality_middle := fun c _ _ h g ↦ α.inv.naturality (𝟙 c ×ₘ (h ×ₘ 𝟙 g))
      naturality_right := fun c d g g' h ↦ by
        have hn := α.inv.naturality (𝟙 c ×ₘ (𝟙 d ×ₘ h))
        refine Eq.trans (congrArg (fun t ↦ γT.proj.map (t ×ₘ h) ≫ _) ?_) hn
        exact (γP.proj.map_id (c, d)).symm
      balance_left := fun c b d g ↦
        compositeMiddle_balance γP γT γQ α hK.cocontinuousLinear_left c b d g
      balance_right := fun c d e g ↦ pairExtension_balance γP γT γQ α hα c d e g }
  exact θ.isBalancedDeligneKellyProduct γP.universal γQ.universal γT.universal hK fun e ↦
    (P.toTensorCat.isCocontinuousLinear_tensorRight (P.rightFunctor.obj e)).of_iso
      (NatIso.ofComponents (fun p ↦ Iso.refl _) fun g ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The iterated composite as a composite of `C` and `Q`, given a factorisation of its
projection. -/
noncomputable def reassociated : CentralAlgebraComposition C Q T where
  proj := K
  cocontinuousBilinear := hK
  middle := compositeMiddle γP γT γQ α
  middle_isMonoidal := compositeMiddle_isMonoidal γP γT γQ α
  middle_crossing b p :=
    compositeMiddle_crossing γP γT γQ α hK.cocontinuousLinear_left b p
  leftIso := compositeLeftIso γP γT γQ α
  leftIso_isMonoidal := compositeLeftIso_isMonoidal γP γT γQ α
  leftIso_crossing a p :=
    compositeLeftIso_crossing γP γT γQ α hK.cocontinuousLinear_left a p
  rightIso := compositeRightIso γP γT γQ α
  rightIso_isMonoidal := compositeRightIso_isMonoidal γP γT γQ α
  rightIso_crossing x p :=
    compositeRightIso_crossing γP γT γQ α hK.cocontinuousLinear_left x p
  universal := isBalancedDeligneKellyProduct_composite γP γT γQ α hK hα

/-- The factorisation matches the reassociated composite with the given ones. -/
theorem isAssociativity_reassociated :
    IsAssociativity γP γT γQ (reassociated γP γT γQ α hK hα)
      fun c d g ↦ (α.app (c, (d, g))).symm where
  naturality f₁ _ _ f₂ _ _ f₃ := α.inv.naturality (f₁ ×ₘ (f₂ ×ₘ f₃))
  tensor c c' d d' g g' := by
    have h := NatTrans.IsMonoidal.tensor (τ := α.inv) (c, (d, g)) (c', (d', g'))
    rw [tripleProj_μ, Category.assoc, Functor.LaxMonoidal.comp_μ] at h
    exact h
  unit :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tripleProj_ε γP γT).symm).trans
      ((NatTrans.IsMonoidal.unit (τ := α.inv)).trans (Functor.LaxMonoidal.comp_ε _ _)))
  leftIso a :=
    (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (α.app _)).2
      ((compositeLeftIso_junction γP γT γQ α a).symm.trans (Category.assoc _ _ _).symm))
  rightIso x :=
    (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq (α.app _)).2
      ((compositeRightIso_junction γP γT γQ α x).symm.trans (Category.assoc _ _ _).symm))
  middle_fst b := by
    have hη : K.map (𝟙 (C.central.right.obj b).1 ×ₘ η γQ.proj) ≫
        K.map (𝟙 (C.central.right.obj b).1 ×ₘ ε γQ.proj) = 𝟙 _ :=
      (K.map_comp _ _).symm.trans ((congrArg K.map (Prod.ext (Category.id_comp _)
        (Functor.Monoidal.η_ε γQ.proj))).trans (K.map_id _))
    have h := compositeMiddle_junction γP γT γQ α b
    let a₁ := α.app (leftB b)
    let a₂ := α.app (rightB b)
    let m := (compositeMiddle γP γT γQ α).hom.app b
    change tripleMiddleB γP γT b ≫ a₂.inv = a₁.inv ≫ _ ≫ m ≫ K.map _
    refine (Iso.comp_inv_eq _).2 ?_
    simp only [Category.assoc]
    refine Eq.trans ?_ (congrArg (a₁.inv ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).symm
    refine Eq.trans ?_ (congrArg
      (fun t ↦ a₁.inv ≫ K.map (𝟙 (C.central.right.obj b).1 ×ₘ η γQ.proj) ≫ t) h).symm
    refine Eq.trans ?_ (congrArg (a₁.inv ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hη)).trans (Category.id_comp _)))).symm
    exact (a₁.inv_hom_id_assoc _).symm
  middle_snd e := by
    let a₁ := α.app (leftE e)
    let a₂ := α.app (rightE e)
    have h : K.map (pairBoxMiddle γQ e) ≫ a₂.hom = a₁.hom ≫ tripleMiddleE γP γT e :=
      pairBoxMiddle_junction γP γT γQ α hα e
    have hM : γT.proj.map (γP.rightIso.hom.app e ×ₘ 𝟙 (𝟙_ G.carrier)) ≫
        tripleMiddleE γP γT e = γT.middle.hom.app e ≫
          γT.proj.map (ε γP.proj ×ₘ 𝟙 (G.leftFunctor.obj e)) := by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
      exact (γT.proj.map_comp _ _).symm.trans ((congrArg γT.proj.map (Prod.ext
        (γP.rightIso.hom_inv_id_app e) (Category.id_comp _))).trans (γT.proj.map_id _))
    change γT.proj.map _ ≫ a₁.inv ≫ K.map (pairBoxMiddle γQ e) = _ ≫ _ ≫ a₂.inv
    have h' : a₁.inv ≫ K.map (pairBoxMiddle γQ e) = tripleMiddleE γP γT e ≫ a₂.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    refine (congrArg (_ ≫ ·) h').trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hM).trans (Category.assoc _ _ _))

end CentralAlgebraComposition

/-- Composites of central algebras can be reassociated: given composites `P` of `C` and `D`, `T`
of `P` and `G`, and `Q` of `D` and `G`, the algebra `T` is a composite of `C` and `Q`, and the two
ways of forming it are matched by associativity. -/
theorem CentralAlgebraComposition.exists_areAssociated {k : Type w} [CommRing k]
    {A B E F : BraidedTensorCat.{w, v, u} k} {C : CentralAlgebra A B} {D : CentralAlgebra B E}
    {G : CentralAlgebra E F} {P : CentralAlgebra A E} {Q : CentralAlgebra B F}
    {T : CentralAlgebra A F} (γP : CentralAlgebraComposition C D P)
    (γT : CentralAlgebraComposition P G T) (γQ : CentralAlgebraComposition D G Q) :
    ∃ γT' : CentralAlgebraComposition C Q T, AreAssociated γP γT γQ γT' := by
  obtain ⟨K, hm, hK, α, hαm, hα⟩ := exists_tripleExtension γP γT γQ
  exact ⟨reassociated γP γT γQ α hK hα, _, isAssociativity_reassociated γP γT γQ α hK hα⟩

end Canon
