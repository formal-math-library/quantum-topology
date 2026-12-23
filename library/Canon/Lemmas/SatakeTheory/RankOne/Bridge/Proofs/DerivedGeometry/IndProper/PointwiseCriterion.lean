import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.IndProper.PointChange
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackConservative
import Canon.Lemmas.DerivedGeometry.IndProper.PullbackLeftAdjoint
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCover
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalAlongLeft

/-!
# Universally left adjointable maps satisfy the pointwise criterion

Let `f : X ⟶ Y` be universally left adjointable over a field of characteristic zero. A point `y` of
`Y` lifts to the path replacement of an affine point `t`. There the universal arrow out of the
pullback of a family on `X` stays strongly initial at every point, since this point is strongly
initial after a change of `t` that keeps universal arrows. So the families of arrows out of the
family on `X` have fibrewise initial objects at `y`, preserved along coCartesian edges.

## Main results

* `DerivedGeometry.Prestack.isStronglyInitial_of_isUniversalArrowTo`: an object under a restricted
  sheaf is strongly initial when its arrow is universal.
* `DerivedGeometry.Prestack.exists_isFibrewiseInitialOver_of_isUniversallyLeftAdjointable`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- Restrictions of sections compose. -/
theorem restrict_comp_restrict {A₁ A₂ A₃ X₀ S Z : SSet.{u + 1}} {q : X₀ ⟶ S}
    {g₁ : A₁ ⊗ Z ⟶ S} {g₂ : A₂ ⊗ Z ⟶ S} {g₃ : A₃ ⊗ Z ⟶ S} {t : Z _⦋0⦌} {a : A₂ ⟶ A₁}
    {a' : A₃ ⟶ A₂} {a'' : A₃ ⟶ A₁}
    {G : (fibre (coCartesianSectionsProj q g₁) t : SSet.{u + 1}) ⟶
      (fibre (coCartesianSectionsProj q g₂) t : SSet.{u + 1})}
    {G' : (fibre (coCartesianSectionsProj q g₂) t : SSet.{u + 1}) ⟶
      (fibre (coCartesianSectionsProj q g₃) t : SSet.{u + 1})}
    {G'' : (fibre (coCartesianSectionsProj q g₁) t : SSet.{u + 1}) ⟶
      (fibre (coCartesianSectionsProj q g₃) t : SSet.{u + 1})}
    (hG : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g₁) t : SSet.{u + 1})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hG' : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g₂) t : SSet.{u + 1})),
      fibreSections.family (φ ≫ G') = a' ▷ T ≫ fibreSections.family φ)
    (hG'' : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g₁) t : SSet.{u + 1})),
      fibreSections.family (φ ≫ G'') = a'' ▷ T ≫ fibreSections.family φ)
    (ha : a' ≫ a = a'') : G ≫ G' = G'' :=
  fibreSections.hom_ext (by
    rw [hG', ← Category.id_comp G, hG, ← Category.id_comp G'', hG'', ← comp_whiskerRight_assoc, ha])

/-- An object under a vertex is strongly initial exactly when an object with the same values under
its image by an isomorphism is. -/
theorem isStronglyInitial_iff_of_isIso_comp {C C' D : SSet.{u + 1}} {G : D ⟶ C} {c : C _⦋0⦌}
    (R : C ⟶ C') [IsIso R] {G' : D ⟶ C'} (hG : G ≫ R = G') {c' : C' _⦋0⦌} (hc : R.app _ c = c')
    {v : (underObjects G c) _⦋0⦌} {v' : (underObjects G' c') _⦋0⦌}
    (hb : (underObjects.base G' c').app _ v' = (underObjects.base G c).app _ v)
    (hh : underObjects.homotopy (SSet.yonedaEquiv.symm v') =
      underObjects.homotopy (SSet.yonedaEquiv.symm v) ≫ R) :
    IsStronglyInitial v' ↔ IsStronglyInitial v := by
  subst hG hc
  exact underObjects.isStronglyInitial_iff_of_isIso R hb hh

/-- A family of objects under a vertex over a point is the projection followed by its arrow. -/
theorem homotopy_yonedaEquiv_symm {C D : SSet.{u + 1}} {G : D ⟶ C} {c : C _⦋0⦌}
    (v : (underObjects G c) _⦋0⦌) :
    underObjects.homotopy (SSet.yonedaEquiv.symm v) =
      snd Δ[0] Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        underObjects.homotopy (SSet.yonedaEquiv.symm v) := by
  rw [← Category.assoc, comp_lift, Category.comp_id]
  refine Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) ?_)
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by rw [Category.id_comp, lift_snd])

section Restriction

variable {P Q : Prestack k} {τ : P ⟶ Q} {A : SSet.{u + 1}} {a : A ⟶ (dgPoints Q : SSet.{u + 1})}
  {ι : (dgPoints P : SSet.{u + 1}) ⟶ A} [IsIso ι]
  {g' : A ⊗ InfinityCat.NFin.{u + 1} ⟶ DGAlgebra k ⊗ InfinityCat.NFin.{u + 1}}
  {G : (QCoh Q : SSet.{u + 1}) ⟶
    (fibre (coCartesianSectionsProj (moduleFamilyProj k) g')
      (InfinityCat.NFin.pt.{u + 1} 1) : SSet.{u + 1})}
  {c : (fibre (coCartesianSectionsProj (moduleFamilyProj k) g')
     (InfinityCat.NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌}
  {c₀ : (QCoh P : SSet.{u + 1}) _⦋0⦌}

/-- Restriction along an isomorphism onto the dg points of the source is pullback followed by an
isomorphism. -/
theorem exists_isIso_restrict_points (hι : ι ≫ a = dgPointsMap τ)
    (hga : a ▷ _ ≫ dgPoints.algebra Q ▷ _ = g')
    (hG : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (QCoh Q : SSet.{u + 1})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u + 1},
      fibreSections.family (SSet.const (X := T) c₀ : T ⟶ (QCoh P : SSet.{u + 1})) =
        ι ▷ T ≫ fibreSections.family (SSet.const (X := T) c : T ⟶ _)) :
    ∃ R : (fibre (coCartesianSectionsProj (moduleFamilyProj k) g') (InfinityCat.NFin.pt.{u + 1} 1) :
        SSet.{u + 1}) ⟶ (QCoh P : SSet.{u + 1}),
      IsIso R ∧ G ≫ R = underlyingPullback τ ∧ R.app _ c = c₀ ∧
      ∀ {T : SSet.{u + 1}} (φ : T ⟶ (fibre (coCartesianSectionsProj (moduleFamilyProj k) g')
          (InfinityCat.NFin.pt.{u + 1} 1) : SSet.{u + 1})),
        fibreSections.family (φ ≫ R) = ι ▷ T ≫ fibreSections.family φ := by
  have hga' : ι ▷ _ ≫ g' = dgPoints.algebra P ▷ InfinityCat.NFin.{u + 1} := by
    rw [← hga, ← comp_whiskerRight_assoc, hι, ← comp_whiskerRight, dgPointsMap_algebra]
  obtain ⟨R, hR⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) hga'
  refine ⟨R, fibreSections.isIso_restrict hga' hR,
    restrict_comp_restrict hG hR (fun χ => family_underlyingPullback τ χ) hι, ?_, hR⟩
  apply SSet.yonedaEquiv.symm.injective
  refine (SSet.yonedaEquiv_symm_comp c R).symm.trans ?_
  rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
  exact fibreSections.hom_ext ((hR _).trans (hc _).symm)

/-- An arrow to a pullback is an object under the vertex it restricts to. -/
theorem exists_vertex_of_edge (hι : ι ≫ a = dgPointsMap τ)
    (hga : a ▷ _ ≫ dgPoints.algebra Q ▷ _ = g')
    (hG : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (QCoh Q : SSet.{u + 1})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u + 1},
      fibreSections.family (SSet.const (X := T) c₀ : T ⟶ (QCoh P : SSet.{u + 1})) =
        ι ▷ T ≫ fibreSections.family (SSet.const (X := T) c : T ⟶ _))
    {d : (QCoh Q : SSet.{u + 1}) _⦋0⦌} (η : Edge c₀ ((underlyingPullback τ).app _ d)) :
    ∃ v : (underObjects G c) _⦋0⦌, (underObjects.base G c).app _ v = d ∧
      fibreSections.family (SSet.yonedaEquiv.symm η.edge : Δ[1] ⟶ (QCoh P : SSet.{u + 1})) =
        ι ▷ Δ[1] ≫ fibreSections.family (CartesianMonoidalCategory.lift
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
            underObjects.homotopy (SSet.yonedaEquiv.symm v)) := by
  obtain ⟨R, _, hGR, hRc, hR⟩ := exists_isIso_restrict_points hι hga hG hc
  have h₀ : (inv R).app _ c₀ = c := by
    rw [← hRc, ← NatTrans.comp_app_apply, IsIso.hom_inv_id, NatTrans.id_app,
      ConcreteCategory.id_apply]
  have h₁ : (inv R).app _ ((underlyingPullback τ).app _ d) = G.app _ d := by
    rw [← hGR, ← NatTrans.comp_app_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨underObjects.ofEdge ((η.map (inv R)).ofEq h₀ h₁), underObjects.base_ofEdge _, ?_⟩
  rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
    Category.id_comp]
  refine Eq.trans (congrArg fibreSections.family ?_) (hR _)
  exact (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id R).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ R) (SSet.yonedaEquiv_symm_comp η.edge _))))

/-- An object under a vertex is strongly initial when its arrow restricts to a universal one. -/
theorem isStronglyInitial_of_isUniversalArrowTo (hι : ι ≫ a = dgPointsMap τ)
    (hga : a ▷ _ ≫ dgPoints.algebra Q ▷ _ = g')
    (hG : ∀ {T : SSet.{u + 1}} (φ : T ⟶ (QCoh Q : SSet.{u + 1})),
      fibreSections.family (φ ≫ G) = a ▷ T ≫ fibreSections.family φ)
    (hc : ∀ T : SSet.{u + 1},
      fibreSections.family (SSet.const (X := T) c₀ : T ⟶ (QCoh P : SSet.{u + 1})) =
        ι ▷ T ≫ fibreSections.family (SSet.const (X := T) c : T ⟶ _))
    {d : (QCoh Q : SSet.{u + 1}) _⦋0⦌} (η : Edge c₀ ((underlyingPullback τ).app _ d))
    (hu : (sheafPullback τ).IsUniversalArrowTo (M := (SSet.hoObj c₀ : qcohHo.obj (op P)))
      (N := SSet.hoObj d) (HomotopyCategory.homMk η.toTruncated))
    {v : (underObjects G c) _⦋0⦌} (hb : (underObjects.base G c).app _ v = d)
    (hv : fibreSections.family (SSet.yonedaEquiv.symm η.edge : Δ[1] ⟶ (QCoh P : SSet.{u + 1})) =
        ι ▷ Δ[1] ≫ fibreSections.family (CartesianMonoidalCategory.lift
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
            underObjects.homotopy (SSet.yonedaEquiv.symm v))) : IsStronglyInitial v := by
  obtain ⟨R, _, hGR, hRc, hR⟩ := exists_isIso_restrict_points hι hga hG hc
  have := (isStableCategory_qcoh P).quasicategory
  have := (isStableCategory_qcoh Q).quasicategory
  have hη : IsStronglyInitial (underObjects.ofEdge (G := underlyingPullback τ) η) := by
    refine isStronglyInitial_underObjects_underlyingPullback τ η (fun x δ => ?_) (fun e he => ?_)
      (underObjects.base_ofEdge η) ?_
    · obtain ⟨φ, hφ⟩ := (hu (SSet.hoObj x)).2 (HomotopyCategory.homMk δ.toTruncated)
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
      exact ⟨e, hφ⟩
    · have : (HomotopyCategory.homMk e.toTruncated :
          (SSet.hoObj d : qcohHo.obj (op Q)) ⟶ SSet.hoObj d) = 𝟙 _ :=
        (hu _).1 (he.trans ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.comp_id _)).symm)
      exact this ▸ inferInstanceAs (IsIso (𝟙 _))
    · rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge, lift_snd_assoc,
        Category.id_comp]
  refine (isStronglyInitial_iff_of_isIso_comp R hGR hRc
    ((underObjects.base_ofEdge η).trans hb.symm) ?_).1 hη
  rw [SSet.yonedaEquiv_symm_zero, underObjects.homotopy_const_ofEdge,
    homotopy_yonedaEquiv_symm v, Category.assoc, Category.assoc]
  exact congrArg (snd _ _ ≫ ·) (fibreSections.hom_ext (hv.trans
    ((hR _).symm.trans (congrArg fibreSections.family (Category.assoc _ _ _)))))

end Restriction

/-- A kept universal arrow restricts to a universal one. -/
theorem isUniversalArrowTo_homMk_map {S S' T T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T}
    {a' : S' ⟶ T'} {w : T' ⟶ T} (h : v ≫ a = a' ≫ w) {c₀ : (QCoh S : SSet.{u + 1}) _⦋0⦌}
    {d : (QCoh T : SSet.{u + 1}) _⦋0⦌} (η : Edge c₀ ((underlyingPullback a).app _ d))
    (hk : IsKeptUniversal h (M := (SSet.hoObj c₀ : qcohHo.obj (op S))) (N := SSet.hoObj d)
      (HomotopyCategory.homMk η.toTruncated))
    (e : (underlyingPullback v).app _ ((underlyingPullback a).app _ d) =
      (underlyingPullback a').app _ ((underlyingPullback w).app _ d)) :
    (sheafPullback a').IsUniversalArrowTo
      (M := (SSet.hoObj ((underlyingPullback v).app _ c₀) : qcohHo.obj (op S')))
      (N := SSet.hoObj ((underlyingPullback w).app _ d))
      (HomotopyCategory.homMk ((η.map (underlyingPullback v)).ofEq rfl e).toTruncated) := by
  unfold IsKeptUniversal at hk
  have hm : (sheafPullback v).map (HomotopyCategory.homMk η.toTruncated :
        (SSet.hoObj c₀ : qcohHo.obj (op S)) ⟶ (sheafPullback a).obj (SSet.hoObj d)) =
      HomotopyCategory.homMk (η.map (underlyingPullback v)).toTruncated := rfl
  refine (congrArg (fun η => (sheafPullback a').IsUniversalArrowTo η) ?_).mp hk
  refine (congrArg (· ≫ eqToHom _) hm).trans ?_
  exact (homMk_ofEq (η.map (underlyingPullback v)) rfl e rfl (congrArg SSet.hoObj e)).trans
    (Category.id_comp _)

/-- Pullbacks of sheaves along the two sides of a commutative square agree. -/
theorem underlyingPullback_app_of_eq {S S' T T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T}
    {a' : S' ⟶ T'} {w : T' ⟶ T} (h : v ≫ a = a' ≫ w) (d : (QCoh T : SSet.{u + 1}) _⦋0⦌) :
    (underlyingPullback v).app _ ((underlyingPullback a).app _ d) =
      (underlyingPullback a').app _ ((underlyingPullback w).app _ d) := by
  have e : underlyingPullback a ≫ underlyingPullback v =
      underlyingPullback w ≫ underlyingPullback a' :=
    (underlyingPullback_comp v a).symm.trans
      ((congrArg underlyingPullback h).trans (underlyingPullback_comp a' w))
  rw [← NatTrans.comp_app_apply, e, NatTrans.comp_app_apply]

/-- A pullback square transported along an isomorphism of one corner compares by an isomorphism
with the chosen pullback. -/
theorem isIso_pullbackLift_of_isPullback {P A B B' A' : SSet.{u + 1}} {τ : P ⟶ B'} {u₁ : P ⟶ A'}
    {h' : A' ⟶ B} {b : B' ⟶ B} {ι : A' ⟶ A} [IsIso ι] {h : A ⟶ B} (hι : ι ≫ h = h')
    (sq : IsPullback τ u₁ b h') :
    IsIso (pullback.lift (u₁ ≫ ι) τ (by rw [Category.assoc, hι, sq.w]) :
      P ⟶ Limits.pullback h b) := by
  have sq' : IsPullback (u₁ ≫ ι) τ h b :=
    sq.flip.of_iso (Iso.refl P) (asIso ι) (Iso.refl B') (Iso.refl B)
      (by simp) (by simp) (by simp [hι]) (by simp)
  rw [show pullback.lift (u₁ ≫ ι) τ _ = sq'.isoPullback.hom from
    pullback.hom_ext (by rw [pullback.lift_fst, IsPullback.isoPullback_hom_fst])
      (by rw [pullback.lift_snd, IsPullback.isoPullback_hom_snd])]
  infer_instance

variable {X Y : Prestack k}

/-- **At every point a universally left adjointable map has fibrewise initial families, preserved
along coCartesian edges.** The sheaves upstairs are read on any space isomorphic to the dg points,
downstairs in any pullback of the family of modules. -/
theorem exists_isFibrewiseInitialOver_of_isUniversallyLeftAdjointable
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (f : X ⟶ Y)
    (hf : IsUniversallyLeftAdjointable f) {A N : SSet.{u + 1}}
    (ι : (dgPoints X : SSet.{u + 1}) ⟶ A) [IsIso ι] {h : A ⟶ (dgPoints Y : SSet.{u + 1})}
    (hι : ι ≫ h = dgPointsMap f) {p : N ⟶ (dgPoints Y : SSet.{u + 1})} {toX : N ⟶ moduleFamily k}
    (hsq : IsPullback toX p (moduleFamilyProj k)
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) ≫
        dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}))
    {F : A ⟶ N} (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (∃ z, (arrowsPushforwardProj p h F).app _ z = y ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 _) z) ∧
    ∀ (z z' : (arrowsPushforward p h F).left _⦋0⦌) (e : Edge z z'),
      (arrowsPushforwardProj p h F).app _ z = y →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 _) z →
      IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ e.edge) →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 _) z' := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have := hq.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hY : SSet.leftFibrations (dgPoints.algebra Y) := leftFibrations_dgPointsAlgebra Y
  have := hY.innerFibration
  have : Quasicategory (dgPoints Y : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra Y)
  -- an affine point through `y` and a point of its path replacement over `y`
  obtain ⟨A₀, t, y₀, rfl⟩ := exists_dgPoint_spec y
  let b : (dgPoints (pathReplacement t) : SSet.{u + 1}) ⟶ dgPoints Y :=
    dgPointsMap (pathReplacement.proj t)
  let y' : (dgPoints (pathReplacement t) : SSet.{u + 1}) _⦋0⦌ :=
    (dgPointsMap (pathReplacement.incl t)).app _ y₀
  have hy' : b.app _ y' = (dgPointsMap t).app _ y₀ := by
    rw [← NatTrans.comp_app_apply, ← dgPointsMap_comp, pathReplacement.incl_proj]
  have hb : SSet.leftFibrations b :=
    leftFibrations_dgPointsMap _ (pathReplacement.leftFibrations_points t)
  let Q := pathReplacement t
  let τ : Prestack.fibreProduct f t ⟶ Q := fibreProduct.toPathReplacement f t
  let ι₁ : (dgPoints (Prestack.fibreProduct f t) : SSet.{u + 1}) ⟶ Limits.pullback h b :=
    pullback.lift (dgPointsMap (fibreProduct.fst f t) ≫ ι) (dgPointsMap τ)
      (by rw [Category.assoc, hι, (isPullback_dgPoints_toPathReplacement f t).w])
  have : IsIso ι₁ := isIso_pullbackLift_of_isPullback hι (isPullback_dgPoints_toPathReplacement f t)
  let g₁' : Limits.pullback h b ⊗ InfinityCat.NFin.{u + 1} ⟶
    DGAlgebra k ⊗ InfinityCat.NFin.{u + 1} :=
    pullback.snd h b ▷ _ ≫ dgPoints.algebra Q ▷ _
  obtain ⟨G, hG⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) (g := dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1}) (g' :=
      g₁')
    (a := pullback.snd h b) rfl
  -- the vertex of the family on the fibre product
  have hsq₁ : IsPullback (pullback.fst p b ≫ toX) (pullback.snd p b) (moduleFamilyProj k)
      (CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) ≫
        dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1}) := by
    rw [sectionUnder.base_comp (a := b) (by rw [← comp_whiskerRight, dgPointsMap_algebra])]
    exact (IsPullback.of_hasPullback p b).paste_horiz hsq
  have hFe₁ : ∀ e, IsCoCartesianEdge (pullback.snd p b)
      ((arrowsPushforward.pulledSection p h b F hF).app _ e) := fun e =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback (hq.of_isPullback hsq)
      (IsPullback.of_hasPullback p b) _).1 (by
        rw [← NatTrans.comp_app_apply, arrowsPushforward.pulledSection_fst, NatTrans.comp_app_apply]
        exact hFe _)
  obtain ⟨c, hc⟩ := sectionUnder.exists_vertex hsq₁ hq (g' := g₁') rfl
    (arrowsPushforward.pulledSection p h b F hF) (arrowsPushforward.pulledSection_snd hF) hFe₁
  obtain ⟨R, hR⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) (g := g₁')
    (g' := dgPoints.algebra (Prestack.fibreProduct f t) ▷ InfinityCat.NFin.{u + 1}) (a := ι₁) (by
      rw [← comp_whiskerRight_assoc, pullback.lift_snd, ← comp_whiskerRight, dgPointsMap_algebra])
  let c₀ : (QCoh (Prestack.fibreProduct f t) : SSet.{u + 1}) _⦋0⦌ := R.app _ c
  have hc₀ : ∀ T : SSet.{u + 1},
      fibreSections.family (SSet.const (X := T) c₀ : T ⟶
        (QCoh (Prestack.fibreProduct f t) : SSet.{u + 1})) =
        ι₁ ▷ T ≫ fibreSections.family (SSet.const (X := T) c : T ⟶ _) := fun T => by
    rw [← hR, SSet.const_comp]
    rfl
  -- the universal arrow over `t`
  obtain ⟨Nd, η₀, hη₀, hk⟩ :=
    (isUniversallyLeftAdjointable_iff.1 hf) A₀ t
    (SSet.hoObj c₀ : qcohHo.obj (op (Prestack.fibreProduct f t)))
  obtain ⟨d, rfl⟩ : ∃ d : (QCoh Q : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj d : qcohHo.obj (op Q)) = Nd := ⟨_, rfl⟩
  have := (isStableCategory_qcoh (Prestack.fibreProduct f t)).quasicategory
  obtain ⟨η, rfl⟩ : ∃ η : Edge c₀ ((underlyingPullback τ).app _ d),
      HomotopyCategory.homMk η.toTruncated = η₀ := TwoCells.exists_homMk_eq η₀
  have hι₁ : ι₁ ≫ pullback.snd h b = dgPointsMap τ := pullback.lift_snd _ _ _
  obtain ⟨v, hvd, hvη⟩ := exists_vertex_of_edge hι₁ rfl hG hc₀ η
  rw [← hy']
  refine sectionUnder.exists_isFibrewiseInitialOver_of_vertex hq hsq hF hFe hb
    (g₁ := dgPoints.algebra Q ▷ InfinityCat.NFin.{u + 1})
    (by rw [← comp_whiskerRight, dgPointsMap_algebra]) rfl hG
    (fun T => by rw [hc, reassoc_of% (arrowsPushforward.pulledSection_fst (p := p) (b := b) hF)])
    v (fun w => ?_) y'
  -- the change of the point to `w`
  obtain ⟨S, r, y₂, hm, sq₂, hy₂, rfl, hkept⟩ := exists_change_point hT f t w
  let m : (dgPoints (pathReplacement (r ≫ t)) : SSet.{u + 1}) ⟶ dgPoints Q :=
    dgPointsMap (fibreProduct.mapRight (𝟙 Y) r rfl : pathReplacement (r ≫ t) ⟶ Q)
  let μ : Prestack.fibreProduct f (r ≫ t) ⟶ Prestack.fibreProduct f t :=
    fibreProduct.mapRight f r rfl
  let ι₂ : (dgPoints (Prestack.fibreProduct f (r ≫ t)) : SSet.{u + 1}) ⟶
      Limits.pullback (pullback.snd h b) m :=
    pullback.lift (dgPointsMap μ ≫ ι₁) (dgPointsMap (fibreProduct.toPathReplacement f (r ≫ t)))
      (by rw [Category.assoc, hι₁, sq₂.w])
  have : IsIso ι₂ := isIso_pullbackLift_of_isPullback hι₁ sq₂
  obtain ⟨G', hG'⟩ := fibreSections.exists_restrict (q := moduleFamilyProj k)
    (t := InfinityCat.NFin.pt.{u + 1} 1) (g :=
      dgPoints.algebra (pathReplacement (r ≫ t)) ▷ InfinityCat.NFin.{u + 1})
    (g' := pullback.snd (pullback.snd h b) m ▷ _ ≫ _) (a := pullback.snd (pullback.snd h b) m) rfl
  refine ⟨_, m, y₂, _, _, G', hm, rfl, hy₂, by rw [← comp_whiskerRight, dgPointsMap_algebra], rfl,
    fun T φ => hG' φ, fun c' hc' v' hb' hh' => ?_⟩
  have hsqμ : μ ≫ τ = fibreProduct.toPathReplacement f (r ≫ t) ≫
      (fibreProduct.mapRight (𝟙 Y) r rfl : pathReplacement (r ≫ t) ⟶ Q) :=
    (toPathReplacement_mapRight f r rfl).symm
  have e := underlyingPullback_app_of_eq hsqμ d
  have hc₂ : ∀ T : SSet.{u + 1}, fibreSections.family
      (SSet.const (X := T) ((underlyingPullback μ).app _ c₀) :
        T ⟶ (QCoh (Prestack.fibreProduct f (r ≫ t)) : SSet.{u + 1})) =
      ι₂ ▷ T ≫ fibreSections.family (SSet.const (X := T) c' : T ⟶ _) := fun T => by
    refine (congrArg fibreSections.family (SSet.const_comp _ _).symm).trans
      ((family_underlyingPullback μ _).trans ?_)
    rw [hc₀, hc', ← comp_whiskerRight_assoc,
      ← comp_whiskerRight_assoc, pullback.lift_fst]
  refine isStronglyInitial_of_isUniversalArrowTo (τ := fibreProduct.toPathReplacement f (r ≫ t))
    (ι := ι₂)
    (pullback.lift_snd _ _ _) rfl hG' hc₂ ((η.map (underlyingPullback μ)).ofEq rfl e)
    (isUniversalArrowTo_homMk_map hsqμ.symm.symm η (hkept _ _ _ hk) e) ?_ ?_
  · refine SSet.yonedaEquiv.symm.injective (fibreSections.hom_ext ?_)
    refine (congrArg fibreSections.family (SSet.yonedaEquiv_symm_comp v' _).symm).trans
      (hb'.trans ?_)
    refine Eq.trans ?_ (congrArg fibreSections.family (SSet.yonedaEquiv_symm_comp d _))
    refine Eq.trans ?_ (family_underlyingPullback _ _).symm
    exact congrArg (fun x => m ▷ Δ[0] ≫ fibreSections.family x)
      ((SSet.yonedaEquiv_symm_comp v _).trans (congrArg SSet.yonedaEquiv.symm hvd))
  · have hedge : ∀ {C D : SSet.{u + 1}} {x₀ x₁ : C _⦋0⦌} (ε : Edge x₀ x₁) (G : C ⟶ D)
      {y₀ y₁ : D _⦋0⦌}
        (h₀ : G.app _ x₀ = y₀) (h₁ : G.app _ x₁ = y₁),
        SSet.yonedaEquiv.symm ((ε.map G).ofEq h₀ h₁).edge = SSet.yonedaEquiv.symm ε.edge ≫ G :=
      fun ε G _ _ _ _ => (SSet.yonedaEquiv_symm_comp ε.edge G).symm
    rw [hedge η (underlyingPullback μ) rfl e]
    refine (family_underlyingPullback μ _).trans ?_
    refine (congrArg (dgPointsMap μ ▷ _ ≫ ·) hvη).trans (Eq.trans ?_
      (congrArg (ι₂ ▷ _ ≫ ·) (fibreSections.family_comp _ _).symm))
    rw [fibreSections.family_comp]
    refine Eq.trans ?_ (congrArg (fun x => ι₂ ▷ _ ≫
      (Limits.pullback (pullback.snd h b) m ◁ CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) ≫ x) hh').symm
    rw [← comp_whiskerRight_assoc,
      show dgPointsMap μ ≫ ι₁ = ι₂ ≫ pullback.fst (pullback.snd h b) m from
        (pullback.lift_fst _ _ _).symm,
      comp_whiskerRight_assoc, whisker_exchange_assoc]
    rfl

end SatakeTheory.RankOne.DerivedGeometry.Prestack
