import Canon.Lemmas.InfinityCat.DualWords.ActionTransport
import Canon.Lemmas.InfinityCat.DualWords.SimplexAdjunction
import Canon.Lemmas.InfinityCat.FamilyWords
import Canon.Lemmas.InfinityCat.PrLExchange.RowSquares
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ObjectActions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.AlgebraEvaluation
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.CartesianObjects
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.EmptyFamilies
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ModuleActions
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ModuleRestriction

/-!
# Acting with an object that has a dual is right adjointable

Let `S₀` be a small monoidal infinity-category whose objects have duals and let `L ⟶ L'` be a map of
modules over its presheaves.  The actions of an object of `S₀` on `L` and `L'` have right adjoints
that commute with `L ⟶ L'`.

## Main results

* `Supplements.IsObjectAction.isAdjointableArrow`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.HomotopyAction CategoryTheory.SegalAction

noncomputable section

namespace Supplements

section Words

variable {V : SSet.{1}} (Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ V)

/-- A map from `[n]` to `[m]`, as a map of simplicial sets. -/
abbrev ordinalMap {m n : ℕ} (f : ordinal.{1} m ⟶ ordinal n) : Δ[1] ⟶ NDelta.{1} 1 :=
  SSet.yonedaEquiv.symm (nerve.edgeMk f).edge

/-- The family of arrows of a family of algebras at a map of the words of a module. -/
theorem simplexFamily_moduleWords {m n : ℕ} (f : ordinal.{1} m ⟶ ordinal n) :
    simplexFamily (wordFamilyEdge Φ (moduleWords.map f)) =
      arrowsAt (ordinalMap f) (𝟙 _) ≫ nerveMap moduleWords ▷ Δ[1] ≫ Φ := by
  have e : ordinalMap f ≫ nerveMap moduleWords =
      SSet.yonedaEquiv.symm (nerve.edgeMk (moduleWords.map f)).edge :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      (congrArg _ (CategoryTheory.nerveMap_app_mk₁ moduleWords f))
  refine (simplexFamily_curry Φ _).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ Φ) ((congrArg (arrowsAt · (𝟙 _)) e).symm.trans
    (arrowsAt_comp_whiskerRight _ _ _).symm)

/-- The words of modules map to those of algebras by arrows at each word. -/
theorem moduleCylinder_comp {K : SSet.{1}} {g : K ⟶ NDelta.{1} 1 ⊗ Δ[1]} {k : K ⟶ Δ[1]} {n : ℕ}
    (hg : g = pointsAt (nerveEquiv.symm (ordinal n)) k) :
    lift ((g ≫ fst _ _) ▷ Δ[1] ≫ moduleCylinder) (fst _ _ ≫ g ≫ snd _ _) ≫ Φ =
      k ▷ Δ[1] ≫ simplexFamily (wordFamilyEdge Φ (moduleToAlgebra.app (ordinal n))) := by
  have e : lift (SSet.const (nerveEquiv.symm (ordinal.{1} n))) (𝟙 Δ[1]) ≫ moduleCylinder =
      SSet.yonedaEquiv.symm (nerve.edgeMk (moduleToAlgebra.app (ordinal.{1} n))).edge :=
    SSet.yonedaEquiv.injective ((component_nerveHomotopy moduleToAlgebra (ordinal n)).trans
      (SSet.yonedaEquiv.apply_symm_apply
        (nerve.edgeMk (moduleToAlgebra.app (ordinal.{1} n))).edge).symm)
  have e₁ : g ≫ fst _ _ = SSet.const (nerveEquiv.symm (ordinal n)) := by
    rw [hg]
    exact lift_fst _ _
  have e₂ : g ≫ snd _ _ = k := by
    rw [hg]
    exact lift_snd _ _
  rw [e₁, e₂]
  refine (congrArg (fun f => lift f (fst _ _ ≫ k) ≫ Φ) ((const_whiskerRight_homotopy moduleCylinder
    (nerveEquiv.symm (ordinal n))).trans (congrArg (snd _ _ ≫ ·) e))).trans ?_
  refine Eq.trans ?_ (congrArg (k ▷ Δ[1] ≫ ·) (simplexFamily_curry Φ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ Φ) (whiskerRight_comp_arrowsAt _ k).symm

end Words

variable {S : PrLModel} {F : PresheafFunctor S.proj S.toPrL}
  {N₀ : NDelta.over.{1} (fun _ : Fin 1 => ⦋1⦌) ⟶ CatInftyTimes.{0}}
  {Φ : NDelta.over.{1} DeltaN.two ⊗ Δ[1] ⟶ S.V}

/-- The side of a triangle of families, as a family of arrows. -/
theorem whiskerLeft_δ_simplexFamily {V : SSet.{1}} {t : (arrowFamilies V) _⦋2⦌} {i : Fin 3}
    {e : (arrowFamilies V) _⦋1⦌} (h : (arrowFamilies V).δ i t = e) :
    Δ[1] ◁ stdSimplex.δ i ≫ simplexFamily t = simplexFamily e := by
  rw [← simplexFamily_δ, h]

/-- Constant families of arrows. -/
theorem simplexFamily_constFamily {V : SSet.{1}} (f : V _⦋1⦌) :
    simplexFamily ((constFamily V).app _ f) = snd _ _ ≫ SSet.yonedaEquiv.symm f := by
  rw [simplexFamily, ← SSet.yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry]
  exact whiskerLeft_snd _ _

section Action

variable {r : modulePoints Φ ⟶ algebraPoints F N₀} {ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total}

/-- The modules, as objects over `[0]`. -/
abbrev moduleFibre (r : modulePoints Φ ⟶ algebraPoints F N₀) : (modulePoints Φ).Subcomplex :=
  tensoredUnderlying (algebraPointsProj F N₀) r

/-- The parameter of the family. -/
abbrev moduleParameter (r : modulePoints Φ ⟶ algebraPoints F N₀) :
    (moduleFibre r : SSet.{1}) ⟶ Δ[1] :=
  (moduleFibre r).ι ≫ modulePointsProj Φ ≫ snd _ _

/-- The modules lie over `[0]`. -/
theorem moduleFibre_ι_comp (hR : IsPointRestriction F N₀ Φ r ρ) :
    (moduleFibre r).ι ≫ modulePointsProj Φ =
      pointsAt (nerveEquiv.symm (ordinal 0)) (moduleParameter r) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ (lift_fst _ _).symm
    rw [Category.assoc, ← hR.comp_proj]
    exact fibre_ι_comp _ _
  · refine Eq.trans ?_ (lift_snd _ _).symm
    exact Category.assoc _ _ _

/-- **The action of an object** is the action of the corresponding object of the algebra on homotopy
categories. -/
theorem exists_actionMap [Quasicategory S.V] (hR : IsPointRestriction F N₀ Φ r ρ)
    (hT : IsTensored (baseFunctor (algebraPointsProj F N₀)) (toBaseHo r) (ordinal 0) IsLastVertex)
    {w : CatInftyTimes.{0} _⦋1⦌} {e : (arrowFamilies S.V) _⦋1⦌} (he : IsObjectInsertion F N₀ Φ w e)
    {t₄ : (arrowFamilies S.V) _⦋2⦌} (h₂ : (arrowFamilies S.V).δ 2 t₄ = e)
    (h₀ : (arrowFamilies S.V).δ 0 t₄ = wordFamilyEdge Φ (moduleWords.map (vertexHom 1 0)))
    (a : (deltaUnderlying 1 (algebraPointsProj F N₀) : SSet.{1}) _⦋0⦌) {η : S.total _⦋1⦌}
    (hη : IsCoCartesianEdge S.totalProj η) (hηw : S.totalProj.app _ η = F.functor.app _ w)
    (hηa : S.total.δ 0 η = (pullback.fst _ _ : algebraPoints F N₀ ⟶ S.total).app _ a.1) :
    ∃ (B : (moduleFibre r : SSet.{1}) ⟶ (moduleFibre r : SSet.{1}))
      (G : (moduleFibre r : SSet.{1}) ⊗ Δ[1] ⟶ S.total), B ≫ moduleParameter r = moduleParameter r ∧
      (G ≫ S.totalProj = moduleParameter r ▷ Δ[1] ≫ simplexFamily ((arrowFamilies S.V).δ 1 t₄) ∧
        ι₀ ≫ G = (moduleFibre r).ι ≫ pullback.fst _ _ ∧
        ι₁ ≫ G = B ≫ (moduleFibre r).ι ≫ pullback.fst _ _ ∧ IsCoCartesianArrows S.totalProj G) ∧
      Nonempty (fibreHo (algebraPointsProj F N₀) r 0 ⋙ act hT (objectWord _ a) ≅
        toBaseHo B ⋙ fibreHo (algebraPointsProj F N₀) r 0) := by
  have hπ := isCoCartesianFibration_catElementsProj S.categories
  obtain ⟨t₁, a₂, a₀, a₁⟩ := he.exists_last
  obtain ⟨t₂, t₃, b₂, b₀, b₁, c₀⟩ := he.exists_other
  have v₀ (f : ordinal.{1} 1 ⟶ ordinal 0) : (ordinalMap f).app _ (stdSimplex.obj₀Equiv.symm 0) =
      nerveEquiv.symm (ordinal.{1} 1) :=
        (yonedaEquiv_symm_app_zero _).trans (nerve.edgeMk f).src_eq
  have v₁ (f : ordinal.{1} 1 ⟶ ordinal 0) : (ordinalMap f).app _ (stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (ordinal.{1} 0) :=
        (yonedaEquiv_symm_app_one _).trans (nerve.edgeMk f).tgt_eq
  obtain ⟨E, H, Q, hE, ⟨hH, H₀, H₁, Hc⟩, hQ, Q₀, Q₁, Qc⟩ := exists_familyInsertion hπ
    (m := moduleValues Φ) (k := moduleParameter r) (φ := ordinalMap (vertexHom 1 1))
    (e := simplexFamily e) (t := simplexFamily t₁) (whiskerLeft_δ_simplexFamily a₂)
    ((whiskerLeft_δ_simplexFamily a₀).trans (simplexFamily_moduleWords Φ _)) (by
      rw [whiskerLeft_δ_simplexFamily a₁, simplexFamily_σ, ← whiskerLeft_δ_simplexFamily a₂,
        ← ι₀_long, whiskerLeft_δ_simplexFamily a₁]) (a := (moduleFibre r).ι)
    ((moduleFibre_ι_comp hR).trans (by rw [v₁]))
  obtain ⟨B, G, R, hB, ⟨hG, G₀, G₁, Gc⟩, hRr, R₀, R₁, Rc⟩ := exists_familyPushforward hπ
    (m := moduleValues Φ) (k := moduleParameter r) (φ := ordinalMap (vertexHom 1 0))
    (e := simplexFamily e) (t := simplexFamily t₄) (whiskerLeft_δ_simplexFamily h₂)
    ((whiskerLeft_δ_simplexFamily h₀).trans (simplexFamily_moduleWords Φ _))
    (hE.trans (by rw [v₀, v₀])) hH H₁ Hc
  have hE' : E ≫ modulePointsProj Φ = pointsAt (nerveEquiv.symm (ordinal 1)) (moduleParameter r) :=
    hE.trans (by rw [v₀])
  -- the other letter
  have hρ : (E ▷ Δ[1] ≫ ρ) ≫ S.totalProj = moduleParameter r ▷ Δ[1] ≫
      simplexFamily (wordFamilyEdge Φ (moduleToAlgebra.app (ordinal 1))) := by
    rw [Category.assoc, hR.comp_totalProj, ← moduleCylinder_comp Φ hE']
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Φ) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, ← comp_whiskerRight_assoc, Category.assoc]
    · rw [Category.assoc, lift_snd, lift_snd, whiskerRight_fst_assoc, Category.assoc]
  have η₀ : (SSet.yonedaEquiv.symm η).app _ (stdSimplex.obj₀Equiv.symm 0) = S.total.δ 1 η :=
    yonedaEquiv_symm_app_zero η
  have η₁ : (SSet.yonedaEquiv.symm η).app _ (stdSimplex.obj₀Equiv.symm 1) = S.total.δ 0 η :=
    yonedaEquiv_symm_app_one η
  obtain ⟨Γ, hΓ, Γ₀, Γ₁, Γc⟩ := exists_familyRestriction hπ (k := moduleParameter r)
    (t := simplexFamily t₂)
    (t' := simplexFamily t₃) (whiskerLeft_δ_simplexFamily b₂) (whiskerLeft_δ_simplexFamily b₀)
    ((whiskerLeft_δ_simplexFamily b₁).trans (whiskerLeft_δ_simplexFamily rfl).symm)
    (η := SSet.yonedaEquiv.symm η) ((whiskerLeft_δ_simplexFamily c₀).trans
      ((simplexFamily_constFamily _).trans (congrArg (snd _ _ ≫ ·) (by
        rw [SSet.yonedaEquiv_symm_comp, hηw])))) (by rwa [Equiv.apply_symm_apply]) (fun c hc => by
      rw [η₀] at hc ⊢
      obtain ⟨Z, hZ, Z₀, Z₁, Zc⟩ := exists_empty_arrows (v := S.totalProj.app _ (S.total.δ 1 η)) (by
        rw [δ_naturality_apply, hηw, ← δ_naturality_apply]
        exact (app_app_of_comp F.functor_proj _).trans he.source) hc
          (c' := SSet.const (S.total.δ 1 η)) (const_comp _ _)
      exact ⟨Z, by rw [hZ, hc, comp_const], Z₀, Z₁, Zc⟩) hH Hc hρ (by
        rw [ι₀_comp_assoc, hR.ι₀_comp, H₁]) (fun x => by
        rw [← Category.assoc, lift_whiskerRight, const_comp]
        exact hR.isCoCartesianEdge _)
  have hp : E ≫ r ≫ algebraPointsProj F N₀ = SSet.const (nerveEquiv.symm (ordinal 1)) := by
    rw [hR.comp_proj, reassoc_of% hE']
    exact lift_fst _ _
  have hΓ' : Γ ≫ S.totalProj =
      SSet.const (nerveEquiv.symm (ordinal.{1} 1)) ≫ algebraValues F N₀ := by
    have e₁ : ι₁ ≫ E ▷ Δ[1] ≫ ρ = E ≫ r ≫ pullback.fst _ _ := by
      rw [ι₁_comp_assoc, hR.ι₁_comp]
    have e₂ : (E ≫ r ≫ pullback.fst _ _) ≫ S.totalProj =
        SSet.const (nerveEquiv.symm (ordinal.{1} 1)) ≫ algebraValues F N₀ := by
      rw [Category.assoc, Category.assoc, pullback.condition, ← hp]
      simp only [Category.assoc]
    refine hΓ.trans ((congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ S.totalProj) e₁).trans e₂))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ algebraValues F N₀) (comp_const _ _))
  have hBr : B ≫ r ≫ algebraPointsProj F N₀ = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [hR.comp_proj, reassoc_of% hB, v₁]
    exact lift_fst _ _
  let B' : (moduleFibre r : SSet.{1}) ⟶ (moduleFibre r : SSet.{1}) :=
    Subcomplex.lift B (range_le_fibre _ _ _ hBr)
  have hB' : B' ≫ (moduleFibre r).ι = B := Subcomplex.lift_ι _ _
  have : Quasicategory (NDelta.{1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (Δ[1] : SSet.{1}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have hA := hπ.of_isPullback (IsPullback.of_hasPullback S.totalProj (algebraValues F N₀))
  have hM := hπ.of_isPullback (IsPullback.of_hasPullback S.totalProj (moduleValues Φ))
  have : Quasicategory (algebraPoints F N₀) :=
    have := hA.1
    quasicategory_of_innerFibration (algebraPointsProj F N₀)
  have : Quasicategory (modulePoints Φ) :=
    have := hM.1
    quasicategory_of_innerFibration (modulePointsProj Φ)
  refine ⟨B', G, ?_, ⟨hG.trans (congrArg _ (whiskerLeft_δ_simplexFamily rfl)), G₀.trans H₀, ?_, Gc⟩,
    nonempty_iso_act_of_families hT a (E := E) (B := B')
      (Γ := pullback.lift Γ (SSet.const (nerveEquiv.symm (ordinal.{1} 1))) hΓ') ?_ ?_ ?_ ?_ (Q := Q)
        (R := R) Q₀ Q₁ ?_ ?_ R₀ (R₁.trans hB'.symm) ?_ ?_⟩
  · rw [← Category.assoc, hB', reassoc_of% hB]
    exact lift_snd _ _
  · rw [G₁, ← hB', Category.assoc]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Γ₀, ι₁_comp_assoc, hR.ι₁_comp, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hp]
      exact comp_const _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Γ₁, η₁, hηa, const_comp]
    · rw [Category.assoc, pullback.lift_snd]
      exact (comp_const _ _).trans ((congrArg SSet.const
        ((vertex_mem_fibre_iff _ _ _).1 a.2).symm).trans (const_comp _ _).symm)
  · exact pullback.lift_snd _ _ _
  · intro x
    refine IsCoCartesianEdge.isInvertibleEdge_of_base hA.1 _
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_) ?_
    · have h := Γc x
      have e₃ : pullback.lift Γ _ hΓ' ≫ pullback.fst _ _ = Γ := pullback.lift_fst _ _ _
      rwa [← e₃, ← Category.assoc, SSet.yonedaEquiv_comp] at h
    · have e₃ : SSet.yonedaEquiv ((lift (SSet.const x) (𝟙 Δ[1]) ≫ pullback.lift Γ _ hΓ') ≫
          pullback.snd _ _) =
            (Edge.id (nerveEquiv.symm (ordinal.{1} 1) : (NDelta.{1} 1) _⦋0⦌)).edge := by
        rw [Category.assoc, pullback.lift_snd]
        exact (congrArg SSet.yonedaEquiv (comp_const _ _)).trans (yonedaEquiv_const_one _)
      rw [SSet.yonedaEquiv_comp] at e₃
      exact e₃ ▸ (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _)
  · rw [hR.comp_proj, reassoc_of% hQ]
    exact lift_fst _ _
  · rw [hR.comp_proj]
    exact isCoCartesianArrows_snd_fst hQ Qc
  · rw [hR.comp_proj, reassoc_of% hRr]
    exact lift_fst _ _
  · rw [hR.comp_proj]
    exact isCoCartesianArrows_snd_fst hRr Rc

end Action

/-- The source of an insertion is the family of the last letter. -/
theorem IsObjectInsertion.ι₀_comp {w : CatInftyTimes.{0} _⦋1⦌} {e : (arrowFamilies S.V) _⦋1⦌}
    (he : IsObjectInsertion F N₀ Φ w e) : ι₀ ≫ simplexFamily e =
      pointsAt (nerveEquiv.symm (ordinal.{1} 0)) (𝟙 _) ≫ moduleValues Φ := by
  obtain ⟨t, a₂, a₀, a₁⟩ := he.exists_last
  have v : (ordinalMap (vertexHom.{1} 1 1)).app _ (stdSimplex.obj₀Equiv.symm 1) =
      nerveEquiv.symm (ordinal.{1} 0) :=
    (yonedaEquiv_symm_app_one _).trans (nerve.edgeMk (vertexHom.{1} 1 1)).tgt_eq
  rw [← whiskerLeft_δ_simplexFamily a₂, ← ι₀_long, whiskerLeft_δ_simplexFamily a₁,
    ι₀_simplexFamily_σ, ← whiskerLeft_δ_simplexFamily a₁, ← ι₁_second,
    whiskerLeft_δ_simplexFamily a₀, simplexFamily_moduleWords, ← v, ← ι₁_arrowsAt]
  exact (Category.assoc _ _ _).symm

/-- The modules are the part of their objects over `[0]`. -/
theorem isPullback_moduleFibre_ι {r : modulePoints Φ ⟶ algebraPoints F N₀}
    {ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total} (hR : IsPointRestriction F N₀ Φ r ρ) :
    IsPullback (moduleFibre r).ι (moduleParameter r) (modulePointsProj Φ)
      (pointsAt (nerveEquiv.symm (ordinal.{1} 0)) (𝟙 _)) := by
  have key : ∀ g : modulePoints Φ ⟶ NDelta.{1} 1, g = modulePointsProj Φ ≫ fst _ _ →
      IsPullback (fibre g (NDelta.pt fun _ => ⦋0⦌)).ι
        ((fibre g (NDelta.pt fun _ => ⦋0⦌)).ι ≫ modulePointsProj Φ ≫ snd _ _) (modulePointsProj Φ)
          (pointsAt (nerveEquiv.symm (ordinal.{1} 0)) (𝟙 _)) := by
    rintro _ rfl
    have h := isPullback_fibre_lift (modulePointsProj Φ ≫ fst _ _) (modulePointsProj Φ ≫ snd _ _)
      (NDelta.pt fun _ => ⦋0⦌)
    have e : lift (modulePointsProj Φ ≫ fst _ _) (modulePointsProj Φ ≫ snd _ _) =
        modulePointsProj Φ := CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
    rwa [e] at h
  exact key _ hR.comp_proj

/-- The objects over `[0]` are those of the last letter. -/
theorem isPullback_moduleFibre {r : modulePoints Φ ⟶ algebraPoints F N₀}
    {ρ : modulePoints Φ ⊗ Δ[1] ⟶ S.total} (hR : IsPointRestriction F N₀ Φ r ρ) :
    IsPullback ((moduleFibre r).ι ≫ pullback.fst _ _) (moduleParameter r) S.totalProj
      (pointsAt (nerveEquiv.symm (ordinal.{1} 0)) (𝟙 _) ≫ moduleValues Φ) :=
  (isPullback_moduleFibre_ι hR).paste_horiz (IsPullback.of_hasPullback _ _)

/-- **Acting with an object that has a dual** is right adjointable. -/
theorem IsObjectAction.isAdjointableArrow (hN₀ : IsWordAlgebra CatInftyTimes.proj N₀)
    (hr : IsRigid (lastEndWords ⋙ liftDiagram smallPointsProj N₀))
    (hΦ' : ∀ k, IsWordAlgebra S.proj (lift (𝟙 _) (SSet.const k) ≫ Φ))
    (hN : NDelta.overMap (fun _ : Fin 1 => SimplexCategory.δ (n := 1) 2) ▷ Δ[1] ≫ Φ =
      fst _ _ ≫ N₀ ≫ F.functor) {w : CatInftyTimes.{0} _⦋1⦌}
    {a b : (arrowFamilies (underlying S.proj : SSet.{1})) _⦋0⦌} (u : Edge a b)
    (hu : IsObjectAction F N₀ Φ w u.edge) : IsAdjointableArrow S.objectsProj u := by
  obtain ⟨e, he, t₄, h₂, h₀, h₁⟩ := hu
  have := S.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  obtain ⟨r, ρ, hR, hT⟩ := exists_isPointRestriction hΦ' hN
  obtain ⟨θ, hθ, Ev, hθc, hz⟩ := exists_simplexEvaluation F N₀
  -- the object that acts
  obtain ⟨o, ho⟩ := exists_smallPoint _ he.source
  obtain ⟨η, -, hη, hηc⟩ := isCoCartesianFibration_smallPointsProj.2 o w ho.symm
  obtain ⟨x, hx⟩ := hz (smallPoints.δ 0 η) (by
    rw [δ_naturality_apply, hη, he.target])
  obtain ⟨B, G, hB, ⟨hG, G₀, G₁, Gc⟩, ⟨i⟩⟩ := exists_actionMap hR hT he h₂ h₀ (Ev.point x)
    (η := θ.app _ η) (hθc _ hηc) ((app_app_of_comp hθ η).trans (congrArg (F.functor.app _) hη))
    ((δ_naturality_apply θ 0 η).symm.trans hx.symm)
  -- its right adjoint
  obtain ⟨y, hy⟩ := Ev.exists_adjunction (isDeltaMonoidal_algebraPointsProj F hN₀)
    (fun k => quasicategory_liftDiagram isCoCartesianFibration_smallPointsProj N₀ _) hr x
  obtain ⟨adj⟩ := hy hT
  have hP := isPullback_moduleFibre hR
  have hq : IsCoCartesianFibration S.objectsProj := isCoCartesianFibration_catElementsProj _
  have hk : IsCoCartesianFibration (moduleParameter r) :=
    (isCoCartesianFibration_catElementsProj S.categories).of_isPullback hP
  have : Quasicategory (Δ[1] : SSet.{1}) := SSet.ChainColimit.quasicategory_stdSimplex 1
  have : Quasicategory (moduleFibre r : SSet.{1}) :=
    have := hk.1
    quasicategory_of_innerFibration (moduleParameter r)
  have : Quasicategory (NDelta.{1} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hM := (isCoCartesianFibration_catElementsProj S.categories).of_isPullback
    (IsPullback.of_hasPullback S.totalProj (moduleValues Φ))
  have : Quasicategory (modulePoints Φ) :=
    have := hM.1
    quasicategory_of_innerFibration (modulePointsProj Φ)
  have : (fibreHo (algebraPointsProj F N₀) r 0).IsEquivalence :=
    isEquivalence_fibreHo hR.innerFibration_comp_algebraPointsProj 0
  let E := (fibreHo (algebraPointsProj F N₀) r 0).asEquivalence
  let T := E.functor ⋙ act hT (objectWord _ (Ev.point y)) ⋙ E.inverse
  have adj' : toBaseHo B ⊣ T := ((E.toAdjunction.comp adj).comp E.symm.toAdjunction).ofNatIsoLeft
    (Functor.isoWhiskerRight i E.inverse ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ Functor.rightUnitor _)
  have i' : E.functor ⋙ act hT (objectWord _ (Ev.point y)) ≅ T ⋙ E.functor :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (E.functor ⋙ act hT (objectWord _ (Ev.point y))) E.counitIso.symm
  -- the rows of the square
  have sq : IsPullback _ S.objectsProj S.totalProj (underlying S.proj).ι :=
    isPullback_elementsPull CatObj.forget (underlying S.proj).ι S.categories
  have e₁ : simplexFamily u.edge ≫ (underlying S.proj).ι =
      Δ[1] ◁ stdSimplex.δ 1 ≫ simplexFamily t₄ := by
    rw [whiskerLeft_δ_simplexFamily h₁, simplexFamily_map]
  have hrow (j : Fin 2) : (rowMap j ≫ prismOf u.edge) ≫ (underlying S.proj).ι =
      pointsAt (nerveEquiv.symm (ordinal.{1} 0)) (𝟙 _) ≫ moduleValues Φ := by
    have e₂ : (rowMap j ≫ prismOf u.edge) ≫ (underlying S.proj).ι =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
          Δ[1] ◁ stdSimplex.δ 1 ≫ simplexFamily t₄ := by
      rw [← e₁, ← rowMap_comp_braiding]
      simp only [Category.assoc]
      rfl
    rw [e₂]
    fin_cases j
    · exact (ι₀_long _).trans
        ((congrArg (ι₀ ≫ ·) (whiskerLeft_δ_simplexFamily h₂)).trans he.ι₀_comp)
    · refine (ι₁_second _).symm.trans ((congrArg (ι₁ ≫ ·) ((whiskerLeft_δ_simplexFamily h₀).trans
        (simplexFamily_moduleWords Φ _))).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ moduleValues Φ) ?_)
      rw [ι₁_arrowsAt]
      exact congrArg (pointsAt · (𝟙 _)) ((yonedaEquiv_symm_app_one _).trans
        (nerve.edgeMk (vertexHom.{1} 1 0)).tgt_eq)
  have hp : lift (snd _ _) (fst _ _ ≫ moduleParameter r) ≫ prismOf u.edge =
      moduleParameter r ▷ Δ[1] ≫ simplexFamily u.edge := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ simplexFamily u.edge) ?_)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, braiding_hom_fst, lift_snd, whiskerRight_fst]
    · rw [Category.assoc, braiding_hom_snd, lift_fst, whiskerRight_snd]
  have hG' : G ≫ S.totalProj = (lift (snd _ _) (fst _ _ ≫ moduleParameter r) ≫
      prismOf u.edge) ≫ (underlying S.proj).ι := by
    rw [hp, hG, Category.assoc, e₁, whiskerLeft_δ_simplexFamily rfl]
  refine isRightAdjointableSquare_of_rows_of_isPullback (k := moduleParameter r) (B := B) (G := G)
    sq hq S.isCoCartesianFibration_op_objectsProj (fun j => ?_) hB hG' G₀ G₁ Gc adj' ?_ ?_
  · rw [hrow]
    exact hP
  · exact hR.parameter_obj hT _ i'
  · rintro c d f ⟨x, y, ε, hε, e⟩
    have key : ∀ a : Arrow ((truncation 2).obj (moduleFibre r : SSet.{1})).HomotopyCategory,
        Arrow.mk (Truncated.HomotopyCategory.homMk ε.toTruncated) = a → IsParameterArrow a.hom := by
      rintro _ rfl
      exact ⟨ε, rfl, (Straightening.isCoCartesianEdge_app_iff_of_isPullback hM
        (isPullback_moduleFibre_ι hR) _).2 hε⟩
    obtain ⟨ε', e', hε'⟩ := hR.isParameterArrow_map hT _ i' (key _ e)
    exact ⟨_, _, ε', IsCoCartesianEdge.of_isPullback (isPullback_moduleFibre_ι hR) hε',
      congrArg Arrow.mk e'⟩

end Supplements

end
