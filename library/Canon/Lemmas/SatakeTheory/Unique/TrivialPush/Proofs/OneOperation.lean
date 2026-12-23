import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourComap

/-!
# Bundles on the neighbourhoods of the tuples over one operation

The tuples over one operation are cofibred in sets over the algebras.  A triple of such a tuple, an
arrow out of it and an incidence over its end can also change the operation; forgetting this change
is homotopic to the identity.  So the maps out of the neighbourhoods of these tuples are the maps
out of their incidences alone.

## Main definitions and results

* `SatakeTheory.atOperation`: the algebras with one operation.
* `SatakeTheory.isEquivalenceOver_comap_atOperation`: the comparison.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k]

variable (k) in
/-- The algebras with one operation. -/
@[reducible] def atOperation (ρ : FactorisationOperation.{u + 1}) :
    animatedAlgebras k ⟶ nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k :=
  lift (SSet.const (nerveEquiv.symm ρ)) (𝟙 _)

variable {X : Over (Spec (CommRingCat.of k))} {ρ : FactorisationOperation.{u + 1}}
  {Z K : SSet.{u + 1}} {s : Z ⟶ (operationTuples X).left} {p : Z ⟶ animatedAlgebras k}
  (sq : IsPullback s p (operationTuples X).hom (atOperation k ρ)) {N₁ : Over Z}
  {g : (Over.map s).obj N₁ ⟶ operationIncidence X}
  (hg : IsPullback g.left N₁.hom (operationIncidence X).hom s) (σ : K ⟶ Z)

include sq

/-- The tuples over one operation are cofibred in sets. -/
theorem isDiscreteLeftFibration_atOperation : IsDiscreteLeftFibration p :=
  (LanglandsSpectral.isDiscreteLeftFibration_operationTuples X).of_isPullback sq

/-- They have the algebras of the tuples. -/
theorem toAlgebras_atOperation : s ≫ operationTuples.toAlgebras X = p := by
  rw [← Category.assoc, sq.w, Category.assoc, lift_snd, Category.comp_id]

/-- They have one operation. -/
theorem toOperation_atOperation :
    s ≫ (operationTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm ρ) := by
  rw [← Category.assoc, sq.w, Category.assoc, lift_fst]
  exact SSet.comp_const _ _

include hg

/-- **Triples without the change of operation**: the arrow of a triple keeps its algebras and its
point and becomes constant on operations. -/
theorem exists_triples_atOperation :
    ∃ j : LanglandsSpectral.Triples (σ ≫ s) ⟶ arrowTriples σ N₁.hom,
      j ≫ triplePoint σ _ = triplePoint _ _ ∧
      toHomotopy (j ≫ tripleArrow σ _) ≫ p = LanglandsSpectral.tripleAlgebras (σ ≫ s) ∧
      j ≫ tripleEnd σ _ ≫ g.left ≫ LanglandsSpectral.incidencePoints X =
        tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X := by
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := LanglandsSpectral.exists_transfer (σ ≫ s) (σ ≫ s) (𝟙 K)
    (Category.id_comp _) (fun v => ⟨eqToHom (by rw [Category.id_comp]), .of_eqToHom _⟩)
  rw [Category.comp_id] at hR₁
  let h : LanglandsSpectral.Triples (σ ≫ s) ⊗ Δ[1] ⟶ Z :=
    sq.lift (toHomotopy (R ≫ tripleArrow _ _)) (LanglandsSpectral.tripleAlgebras _) (by
      rw [hR₂]
      apply CartesianMonoidalCategory.hom_ext
      · refine (lift_fst _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (lift_fst _ _))).symm)
        rw [Category.id_comp, Category.assoc (triplePoint _ _), Category.assoc σ,
          toOperation_atOperation sq]
        exact (congrArg (fst _ _ ≫ ·) ((congrArg (triplePoint _ _ ≫ ·) (SSet.comp_const _ _)).trans
          (SSet.comp_const _ _))).trans ((SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
      · exact (lift_snd _ _).trans (((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (lift_snd _ _))).trans (Category.comp_id _)).symm)
  have h₁ : h ≫ s = toHomotopy (R ≫ tripleArrow _ _) := sq.lift_fst _ _ _
  have h₂ : h ≫ p = LanglandsSpectral.tripleAlgebras _ := sq.lift_snd _ _ _
  have h₀ : triplePoint _ _ ≫ σ = toArrows h ≫ source _ := by
    rw [comp_source, toHomotopy_toArrows]
    apply sq.hom_ext
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) h₁)).symm
      rw [← comp_source, Category.assoc R, ← triplePoint_comp, ← Category.assoc R, hR₁]
      exact Category.assoc _ _ _
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) h₂)).symm
      rw [reassoc_of% (LanglandsSpectral.tripleArrow_start (σ ≫ s)), Category.assoc]
      exact congrArg (fun f => triplePoint _ _ ≫ σ ≫ f) (toAlgebras_atOperation sq).symm
  let w := hg.lift (R ≫ tripleEnd _ _) (toArrows h ≫ target _) (by
    rw [Category.assoc R, ← tripleArrow_comp, ← Category.assoc R, comp_target, comp_target,
      toHomotopy_toArrows, Category.assoc]
    exact congrArg (ι₁ ≫ ·) h₁.symm)
  refine ⟨triplesLift σ _ (triplePoint _ _) (toArrows h) w h₀ (hg.lift_snd _ _ _).symm,
    triplesLift_point _ _ _ _ _ _ _, ?_, ?_⟩
  · rw [triplesLift_arrow, toHomotopy_toArrows, h₂]
  · rw [triplesLift_end_assoc, ← hR₃]
    exact (hg.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

variable {σ} {j : LanglandsSpectral.Triples (σ ≫ s) ⟶ arrowTriples σ N₁.hom}
  (h₁ : j ≫ triplePoint σ _ = triplePoint _ _)
  (h₂ : toHomotopy (j ≫ tripleArrow σ _) ≫ p = LanglandsSpectral.tripleAlgebras (σ ≫ s))
  (h₃ : j ≫ tripleEnd σ _ ≫ g.left ≫ LanglandsSpectral.incidencePoints X =
    tripleEnd _ _ ≫ LanglandsSpectral.incidencePoints X)

include h₁ h₂ h₃

/-- A triple over one operation keeps its operation. -/
theorem along_triples_atOperation :
    mappingFibration.alongTriples s g σ (σ ≫ s) rfl ≫ j = 𝟙 _ := by
  let a := mappingFibration.alongTriples s g σ (σ ≫ s) rfl
  have hp : a ≫ triplePoint (σ ≫ s) _ = triplePoint σ _ := alongTriples_point s g σ
  have ha : a ≫ tripleArrow (σ ≫ s) _ = tripleArrow σ _ ≫ (ihom Δ[1]).map s :=
    alongTriples_arrow s g σ
  have he : a ≫ tripleEnd (σ ≫ s) _ = tripleEnd σ _ ≫ g.left := alongTriples_end s g σ
  have hj₁ : (a ≫ j) ≫ triplePoint σ _ = 𝟙 _ ≫ triplePoint σ _ := by
    rw [Category.assoc, h₁, hp, Category.id_comp]
  have hj₂ : (a ≫ j) ≫ tripleArrow σ _ = 𝟙 _ ≫ tripleArrow σ _ := by
    refine toHomotopy_injective (LanglandsSpectral.homotopy_ext_of_start
      (isDiscreteLeftFibration_atOperation sq) ?_ ?_)
    · rw [Category.assoc, toHomotopy_comp, Category.assoc, h₂, Category.id_comp]
      have : (a ▷ Δ[1]) ≫ LanglandsSpectral.tripleAlgebras (σ ≫ s) =
          toHomotopy (a ≫ tripleArrow (σ ≫ s) _) ≫ operationTuples.toAlgebras X := by
        rw [toHomotopy_comp, Category.assoc]
      rw [this, ha, toHomotopy_comp_ihom_map, Category.assoc, toAlgebras_atOperation sq]
    · rw [← comp_source, ← comp_source]
      have h₀ : ∀ f : arrowTriples σ N₁.hom ⟶ arrowTriples σ N₁.hom,
          (f ≫ tripleArrow σ N₁.hom) ≫ source _ = (f ≫ triplePoint σ _) ≫ σ := fun f =>
        (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (triplePoint_comp σ N₁.hom).symm).trans
          (Category.assoc _ _ _).symm)
      rw [h₀, h₀, hj₁]
  have hN : ((a ≫ j) ≫ tripleEnd σ N₁.hom) ≫ N₁.hom = (𝟙 _ ≫ tripleEnd σ N₁.hom) ≫ N₁.hom := by
    have e : ∀ f : arrowTriples σ N₁.hom ⟶ arrowTriples σ N₁.hom,
        (f ≫ tripleEnd σ N₁.hom) ≫ N₁.hom = (f ≫ tripleArrow σ N₁.hom) ≫ target _ := fun f =>
      (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (tripleArrow_comp σ N₁.hom).symm).trans
        (Category.assoc _ _ _).symm)
    rw [e, e, hj₂]
  refine triples_ext hj₁ hj₂ (hg.hom_ext (LanglandsSpectral.incidence_hom_ext ?_ ?_) hN)
  · rw [Category.assoc, hg.w, ← Category.assoc, hN, Category.assoc (𝟙 _ ≫ tripleEnd _ _) g.left,
      hg.w, ← Category.assoc]
  · rw [Category.id_comp]
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (a ≫ ·) h₃).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ LanglandsSpectral.incidencePoints X) he)))))

omit hg in
/-- Back to triples of the factorisation operad this forgets the change of operation, which is
homotopic to the identity over the algebras. -/
theorem exists_homotopy_atOperation :
    ∃ H : LanglandsSpectral.Triples (σ ≫ s) ⊗ Δ[1] ⟶ LanglandsSpectral.Triples (σ ≫ s),
      ι₀ ≫ H = j ≫ mappingFibration.alongTriples s g σ (σ ≫ s) rfl ∧ ι₁ ≫ H = 𝟙 _ ∧
      H ≫ arrowTriples.hom _ _ ≫ operationTuples.toAlgebras X =
        fst _ _ ≫ arrowTriples.hom _ _ ≫ operationTuples.toAlgebras X := by
  let a := mappingFibration.alongTriples s g σ (σ ≫ s) rfl
  have hp : a ≫ triplePoint (σ ≫ s) _ = triplePoint σ _ := alongTriples_point s g σ
  have ha : a ≫ tripleArrow (σ ≫ s) _ = tripleArrow σ _ ≫ (ihom Δ[1]).map s :=
    alongTriples_arrow s g σ
  have he : a ≫ tripleEnd (σ ≫ s) _ = tripleEnd σ _ ≫ g.left := alongTriples_end s g σ
  have hR₁ : (j ≫ a) ≫ triplePoint (σ ≫ s) _ = triplePoint (σ ≫ s) _ := by
    rw [Category.assoc, hp, h₁]
  have hR₂ : toHomotopy ((j ≫ a) ≫ tripleArrow (σ ≫ s) _) ≫ (operationTuples X).hom =
      lift (fst _ _ ≫ (triplePoint (σ ≫ s) _ ≫ σ ≫ s) ≫ (operationTuples X).hom ≫ fst _ _)
        (LanglandsSpectral.tripleAlgebras (σ ≫ s)) := by
    rw [Category.assoc, ha, ← Category.assoc, toHomotopy_comp_ihom_map, Category.assoc]
    refine (congrArg (_ ≫ ·) sq.w).trans ?_
    rw [← Category.assoc, h₂, comp_lift, Category.comp_id, Category.assoc (triplePoint _ _),
      Category.assoc σ, toOperation_atOperation sq]
    exact congrArg (lift · _) ((SSet.comp_const _ _).trans ((congrArg (fst _ _ ≫ ·)
      ((congrArg (triplePoint _ _ ≫ ·) (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _))).trans (SSet.comp_const _ _)).symm)
  have hR₃ : (j ≫ a) ≫ tripleEnd (σ ≫ s) _ ≫ LanglandsSpectral.incidencePoints X =
      tripleEnd (σ ≫ s) _ ≫ LanglandsSpectral.incidencePoints X := by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (j ≫ ·) ?_) h₃)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ LanglandsSpectral.incidencePoints X) he).trans (Category.assoc _ _ _))
  obtain ⟨H, hH₀, hH₁, hH⟩ := LanglandsSpectral.exists_transfer_homotopy (σ ≫ s) (j ≫ a)
    hR₁ hR₂ hR₃
  exact ⟨H, hH₀, hH₁, by simpa only [Category.assoc] using hH⟩

omit h₁ h₂ h₃

variable (W : Prestack k)

/-- **Bundles on the neighbourhoods of the tuples over one operation** are the maps out of the
incidences of these tuples alone. -/
theorem isEquivalenceOver_comap_atOperation :
    IsEquivalenceOver ((Over.pullback s).obj (representationPoints X W)).hom
      (mappingFibration N₁ ((Over.pullback s).obj
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj))).hom
      (mappingFibration.comap s g
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)).left := by
  have hA : Quasicategory (animatedAlgebras k) := animatedAlgebras.quasicategory k
  have := InfinityCat.quasicategory_tensorObj (nerve FactorisationOperation.{u + 1})
    (animatedAlgebras k)
  have hT : leftFibrations (operationTuples X).hom :=
    (isDiscreteLeftFibration_nerveElements _ _).leftFibrations
  have := SSet.leftFibrations.innerFibration hT
  have := SSet.leftFibrations.innerFibration
    (isDiscreteLeftFibration_atOperation sq).leftFibrations
  have := quasicategory_of_innerFibration (operationTuples X).hom
  have := quasicategory_of_innerFibration p
  refine isEquivalenceOver_comap_of_precomp
    (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) W.obj.hom
      (operationTuples.toAlgebras X) W.property) fun b => ?_
  obtain ⟨j, h₁, h₂, h₃⟩ := exists_triples_atOperation sq hg (SSet.const b : Δ[0] ⟶ Z)
  obtain ⟨H, hH₀, hH₁, hH⟩ := exists_homotopy_atOperation sq h₁ h₂ h₃
  refine isWeakEquivalence_precomp_of_isPullback
    (IsPullback.of_hasPullback W.obj.hom (operationTuples.toAlgebras X)) _ _ j ?_ H hH₀ hH₁ hH
      (fst _ _) ?_ ?_ ?_
  · have e : j ≫ arrowTriples.hom (SSet.const b : Δ[0] ⟶ Z) N₁.hom =
        ι₁ ≫ toHomotopy (j ≫ tripleArrow (SSet.const b : Δ[0] ⟶ Z) _) := by
      rw [← comp_target, Category.assoc j, tripleArrow_comp]
    rw [Category.assoc, toAlgebras_atOperation sq, ← Category.assoc, e, Category.assoc, h₂,
      ← Category.assoc ι₁, ← LanglandsSpectral.tripleEnd_hom]
  · rw [ι₀_fst, along_triples_atOperation sq hg h₁ h₂ h₃]
  · exact ι₁_fst _
  · rfl

end SatakeTheory

end
