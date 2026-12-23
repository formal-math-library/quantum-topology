import Canon.Lemmas.MainEquivalence.Push.LineFrames
import Canon.Lemmas.MainEquivalence.Push.TypeMaps
import Canon.Lemmas.MainEquivalence.Push.Untwist
import Canon.Lemmas.MainEquivalence.VacuumCharacter.ScaledCharts
import Canon.MainEquivalence.ConstantType
import Canon.MainEquivalence.MovedFrame

/-!
# Frames of a bundle for a torus with a given push

Let the push of a bundle for a torus along a section of a line have a frame on two charts. Then the
bundle has a frame whose transition is changed by the power of a cocharacter that belongs to the
zeros of the section.

## Main result

* `MainEquivalence.TypePush.exists_frames`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BunUnipotent ClassicalLanglands HopfAlgebra LanglandsStatement SatakeTheory.MainEquivalence
open LanglandsTheory.BunPicard HopfAlgebra.BorelTorus
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.PointFibre (ratPoint)
open scoped MonObj

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- The value of a cocharacter at a point of the multiplicative group. -/
theorem unitPoint_comp_groupMap {A : Type u} [CommRing A] [Algebra k A] (ν : Λ →+ ℤ) (u : Aˣ) :
    unitPoint k u ≫ groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν) =
      algHomEquivSpec (AddMonoidAlgebra.lift k A Λ
        ((Units.coeHom A).comp ((zpowersHom _ u).comp ν.toMultiplicative))) := by
  refine (algHomEquivSpec_comp _ _).symm.trans (congrArg algHomEquivSpec ?_)
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  refine (congrArg (AddMonoidAlgebra.lift k A ℤ _)
    (AddMonoidAlgebra.mapDomainBialgHom_single ν x 1)).trans ?_
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single]
  rfl

/-- The two maps to a constant curve from the overlap of two charts. -/
theorem overlap_toConstant (C : TwoChartCover X.hom) :
    algHomEquivSpec C.toTwoChartCurve.i₁ ≫ toConstant C.ι₁ =
      algHomEquivSpec C.toTwoChartCurve.i₀ ≫ toConstant C.ι₀ :=
  (comp_lift _ _ _).trans ((congrArg₂ lift C.isPullback_ι.w.symm
    ((algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec (Subsingleton.elim _ _)).trans
      (algHomEquivSpec_comp _ _)))).trans (comp_lift _ _ _).symm)

/-- A moved point, moved back. -/
theorem _root_.SatakeTheory.MainEquivalence.movePoint_mul {A Λ : Type*} [CommRing A] [AddCommGroup Λ]
    (g : Multiplicative Λ →* A) (τ : Aˣ) (ν : Λ →+ ℤ) (n : ℕ) :
    movePoint g τ (n • ν) *
      (Units.coeHom A).comp ((zpowersHom _ (τ⁻¹ ^ n)).comp ν.toMultiplicative) = g :=
  MonoidHom.ext fun x ↦ by simp [movePoint, mul_assoc, zpow_mul]

omit [IsAlgClosed k] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] in
/-- A moved point as a map of schemes, moved back. -/
theorem movePoint_mul_unitPoint {A : Type u} [CommRing A] [Algebra k A] (g : Multiplicative Λ →* A)
    (τ : Aˣ) (ν : Λ →+ ℤ) (n : ℕ) :
    algHomEquivSpec (AddMonoidAlgebra.lift k A Λ (movePoint g τ (n • ν))) *
      (unitPoint k (τ⁻¹ ^ n) ≫ groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν)) =
        algHomEquivSpec (AddMonoidAlgebra.lift k A Λ g) := by
  rw [unitPoint_comp_groupMap]
  exact (charPoint_mul (A := .of k A) _ _).symm.trans (congrArg (fun g ↦
    algHomEquivSpec (AddMonoidAlgebra.lift k A Λ g)) (movePoint_mul g τ ν n))

/-- **Frames of the type of a push**: on two charts of which only the second contains the zeros. -/
theorem TypePush.exists_frames {c' : Contraction P.torusGroup} (hc' : c'.act = snd _ _) {ν : Λ →+ ℤ}
    (hν : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν))
    {T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {τ : w.curve.Aˣ} (hτ : IsChartCoordinate w.cover t τ) {n : ℕ}
    (hp : p.sec.HasZeros fun _ : Fin n => y) :
    ∃ (z₀ : (Spec (.of w.curve.A₀)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot)
      (z₁ : (Spec (.of w.curve.A₁)).asOver (Spec (.of k)) ⟶ (T.prod p.line).tot),
      z₀ ≫ (T.prod p.line).proj = toConstant w.cover.ι₀ ∧
      z₁ ≫ (T.prod p.line).proj = toConstant w.cover.ι₁ ∧
      z₀ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₀ ∧ z₁ ≫ p.map.hom ≫ F.pullbackFst _ = w.sect₁ ∧
      z₀ ≫ T.prodSnd p.line ≫ p.sec.toFun = 1 ∧
      algHomEquivSpec w.curve.i₁ ≫ z₁ = lift (algHomEquivSpec w.curve.i₀ ≫ z₀)
        (lift (algHomEquivSpec (AddMonoidAlgebra.lift k _ Λ (movePoint w.point τ (n • ν))))
          (unitPoint k (τ⁻¹ ^ n))) ≫ (T.prod p.line).act := by
  have := c'.isMonHom
  have hb : X ◁ (algSpec (.of k)).map p.base.op = 𝟙 _ := by
    rw [show p.base = 𝟙 (CommAlgCat.of k k) from CommAlgCat.hom_ext (Subsingleton.elim _ _)]
    simp
  have h₁ := p.map.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ p.map.hom) κ ≫
    (constantType F).torsor.act) (pushCocycle_eq_centralMul hc' p.sec T))
  have H := SchemeTorsor.isPullback_of_twist p.map.hom_proj h₁
  obtain ⟨l₀, l₁, hl₀, hl₁, hs, hl⟩ := exists_lineFrames ht hτ hp
  have hq := F.isPullback_pullbackFst (fst X ((algSpec (.of k)).obj (op (.of k k))))
  let f₀ := hq.lift w.sect₀ (toConstant w.cover.ι₀) (w.sect₀_proj.trans (lift_fst _ _).symm)
  let f₁ := hq.lift w.sect₁ (toConstant w.cover.ι₁) (w.sect₁_proj.trans (lift_fst _ _).symm)
  have hf₀ : f₀ ≫ (F.pullback (fst X _)).proj =
      l₀ ≫ p.line.proj ≫ X ◁ (algSpec (.of k)).map p.base.op := by
    rw [hb, Category.comp_id, hl₀]
    exact hq.lift_snd _ _ _
  have hf₁ : f₁ ≫ (F.pullback (fst X _)).proj =
      l₁ ≫ p.line.proj ≫ X ◁ (algSpec (.of k)).map p.base.op := by
    rw [hb, Category.comp_id, hl₁]
    exact hq.lift_snd _ _ _
  have e₀ : H.lift f₀ l₀ hf₀ ≫ p.map.hom = f₀ := H.lift_fst _ _ _
  have e₁ : H.lift f₁ l₁ hf₁ ≫ p.map.hom = f₁ := H.lift_fst _ _ _
  have e₀' : H.lift f₀ l₀ hf₀ ≫ T.prodSnd p.line = l₀ := H.lift_snd _ _ _
  have e₁' : H.lift f₁ l₁ hf₁ ≫ T.prodSnd p.line = l₁ := H.lift_snd _ _ _
  refine ⟨H.lift f₀ l₀ hf₀, H.lift f₁ l₁ hf₁, ?_, ?_, ?_, ?_, ?_, H.hom_ext ?_ ?_⟩
  · rw [T.prod_proj, (T.isPullback_prodFst p.line).w, reassoc_of% e₀', hl₀]
  · rw [T.prod_proj, (T.isPullback_prodFst p.line).w, reassoc_of% e₁', hl₁]
  · rw [reassoc_of% e₀]
    exact hq.lift_fst _ _ _
  · rw [reassoc_of% e₁]
    exact hq.lift_fst _ _ _
  · rw [reassoc_of% e₀', hs]
  · rw [Category.assoc, e₁, Category.assoc, h₁, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
      Category.assoc, e₀, SchemeTorsor.lift_centralMul, hν, movePoint_mul_unitPoint]
    refine hq.hom_ext ?_ ?_
    · rw [Category.assoc, hq.lift_fst, w.transition, Category.assoc]
      refine Eq.trans ?_ (congrArg (lift _ _ ≫ ·) (F.act_pullbackFst _)).symm
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc, hq.lift_fst]
    · rw [Category.assoc, Category.assoc]
      refine Eq.trans ?_ (congrArg (lift _ _ ≫ ·) (F.pullback _).act_proj).symm
      rw [lift_fst_assoc, Category.assoc, hq.lift_snd, hq.lift_snd, overlap_toConstant]
  · rw [Category.assoc, e₁', hl, Category.assoc, T.act_prodSnd, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, lift_snd, Category.assoc, e₀']

end MainEquivalence

end
