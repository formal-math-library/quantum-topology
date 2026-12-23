/-
Sections over intersections with charts.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorPairing
import Canon.Lemmas.StatementNotions.EquivariantSheaf.ChartCover
import Canon.Lemmas.StatementNotions.EquivariantSheaf.QuasicoherentImage

/-!
# Sections over intersections with charts

The sections of a module on a chart, extended to the functions on the intersection of the chart with
an open, localise when the open becomes smaller, if the functions on the intersections do.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.imageSections`
* `StatementNotions.EquivariantSheaf.isLocalizedModule_chartTensor`
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

section General

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {A : GradedRingDiagram Q} {ρ : Comorphism W A} {p : Map W A} (hρ : ρ.IsSectionOf p)
  (M : A.Modules) (U : P)

/-- The functions on the preimage as an algebra. -/
abbrev imageAlgebra : Algebra (A.ring (p.base U)) (A.ring (ρ.base U)) :=
  (A.res (hρ.base_le U)).toRingHom.toAlgebra

/-- The sections of the pullback tensored with the functions on preimages. -/
def imageSections : letI := imageAlgebra hρ U
    A.ring (ρ.base U) ⊗[A.ring (p.base U)] Tot M (p.base U) ≃+
      Tot ((imageTensor ρ p).obj M) U :=
  letI := imageAlgebra hρ U
  ((TensorProduct.congr (factorEquiv hρ U).symm (LinearEquiv.refl _ _)).trans
    (TensorProduct.comm _ _ _)).toAddEquiv.trans
      (p.pullTensorTotEquiv (imageFunctions ρ) U M).toAddEquiv

theorem imageSections_tmul (a : A.ring (ρ.base U)) (z : Tot M (p.base U)) :
    letI := imageAlgebra hρ U
    imageSections hρ M U (a ⊗ₜ[A.ring (p.base U)] z) =
      p.pairTot (imageFunctions ρ) U M z
        ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).symm a) :=
  rfl

/-- Functions act through their pullbacks. -/
theorem imageSections_smul (f : W.ring U) :
    letI := imageAlgebra hρ U
    ∀ t : A.ring (ρ.base U) ⊗[A.ring (p.base U)] Tot M (p.base U),
      imageSections hρ M U (ρ.app U f • t) = f • imageSections hρ M U t := by
  let := imageAlgebra hρ U
  intro t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add t t' ht ht' => rw [smul_add, map_add, map_add, smul_add, ht, ht']
  | tmul a z =>
    rw [TensorProduct.smul_tmul', imageSections_tmul, imageSections_tmul, ← p.pairTot_smul_right]
    refine congrArg (p.pairTot (imageFunctions ρ) U M z) ?_
    refine (Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).injective ?_
    refine ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).apply_symm_apply _).trans ?_
    refine Eq.trans ?_ (Comorphism.IsSectionOf.imageUnitValue_smul U f _).symm
    exact congrArg (ρ.app U f * ·)
      ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).apply_symm_apply a).symm

theorem imageUnitValue_totRes {U U' : P} (h : U ≤ U') (w : Tot (imageFunctions ρ) U) :
    Comorphism.IsSectionOf.imageUnitValue (ρ := ρ) U' (totRes (imageFunctions ρ) h w) =
      A.res (ρ.base_monotone h) (Comorphism.IsSectionOf.imageUnitValue U w) :=
  (congrArg (totUnitValue _) (ρ.totEquiv_totRes h w)).trans (totUnitValue_totRes _ _)

/-- Restriction of the sections. -/
theorem totRes_imageSections {U U' : P} (h : U ≤ U') (a : A.ring (ρ.base U))
    (z : Tot M (p.base U)) :
    letI := imageAlgebra hρ U
    letI := imageAlgebra hρ U'
    totRes ((imageTensor ρ p).obj M) h (imageSections hρ M U (a ⊗ₜ[A.ring (p.base U)] z)) =
      imageSections hρ M U' (A.res (ρ.base_monotone h) a ⊗ₜ[A.ring (p.base U')]
        totRes M (p.base_monotone h) z) := by
  refine (p.pairTot_totRes (imageFunctions ρ) M h z _).trans ?_
  refine congrArg (p.pairTot (imageFunctions ρ) U' M _)
    ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U').injective ?_)
  refine (imageUnitValue_totRes h _).trans ?_
  refine Eq.trans ?_ ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U').apply_symm_apply _).symm
  exact congrArg (A.res _) ((Comorphism.IsSectionOf.imageUnitEquiv (ρ := ρ) U).apply_symm_apply a)

end General

section Chart

variable {P Q : Type} [Preorder P] [SemilatticeSup Q] (V : GradedRingDiagram Q) {f : P → Q}
  (hf : Monotone f) (M : V.Modules) (S : P) {T T' : Q} (h : T ≤ T') (g : V.ring T)

/-- **The pullback from a chart, tensored with the functions on intersections, localises.** -/
theorem isLocalizedModule_chartTensor
    (hg : letI := (V.res (sup_le_sup_left h (f S))).toRingHom.toAlgebra
      IsLocalization.Away (V.res (le_sup_right (a := f S) (b := T)) g) (V.ring (f S ⊔ T'))) :
    IsLocalizedModule (Submonoid.powers (show ((reindex V hf).prod V).ring (S, T) from
        (1 : V.ring (f S)) ⊗ₜ[ℂ] g))
      (totResHom ((imageTensor (joinComorphism V hf) (chartMap V hf)).obj M)
        (show ((S, T) : P × Q) ≤ (S, T') from ⟨le_rfl, h⟩)).hom := by
  let hρ := isSectionOf_chartMap V hf
  let R₁ := V.ring (f S ⊔ T)
  let R₂ := V.ring (f S ⊔ T')
  let : Algebra (V.ring (f S)) R₁ := imageAlgebra hρ (S, T)
  let : Algebra (V.ring (f S)) R₂ := imageAlgebra hρ (S, T')
  let : Algebra R₁ R₂ := (V.res (sup_le_sup_left h (f S))).toRingHom.toAlgebra
  have : IsScalarTower (V.ring (f S)) R₁ R₂ := IsScalarTower.of_algebraMap_eq fun a =>
    (V.res_trans (le_sup_left (a := f S) (b := T)) (sup_le_sup_left h (f S)) a).symm
  let g' : R₁ := V.res (le_sup_right (a := f S) (b := T)) g
  have hg' : IsLocalization.Away g' R₂ := hg
  have : IsLocalizedModule (Submonoid.powers g') (Algebra.linearMap R₁ R₂) := inferInstance
  let F := AlgebraTensorModule.rTensor (V.ring (f S)) (Tot M (f S)) (Algebra.linearMap R₁ R₂)
  have hF : IsLocalizedModule (Submonoid.powers g') F := inferInstance
  let a : ((reindex V hf).prod V).ring (S, T) := (1 : V.ring (f S)) ⊗ₜ[ℂ] g
  let hT : ((S, T) : P × Q) ≤ (S, T') := ⟨le_rfl, h⟩
  have ha : (joinComorphism V hf).app (S, T) a = g' :=
    (joinComorphism_tmul V hf (S, T) 1 g).trans ((congrArg (· * _) (map_one _)).trans (one_mul _))
  let e₁ : R₁ ⊗[V.ring (f S)] Tot M (f S) ≃+
    Tot ((imageTensor (joinComorphism V hf) (chartMap V hf)).obj M) (S, T) :=
    imageSections hρ M (S, T)
  let e₂ : R₂ ⊗[V.ring (f S)] Tot M (f S) ≃+
    Tot ((imageTensor (joinComorphism V hf) (chartMap V hf)).obj M) (S, T') :=
    imageSections hρ M (S, T')
  have h₁ (x : R₁ ⊗[V.ring (f S)] Tot M (f S)) : e₁ (g' • x) = a • e₁ x :=
    ha ▸ imageSections_smul hρ M (S, T) a x
  have h₂ (x : R₂ ⊗[V.ring (f S)] Tot M (f S)) :
      e₂ (algebraMap R₁ R₂ g' • x) = ((reindex V hf).prod V).res hT a • e₂ x := by
    refine Eq.trans ?_ (imageSections_smul hρ M (S, T') _ x)
    refine congrArg (fun b : R₂ => e₂ (b • x)) ?_
    exact (congrArg (algebraMap R₁ R₂) ha.symm).trans ((joinComorphism V hf).natural hT a)
  have h₃ (x : R₁ ⊗[V.ring (f S)] Tot M (f S)) :
      totRes ((imageTensor (joinComorphism V hf) (chartMap V hf)).obj M) hT (e₁ x) = e₂ (F x) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero e₁, map_zero, map_zero F, map_zero e₂]
    | add x y hx hy => rw [map_add e₁, map_add, map_add F, map_add e₂, hx, hy]
    | tmul b z =>
      refine (totRes_imageSections hρ M hT b z).trans ?_
      exact congrArg (fun y : Tot M (f S) =>
        e₂ (algebraMap R₁ R₂ b ⊗ₜ[V.ring (f S)] y)) (totRes_self z)
  exact IsLocalizedModule.of_addEquiv a g' _ F e₁ e₂ h₁ h₂ h₃ hF

end Chart

end StatementNotions.EquivariantSheaf

end
