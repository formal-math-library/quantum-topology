import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Family

/-!
# The associated bundle of a base-changed torsor

An equivariant map of torsor algebras over a map `B → B'` of the bases exhibits the sections of
an associated bundle of the target as the extension of scalars of those of the source.  For a map
of the parameter rings `R → R'` of a chart this extension is along `R → R'`.

* `HopfAlgebra.AffineTorsor.Hom.bijective_liftBaseChange_rows`: base change along
  the bases.
* `HopfAlgebra.AffineTorsor.Hom.exists_rowsEquiv`: base change along the parameters
  of a chart.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (chartAlgebra chartEquiv chartEquiv_tmul smulCommClass_chart)

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}
  {n : ℕ} {c : Fin n → Fin n → H}

/-- The sections of an associated bundle of the target of a map of torsors are the extension of
scalars of those of the source. -/
theorem Hom.bijective_liftBaseChange_rows [Algebra B B'] [Algebra B P'] [IsScalarTower B B' P']
    {φ : B →ₐ[k] B'} (f : Hom φ P P') (hφ : ∀ b, φ b = algebraMap B B' b)
    (hc : FDComod.IsComatrix (k := k) c) (g : P.rows c →ₗ[B] P'.rows c)
    (hg : ∀ v, g v = f.mapRows v) : Function.Bijective (g.liftBaseChange B') := by
  let : Algebra P P' := f.toAlgHom.toRingHom.toAlgebra
  have : IsScalarTower B P P' := IsScalarTower.of_algebraMap_eq fun b ↦ by
    rw [IsScalarTower.algebraMap_apply B B' P', ← hφ]
    exact (f.map_algebraMap b).symm
  let e : P' ⊗[B] P.rows c ≃ₗ[P'] Fin n → P' :=
    (AlgebraTensorModule.cancelBaseChange B P P' P' (P.rows c)).symm ≪≫ₗ
      AlgebraTensorModule.congr (LinearEquiv.refl P' P')
        (LinearEquiv.ofBijective _ (P.isTorsor.bijective_rowsMap hc)) ≪≫ₗ
      TensorProduct.piScalarRight P P' P' (Fin n)
  have he : ∀ (a : P') v, e (a ⊗ₜ v) = a • (f.mapRows v : Fin n → P') := fun a v ↦
    funext fun j ↦ by
      simp [e, RingHom.algebraMap_toAlgebra, Algebra.smul_def, mul_comm a]
      exact congrArg (fun x ↦ f.toAlgHom (x j) * a)
        ((P.isTorsor.rowsMap_tmul 1 v).trans (one_smul P _))
  let γ := (P'.isTorsor.rowsMap c).comp
    (AlgebraTensorModule.lTensor P' P' (g.liftBaseChange B'))
  have hγ : ∀ z, γ z = e (AlgebraTensorModule.cancelBaseChange B B' P' P' (P.rows c) z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [tmul_add, map_add, map_add, map_add, hx, hy]
      | tmul b v =>
        rw [AlgebraTensorModule.cancelBaseChange_tmul, he]
        show P'.isTorsor.rowsMap c (a ⊗ₜ[B'] (g.liftBaseChange B' (b ⊗ₜ[B] v))) = _
        refine (P'.isTorsor.rowsMap_tmul a _).trans (funext fun j ↦ ?_)
        rw [LinearMap.liftBaseChange_tmul, hg]
        simp [Algebra.smul_def, mul_comm, mul_left_comm]
  have hbij : Function.Bijective γ := by
    rw [show ⇑γ = _ ∘ _ from funext hγ]
    exact e.bijective.comp (LinearEquiv.bijective _)
  have := P'.isTorsor.faithfullyFlat
  exact (Module.FaithfullyFlat.lTensor_bijective_iff_bijective (R := B') (M := P')
    (g.liftBaseChange B')).1
      ((Function.Bijective.of_comp_iff' (P'.isTorsor.bijective_rowsMap hc) _).1 hbij)

/-- The sections of an associated bundle over a chart as a module over the parameters. -/
@[reducible]
def rowsModule {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) : Module R (P.rows c) :=
  Module.compHom _ (algebraMap R (R ⊗[k] A))

attribute [local instance] rowsModule

/-- The action of the parameters on the sections over a chart. -/
theorem isScalarTower_rows {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    (P : AffineTorsor k H (R ⊗[k] A)) : IsScalarTower R (R ⊗[k] A) (P.rows c) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- On a chart the sections of an associated bundle of a base-changed torsor are the extension of
scalars along the parameters. -/
theorem Hom.exists_rowsEquiv {R R' A : Type u} [CommRing R] [Algebra k R] [CommRing R']
    [Algebra k R'] [CommRing A] [Algebra k A] [Algebra R R'] [IsScalarTower k R R']
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (f : Hom (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R') (AlgHom.id k A)) P P')
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ e : R' ⊗[R] P.rows c ≃ₗ[R'] P'.rows c,
      ∀ s v, e (s ⊗ₜ v) = (s ⊗ₜ[k] (1 : A)) • f.mapRows v := by
  let := chartAlgebra (k := k) (R := R) R' A
  have := smulCommClass_chart (k := k) (R := R) R' A
  have := P.isScalarTower_rows (c := c)
  have := P'.isScalarTower_rows (c := c)
  let : Algebra (R ⊗[k] A) P' :=
    ((algebraMap (R' ⊗[k] A) P').comp (algebraMap (R ⊗[k] A) (R' ⊗[k] A))).toAlgebra
  have : IsScalarTower (R ⊗[k] A) (R' ⊗[k] A) P' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : P.rows c →ₗ[R ⊗[k] A] P'.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul (R' ⊗[k] A) b _) }
  let e := LinearEquiv.ofBijective _ (f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦
    rfl)
  refine ⟨chartEquiv (k := k) (A := A) R' ≪≫ₗ e.restrictScalars R', fun s v ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, chartEquiv_tmul, LinearEquiv.restrictScalars_apply]
  simp [e, g]

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor
