/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.PairData.InvariantPairing
import Canon.Lemmas.SatakeTheory.PairData.JetScalars
import Canon.Lemmas.SatakeTheory.PairData.ParityRetracts
import Canon.Lemmas.SatakeTheory.PairData.ProjectionUnits

/-!
# The invariance of a Satake module on classes

The jets of the group act on the ambient of a level.  For a Satake module of a connected reductive
group there is one isomorphism of its inverse images along the action and along the projection
that carries the classes out of the point moved along the action to those moved along the
projection.

## Main results

* `SatakeTheory.exists_invariance_classes`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake

namespace SatakeTheory

open SmoothSpace (toPoint pointModule)

variable {k : Type u} [Field k] [CharZero k]

-- this linter walks through the large proof terms below for minutes
set_option linter.unusedSectionVars false in
/-- **Invariance on the classes** for the external products of smooth spaces. -/
private theorem invariantClassesAlong_smooth {J A : SmoothSpace k}
    {μ : ((smoothExternalSystem k).tensor.obj J).obj J ⟶ J}
    {act : ((smoothExternalSystem k).tensor.obj J).obj A ⟶ A}
    (hp : (smoothExternalSystem k).tmap (𝟙 J) act ≫ sndHom J A = sndHom J (J.prod A) ≫ act)
    (hsh : ∃ sh r : ((smoothExternalSystem k).tensor.obj J).obj A ⟶
        ((smoothExternalSystem k).tensor.obj J).obj A,
      sh ≫ r = 𝟙 _ ∧ sh ≫ fstHom J A = fstHom J A ∧ sh ≫ sndHom J A = act ∧ r ≫ act = sndHom J A)
    (h0 : ∀ a : ∀ n, Ext.{u} (pointFunctions J) (pointFunctions J) n,
      ∃ c : k, classPart k _ _ (· = 0) a = c • gradedOf (𝟙 _))
    (hJ : quasicoherentModules J (pointFunctions J)) {B : A.Modules}
    (hcoc : (smoothPullbackSystem k).HasCocycle act (sndHom J A)
      ((smoothExternalSystem k).tmap μ (𝟙 A))
      ((smoothAssociatorSystem k).assocV J J A ≫ (smoothExternalSystem k).tmap (𝟙 J) act)
      ((smoothAssociatorSystem k).assocV J J A ≫ sndHom J (J.prod A)) B)
    {ι : Type*} (s : Finset ι) {B' : ι → A.Modules} (R : ∀ a, Retract (B' a) B)
    (hsum : ∑ a ∈ s, (R a).r ≫ (R a).i = 𝟙 B) (hB' : ∀ a, quasicoherentModules A (B' a))
    (hpar : ∀ a, ∃ par : ℕ, ∀ j, ¬ Even (j + par) →
      ∀ x : Ext.{u} (pointFunctions A) (B' a) j, x = 0) :
    InvariantClassesAlong (systemPoints k) act (sndHom J A) B := by
  have h := Internal.invariantClassesAlong_ofPairing (E := smoothExternalSystem k)
    (N := smoothAssociatorSystem k) (fstV := fun _ _ => prod.fst) (sndV := fun _ _ => prod.snd)
    (pair := fun P Q A B => externalPairing P.toOver Q.toOver A B) (iota := @pointIota k _ _)
    (good := quasicoherentModules) (μ := μ) (act := act) (prA := sndHom J A) (prJ := fstHom J A)
    (pr₃ := sndHom J (J.prod A)) (B := B)
  have h := h emap_externalPairing
  have h := h carries_pointIota
  have h := h (fun f g => SmoothSpace.tensorMap_fst f g)
  have h := h (fun f g => SmoothSpace.tensorMap_snd f g)
  have h := h (fun f g A B => isPairingPullback_theta f g A B)
  have h := h carriesPairing_smoothAssociatorSystem
  have h := h isIso_pointIota
  have h := h hp
  have h := h (hasSndSectionUnit_sndHom J A)
  have h := h (hasSndSectionUnit_sndHom J (J.prod A))
  have h := h (hasFstSectionUnit_fstHom J A)
  have h := h hsh
  have h := h h0
  have h := h quasicoherentModules_ext
  have h := h kunnethBijective_smoothExternalSystem
  have h := h (exists_bound_of_quasicoherentModules _)
  have h := h hJ
  have h := h hcoc s R hsum hB' hpar
  unfold systemPoints smoothPointProducts
  beta_reduce
  exact h

/-- The products of smooth maps are those of the system. -/
theorem prodMap_eq_tmap {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    SmoothSpace.prodMap f g = (smoothExternalSystem k).tmap f g :=
  SmoothSpace.hom_ext (smoothExternalSystem_tmap_map_eq f g).symm

variable [IsAlgClosed k]

/-- Classes of the functions in degree zero are scalars on a connected smooth space. -/
private theorem exists_classPart_zero_eq_smul_space (S : SmoothSpace k)
    [ConnectedSpace S.toOver.left] (a : ∀ n, Ext.{u} (pointFunctions S) (pointFunctions S) n) :
    ∃ c : k, classPart k _ _ (· = 0) a = c • gradedOf (𝟙 _) :=
  exists_classPart_zero_eq_smul (transferPullbackEvalIso (toPoint S).map) a

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  [Algebra.Smooth k H] (ρ : MatrixRealisation k H)

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The action of the jets has a cocycle on every invariant module. -/
private theorem exists_hasCocycle {a : ℕ} {M : (ambientSpace ρ a).Modules} [IsDomain H]
    (hK : isQuasicoherentDModule (ρ.latticeAmbient a k) M)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) M)
    (α : ((jetSpace k H a).prod (jetSpace k H a)).prod (ambientSpace ρ a) ⟶
      (jetSpace k H a).prod ((jetSpace k H a).prod (ambientSpace ρ a)))
    (hα : α.map = (Limits.prod.associator _ _ _).hom) :
    ∃ μ : (jetSpace k H a).prod (jetSpace k H a) ⟶ jetSpace k H a,
      (smoothPullbackSystem k).HasCocycle (jetActionHom ρ a)
        (sndHom (jetSpace k H a) (ambientSpace ρ a))
        (SmoothSpace.prodMap μ (𝟙 (ambientSpace ρ a)))
        (α ≫ SmoothSpace.prodMap (𝟙 (jetSpace k H a)) (jetActionHom ρ a))
        (α ≫ sndHom (jetSpace k H a) ((jetSpace k H a).prod (ambientSpace ρ a))) M := by
  obtain ⟨μ, i, A', B', P', hma, hmp, hna, hnp, hqa, hqp, hcoc, hnat⟩ :=
    exists_jetInvariance_cocycle ρ a (K := M) hK hinv α hα
  exact ⟨μ, i, A', B', P', hma, hmp, hna, hnp, hqa, hqp, hcoc, hnat⟩

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]

/-- **The invariance of a Satake module carries the classes moved along the action to those moved
along the projection.** -/
theorem exists_invariance_classes (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X) {a : ℕ} {M : (ambientSpace ρ a).Modules}
    (hM : ρ.IsSatakeModule P a M) : InvariantClassesAlong (systemPoints k) (jetActionHom ρ a)
      (sndHom (jetSpace k H a) (ambientSpace ρ a)) M := by
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * a)
  have : ConnectedSpace (jetSpace k H a).toOver.left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (JetAlgebra k H (2 * a))))
  have h0 := exists_classPart_zero_eq_smul_space (jetSpace k H a)
  obtain ⟨μ, hμ⟩ := exists_hasCocycle ρ hM.1.1.1 hM.2.2
    ((smoothAssociatorSystem k).assocV _ _ _) (smoothAssociatorSystem_assocV _ _ _)
  rw [prodMap_eq_tmap, prodMap_eq_tmap] at hμ
  obtain ⟨B', s, R, hsum, hB', hpar⟩ := exists_retracts_pointClasses_parity hG P ρ hM
  obtain ⟨sh, r, hsr, hJ, hA, hr⟩ := exists_jetShearHom ρ a
  exact invariantClassesAlong_smooth (SmoothSpace.hom_ext (SmoothSpace.tensorMap_snd _ _).symm)
    ⟨sh, r, hsr, SmoothSpace.hom_ext hJ, hA, hr⟩ h0 (quasicoherentModules_jetSpace H a) hμ s R
    hsum hB' hpar

end SatakeTheory

end
