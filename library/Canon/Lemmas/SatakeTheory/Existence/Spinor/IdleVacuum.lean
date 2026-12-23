import Canon.Lemmas.SatakeTheory.Existence.Idle.Determinant
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SpinorSpaceMap

/-!
# The vacuum of an idle run of steps

The bundles before and after an idle run of steps have the same sections off the point, so the
vacuum spans the vacuum line of the run.  Its square is the identity under the identification of
the relative determinant of the run with the algebra.

## Main results

* `SatakeTheory.SpinorSpace.idleVacuum`: the generator, with `SatakeTheory.SpinorSpace.scalar_square`
  and `SatakeTheory.SpinorMap.lineMap_idleVacuum`.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  TensorProduct CliffordAlgebra LanglandsSpectral LanglandsStatement.RankedDet
open LanglandsStatement.FactorisationOperation (Label)

set_option linter.unusedSectionVars false -- slow on relative determinants

namespace SatakeTheory

attribute [local instance] invertibleTwo

section Lattices

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {N₀ N₁ V : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup V] [Module R V]
  {Q : QuadraticForm R V} {j₀ : N₀ →ₗ[R] V} {j₁ : N₁ →ₗ[R] V} {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)} (H : IsPolarised Q j₀ j₁ J Γ) (h : Tori.IsFull Γ)

include H h

/-- Equal lattices have one image. -/
theorem IsPolarised.range_eq_of_isFull : LinearMap.range j₀ = LinearMap.range j₁ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h.1.ge (Submodule.mem_top (x := x))
    exact ⟨p.2, ((H.mem_iff p).1 hp).symm⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := h.2.ge (Submodule.mem_top (x := x))
    exact ⟨p.1, (H.mem_iff p).1 hp⟩

/-- The identity of equal lattices has determinant one. -/
theorem IsPolarised.exists_isSpinorDet_one [Invertible (2 : R)] {P : Type*} [AddCommGroup P]
    [Module R P] {d : P → Family R J Γ}
    (hd : ∃ E : P ≃ₗ[R] rankedDetLine R J Γ, ∀ ω, (E ω).1 = d ω) :
    ∃ ω, IsSpinorDet Q j₀ j₁ 1 (d ω) ∧ Tori.equalScalar h (d ω) = 1 := by
  have hρ : (LinearMap.range j₀).map ((1 : V ≃ₗ[R] V) : V →ₗ[R] V) = LinearMap.range j₁ :=
    (Submodule.map_id _).trans (H.range_eq_of_isFull h)
  obtain ⟨r, hr⟩ := exists_latticeMap H.injective₁ hρ.le
  have hfix : FixesStage r (h.stage R J).1.1 := fun p hp =>
    H.injective₁ ((hr p.1).trans ((H.mem_iff p).1 hp))
  have hu := (existsUnique_isDetOf H.eq_zero_fst H.eq_zero_snd H.directed
    ((1 : Rˣ) : R) hfix).exists
  obtain ⟨ω, hω⟩ := hu
  have hx : exteriorPower.zeroEquiv R N₁ ((1 : R) • exteriorPower.map 0 r
      ((exteriorPower.zeroEquiv R N₀).symm 1)) = 1 := by
    rw [one_smul, zeroEquiv_map, LinearEquiv.apply_symm_apply]
  have e := (Tori.relates_stage_iff h ω.1 ((exteriorPower.zeroEquiv R N₀).symm 1)
    ((1 : R) • exteriorPower.map 0 r ((exteriorPower.zeroEquiv R N₀).symm 1))).1
      (hω (h.stage R J) hfix _)
  rw [hx, LinearEquiv.apply_symm_apply, mul_one] at e
  obtain ⟨E, hE⟩ := hd
  refine ⟨E.symm ω, ?_⟩
  rw [← hE, E.apply_symm_apply]
  exact ⟨⟨1, 1, 1, r, .one, hρ, hr, hω⟩, e.symm⟩

end Lattices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- The vacuum in the vacuum line of an idle run. -/
def SpinorSpace.idleVacuum [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)} {V : Type u}
    [AddCommGroup V] [Module A.algebra V] (S : SpinorSpace A V) [Subsingleton (Label A.operation)]
    {D : RootSet A.operation} (hD : IsIdleRun A D) : S.line D :=
  ⟨vacuum S.form _, fun _ hv => ι_smul_vacuum
    (((S.isPolarised D.labels_eq_univ D.agreesOff_before_after).range_eq_of_isFull
      hD.isFull).ge hv)⟩

variable [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  [IsSmoothProjectiveCurve X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H)} {V W : Type u}
  [AddCommGroup V] [Module A.algebra V] [AddCommGroup W] [Module B.algebra W]
  [Subsingleton (Label A.operation)] [Subsingleton (Label B.operation)] {S : SpinorSpace A V}
  {T : SpinorSpace B W} {D : RootSet A.operation} {D' : RootSet B.operation}
  (hD : IsIdleRun A D) (hD' : IsIdleRun B D')

/-- The square of the vacuum of an idle run is one. -/
theorem SpinorSpace.scalar_square :
    hD.scalar ((S.square hH D).map (S.idleVacuum hD ⊗ₜ S.idleVacuum hD)) = 1 := by
  obtain ⟨ω, hω, e⟩ := (S.isPolarised D.labels_eq_univ
    D.agreesOff_before_after).exists_isSpinorDet_one hD.isFull (exists_runFamilyEquiv hH A D)
  have hx : (S.idleVacuum hD).1 = (1 : A.algebra) • ((1 : (CliffordAlgebra S.form)ˣ) :
      CliffordAlgebra S.form) • vacuum S.form _ := by
    rw [one_smul, Units.val_one, one_smul]
    rfl
  refine (congrArg hD.scalar ((S.square hH D).isSpinorSquare 1 ω hω _ _ 1 1 hx hx)).trans
    ((hD.scalar.map_smul _ _).trans ?_)
  rw [mul_one, one_smul]
  exact e

/-- Maps of vacuum lines keep the vacua of idle runs. -/
theorem SpinorMap.lineMap_idleVacuum {f : ChainPoint.Hom A B} (φ : SpinorMap S T f)
    (h : RootSet.IsComap f.operation D D') :
    φ.lineMap h (S.idleVacuum hD) = T.idleVacuum hD' :=
  Subtype.ext (by
    have e := fockMap_smul_vacuum φ.map φ.form_map (φ.map_mem h) 1
    rw [map_one, one_smul, one_smul] at e
    exact e)

end SatakeTheory
