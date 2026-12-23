import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Morphism
import Canon.Lemmas.ClassicalLanglands.LocalFrame.FrameLocalization
import Canon.Lemmas.LanglandsStatement.Semipurity.ChartBasicOpen
import Canon.Lemmas.LanglandsStatement.Semipurity.LatticeVanishing
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.StructureSheafChart
import Mathlib.Tactic.Clean

/-!
# Lattices and minors of vector fields on a smaller open

Vector fields have order at most one in every coordinate system. Lattices stable under vector
fields on an affine open restrict to lattices on its basic opens, and where some functions show
the fields to be independent, the maximal minors of their matrix in any coordinates generate the
unit ideal.

## Main results

* `Semipurity.span_minors_eq_top`
* `Semipurity.isLatticeModule_basicOpen`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement

noncomputable section

namespace SatakePackage.Semipurity

open _root_.Semipurity

open SatakePackage

/-- If a matrix times another has unit determinant, its maximal minors generate the unit ideal. -/
theorem span_minors_eq_top {A : Type*} [CommRing A] {d n : ℕ} (M : Matrix (Fin d) (Fin n) A)
    (N : Matrix (Fin n) (Fin d) A) (h : IsUnit (M * N).det) :
    Ideal.span (Set.range fun S : Fin d ↪ Fin n => (M.submatrix id S).det) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  let : Field (A ⧸ p) := Ideal.Quotient.field p
  let φ := Ideal.Quotient.mk p
  let M' := M.map φ
  have hsurj : Function.Surjective M'.mulVec := by
    intro y
    have hu : IsUnit (M' * N.map φ).det := by
      rw [show M' * N.map φ = (M * N).map φ from Matrix.map_mul.symm]
      exact (RingHom.map_det φ (M * N)) ▸ h.map φ
    exact ⟨(N.map φ).mulVec ((M' * N.map φ)⁻¹.mulVec y), by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_mulVec]⟩
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (A ⧸ p) M'.col
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have htop : Submodule.span (A ⧸ p) (Set.range (M'.col ∘ a)) = ⊤ := by
    rw [hsp, ← Matrix.range_mulVecLin]
    exact LinearMap.range_eq_top.2 hsurj
  have hcard : Fintype.card κ = d := by
    have := Module.finrank_eq_card_basis (Module.Basis.mk hli htop.ge)
    simpa using this.symm
  let e : Fin d ≃ κ := ((Fintype.equivFinOfCardEq hcard).symm)
  let S : Fin d ↪ Fin n := e.toEmbedding.trans ⟨a, ha⟩
  have hu : IsUnit ((M.submatrix id S).map φ) :=
    Matrix.linearIndependent_cols_iff_isUnit.1 (hli.comp e e.injective)
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu
  exact hu.ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨S, rfl⟩)))

/-- Lattices stable under operators pass to the localisation of a module. -/
theorem IsLatticeModule.of_localization {A A' D D' N N' : Type*} [CommRing A] [CommRing A']
    [Ring D] [Ring D'] {ψ : A →+* D} {ψ' : A' →+* D'} [AddCommGroup N] [Module D N]
    [AddCommGroup N'] [Module D' N'] {d : ℕ} {v : Fin d → D} {v' : Fin d → D'}
    (hlat : IsLatticeModule ψ v N) (hfin : Module.Finite D' N') {res : N →+ N'} {ρ : A → A'}
    (hψ : ∀ a x, res (ψ a • x) = ψ' (ρ a) • res x) (hv : ∀ i x, res (v i • x) = v' i • res x)
    (hsurj : ∀ y, ∃ (x : N) (a : A'), ψ' a • res x = y) : IsLatticeModule ψ' v' N' := by
  classical
  refine ⟨hfin, fun s => ?_⟩
  choose t a hta using hsurj
  obtain ⟨r, m, hs, hm⟩ := hlat.2 (s.image t)
  have key : ∀ y ∈ (combination ψ m).range,
      res y ∈ (combination ψ' fun i => res (m i)).range := by
    rintro _ ⟨c, rfl⟩
    exact ⟨fun i => ρ (c i), by simp only [combination_apply, map_sum, hψ]⟩
  refine ⟨r, fun i => res (m i), fun y hy => ?_, fun i b => hv i (m b) ▸ key _ (hm i b)⟩
  exact hta y ▸ smul_mem_range_combination ψ' (a y)
    (key _ (hs _ (Finset.mem_image_of_mem t hy)))

attribute [local instance] sectionsAlgebra

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

omit [CharZero k] in
/-- A vector field has order at most one on every open. -/
theorem isDifferentialOperatorLE_vectorField (P : vectorFields X U)
    (V : {V : X.left.Opens // V ≤ U}) : IsDifferentialOperatorLE Γ(X.left, V.1) 1 (P.1.1 V) := by
  intro a b m
  simp only [scalarCommutator_apply, smul_eq_mul]
  rw [vectorFields_leibniz P V a (b * m), vectorFields_leibniz P V a m]
  ring

/-- A vector field has order less than two in every frame of coordinates. -/
theorem vectorField_mem_orderLT (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (P : vectorFields X U) :
    P.1 ∈ (differentialFrameOn X hU c).orderLT 2 := by
  rw [show P.1 = (AlgEquiv.ofBijective (evalOperators X hU.isCompact)
    (evalOperators_bijective X hU c)).symm.toRingEquiv (evalOperators X hU.isCompact P.1) from
      ((AlgEquiv.ofBijective (evalOperators X hU.isCompact)
        (evalOperators_bijective X hU c)).symm_apply_apply P.1).symm]
  refine (DifferentialFrame.map_mem_orderLT_iff (Φ := c.differentialFrame)
    (Ψ := differentialFrameOn X hU c) _ (fun _ => rfl) fun _ => rfl).2 ?_
  exact c.mem_orderLT_differentialFrame_iff.2 (isDifferentialOperatorLE_vectorField P ⟨U, le_rfl⟩)

omit [CharZero k] in
/-- The derivation of a restricted vector field on a restricted function. -/
theorem vectorFieldDerivation_restrict {V : X.left.Opens} (h : V ≤ U) (P : vectorFields X U)
    (a : Γ(X.left, U)) :
    vectorFieldDerivation (restrictVectorField h P) (restrictSections X h a) =
      restrictSections X h (vectorFieldDerivation P a) :=
  (P.1.2.1 ⟨U, le_rfl⟩ ⟨V, h⟩ h a).symm

omit [CharZero k] in
/-- Lattices stable under vector fields restrict to basic opens. -/
theorem isLatticeModule_basicOpen {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsChartModule U M) (hU : IsAffineOpen U) {d : ℕ}
    {v : Fin d → vectorFields X U}
    (hlat : IsLatticeModule (functionOperators X U) (fun a => (v a).1) ((sectionsAt U).obj M))
    {W : X.left.Opens} (g : Γ(X.left, U)) (hW : W = X.left.basicOpen g) (hWU : W ≤ U) :
    IsLatticeModule (functionOperators X W) (fun a => (restrictVectorField hWU (v a)).1)
      ((sectionsAt W).obj M) := by
  subst hW
  refine hlat.of_localization (finite_sheafSections (hM.basicOpen hU g))
    (res := restrictModule X M hWU) (ρ := restrictSections X hWU)
    (fun a x => (restrictModule_smul X M hWU (mulOn X U a) x).trans
      (congrArg (· • restrictModule X M hWU x) (restrictOperators_mulOn hWU a)))
    (fun i x => restrictModule_smul X M hWU (v i).1 x) fun y => ?_
  obtain ⟨j, t, ht⟩ := exists_lift_of_isLocalizingOn U hM.1 g y
  obtain ⟨b, hb⟩ := exists_mul_pow_restrictSections_eq_one hU g j
  exact ⟨t, b, (congrArg (mulOn X _ b • ·) ht).trans ((mulOn_smul_smul _ _ _ y).trans
    ((congrArg (fun a => mulOn X _ a • (show sectionsModule X M _ from y)) hb).trans
      ((congrArg (· • (show sectionsModule X M _ from y)) (map_one (mulOn X _))).trans
        (one_smul _ _))))⟩

end SatakePackage.Semipurity
