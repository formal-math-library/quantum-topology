import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.JetInvarianceSpaces
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParityParts
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowKunneth

/-!
# Parts of a Satake module with classes of one parity out of the point

A Satake module is the sum of quasi-coherent retracts, each with classes of one parity out of the
inverse image of the functions of the point.  That inverse image is itself quasi-coherent.

## Main results

* `SatakeTheory.quasicoherentModules_pull_pointModule`, `SatakeTheory.quasicoherentModules_jetSpace`
* `SatakeTheory.exists_retracts_pointClasses_parity`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SatakePackage.ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

open SatakePackage

/-- Classes out of an isomorphic source vanish as well. -/
private theorem ext_eq_zero_of_iso {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {O O' K : C} (e : O ≅ O') {j : ℕ} (h : ∀ x : Ext O' K j, x = 0) (x : Ext O K j) : x = 0 := by
  have hx := congrArg (fun z => (Ext.mk₀ e.hom).comp z (zero_add j))
    (h ((Ext.mk₀ e.inv).comp x (zero_add j)))
  simpa [Ext.mk₀_comp_mk₀_assoc] using hx

attribute [local instance] SheafOfModules.hasExt

open SatakePackage.LanglandsSatake.SmoothSpace (toPoint pointModule)

variable {k : Type u} [Field k] [CharZero k]

/-- The inverse image of the functions of the point is quasi-coherent on a quasi-compact separated
smooth space. -/
theorem quasicoherentModules_pull_pointModule (S : SmoothSpace k) [QuasiCompact S.toOver.hom]
    [IsSeparated S.toOver.hom] :
    quasicoherentModules S (((smoothPullbackSystem k).pull (toPoint S)).obj (pointModule k)) :=
  ⟨‹_›, ‹_›, (isQuasicoherentDModule _).prop_of_iso (transferPullbackEvalIso (toPoint S).map).symm
    (DModule.structureSheaf _).property⟩

/-- The inverse image of the functions of the point is quasi-coherent on the jets. -/
theorem quasicoherentModules_jetSpace (H : Type u) [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] (a : ℕ) : quasicoherentModules (jetSpace k H a)
      (((smoothPullbackSystem k).pull (toPoint (jetSpace k H a))).obj (pointModule k)) :=
  have : IsAffineHom (jetSpace k H a).toOver.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k _))))
  quasicoherentModules_pull_pointModule _

/-- Retracts with classes of one parity out of the functions, on the underlying space. -/
private theorem exists_retracts_of_ext_parity (S : SmoothSpace k) [QuasiCompact S.toOver.hom]
    [IsSeparated S.toOver.hom] {T : Over (Spec (CommRingCat.of k))} (hT : T = S.toOver)
    {M : SheafOfModules.{u} (differentialOperatorSheaf T)} {M' : S.Modules} (hM' : HEq M M')
    (hM : isQuasicoherentDModule T M) {ι : Type*}
    (h : ∃ (B' : ι → SheafOfModules.{u} (differentialOperatorSheaf T)) (s : Finset ι)
      (R : ∀ b, Retract (B' b) M), ∑ b ∈ s, (R b).r ≫ (R b).i = 𝟙 M ∧
        ∀ b, ∃ par : ℕ, ∀ j : ℕ, ¬ Even (j + par) →
          ∀ x : Ext (structureModule T) (B' b) j, x = 0) :
    ∃ (B' : ι → S.Modules) (s : Finset ι) (R : ∀ b, Retract (B' b) M'),
      ∑ b ∈ s, (R b).r ≫ (R b).i = 𝟙 M' ∧ (∀ b, quasicoherentModules S (B' b)) ∧
        ∀ b, ∃ par : ℕ, ∀ j : ℕ, ¬ Even (j + par) → ∀ x : Ext
          (((smoothPullbackSystem k).pull (toPoint S)).obj (pointModule k)) (B' b) j, x = 0 := by
  subst hT
  obtain rfl := eq_of_heq hM'
  obtain ⟨B', s, R, hsum, hpar⟩ := h
  exact ⟨B', s, R, hsum, fun b => ⟨‹_›, ‹_›, isQuasicoherentDModule_of_retract (R b) hM⟩,
    fun b => (hpar b).imp fun par h j hj =>
      ext_eq_zero_of_iso (transferPullbackEvalIso (toPoint S).map) (h j hj)⟩

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H)

include hG in
/-- **A Satake module is the sum of quasi-coherent retracts with classes of one parity** out of the
functions of the point. -/
theorem exists_retracts_pointClasses_parity {a : ℕ} {M : (ambientSpace ρ a).Modules}
    (hM : ρ.IsSatakeModule P a M) :
    ∃ (B' : ZMod 2 × ℕ → (ambientSpace ρ a).Modules) (s : Finset (ZMod 2 × ℕ))
      (R : ∀ b, Retract (B' b) M), ∑ b ∈ s, (R b).r ≫ (R b).i = 𝟙 M ∧
        (∀ b, quasicoherentModules (ambientSpace ρ a) (B' b)) ∧
        ∀ b, ∃ par : ℕ, ∀ j : ℕ, ¬ Even (j + par) → ∀ x : Ext
          (((smoothPullbackSystem k).pull (toPoint (ambientSpace ρ a))).obj (pointModule k))
            (B' b) j, x = 0 :=
  have := ρ.isProper_latticeAmbient a k
  exists_retracts_of_ext_parity (ambientSpace ρ a) (T := ρ.latticeAmbient a k) rfl HEq.rfl
    hM.1.isQuasicoherent (exists_retracts_ext_parity hG P ρ hM)

end SatakePackage.SatakeTheory

end
