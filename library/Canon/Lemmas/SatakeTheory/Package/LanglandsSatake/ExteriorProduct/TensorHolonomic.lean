import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.Components
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.DiagonalGrowth
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorAffineSections

/-!
# The tensor product over the functions of two holonomic modules

On a smooth scheme over a field of characteristic zero the tensor product over the functions of two
D-modules, the bidifferential operators tensored with the module of pairs, is holonomic if both
modules are: on a chart with coordinates its sections are a quotient of the tensor product over the
field of the sections, restricted to the diagonal.

## Main results

* `LanglandsSatake.hasCharDimLE_of_leibnizPairing`
* `LanglandsSatake.isHolonomicDModule_tensor`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- A module spanned by a pairing of two modules over the ring of a frame that is linear over the
functions in both and satisfies the Leibniz rule has small characteristic variety when they have. -/
theorem hasCharDimLE_of_pairing {k A D : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] [Ring D] [Algebra k D] {n : ℕ} {Φ : DifferentialFrame A D n}
    (hk : ∀ c, Φ.coeff (algebraMap k A c) = algebraMap k D c) (x : Fin n → A)
    (hx : ∀ i j, Φ.der i (x j) = if i = j then 1 else 0) {M N Q : Type u} [AddCommGroup M]
    [Module D M] [AddCommGroup N] [Module D N] [AddCommGroup Q] [Module D Q]
    (hM : Φ.HasCharDimLE M n) (hN : Φ.HasCharDimLE N n) (b : M →+ N →+ Q) {c : A → D}
    (hc : ⇑Φ.coeff = c) {aM : D → M → M} (haM : (fun P m => P • m) = aM) {aN : D → N → N}
    (haN : (fun P m => P • m) = aN) {aQ : D → Q → Q} (haQ : (fun P m => P • m) = aQ)
    (hl : ∀ f m m', b (aM (c f) m) m' = aQ (c f) (b m m'))
    (hr : ∀ f m m', b m (aN (c f) m') = aQ (c f) (b m m'))
    (hop : ∀ i m m', aQ (Φ.op i) (b m m') = b (aM (Φ.op i) m) m' + b m (aN (Φ.op i) m'))
    (hspan : AddSubmonoid.closure (Set.range fun p : M × N => b p.1 p.2) = ⊤) :
    Φ.HasCharDimLE Q n := by
  subst hc haM haN haQ
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k A).FG)
  have hg : Algebra.adjoin k (Set.range fun l : Fin s.card => (s.equivFin.symm l).1) = ⊤ := by
    rw [Set.range_comp' Subtype.val, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    exact hs
  let := Module.compHom M (algebraMap k D)
  let := Module.compHom N (algebraMap k D)
  let := Module.compHom Q (algebraMap k D)
  have : IsScalarTower k D M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower k D Q := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let β : M →ₗ[k] N →ₗ[k] Q :=
    LinearMap.mk₂ k (fun a a' => b a a') (fun a a' a'' => DFunLike.congr_fun (map_add b a a') a'')
      (fun r a a' => by
        change b (algebraMap k D r • a) a' = algebraMap k D r • b a a'
        rw [← hk]
        exact hl _ _ _)
      (fun a a' a'' => map_add (b a) a' a'')
      fun r a a' => by
        change b a (algebraMap k D r • a') = algebraMap k D r • b a a'
        rw [← hk]
        exact hr _ _ _
  refine hasCharDimLE_of_diagonalQuotient hk x hx hg hM hN (TensorProduct.lift β) (fun z => ?_) hl
    hr hop
  have hz : z ∈ AddSubmonoid.closure (Set.range fun p : M × N => b p.1 p.2) :=
    hspan.symm ▸ AddSubmonoid.mem_top _
  induction hz using AddSubmonoid.closure_induction with
  | mem y hy =>
    obtain ⟨⟨a, a'⟩, rfl⟩ := hy
    exact ⟨a ⊗ₜ a', rfl⟩
  | zero => exact ⟨0, map_zero _⟩
  | add y y' _ _ hy hy' =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨a', rfl⟩ := hy'
    exact ⟨a + a', map_add _ a a'⟩

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  (M N : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- On a chart, sections spanned by a pairing of those of two holonomic modules which is linear
over the functions in both and satisfies the Leibniz rule have small characteristic variety. -/
theorem hasCharDimLE_of_leibnizPairing {T : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n)) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (b : DSections M U →+ DSections N U →+ DSections T U)
    (hl : ∀ f m m', b (functionSMul M f m) m' = functionSMul T f (b m m'))
    (hr : ∀ f m m', b m (functionSMul N f m') = functionSMul T f (b m m'))
    (hop : ∀ i m m', operatorSMul T ((differentialFrameOn X hU c).op i) (b m m') =
      b (operatorSMul M ((differentialFrameOn X hU c).op i) m) m' +
        b m (operatorSMul N ((differentialFrameOn X hU c).op i) m'))
    (hspan : AddSubmonoid.closure (Set.range fun p : DSections M U × DSections N U => b p.1 p.2) =
      ⊤) : (differentialFrameOn X hU c).HasCharDimLE (dSections T U) n :=
  have := finiteType_sections (X := X) hU
  hasCharDimLE_of_pairing (differentialFrameOn_coeff_algebraMap hU c) c.coord
    (fun i j => c.deriv_coord i j) ((isHolonomicDModule_iff.1 hM).2 ⟨U, hU⟩ n c)
    ((isHolonomicDModule_iff.1 hN).2 ⟨U, hU⟩ n c) b (c := mulOn X U)
    (funext (coe_differentialFrameOn_coeff X hU c)) (aM := operatorSMul M) rfl
    (aN := operatorSMul N) rfl (aQ := operatorSMul T) rfl hl hr hop hspan

/-- **The tensor product over the functions of two holonomic modules is holonomic.** -/
theorem isHolonomicDModule_tensor (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    IsHolonomicDModule ((bidifferentialBimodule X).sheafTensorOnSheaves.obj
      (externalModuleOfPair M N)) := zeta% reduceProj% clean% by
  have hd : ∀ x : X.left, ∃ (U : X.left.affineOpens) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U.1) (Fin n)), x ∈ U.1 ∧
        (differentialFrameOn X U.2 c).HasCharDimLE (dSections (tensorOverFunctions M N) U.1) n := by
    intro x
    obtain ⟨n, U, -, hx, hU, ⟨c⟩⟩ := exists_coordinateChart (X := X) (U := ⊤) (x := x) trivial
    refine ⟨⟨U, hU⟩, n, c, hx, hasCharDimLE_of_leibnizPairing M N hU c hM hN
      (T := tensorOverFunctions M N) (sectionTensor M N U) sectionTensor_functionSMul_left
      sectionTensor_functionSMul_right
      (fun i => operatorSMul_sectionTensor_of_isVectorField (isVectorField_op hU c i))
      (eq_top_iff.2 fun z _ => ?_)⟩
    obtain ⟨w, rfl⟩ := (bijective_tensorSectionLift hM.isQuasicoherent hN.isQuasicoherent hU).2 z
    induction w using TensorProduct.induction_on with
    | zero => exact Eq.mpr (congrArg (· ∈ _) (map_zero _)) (zero_mem _)
    | tmul a a' => exact AddSubmonoid.subset_closure ⟨(a, a'), rfl⟩
    | add a a' ha ha' =>
      exact Eq.mpr (congrArg (· ∈ _) (map_add _ a a')) (add_mem (ha trivial) (ha' trivial))
  exact isHolonomicDModule_of_forall_exists
      ⟨isQuasicoherentDModule_tensor hM.isQuasicoherent hN.isQuasicoherent,
    fun x => by
      obtain ⟨U, n, c, hx, h⟩ := hd x
      exact ⟨U.1, hx, U.2, h.1⟩⟩ hd

end SatakePackage.LanglandsSatake

end
