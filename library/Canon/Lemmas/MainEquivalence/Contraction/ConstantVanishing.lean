import Canon.Lemmas.Algebra.Homology.DerivedCategory.SingleHom
import Canon.Lemmas.MainEquivalence.Contraction.ConstantModule
import Canon.Lemmas.MainEquivalence.Contraction.PositivePart

/-!
# Arrows from the constant module to cones of positive eigenvalues

Let some directions of a differential frame of a ring `D` have coordinates of positive weights, and
let `θ` be the Euler operator. There are no arrows from the translates of the constant module along
these directions to the cones of `θ - d` for positive `d`, nor to what these cones generate.

## Main results

* `DifferentialFrame.PositiveCoordinates.hom_eigenCone_eq_zero`
* `DifferentialFrame.PositiveCoordinates.constantModule_hom_eq_zero`
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated Abelian DerivedCategory

universe t v u

/-- Arrows from the translates of an object vanish if those to translates do. -/
theorem CategoryTheory.eq_zero_of_forall_shift {C : Type u} [Category.{v} C] [Preadditive C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] {K Y : C}
    (h : ∀ (j : ℤ) (f : K ⟶ Y⟦j⟧), f = 0) (j : ℤ) (f : K⟦j⟧ ⟶ Y) : f = 0 := by
  refine (shiftFunctor _ (-j)).map_injective ?_
  rw [← cancel_epi ((shiftFunctorCompIsoId _ j (-j) (add_neg_cancel j)).inv.app _),
    Functor.map_zero, comp_zero]
  exact h (-j) _

namespace DerivedCategory

variable {A : Type u} [Ring A] {θ : A} [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Arrows into the translates of a cone vanish if `θ - d` is bijective on those into the free
module. -/
theorem hom_eigenCone_eq_zero {K : DerivedCategory (ModuleCat.{u} A)} {d : ℤ}
    (h : ∀ j : ℤ, Function.Bijective fun g : K ⟶ (freeObject A)⟦j⟧ =>
      g ≫ (shiftFunctor _ j).map (scalarArrow (θ - d))) (j : ℤ) (f : K ⟶ (eigenCone θ d)⟦j⟧) :
    f = 0 := by
  obtain ⟨π, δ, hT⟩ := exists_eigenTriangle θ d
  have h₀ : f ≫ (shiftFunctor _ j).map δ = 0 := by
    let e := shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} A)) 1 j (1 + j) rfl
    rw [← cancel_mono (e.inv.app _), zero_comp]
    refine (h (1 + j)).1 ?_
    change _ ≫ _ = (0 : _ ⟶ _) ≫ _
    rw [assoc, ← e.inv.naturality, Functor.comp_map, zero_comp, assoc, ← Functor.map_comp_assoc,
      show δ ≫ (shiftFunctor _ (1 : ℤ)).map (scalarArrow (θ - d)) = 0 from
        comp_distTriang_mor_zero₃₁ _ hT, Functor.map_zero, zero_comp, comp_zero]
  obtain ⟨g, hg⟩ : ∃ g : K ⟶ (freeObject A)⟦j⟧, f = g ≫ (shiftFunctor _ j).map π := by
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished _ hT j) f (by
      exact (Linear.comp_units_smul _ _ _).trans ((congrArg (j.negOnePow • ·)
        ((assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₀).trans zero_comp))).trans (smul_zero _)))
    exact ⟨j.negOnePow • g, hg.trans ((Linear.comp_units_smul _ _ _).trans
      (Linear.units_smul_comp _ _ _).symm)⟩
  obtain ⟨g, rfl⟩ := (h j).2 g
  rw [hg]
  change (_ ≫ _) ≫ _ = 0
  rw [assoc, ← Functor.map_comp, show scalarArrow (θ - d) ≫ π = 0 from
    comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero, comp_zero]

/-- The same for a module, in terms of extensions. -/
theorem single_hom_eigenCone_eq_zero [HasExt.{u} (ModuleCat.{u} A)] {N : ModuleCat.{u} A} {d : ℤ}
    (h : ∀ i : ℕ, Function.Bijective fun γ : Ext.{u} N (ModuleCat.of A A) i =>
      γ.comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op (θ - d)))) (add_zero i)) (j : ℤ)
    (f : (singleFunctor _ 0).obj N ⟶ (eigenCone θ d)⟦j⟧) : f = 0 := by
  refine hom_eigenCone_eq_zero (fun j => ?_) j f
  obtain hj | ⟨i, rfl⟩ := (lt_or_ge j 0).imp_right Int.eq_ofNat_of_zero_le
  · exact ⟨fun g g' _ =>
        (single_hom_shift_eq_zero hj g).trans (single_hom_shift_eq_zero hj g').symm,
      fun g => ⟨0, zero_comp.trans (single_hom_shift_eq_zero hj g).symm⟩⟩
  have hc (γ : Ext.{u} N (ModuleCat.of A A) i) : Ext.homEquiv (γ.comp
      (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op (θ - d)))) (add_zero i)) =
        Ext.homEquiv γ ≫ (shiftFunctor _ (i : ℤ)).map (scalarArrow (θ - d)) := by
    change Ext.hom _ = Ext.hom γ ≫ _
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
    rfl
  have : (fun g => g ≫ (shiftFunctor _ (i : ℤ)).map (scalarArrow (θ - d))) ∘
      Ext.homEquiv = Ext.homEquiv ∘ fun γ : Ext.{u} N (ModuleCat.of A A) i =>
        γ.comp (Ext.mk₀ (FilteredAlgebra.rightScalar (MulOpposite.op (θ - d)))) (add_zero i) :=
    funext fun γ => (hc γ).symm
  exact (Function.Bijective.of_comp_iff _ Ext.homEquiv.bijective).1
    (this ▸ Ext.homEquiv.bijective.comp (h i))

end DerivedCategory

namespace DifferentialFrame.PositiveCoordinates

variable (k : Type t) [Field k] [CharZero k] {R D : Type u} [CommRing R] [Ring D] [Algebra k D]
  {N n : ℕ} {Φ : DifferentialFrame R D N} (W : Φ.PositiveCoordinates n)
  [HasDerivedCategory.{u} (ModuleCat.{u} D)]

include k in
/-- **There are no arrows from the constant module** to the translates of the cones of positive
eigenvalues. -/
theorem hom_eigenCone_eq_zero {d : ℤ} (hd : 0 < d) (j : ℤ)
    (f : (singleFunctor _ 0).obj (Φ.constantModule W.direction) ⟶ (eigenCone W.euler d)⟦j⟧) :
    f = 0 := by
  have := hasExt_of_hasDerivedCategory.{u} (ModuleCat.{u} D)
  obtain ⟨Λ, hΛ, hop, hmul, h₀⟩ := Φ.exists_ext_constantModule k W.direction
  refine single_hom_eigenCone_eq_zero (fun i => ?_) j f
  obtain rfl | hi := eq_or_ne i n
  · exact W.bijective_of_eigen (k := k) (T :=
      { toFun := fun γ => γ.comp (Ext.mk₀ (FilteredAlgebra.rightScalar
          (MulOpposite.op (W.euler - d)))) (add_zero i)
        map_add' := fun _ _ => Ext.add_comp _ _ _ _
        map_smul' := fun r γ => Ext.smul_comp _ _ _ _ }) hΛ hop hd fun a => hmul a _
  · have := h₀ i hi
    exact ⟨Function.injective_of_subsingleton _, fun γ => ⟨0, Subsingleton.elim _ _⟩⟩

theorem factorsFiniteSums_constantModule {n : ℕ} (σ : Fin n ↪ Fin N) :
    CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} D))
      ((singleFunctor _ 0).obj (Φ.constantModule σ)) :=
  mem_of_regular (CompactThick.factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} D)))
    (fun i => Semipurity.rightMul Φ (σ i))
    (fun _ _ => ModuleCat.hom_ext (Semipurity.rightMul_comm Φ _ _))
    (ModuleCat.ofHom (Submodule.mkQ _))
    (fun i => ModuleCat.hom_ext (LinearMap.ext fun a => (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_iSup_of_mem i ⟨a, rfl⟩)))
    (Φ.isRegularFamily_mkQ σ) factorsFiniteSums_free

include k in
/-- Translates of the constant module have no arrows to what the cones of positive eigenvalues
generate. -/
theorem constantModule_hom_eq_zero {Y : DerivedCategory (ModuleCat.{u} D)}
    (hY : localizing (positiveCones W.euler) Y) (j : ℤ)
    (f : ((singleFunctor _ 0).obj (Φ.constantModule W.direction))⟦j⟧ ⟶ Y) : f = 0 :=
  eq_zero_of_forall_shift (fun i => eq_zero_of_localizing
    (factorsFiniteSums_constantModule W.direction)
    (fun n => eq_zero_of_forall_shift (W.hom_eigenCone_eq_zero k (by omega)))
    ((localizing (positiveCones W.euler)).le_shift i _ hY)) j f

end DifferentialFrame.PositiveCoordinates

end
