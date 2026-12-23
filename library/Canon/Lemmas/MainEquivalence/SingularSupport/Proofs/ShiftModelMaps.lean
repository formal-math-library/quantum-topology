import Canon.Lemmas.MainEquivalence.SingularSupport.Proofs.ShiftedClasses
import Canon.Lemmas.MainEquivalence.SingularSupport.ShiftModel

/-!
# Classes of degree two over the model of a deformation

A class of degree two on a module over a differential graded algebra goes along a deformation of a
point of the algebra to one map of degree two of the residue field over the deformation.

## Main results

* `SatakeTheory.MainEquivalence.exists_connectingMap_shiftModel`: this map.
* `SatakeTheory.MainEquivalence.exists_map_comp_eq`: the class in a category of sheaves.
-/

universe u

open CategoryTheory Category DerivedGeometry DerivedGeometry.DGModule DerivedGeometry.DG

namespace SatakeTheory.MainEquivalence

attribute [local instance] FreeGenerators.order DivisionRing.toRatAlgebra

/-- A class that a functor carries to the target of all maps to one object. -/
theorem exists_map_comp_eq {A A' B D : Type*} [Category* A] [Category* A'] [Category* B]
    [Category* D] [HasShift A ℤ] [HasShift A' ℤ] [HasShift B ℤ] {X : A ⥤ A'} [X.CommShift ℤ]
    {E : A ⥤ B} [E.CommShift ℤ] {E' : A' ⥤ D} [E'.Full] {H : B ⥤ D} (e : E ⋙ H ≅ X ⋙ E')
    {N : A} {N' : A'} {n : ℤ} {ξ : ShiftedHom N N n} {ζ : ShiftedHom N' N' n}
    (h : ∀ c : X.obj N ⟶ N', ShiftedHom.comp (ξ.map X) (ShiftedHom.mk₀ (0 : ℤ) rfl c) (zero_add n) =
      (ShiftedHom.mk₀ (0 : ℤ) rfl c).comp ζ (add_zero n)) {U V : D} (b : U ≅ E'.obj N')
    (v : V ≅ E'.obj (N'⟦n⟧)) (θ : H.obj ((E.obj N)⟦n⟧) ⟶ V) :
    ∃ (c : H.obj (E.obj N) ⟶ U) (ζ' : U ⟶ V), H.map (ξ.map E) ≫ θ = c ≫ ζ' := by
  obtain ⟨θ', hθ'⟩ := E'.map_surjective
    (e.inv.app _ ≫ H.map ((E.commShiftIso n).hom.app N) ≫ θ ≫ v.hom)
  obtain ⟨c, hc⟩ := (shiftFunctor A' n).map_surjective ((X.commShiftIso n).inv.app N ≫ θ')
  have h₁ : X.map ξ ≫ θ' = c ≫ ζ := by
    have h₂ := h c
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, hc, ShiftedHom.map, assoc,
      Iso.hom_inv_id_app_assoc] at h₂
    exact h₂
  refine ⟨e.hom.app N ≫ E'.map c ≫ b.inv, b.hom ≫ E'.map ζ ≫ v.inv, ?_⟩
  have h₂ := congrArg (fun f => e.hom.app N ≫ E'.map f ≫ v.inv) h₁
  have h₃ : e.hom.app N ≫ E'.map (X.map ξ) = H.map (E.map ξ) ≫ e.hom.app _ :=
    (e.hom.naturality ξ).symm
  simp only [Functor.map_comp, hθ', assoc, Iso.hom_inv_id, comp_id] at h₂
  rw [reassoc_of% h₃, Iso.hom_inv_id_app_assoc] at h₂
  simp [ShiftedHom.map, h₂]

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V]

/-- **The connecting map** of a module over the model with homology in degree zero alone, in the
triangulated category. -/
theorem exists_connectingMap_shiftModel {ℓ : V →ₗ[K] K} {v₀ : V} (hv₀ : ℓ v₀ = 1)
    {N : SemifreeModule (resolvedAlgebra (squareZeroShift k K V 1)).1.obj}
    (hN : ∀ n ≠ 0, N.toDGModule.HomologyVanishes n) :
    ∃ ζ : ShiftedHom (stableObject N) (stableObject N) (2 : ℤ),
      ∀ {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (G : FreeGenerators R.1)
        (θ : R.1.zeroHomology →ₐ[k] K)
        {g : homCycles (differentials R.1) (DGModule.self R.1.obj) (-1)} {v : V}
        {φ : R.1 ⟶ (resolvedAlgebra (squareZeroShift k K V 1)).1} (_ : ℓ v = 1)
        (_ : φ ≫ resolutionProj _ = G.shiftMap θ (fun _ : Fin 1 => g) fun _ => v)
        (M : SemifreeModule R.1.obj)
        (c : (stableModuleBaseChange φ).obj (stableObject M) ⟶ stableObject N),
          ShiftedHom.comp (ShiftedHom.map (shiftedClass 2 (contractAtiyah M (homClass g)))
            (stableModuleBaseChange φ)) (ShiftedHom.mk₀ (0 : ℤ) rfl c) (zero_add (2 : ℤ)) =
              (ShiftedHom.mk₀ (0 : ℤ) rfl c).comp ζ (add_zero _) := by
  obtain ⟨ζ, hζ, -⟩ := exists_connectingClass_shiftModel hv₀ hN
  refine ⟨shiftedClass 2 ζ, fun {R} G θ {g v φ} hv hφ M c => ?_⟩
  obtain ⟨c', hc'⟩ := stableClass_bijective.2 ((stableBaseChange φ M).inv ≫ c)
  obtain rfl : (stableBaseChange φ M).hom ≫ stableClass c' = c := by simp [hc']
  have h := congrArg (shiftedClass 2) (hζ G θ hv hφ M (n := 0) (l := -2) (by norm_num)
    (by norm_num) c')
  have h₁ := shiftedClass_homComp (n := 2) (m := 0) rfl c' (SemifreeModule.baseChangeHomHomology φ
    M M (-2) (contractAtiyah M (homClass g))) (by norm_num) (by norm_num)
  have h₂ := shiftedClass_homComp (n := 0) (m := 2) rfl ζ c' (by norm_num) (by norm_num)
  have h₃ := map_shiftedClass φ 2 (contractAtiyah M (homClass g))
  have h₄ : ShiftedHom.mk₀ (0 : ℤ) rfl ((stableBaseChange φ M).hom ≫ stableClass c') =
      (ShiftedHom.mk₀ (0 : ℤ) rfl (stableBaseChange φ M).hom).comp
        (ShiftedHom.mk₀ (0 : ℤ) rfl (stableClass c')) (zero_add _) :=
    (ShiftedHom.mk₀_comp_mk₀ _ _ _ _ _).symm
  rw [h₄]
  refine (ShiftedHom.comp_assoc _ _ _ (zero_add _) (zero_add _) (by norm_num)).symm.trans ?_
  refine (congrArg (fun x => ShiftedHom.comp x _ _) h₃).trans ?_
  refine (ShiftedHom.comp_assoc _ _ _ (add_zero _) (zero_add _) (by norm_num)).trans ?_
  refine Eq.trans ?_ (ShiftedHom.comp_assoc _ _ _ (zero_add _) (add_zero _) (by norm_num)).symm
  exact congrArg (fun x => ShiftedHom.comp _ x _) (h₁.symm.trans (h.trans h₂))

end SatakeTheory.MainEquivalence
