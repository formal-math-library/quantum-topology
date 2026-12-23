import Canon.HigherCat.Duals.Witnesses.VectDuals
import Canon.HigherCat.InvertibleObj

/-!
# The invertible vector spaces are the lines

In the symmetric monoidal category of vector spaces over a field, in the form
`HigherCat.vectGamma K`, an object is invertible exactly when its vector space has dimension one,
while every finite-dimensional space is fully dualizable.

## Main results

* `Checks.InvertibleTheories.isInvertibleObj_vectGamma_iff`
* `Checks.InvertibleTheories.isFullyDualizable_and_not_isInvertibleObj_vectGamma_object`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat

namespace Checks.InvertibleTheories

variable (K : Type u) [Field K]

/-- The image of a tuple under a map of pointed sets has as space the tensor product over the
preimage of the label. -/
theorem finrank_space_map {m : ℕ} (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (p : ((vectGamma K).obj m).Obj) {S : Set (Fin (m + 1))} (hS : φ.hom.toFun ⁻¹' {1} = S) :
    Module.finrank K (vectGamma.space K (objMap ((vectGamma K).map φ) p)) =
      Module.finrank K ((isoNerveObj (C := TensorFamily K m) p).V S) := by
  subst hS
  have h : objMap ((vectGamma K).map φ) p = isoNervePoint
      ((TensorFamily.push φ.hom.toFun φ.hom.map_point).obj
        (isoNerveObj (C := TensorFamily K m) p)) := by
    refine Eq.trans ?_ (isoNerveMap_app_isoNervePoint _ _)
    exact congrArg (objMap ((vectGamma K).map φ))
      (isoNervePoint_isoNerveObj (C := TensorFamily K m) p).symm
  rw [h]
  rfl

/-- The unit objects are lines. -/
theorem finrank_space_unit (e : ((vectGamma K).obj (0 : ℕ)).Obj)
    (φ : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)) :
    Module.finrank K (vectGamma.space K (objMap ((vectGamma K).map φ) e)) = 1 := by
  refine (finrank_space_map K φ e (S := ∅) ?_).trans
    ((isoNerveObj (C := TensorFamily K 0) e).unitEquiv.finrank_eq.symm.trans
      (Module.finrank_self K))
  ext j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  simp [show φ.hom.toFun (0 : Fin 1) = (0 : Fin 2) from φ.hom.map_point]

/-- **The invertible vector spaces are the lines.** -/
theorem isInvertibleObj_vectGamma_iff (x : ((vectGamma K).obj (1 : ℕ)).Obj) :
    IsInvertibleObj (vectGamma K) x ↔ Module.finrank K (vectGamma.space K x) = 1 := by
  constructor
  · rintro ⟨y, p, e, h₀, -, hf⟩
    obtain ⟨i₀⟩ := (isEquivalentObj_vectGamma_iff K _ _).1 h₀
    obtain ⟨iF⟩ := (isEquivalentObj_vectGamma_iff K _ _).1 hf
    set X := isoNerveObj (C := TensorFamily K 2) p
    have d₀ : Module.finrank K (X.V {1}) = Module.finrank K (vectGamma.space K x) :=
      (finrank_space_map K _ p
        (by ext j; fin_cases j <;> simp [SegalGamma.segalMorphism])).symm.trans i₀.finrank_eq
    have dF : Module.finrank K (X.V ({1} ∪ {2})) = 1 := by
      refine (finrank_space_map K foldMorphism p ?_).symm.trans (iF.finrank_eq.trans
        (finrank_space_unit K e _))
      ext j; fin_cases j <;> simp [foldMorphism]
    have dm := (X.mulEquiv {1} {2} (by simp) (by simp) (by simp)).finrank_eq
    rw [Module.finrank_tensorProduct, dF] at dm
    rw [← d₀]
    exact Nat.eq_one_of_mul_eq_one_right dm
  · intro h
    let e : ((vectGamma K).obj (0 : ℕ)).Obj :=
      isoNervePoint (TensorFamily.free K fun _ : Fin 0 => ModuleCat.of K K)
    let p := objMap ((vectGamma K).map (SegalGamma.unitHom (2 : ℕ))) e
    have key : ∀ φ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ),
        objMap ((vectGamma K).map φ) p = gammaBase (vectGamma K) e (1 : ℕ) :=
      objMap_map_gammaBase (vectGamma K) e
    have hx : IsEquivalentObj ((vectGamma K).obj (1 : ℕ)) (gammaBase (vectGamma K) e (1 : ℕ)) x :=
      (isEquivalentObj_vectGamma_iff K _ _).2 ?_
    · refine ⟨x, p, e, ?_, ?_, ?_⟩
      · rwa [key]
      · rwa [key]
      · rw [key]
        exact (isEquivalentObj_vectGamma_iff K _ _).2 ⟨LinearEquiv.refl K _⟩
    · have h1 := finrank_space_unit K e (SegalGamma.unitHom (1 : ℕ))
      have := Module.finite_of_finrank_eq_succ h
      have := Module.finite_of_finrank_eq_succ h1
      exact ⟨LinearEquiv.ofFinrankEq _ _ (h1.trans h.symm)⟩

/-- The object of a vector space is invertible exactly when the space is a line. -/
theorem isInvertibleObj_vectGamma_object_iff (V : ModuleCat.{u} K) :
    IsInvertibleObj (vectGamma K) (vectGamma.object K V) ↔ Module.finrank K V = 1 := by
  rw [isInvertibleObj_vectGamma_iff, (vectGamma.spaceObjectEquiv K V).finrank_eq]

/-- **Having duals is weaker than having an inverse**: a finite-dimensional space of dimension
other than one is fully dualizable and not invertible. -/
theorem isFullyDualizable_and_not_isInvertibleObj_vectGamma_object (V : ModuleCat.{u} K)
    [Module.Finite K V] (hV : Module.finrank K V ≠ 1) :
    IsFullyDualizable (vectGamma K) (vectGamma.object K V) ∧
      ¬ IsInvertibleObj (vectGamma K) (vectGamma.object K V) :=
  ⟨isFullyDualizable_vectGamma_of_finite K _
      (Module.Finite.equiv (vectGamma.spaceObjectEquiv K V).symm),
    fun h => hV ((isInvertibleObj_vectGamma_object_iff K V).1 h)⟩

end Checks.InvertibleTheories
