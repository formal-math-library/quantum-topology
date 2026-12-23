import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionMap

/-!
# Maps of D-modules from the chain rule

Semilinear maps of the sections of a D-module on `Y` to those of one on `X`, along `f : X ⟶ Y`, form
a map of D-modules over `f` when vector fields act on their values by the chain rule in coordinates.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry Opposite TopologicalSpace

namespace SatakeTheory

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  {f : X ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A double sum, the coefficients collected. -/
private theorem sum_smul_sum {B R L : Type*} [Semiring B] [Semiring R] [AddCommMonoid L]
    [Module R L] (φ : B →+* R) {n r : ℕ} (w : Fin n → B) (d : Fin n → Fin r → B) (q : Fin r → L) :
    ∑ l, φ (w l) • ∑ i, φ (d l i) • q i = ∑ i, φ (∑ l, w l * d l i) • q i := by
  simp only [map_sum, map_mul, Finset.sum_smul, mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

omit [CharZero k] [Smooth Y.hom] in
private theorem restrictDSection_functionSMul {U W : X.left.Opens} (h : W ≤ U) (a : Γ(X.left, U))
    (m : DSections N U) : restrictDSection N h (functionSMul N a m) =
      functionSMul N (restrictSections X h a) (restrictDSection N h m) :=
  (restrictDSection_operatorSMul h _ m).trans
    (congrArg (operatorSMul N · _) (restrictOperators_mulOn h a))

/-- Semilinear maps of sections that obey the chain rule, as a map of D-modules over `f`. -/
def mapOfChainRule (app : ∀ V : Y.left.Opens, DSections M V →+ DSections N (f.left ⁻¹ᵁ V))
    (app_restrict : ∀ {V V' : Y.left.Opens} (h : V' ≤ V) (m : DSections M V),
      app V' (restrictDSection M h m) = restrictDSection N (f.left.preimage_mono h) (app V m))
    (app_smul : ∀ (V : Y.left.Opens) (a : Γ(Y.left, V)) (m : DSections M V),
      app V (functionSMul M a m) = functionSMul N (pullbackSections f le_rfl a) (app V m))
    (chain : ∀ {V : Y.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
      (c : CoordinateSystem k Γ(Y.left, V) (Fin n)) {W : X.left.Opens} (h : W ≤ f.left ⁻¹ᵁ V)
      {v : differentialOperatorsOn X W} (_ : IsVectorField v) (m : DSections M V),
      operatorSMul N v (restrictDSection N h (app V m)) =
        ∑ l, functionSMul N (v.1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)))
          (restrictDSection N h (app V (operatorSMul M ((differentialFrameOn Y hV c).op l) m)))) :
    DModuleMap f M N where
  app := app
  app_restrict h m := app_restrict h m
  app_smul V a m := by
    rw [app_smul, show pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) a = (f.left.app V).hom a by
      rw [Scheme.Hom.app_eq_appLE]; rfl]
  app_derivative V m r a p hrep U' (hU' : U' ≤ f.left ⁻¹ᵁ V) v hv := by
    refine dSections_ext_nhds fun x hx => ?_
    obtain ⟨U, hxU, hUV, hU, n, ⟨c⟩⟩ := exists_coordinateSystem_le (show f.left x ∈ V from hU' hx)
    let W : X.left.Opens := U' ⊓ f.left ⁻¹ᵁ U
    have hW : W ≤ U' := inf_le_left
    have h : W ≤ f.left ⁻¹ᵁ U := inf_le_right
    have hw : IsVectorField (restrictOperators X hW v) := fun T => hv ⟨T.1, T.2.trans hW⟩
    refine ⟨W, hW, ⟨hx, hxU⟩, ?_⟩
    let u : DSections M U →+ DSections N W := (restrictDSection N h).comp (app U)
    have hu (a : Γ(Y.left, U)) (m : DSections M U) :
        u (functionSMul M a m) = functionSMul N (pullbackSections f h a) (u m) := by
      refine (congrArg (restrictDSection N h) (app_smul U a m)).trans ?_
      rw [restrictDSection_functionSMul, restrict_pullbackSections]
      rfl
    have hres (q : DSections M V) : restrictDSection N hW (restrictDSection N hU' (app V q)) =
        u (restrictDSection M hUV q) :=
      (restrictDSection_restrictDSection _ _ _).trans
        ((restrictDSection_restrictDSection (f.left.preimage_mono hUV) h _).symm.trans
          (congrArg (restrictDSection N h) (app_restrict hUV q)).symm)
    have hval : ∀ i, restrictSections X hW (v.1 ⟨U', le_rfl⟩
        (restrictSections X hU' ((f.left.app V).hom (a i)))) =
        ∑ l, (restrictOperators X hW v).1 ⟨W, le_rfl⟩ (pullbackSections f h (c.coord l)) *
          pullbackSections f h (c.deriv l (restrictSections Y hUV (a i))) := fun i => by
      rw [← vectorField_pullbackSections f c h hw]
      refine (v.2.1 ⟨U', le_rfl⟩ ⟨W, hW⟩ hW _).trans (congrArg (v.1 ⟨W, hW⟩) ?_)
      rw [show (f.left.app V).hom (a i) = pullbackSections f (le_refl (f.left ⁻¹ᵁ V)) (a i) by
          rw [Scheme.Hom.app_eq_appLE]; rfl,
        restrict_pullbackSections, restrict_pullbackSections]
      exact pullbackSections_restrict f h hUV (a i)
    have hop (l : Fin n) : u (operatorSMul M ((differentialFrameOn Y hU c).op l)
        (restrictDSection M hUV m)) =
        ∑ i, functionSMul N (pullbackSections f h (c.deriv l (restrictSections Y hUV (a i))))
          (u (restrictDSection M hUV (p i))) := by
      rw [hrep U hUV ((differentialFrameOn Y hU c).op l)
        (fun T => isVectorField_restrictOperators_op hU c (le_refl U) l T), map_sum]
      refine Finset.sum_congr rfl fun i _ => (hu _ _).trans ?_
      rw [differentialFrameOn_op_apply Y hU c l]
    refine (restrictDSection_operatorSMul hW v _).trans ?_
    rw [hres, map_sum]
    refine (chain hU c h hw _).trans ((Finset.sum_congr rfl fun l _ =>
      congrArg (functionSMul N _) (hop l)).trans
        ((sum_smul_sum (L := sectionsModule X N W) (mulOn X W) _ _ _).trans
          (Finset.sum_congr rfl fun i _ => ?_)))
    rw [restrictDSection_functionSMul, hres, hval]
    rfl

end SatakeTheory

end
