import Canon.Other.Proofs.Category.FSIndicator
import Canon.Other.Proofs.Lemmas.Category.Center.Induction.Twist
import Canon.Other.Proofs.Lemmas.Category.Center.TwistClosure
import Canon.Other.Proofs.Lemmas.Category.QuantumTrace.Splitting

/-!
# The indicators as traces of powers of the balancing of induced objects

Seen from `V`, the object induced from `V` crosses every object through the unit. So a power of its
balancing, compressed to `V`, is a sum over dual bases of the morphisms out of the unit of the
rotation followed by the dual vector: its trace is the indicator of `V`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits Module

namespace Canon

universe w v u

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C]

/-- Rotation as a closure: put a strand behind, and close up the leading factor on the left. -/
theorem rotateHom_eq_leftPartialTrace {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    rotateHom f = leftPartialTrace V ((ρ_ V).hom ≫ (λ_ V).inv ≫ f ▷ V ≫ (α_ V W V).hom) := by
  calc rotateHom f
      = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ f ▷ (Vᘁ)ᘁ ⊗≫ (ε_ V Vᘁ ▷ W) ▷ (Vᘁ)ᘁ ⊗≫
          𝟙 (W ⊗ (Vᘁ)ᘁ)) ≫ W ◁ (PivotalCategory.pivotalIso V).inv := by
        rw [rotateHom]; monoidal
    _ = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ((Vᘁ : C) ◁ (PivotalCategory.pivotalIso V).inv) ⊗≫
          (Vᘁ : C) ◁ f ▷ V ⊗≫ ε_ V Vᘁ ▷ (W ⊗ V) ⊗≫ 𝟙 (W ⊗ V) := by
        have n := whisker_exchange ((Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W)
          (PivotalCategory.pivotalIso V).inv
        calc _ = η_ Vᘁ (Vᘁ)ᘁ ⊗≫ (((Vᘁ : C) ◁ f ⊗≫ ε_ V Vᘁ ▷ W ⊗≫ 𝟙 W) ▷ (Vᘁ)ᘁ ≫
              W ◁ (PivotalCategory.pivotalIso V).inv) := by monoidal
          _ = _ := by rw [← n]; monoidal
    _ = _ := by rw [leftPartialTrace_eq, pivotalCoevaluation]; monoidal

end Pivotal

namespace DrinfeldCenter

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategory C]

omit [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C] in
/-- A crossing through the unit, rebracketed and closed up around the strands of `V`, has for
trace on the left the rotation of the vector followed by the covector. -/
theorem rightCatTrace_rightPartialTrace_crossUnit {V W : C} (g : 𝟙_ C ⟶ V ⊗ W)
    (f : V ⊗ W ⟶ 𝟙_ C) (φ : W ⊗ V ⟶ V ⊗ W) :
    rightCatTrace (rightPartialTrace (V ⊗ W)
        (crossUnit V g f ≫ (α_ V W V).hom ≫ V ◁ φ)) = rotateHom g ≫ φ ≫ f := by
  have h1 : rightPartialTrace (V ⊗ W) (crossUnit V g f ≫ (α_ V W V).hom ≫ V ◁ φ) =
      (λ_ V).inv ≫ g ▷ V ≫ (α_ V W V).hom ≫ V ◁ (φ ≫ f) ≫ (ρ_ V).hom := by
    simp only [crossUnit, Category.assoc]
    refine (rightPartialTrace_slide _ f).symm.trans ?_
    rw [show ((ρ_ V).hom ≫ (λ_ V).inv ≫ g ▷ V ≫ (α_ V W V).hom ≫ V ◁ φ) ≫ V ◁ f =
      ((λ_ V).inv ≫ g ▷ V ≫ (α_ V W V).hom ≫ V ◁ (φ ≫ f) ≫ (ρ_ V).hom) ▷ 𝟙_ C by simp,
      rightPartialTrace_unit_whiskerRight]
  rw [h1, rightCatTrace_eq_leftPartialTrace, rotateHom_eq_leftPartialTrace]
  have e := leftPartialTrace_naturality (𝟙 (𝟙_ C))
    ((ρ_ V).hom ≫ (λ_ V).inv ≫ g ▷ V ≫ (α_ V W V).hom) (φ ≫ f)
  rw [Category.id_comp] at e
  rw [← e]
  congr 1
  simp

variable [HasScalarEnd_o k (𝟙_ C)] {ι : Type w} [Fintype ι] {s : ι → C}
  {h : IsSplittingFamily k s} {u : ι} {e : s u ≅ 𝟙_ C} {δ : ι → k}
  [∀ X Y : C, Module.Finite k (X ⟶ Y)]

omit [RigidCategory C] [PivotalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The trace of a linear map on the morphisms out of the unit, from dual bases. -/
theorem trace_eq_sum_endScalar (h : IsSplittingFamily k s) (e : s u ≅ 𝟙_ C) {U : C}
    (T : (𝟙_ C ⟶ U) →ₗ[k] (𝟙_ C ⟶ U)) :
    LinearMap.trace k _ T =
      ∑ b, endScalar k (T (e.inv ≫ h.incl U u b) ≫ h.proj U u b ≫ e.hom) := by
  rw [← LinearMap.trace_conj' T (Linear.homCongr k e.symm (Iso.refl U))]
  refine h.trace_eq_sum_incl _ _ fun b => ?_
  simp only [LinearEquiv.conj_apply_apply, Linear.homCongr_apply, Linear.homCongr_symm_apply,
    Iso.symm_inv, Iso.symm_hom, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
  have hc := endScalar_smul_id (k := k) (T (e.inv ≫ h.incl U u b) ≫ h.proj U u b ≫ e.hom)
  generalize endScalar k (T (e.inv ≫ h.incl U u b) ≫ h.proj U u b ≫ e.hom) = c at hc
  rw [← cancel_epi e.inv, ← cancel_mono e.hom]
  simp [← hc]

variable [IsSpherical C] {V : C} {Y : DrinfeldCenter C} {i : V ⟶ Y.1} {p : Y.1 ⟶ V}

/-- Compressed to `V`, a power of the balancing of the object induced from `V` has the indicator
of `V` as its trace. -/
theorem endScalar_catTrace_incl_balancing_pow_proj (hb : ∀ U, i ▷ U ≫ (Y.2.β U).hom ≫ U ◁ p =
      unitSwap h e V U) (n : ℕ) :
    endScalar k (catTrace (i ≫ ((End.of (balancing Y).hom ^ (n + 1) : End Y) : Y ⟶ Y).f ≫ p)) =
      fsIndicator k V (n + 1) := by
  rw [← rightPartialTrace_halfBraiding_tensorPow Y p (n + 1), IsSpherical.trace_eq]
  conv_lhs => rw [← Category.comp_id (rightPartialTrace _ _)]
  have hb' : i ▷ tensorPow V (n + 1) ≫ (Y.2.β (tensorPow V (n + 1))).hom ≫
      tensorPow V (n + 1) ◁ p ≫ (tensorPowSuccIso V (n + 1)).hom =
        unitSwap h e V (tensorPow V (n + 1)) ≫ (tensorPowSuccIso V (n + 1)).hom := by
    rw [← hb]; exact (by simp only [Category.assoc])
  rw [← rightPartialTrace_naturality, id_whiskerRight, Category.comp_id]
  refine Eq.trans (congrArg (fun t => endScalar k (rightCatTrace (rightPartialTrace _ t))) hb') ?_
  rw [unitSwap, Preadditive.sum_comp, fsIndicator, trace_eq_sum_endScalar h e]
  change endScalar k (rightCatTrace (rightPartialTrace (V ⊗ tensorPow V n)
    (∑ b, crossUnit V (e.inv ≫ h.incl (V ⊗ tensorPow V n) u b) (h.proj _ u b ≫ e.hom) ≫
      (α_ V (tensorPow V n) V).hom ≫ V ◁ (tensorPowSuccIso V n).hom))) = _
  rw [← IsSpherical.trace_eq]
  have hsum : ∀ {α : Type} [Fintype α] (F : α → ((V ⊗ (V ⊗ tensorPow V n)) ⟶
      (V ⊗ (V ⊗ tensorPow V n)))), rightPartialTrace (V ⊗ tensorPow V n) (∑ b, F b) =
        ∑ b, rightPartialTrace (V ⊗ tensorPow V n) (F b) := fun F =>
    map_sum (AddMonoidHom.mk' (rightPartialTrace (X := V) (Y := V) (V ⊗ tensorPow V n))
      (rightPartialTrace_add _)) F Finset.univ
  rw [hsum, endScalar_catTrace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [IsSpherical.trace_eq]
  exact congrArg (endScalar k) ((rightCatTrace_rightPartialTrace_crossUnit (W := tensorPow V n)
    _ _ (tensorPowSuccIso V n).hom).trans (Category.assoc _ _ _).symm)

/-- The trace of a power of the balancing of the object induced from `V` is the weighted sum of
the dimensions of the family times the indicator of `V`. -/
theorem IsInduced.endScalar_catTrace_balancing_pow
    (H : IsInduced h e (fun j => PivotalCategory.pivotalIso (s j)) δ V Y i p) (n : ℕ) :
    endScalar k (catTrace ((End.of (balancing Y).hom ^ (n + 1) : End Y) : Y ⟶ Y).f) =
      (∑ j, δ j * qdim k (s j)) * fsIndicator k V (n + 1) := by
  rw [H.endScalar_catTrace, endScalar_catTrace_incl_balancing_pow_proj H.braiding]

end DrinfeldCenter

end Canon
