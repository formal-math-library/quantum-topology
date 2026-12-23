import Canon.Other.Proofs.Lemmas.Category.FSRotation
import Canon.Other.Proofs.Lemmas.Category.HomTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.SplitFamily

/-!
# The encircled cyclic braid in a ribbon fusion category

The trace of the cyclic braid on copies of `X` encircled by a simple object, in terms of twists,
dimensions and multiplicities.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

/-- The trace of a power of the twist, by multiplicities of the simple classes. -/
theorem endScalar_catTrace_twist_pow (Y : C) (m : ℕ) :
    endScalar k (catTrace (End.of (RibbonCategory.twist Y).hom ^ m : End Y)) =
      ∑ s : SimpleClass C,
        (multiplicity k Y s : k) * (twistScalar k s.rep ^ m * qdim k s.rep) := by
  have nat : ∀ (m : ℕ) {X : C} (f : X ⟶ Y), f ≫ (End.of (RibbonCategory.twist Y).hom ^ m : End Y) =
      (End.of (RibbonCategory.twist X).hom ^ m : End X) ≫ f := by
    intro m
    induction m with
    | zero => intro X f; simp 
    | succ m ih =>
      intro X f
      rw [pow_succ', pow_succ', End.mul_def, End.mul_def, ← Category.assoc, ih, Category.assoc,
        RibbonCategory.twist_naturality, ← Category.assoc]
  have hrep : ∀ s : SimpleClass C, (End.of (RibbonCategory.twist s.rep).hom ^ m : End s.rep) =
      (twistScalar k s.rep ^ m) • 𝟙 s.rep := by
    intro s
    induction m with
    | zero => simp 
    | succ m ih =>
      rw [pow_succ', End.mul_def, ih, twist_eq_smul (k := k) s.rep]
      simp [smul_smul, pow_succ, mul_comm]
  rw [← (isSplittingFamily_simpleRep (k := k) (C := C)).sum_qdim_mul_trace_rightComp]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : Linear.rightComp k s.rep (End.of (RibbonCategory.twist Y).hom ^ m : End Y) =
      (twistScalar k s.rep ^ m) • LinearMap.id :=
    LinearMap.ext fun f => (nat m f).trans (by simp [hrep])
  rw [h, map_smul, LinearMap.trace_id, smul_eq_mul, multiplicity_eq_finrank_hom]
  ring

omit [IsAlgClosed k] [IsFusionCategory k C] [Finite (SimpleClass C)] in
/-- Powers of the twisted double braiding are powers of the twist of the tensor product, divided
by the twist of the absolutely simple factor. -/
theorem twistedMonodromy_pow (A X : C) [HasScalarEnd_o k A] (m : ℕ) :
    (twistedMonodromy A X ^ m : End (A ⊗ X)) =
      (twistScalar k A ^ m)⁻¹ • (End.of (RibbonCategory.twist (A ⊗ X)).hom ^ m : End (A ⊗ X)) := by
  have hθ : (RibbonCategory.twist (A ⊗ X)).hom = twistScalar k A • twistedMonodromy A X := by
    rw [RibbonCategory.twist_tensor, twistedMonodromy, twist_eq_smul (k := k) A, tensorHom_def,
      BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]
    simp
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : (End.of (RibbonCategory.twist (A ⊗ X)).hom ^ (m + 1) : End (A ⊗ X)) =
        twistScalar k A • ((End.of (RibbonCategory.twist (A ⊗ X)).hom ^ m : End (A ⊗ X)) ≫
          twistedMonodromy A X) := by
      rw [pow_succ', End.mul_def, ← Linear.comp_smul, ← hθ]
    rw [hs, pow_succ' (M := End (A ⊗ X)), End.mul_def, ih, Linear.smul_comp, smul_smul]
    congr 1
    have := twistScalar_ne_zero (k := k) A
    rw [pow_succ]
    field_simp

/-- The trace of the cyclic braid on `n + 1` copies of `X`, encircled by a simple object. -/
theorem endScalar_catTrace_cyclicBraid (i : SimpleClass C) (X : C) (n : ℕ) :
    endScalar k (catTrace (i.rep ◁ cyclicBraid X n ≫
        (β_ i.rep (X ⊗ tensorPow X n)).hom ≫ (β_ (X ⊗ tensorPow X n) i.rep).hom)) =
      ∑ j : SimpleClass C, (multiplicity k (i.rep ⊗ X) j : k) * qdim k j.rep *
        twistScalar k j.rep ^ (n + 1) * (twistScalar k i.rep ^ (n + 1))⁻¹ := by
  have h := catTrace_cyclicBraid_encircled i.rep X n (𝟙 _)
  rw [id_whiskerRight, Category.id_comp, Category.id_comp, Iso.inv_hom_id_assoc] at h
  rw [h, twistedMonodromy_pow (k := k), catTrace_smul, endScalar_smul,
    endScalar_catTrace_twist_pow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

end Canon
