import Canon.Other.Proofs.Category.Modular.CentralCharge
import Canon.Other.Proofs.Lemmas.Category.Braided.Trace
import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing

/-!
# Braided functors between categories with positive dimensions

A braided linear functor between pre-modular categories with positive dimensions preserves
dimensions, and the simple summands of the image of a simple object have its twist. If every
object of the target is a retract of an image, the formal regular object goes to a multiple of the
regular object, so the Gauss sum and the global dimension are multiplied by the same number.
-/

open CategoryTheory MonoidalCategory Limits ExactPairing
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ u₁ u₂

section Multiplicity

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [IsSemisimpleCategory C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [∀ X : D, IsArtinianObject X]
  [∀ X : D, IsNoetherianObject X] [∀ X : C, IsArtinianObject X]
  [∀ X : C, IsNoetherianObject X] [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

omit [Field k] [IsAlgClosed k] [Finite (SimpleClass C)] in
/-- The multiplicities of the image of an object under an additive functor out of a semisimple
category are the sums of those of the images of its simple summands. -/
theorem multiplicity_map [Fintype (SimpleClass C)] (F : C ⥤ D) [F.Additive] (X : C)
    (t : SimpleClass D) :
    multiplicity k (F.obj X) t =
      ∑ s : SimpleClass C, multiplicity k X s * multiplicity k (F.obj s.rep) t := by
  classical
  obtain ⟨n, f, hf, ⟨e⟩⟩ := exists_iso_biproduct X
  rw [multiplicity_congr k (F.mapIso e ≪≫ F.mapBiproduct f), multiplicity_biproduct,
    ← Finset.sum_fiberwise Finset.univ (fun i => SimpleClass.mk (f i))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [multiplicity_eq_card k e, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← (Finset.mem_filter.1 hi).2, multiplicity_congr k (F.mapIso (SimpleClass.rep_mk (f i)).some)]
  rfl

end Multiplicity

section Image

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D] [Finite (SimpleClass D)]
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ]

omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  [IsFusionCategory ℂ C] [Finite (SimpleClass C)] [Abelian D] [Linear ℂ D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
  [IsFusionCategory ℂ D] [Finite (SimpleClass D)] [F.Additive] [F.Linear ℂ] in
/-- A braided functor preserves closures by braidings. -/
theorem map_braidedClosure (X X' : C) [ExactPairing X X'] (f : X ⟶ X) :
    letI := mapExactPairing F X X'
    braidedClosure (F.obj X) (F.obj X') (F.map f) =
      ε F ≫ F.map (braidedClosure X X' f) ≫ η F := by
  let := mapExactPairing F X X'
  have hb : (β_ (F.obj X') (F.obj X)).inv ≫ μ F X' X =
      μ F X X' ≫ F.map (β_ X' X).inv := by
    rw [Iso.inv_comp_eq]
    have h := Functor.map_braiding F X' X
    rw [← cancel_mono (F.map (β_ X' X).hom)]
    simp only [Category.assoc]
    rw [← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id, h,
      Functor.Monoidal.μ_δ_assoc]
  rw [braidedClosure]
  change (ε F ≫ F.map _ ≫ δ F _ _) ≫ F.map _ ▷ _ ≫ _ ≫ μ F _ _ ≫ F.map _ ≫ η F = _
  simp only [Category.assoc]
  rw [reassoc_of% hb, ← Functor.Monoidal.map_whiskerRight_assoc, ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← F.map_comp_assoc]
  simp [braidedClosure]

omit [Finite (SimpleClass C)] [Finite (SimpleClass D)] [F.Additive] in
/-- The traces of the twists of the image of an object and of the object agree. -/
theorem endScalar_catTrace_twist_map (X : C) :
    endScalar ℂ (catTrace (RibbonCategory.twist (F.obj X)).hom) =
      endScalar ℂ (catTrace (RibbonCategory.twist X).hom) := by
  have hC : catTrace (RibbonCategory.twist X).hom = braidedTrace (𝟙 X) := by
    rw [IsSpherical.trace_eq, RibbonCategory.rightCatTrace_eq, Iso.inv_hom_id]; rfl
  have hD : catTrace (RibbonCategory.twist (F.obj X)).hom = braidedTrace (𝟙 (F.obj X)) := by
    rw [IsSpherical.trace_eq, RibbonCategory.rightCatTrace_eq, Iso.inv_hom_id]; rfl
  let := mapExactPairing F X (Xᘁ : C)
  rw [hC, hD, endScalar_eq_iff, braidedTrace_eq_closure (F.obj (Xᘁ : C)), ← F.map_id,
    map_braidedClosure]
  conv_lhs => rw [← endScalar_smul_id (k := ℂ) (braidedClosure X (Xᘁ : C) (𝟙 X))]
  rw [F.map_smul, F.map_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Functor.Monoidal.ε_η]
  rfl

variable (hC : HasPositiveDimensions C) (hD : HasPositiveDimensions D)

/-- The weight of a class of the target in the image of the formal regular object of the source:
the sum of the dimensions times the multiplicities of the class in the images. -/
noncomputable abbrev imageWeight (y : SimpleClass D) : ℝ :=
  ∑ s : SimpleClass C, (qdim ℂ s.rep).re * (multiplicity ℂ (F.obj s.rep) y : ℝ)

include hC

omit [F.Braided] [F.Additive] [F.Linear ℂ] [Finite (SimpleClass C)] in
/-- The dimension of a simple object is its real part, which is positive. -/
theorem qdim_re (s : SimpleClass C) :
    0 < (qdim ℂ s.rep).re ∧ qdim ℂ s.rep = ((qdim ℂ s.rep).re : ℂ) := by
  obtain ⟨r, hr, he⟩ := hC.exists_qdim_eq s.rep
  simp [he, hr]

omit [F.Linear ℂ] [RibbonCategory D] in
/-- The weights form an eigenvector for tensoring with images. -/
theorem sum_imageWeight_mul (t : SimpleClass C) (z : SimpleClass D) :
    ∑ y : SimpleClass D, imageWeight F y * (multiplicity ℂ (y.rep ⊗ F.obj t.rep) z : ℝ) =
      (qdim ℂ t.rep).re * imageWeight F z := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  calc _ = ∑ s : SimpleClass C, (qdim ℂ s.rep).re *
        (multiplicity ℂ (F.obj (s.rep ⊗ t.rep)) z : ℝ) := by
        simp only [imageWeight, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← multiplicity_congr ℂ (Functor.Monoidal.μIso F s.rep t.rep),
          show F.obj s.rep ⊗ F.obj t.rep = (tensorRight (F.obj t.rep)).obj (F.obj s.rep) from rfl,
          multiplicity_map (k := ℂ) (tensorRight (F.obj t.rep))]
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by simp [mul_assoc]
    _ = _ := by
        simp only [multiplicity_map (k := ℂ) F (_ ⊗ _)]
        push_cast
        simp only [imageWeight, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← mul_assoc, ← Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _), ← Finset.sum_mul]
        congr 1
        have h := congrArg Complex.re (sum_qdim_mul_multiplicity (k := ℂ) t.rep u)
        simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_im, mul_zero, sub_zero,
          Complex.natCast_re] at h
        rw [h, (qdim_re hC t).2, (qdim_re hC u).2]
        simp [mul_comm]

include hD

omit [F.Linear ℂ] in
/-- A braided functor between categories with positive dimensions preserves dimensions. -/
theorem qdim_map (t : SimpleClass C) : qdim ℂ (F.obj t.rep) = qdim ℂ t.rep := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  set S : ℝ := ∑ y : SimpleClass D, imageWeight F y * (qdim ℂ y.rep).re
  have hS : 0 < S := by
    refine Finset.sum_pos' (fun y _ => mul_nonneg (Finset.sum_nonneg fun s _ =>
      mul_nonneg (qdim_re hC s).1.le (Nat.cast_nonneg _)) (qdim_re hD y).1.le)
      ⟨unitClass ℂ D, Finset.mem_univ _, mul_pos ?_ (qdim_re hD _).1⟩
    refine Finset.sum_pos' (fun s _ => mul_nonneg (qdim_re hC s).1.le (Nat.cast_nonneg _))
      ⟨unitClass ℂ C, Finset.mem_univ _, mul_pos (qdim_re hC _).1 ?_⟩
    have := simple_unit ℂ (C := C)
    have := simple_unit ℂ (C := D)
    rw [multiplicity_congr ℂ (F.mapIso (nonempty_unitClass_iso (k := ℂ)).some ≪≫
      (Functor.Monoidal.εIso F).symm), multiplicity_simple, if_pos (by rfl)]
    simp
  have h : (qdim ℂ (F.obj t.rep)) * (S : ℂ) = qdim ℂ t.rep * (S : ℂ) := by
    have hz : ∀ z, qdim ℂ z.rep * ((∑ y : SimpleClass D, imageWeight F y *
        (multiplicity ℂ (y.rep ⊗ F.obj t.rep) z : ℝ) : ℝ) : ℂ) =
        qdim ℂ z.rep * (((qdim ℂ t.rep).re * imageWeight F z : ℝ) : ℂ) := fun z => by
      rw [sum_imageWeight_mul F hC t z]
    calc qdim ℂ (F.obj t.rep) * (S : ℂ)
        = ∑ y : SimpleClass D, (imageWeight F y : ℂ) * qdim ℂ (y.rep ⊗ F.obj t.rep) := by
          simp only [S]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [qdim_tensor, ← (qdim_re hD y).2]
          ring
      _ = ∑ z : SimpleClass D, qdim ℂ z.rep * ((∑ y : SimpleClass D, imageWeight F y *
            (multiplicity ℂ (y.rep ⊗ F.obj t.rep) z : ℝ) : ℝ) : ℂ) := by
          simp only [qdim_eq_sum_multiplicity (k := ℂ) (_ ⊗ F.obj t.rep)]
          push_cast
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          rw [Finset.sum_congr rfl fun z _ => hz z]
          simp only [S]
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← (qdim_re hC t).2, ← (qdim_re hD z).2]
          ring
  exact mul_right_cancel₀ (by exact_mod_cast hS.ne') h

/-- A simple summand of the image of a simple object has the twist of that object. -/
theorem twistScalar_eq_of_multiplicity_ne_zero (s : SimpleClass C) (y : SimpleClass D)
    (h : multiplicity ℂ (F.obj s.rep) y ≠ 0) :
    twistScalar ℂ y.rep = twistScalar ℂ s.rep := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  set θ := twistScalar ℂ s.rep with hθdef
  have hθ : ‖θ‖ = 1 := (isOfFinOrder_twistScalar s).norm_eq_one
  have htr := (endScalar_catTrace_twist_map F s.rep).symm.trans
    (endScalar_catTrace_twist_eq_sum_multiplicity (F.obj s.rep))
  rw [endScalar_catTrace_twist, ← qdim_map F hC hD s, qdim_eq_sum_multiplicity, Finset.mul_sum,
    ← hθdef] at htr
  have h0 : ∑ z : SimpleClass D, (multiplicity ℂ (F.obj s.rep) z : ℝ) * (qdim ℂ z.rep).re *
      ‖twistScalar ℂ z.rep - θ‖ ^ 2 = 0 := by
    have hsum : ∑ z : SimpleClass D, (starRingEnd ℂ θ) *
        ((multiplicity ℂ (F.obj s.rep) z : ℂ) *
          ((twistScalar ℂ z.rep - θ) * qdim ℂ z.rep)) = 0 := by
      rw [← Finset.mul_sum]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      rw [← htr, ← mul_sub]
      simp only [mul_left_comm θ, sub_self, mul_zero]
    have h := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← mul_zero (-2 : ℝ), ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz : ‖twistScalar ℂ z.rep‖ = 1 := (isOfFinOrder_twistScalar z).norm_eq_one
    rw [Complex.sq_norm, Complex.normSq_sub]
    rw [(qdim_re hD z).2]
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.normSq_eq_norm_sq, hz, hθ]
    have h1 : θ.re * θ.re + θ.im * θ.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hθ, one_pow]
    linear_combination (-2 * (multiplicity ℂ (F.obj s.rep) z : ℝ) * (qdim ℂ z.rep).re) * h1
  have := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (qdim_re hD z).1.le) (sq_nonneg _)).1 h0 y (Finset.mem_univ y)
  rcases mul_eq_zero.1 this with h' | h'
  · rcases mul_eq_zero.1 h' with h'' | h''
    · exact absurd (Nat.cast_eq_zero.1 h'') h
    · exact absurd h'' (qdim_re hD y).1.ne'
  · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h'))

variable (hgen : ∀ Y : D, ∃ X, Nonempty (Retract Y (F.obj X)))

include hgen

omit [F.Linear ℂ] in
/-- The weights are a multiple of the dimensions if the images generate. -/
theorem imageWeight_eq (y : SimpleClass D) :
    imageWeight F y = imageWeight F (unitClass ℂ D) * (qdim ℂ y.rep).re := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  obtain ⟨z₀, -, hz₀⟩ := Finset.exists_min_image (Finset.univ : Finset (SimpleClass D))
    (fun z => imageWeight F z / (qdim ℂ z.rep).re) ⟨y, Finset.mem_univ y⟩
  set c := imageWeight F z₀ / (qdim ℂ z₀.rep).re with hc
  have hnn : ∀ z, 0 ≤ imageWeight F z - c * (qdim ℂ z.rep).re := fun z =>
    sub_nonneg.2 ((le_div_iff₀ (qdim_re hD z).1).1 (hz₀ z (Finset.mem_univ z)))
  suffices h : ∀ z, imageWeight F z = c * (qdim ℂ z.rep).re by
    have := simple_unit ℂ (C := D)
    rw [h y, h (unitClass ℂ D), qdim_unitClass]
    simp
  intro z
  -- some image takes the class `z` to `z₀`
  have hW : ∃ w : SimpleClass D, 0 < multiplicity ℂ (z.rep ⊗ w.rep) z₀ := by
    by_contra hne
    push Not at hne
    have h := sum_qdim_mul_multiplicity (k := ℂ) z.rep z₀
    rw [Finset.sum_eq_zero fun w _ => by
      rw [multiplicity_congr ℂ (β_ w.rep z.rep), Nat.le_zero.1 (hne w)]; simp] at h
    exact mul_ne_zero (qdim_simple_ne_zero _) (qdim_simple_ne_zero _) h.symm
  obtain ⟨w, hw⟩ := hW
  obtain ⟨X, ⟨r⟩⟩ := hgen w.rep
  have hX : 0 < multiplicity ℂ (F.obj X) w := by
    rw [multiplicity_eq_finrank_hom, Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨r.i, fun h => id_nonzero w.rep (by rw [← r.retract, h, zero_comp])⟩
  rw [multiplicity_map (k := ℂ) F X] at hX
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hX.ne'
  have hpos : 0 < multiplicity ℂ (z.rep ⊗ F.obj t.rep) z₀ := by
    rw [show z.rep ⊗ F.obj t.rep = (tensorLeft z.rep).obj (F.obj t.rep) from rfl,
      multiplicity_map (k := ℂ) (tensorLeft z.rep)]
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero (right_ne_zero_of_mul ht)) hw)
      (Finset.single_le_sum (f := fun u => multiplicity ℂ (F.obj t.rep) u *
        multiplicity ℂ ((tensorLeft z.rep).obj u.rep) z₀) (fun u _ => Nat.zero_le _)
        (Finset.mem_univ w))
  have hd : ∑ u : SimpleClass D, (qdim ℂ u.rep).re *
      (multiplicity ℂ (u.rep ⊗ F.obj t.rep) z₀ : ℝ) =
        (qdim ℂ t.rep).re * (qdim ℂ z₀.rep).re := by
    have h := congrArg Complex.re (sum_qdim_mul_multiplicity (k := ℂ) (F.obj t.rep) z₀)
    rw [qdim_map F hC hD, (qdim_re hC t).2, (qdim_re hD z₀).2] at h
    simpa [Complex.re_sum, mul_comm] using h
  have hsum : ∑ u : SimpleClass D, (imageWeight F u - c * (qdim ℂ u.rep).re) *
      (multiplicity ℂ (u.rep ⊗ F.obj t.rep) z₀ : ℝ) = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, sum_imageWeight_mul F hC, mul_assoc,
      ← Finset.mul_sum, hd]
    rw [hc]
    field_simp [(qdim_re hD z₀).1.ne']
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ =>
    mul_nonneg (hnn u) (Nat.cast_nonneg _)).1 hsum z (Finset.mem_univ z)
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (Nat.cast_ne_zero.2 hpos.ne'))

/-- The Gauss sum and the dimension of the source are those of the target times the weight of
the unit, if the images generate. -/
theorem gaussSum_and_sphericalDim_of_generating :
    gaussSum ℂ C = (imageWeight F (unitClass ℂ D) : ℂ) * gaussSum ℂ D ∧
      sphericalDim ℂ C = (imageWeight F (unitClass ℂ D) : ℂ) * sphericalDim ℂ D := by
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := D)
  have key : ∀ (a : SimpleClass C → ℂ) (b : SimpleClass D → ℂ),
      (∀ s y, multiplicity ℂ (F.obj s.rep) y ≠ 0 → b y = a s) →
      ∑ s : SimpleClass C, a s * qdim ℂ s.rep ^ 2 =
        (imageWeight F (unitClass ℂ D) : ℂ) * ∑ y : SimpleClass D, b y * qdim ℂ y.rep ^ 2 := by
    intro a b hab
    calc ∑ s : SimpleClass C, a s * qdim ℂ s.rep ^ 2
        = ∑ s : SimpleClass C, ∑ y : SimpleClass D, b y * qdim ℂ y.rep *
            (qdim ℂ s.rep * (multiplicity ℂ (F.obj s.rep) y : ℂ)) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [sq, ← mul_assoc]
          conv_lhs => arg 2; rw [← qdim_map F hC hD s, qdim_eq_sum_multiplicity]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : multiplicity ℂ (F.obj s.rep) y = 0
          · simp [h]
          · rw [hab s y h]; ring
      _ = ∑ y : SimpleClass D, b y * qdim ℂ y.rep * (imageWeight F y : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [imageWeight]
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← (qdim_re hC s).2]
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [imageWeight_eq F hC hD hgen y]
          push_cast
          rw [← (qdim_re hD y).2]
          ring
  refine ⟨key _ _ fun s y => twistScalar_eq_of_multiplicity_ne_zero F hC hD s y, ?_⟩
  simpa only [sphericalDim, one_mul] using key (fun _ => 1) (fun _ => 1) fun _ _ _ => rfl

end Image

end Canon
