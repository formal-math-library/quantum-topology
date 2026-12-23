import Canon.Other.Proofs.Lemmas.Category.Fusion.Embedding
import Canon.Other.Proofs.Lemmas.Category.Fusion.EquivalenceFPDim
import Canon.Other.Proofs.Lemmas.Category.Modular.Characters
import Canon.Other.Proofs.Lemmas.Category.Modular.Transparency
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.Category.MuegerCentre

/-!
# Two mutually centralizing embeddings bound the rank of a modular category

Let a ribbon fusion category `C` sit in a modular category `M`, whose dimension is the square of
that of `C`, in two ways whose images centralize each other and share only transparent objects.
The rows of the S-matrix, restricted to the classes `S` occurring in the products of the two
images, pair to zero unless two classes differ by a shared object, and the pairing of a class with
its dual is positive in every complex embedding. So there are at most as many pairwise unrelated
classes as there are classes in `S`, and the rank of `M` is bounded by the rank of `C` and the
Frobenius–Perron dimensions of its transparent simple objects.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v v' u u'

section Multiplicity

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

omit [IsAlgClosed k] in
/-- The dimension of an object is the sum of those of its constituents, with multiplicities. -/
theorem fpDim_eq_sum_multiplicity [Fintype (SimpleClass C)] (A : C) :
    fpDim k A = ∑ s, (multiplicity k A s : ℝ) * fpDim k s.rep := by
  rw [fpDim, BasedRing.fpDim_eq_sum]
  refine Finset.sum_congr (by ext; simp) fun s _ => ?_
  rw [GrothendieckRing.repr_classOf, fpDim, GrothendieckRing.classOf_rep, Int.cast_natCast]

/-- A multiplicity times the dimension of the constituent is at most the dimension. -/
theorem multiplicity_mul_fpDim_le (A : C) (s : SimpleClass C) :
    (multiplicity k A s : ℝ) * fpDim k s.rep ≤ fpDim k A := by
  have := IsMultifusionCategory.finite_simpleClass (C := C) k
  let := Fintype.ofFinite (SimpleClass C)
  rw [fpDim_eq_sum_multiplicity k A]
  exact Finset.single_le_sum (f := fun t => (multiplicity k A t : ℝ) * fpDim k t.rep)
    (fun t _ => mul_nonneg (Nat.cast_nonneg _)
      (zero_le_one.trans (one_le_fpDim_of_simple k t.rep))) (Finset.mem_univ s)

variable [BraidedCategory C]

/-- The sum of the squared multiplicities in a product of two simple objects is the sum over the
classes of the products of those in the two products with the duals. -/
theorem sum_multiplicity_sq_tensor [Fintype (SimpleClass C)] (U V : SimpleClass C) :
    ∑ z, multiplicity k (U.rep ⊗ V.rep) z ^ 2 =
      ∑ W, multiplicity k ((GrothendieckRing.dualClass k U).rep ⊗ U.rep) W *
        multiplicity k ((GrothendieckRing.dualClass k V).rep ⊗ V.rep) W := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  set U' := GrothendieckRing.dualClass k U
  calc ∑ z, multiplicity k (U.rep ⊗ V.rep) z ^ 2
      = ∑ z, multiplicity k (U.rep ⊗ V.rep) z *
          multiplicity k ((tensorLeft U'.rep).obj z.rep) V :=
        Finset.sum_congr rfl fun z _ => by
          rw [sq, show (tensorLeft U'.rep).obj z.rep = U'.rep ⊗ z.rep from rfl,
            multiplicity_dualClass_tensor U z V]
    _ = multiplicity k ((tensorLeft U'.rep).obj (U.rep ⊗ V.rep)) V :=
        (multiplicity_map (k := k) (tensorLeft U'.rep) _ V).symm
    _ = multiplicity k ((tensorRight V.rep).obj (U'.rep ⊗ U.rep)) V :=
        congrFun (multiplicity_congr k (α_ U'.rep U.rep V.rep).symm) V
    _ = _ := by
        rw [multiplicity_map (k := k) (tensorRight V.rep) _ V]
        refine Finset.sum_congr rfl fun W _ => ?_
        rw [show (tensorRight V.rep).obj W.rep = W.rep ⊗ V.rep from rfl,
          congrFun (multiplicity_congr k (β_ W.rep V.rep)) V,
          multiplicity_dualClass_tensor V V W]

end Multiplicity

section Positive

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)]

/-- The products of the entries of a row of the S-matrix with those of the dual row do not sum to
zero over a set of classes at one of which the row does not vanish. -/
theorem sum_sMatrix_mul_sMatrix_dualClass_ne_zero (X : SimpleClass C) {S : Finset (SimpleClass C)}
    {Z₀ : SimpleClass C} (hmem : Z₀ ∈ S) (h0 : sMatrix k C X Z₀ ≠ 0) :
    ∑ Z ∈ S, sMatrix k C X Z * sMatrix k C (GrothendieckRing.dualClass k X) Z ≠ 0 := by
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ k) := algebraicClosure.isAlgebraic ℚ k
  obtain ⟨φ⟩ : Nonempty (algebraicClosure ℚ k →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
  have hm : ∀ X Y : SimpleClass C, sMatrix k C X Y ∈ algebraicClosure ℚ k := fun X Y => by
    obtain ⟨p, hp, hp0⟩ := isIntegral_sMatrix (k := k) X Y
    exact mem_algebraicClosure_iff.2 (IsIntegral.tower_top (R := ℤ) ⟨p, hp, hp0⟩).isAlgebraic
  let s : SimpleClass C → SimpleClass C → algebraicClosure ℚ k :=
    fun X Y => ⟨sMatrix k C X Y, hm X Y⟩
  have key : ∀ Z, φ (s X Z * s (GrothendieckRing.dualClass k X) Z) =
      (Complex.normSq (φ (s X Z)) : ℂ) := fun Z => by
    have hc := map_sMatrix_conj (k := k) (algebraicClosure ℚ k).val.toRingHom φ.toRingHom s
      (fun _ _ => rfl) Z X
    rw [show s Z X = s X Z from Subtype.ext (sMatrix_comm Z X),
      show s Z (GrothendieckRing.dualClass k X) = s (GrothendieckRing.dualClass k X) Z from
        Subtype.ext (sMatrix_comm Z _)] at hc
    rw [map_mul, ← Complex.mul_conj]
    exact congrArg _ hc.symm
  intro h
  have h' : (∑ Z ∈ S, s X Z * s (GrothendieckRing.dualClass k X) Z) = 0 := by
    refine Subtype.ext ?_
    push_cast
    exact h
  have h'' := congrArg φ h'
  rw [map_sum, Finset.sum_congr rfl fun Z _ => key Z, map_zero, ← Complex.ofReal_sum,
    Complex.ofReal_eq_zero, Finset.sum_eq_zero_iff_of_nonneg fun Z _ => Complex.normSq_nonneg _]
    at h''
  have h3 := h'' Z₀ hmem
  rw [Complex.normSq_eq_zero, map_eq_zero] at h3
  exact h0 (congrArg Subtype.val h3)

/-- The squared dimensions of a non-empty set of classes do not sum to zero. -/
theorem sum_qdim_sq_ne_zero {S : Finset (SimpleClass C)} (hS : S.Nonempty) :
    ∑ Z ∈ S, qdim k Z.rep ^ 2 ≠ 0 := by
  obtain ⟨Z₀, hZ₀⟩ := hS
  have h := sum_sMatrix_mul_sMatrix_dualClass_ne_zero (k := k) (unitClass k C) hZ₀
    (by rw [sMatrix_unitClass_left]; exact qdim_simple_ne_zero _)
  have hd : GrothendieckRing.dualClass k (unitClass k C) = unitClass k C := by
    have h' := multiplicity_unitClass (k := k) (unitClass k C) (unitClass k C)
    rw [multiplicity_congr k (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ
        (nonempty_unitClass_iso (k := k)).some) ≪≫ λ_ (𝟙_ C) ≪≫
          (nonempty_unitClass_iso (k := k)).some.symm), multiplicity_simple] at h'
    by_contra hne
    simp [hne] at h'
  simpa only [hd, sMatrix_unitClass_left, ← sq] using h

omit [CharZero k] [RibbonCategory C] in
/-- A function on the classes following the fusion rules is orthogonal to every other one which
is the same at dual classes. -/
theorem sum_mul_eq_zero_of_mul_eq_sum (χ g : SimpleClass C → k)
    (hχ : ∀ Z Y : SimpleClass C,
      χ Z * χ Y = ∑ W, (multiplicity k (Z.rep ⊗ Y.rep) W : k) * χ W)
    (hdual : ∀ Y, χ (GrothendieckRing.dualClass k Y) = χ Y)
    (hmul : ∀ Z Y : SimpleClass C,
      g Z * g Y = ∑ W, (multiplicity k (Z.rep ⊗ Y.rep) W : k) * g W)
    (h : ∃ Z, g Z ≠ χ Z) :
    ∑ Y, χ Y * g Y = 0 := by
  obtain ⟨Z, hZ⟩ := h
  set D := GrothendieckRing.dualClass k (C := C)
  have hD : Function.Involutive D := GrothendieckRing.dualClass_dualClass k
  have key : g Z * ∑ Y, χ Y * g Y = χ Z * ∑ Y, χ Y * g Y := by
    calc g Z * ∑ Y, χ Y * g Y
        = ∑ Y : SimpleClass C, ∑ W : SimpleClass C,
            χ Y * ((multiplicity k (Z.rep ⊗ Y.rep) W : k) * g W) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Y _ => by rw [← Finset.mul_sum, ← hmul]; ring
      _ = ∑ W, g W * ∑ Y : SimpleClass C,
            (multiplicity k (Z.rep ⊗ (D W).rep) (D Y) : k) * χ (D Y) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [multiplicity_rotate, hdual]
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => ?_
          have e := Equiv.sum_comp hD.toPerm fun Y : SimpleClass C =>
            (multiplicity k (Z.rep ⊗ (D W).rep) Y : k) * χ Y
          simp only [Function.Involutive.coe_toPerm] at e
          rw [e, ← hχ, hdual]
          ring
  exact (mul_eq_mul_right_iff.1 key).resolve_left hZ

end Positive

section Embeddings

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {M : Type u'} [Category.{v'} M] [Abelian M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [RigidCategory M]
  [BraidedCategory M] [RibbonCategory M] [IsFusionCategory k M] [Finite (SimpleClass M)]
  (F G : C ⥤ M) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

omit [RibbonCategory C] [BraidedCategory C] in
/-- The fusion rules of the source for the entries of a row at the images. -/
theorem sMatrix_mul_simpleImage (w : SimpleClass M) (Z Y : SimpleClass C) :
    sMatrix k M w (simpleImage k F Z) * sMatrix k M w (simpleImage k F Y) =
      qdim k w.rep * ∑ W, (multiplicity k (Z.rep ⊗ Y.rep) W : k) *
        sMatrix k M w (simpleImage k F W) := by
  rw [sMatrix_mul_eq_sum, ← sum_multiplicity_obj (k := k) F (Z.rep ⊗ Y.rep)
    fun t => sMatrix k M w t]
  congr 1
  refine Finset.sum_congr (by ext; simp) fun t _ => ?_
  rw [multiplicity_congr k (((nonempty_simpleImage_rep_iso (k := k) F Z).some ⊗ᵢ
      (nonempty_simpleImage_rep_iso (k := k) F Y).some) ≪≫
    Functor.Monoidal.μIso F Z.rep Y.rep)]

variable (hqF : ∀ X : C, qdim k (F.obj X) = qdim k X)

omit [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful] [Finite (SimpleClass C)]
  [Finite (SimpleClass M)] [F.Monoidal] [F.Additive] in
include hqF in
/-- The dimension of the image of a class. -/
theorem qdim_simpleImage (Z : SimpleClass C) :
    qdim k (simpleImage k F Z).rep = qdim k Z.rep := by
  rw [qdim_congr (nonempty_simpleImage_rep_iso (k := k) F Z).some, hqF]

open scoped Classical in
/-- The dimensions of the source pair to its dimension with a row proportional to them on the
images, and to zero with any other row. -/
theorem sum_qdim_mul_sMatrix_simpleImage [CharZero k] (w : SimpleClass M) :
    ∑ Y, qdim k Y.rep * sMatrix k M w (simpleImage k F Y) =
      if ∀ Z, sMatrix k M w (simpleImage k F Z) = qdim k w.rep * qdim k Z.rep
        then qdim k w.rep * globalDim k C else 0 := by
  split_ifs with h
  · rw [globalDim_eq_sum_qdim_sq, Finset.mul_sum]
    exact Finset.sum_congr (by ext; simp) fun Y _ => by rw [h]; ring
  · have hw : qdim k w.rep ≠ 0 := qdim_simple_ne_zero w.rep
    push Not at h
    obtain ⟨Z, hZ⟩ := h
    have key := sum_mul_eq_zero_of_mul_eq_sum (k := k) (fun Y => qdim k Y.rep)
      (fun Y => sMatrix k M w (simpleImage k F Y) / qdim k w.rep) qdim_mul_eq_sum
      (fun Y => qdim_dualClass Y) (fun Z Y => ?_)
      ⟨Z, fun he => hZ (by rw [← he, mul_div_cancel₀ _ hw])⟩
    · calc ∑ Y, qdim k Y.rep * sMatrix k M w (simpleImage k F Y)
          = qdim k w.rep *
            ∑ Y, qdim k Y.rep * (sMatrix k M w (simpleImage k F Y) / qdim k w.rep) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Y _ => by field_simp
        _ = 0 := by rw [← mul_zero (qdim k w.rep), ← key]
    · rw [div_mul_div_comm, sMatrix_mul_simpleImage F, mul_div_mul_left _ _ hw, Finset.sum_div]
      exact Finset.sum_congr (by ext; simp) fun W _ => by rw [mul_div_assoc]

variable [CharZero k] (hqG : ∀ X : C, qdim k (G.obj X) = qdim k X)
  (hS : IsUnit (sMatrix k M)) (hdim : globalDim k M = globalDim k C ^ 2)
  (hcen : ∀ X Y : C, Centralizes (F.obj X) (G.obj Y))
  (hFG : ∀ X Y : SimpleClass C, Nonempty (F.obj X.rep ≅ G.obj Y.rep) →
    X = Y ∧ muegerCentre C X.rep)

open scoped Classical in
/-- The classes of the source with the same image under the two functors. -/
noncomputable abbrev sharedClasses : Finset (SimpleClass C) :=
  Finset.univ.filter fun e => simpleImage k F e = simpleImage k G e

open scoped Classical in
/-- The classes of the target that occur in products of the two images. -/
noncomputable abbrev productClasses : Finset (SimpleClass M) :=
  Finset.univ.filter fun z => ∃ X Y : SimpleClass C,
    multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z ≠ 0

omit [BraidedCategory C] [RibbonCategory C] [RibbonCategory M] [F.Monoidal] [F.Additive]
  [G.Monoidal] [G.Additive] [CharZero k] in
include hcen in
/-- A shared class centralizes the constituents of the products of the two images. -/
theorem centralizes_of_shared {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G)
    {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    Centralizes (simpleImage k F e).rep z.rep := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨X, Y, hXY⟩ := hz
  have hX : Centralizes (simpleImage k F e).rep (simpleImage k F X).rep := by
    rw [he]
    exact (((hcen X.rep e.rep).of_iso_right (nonempty_simpleImage_rep_iso (k := k) G e).some.symm)
      |>.symm).of_iso_right (nonempty_simpleImage_rep_iso (k := k) F X).some.symm
  have hY : Centralizes (simpleImage k F e).rep (simpleImage k G Y).rep :=
    ((hcen e.rep Y.rep).of_iso_left (nonempty_simpleImage_rep_iso (k := k) F e).some.symm)
      |>.of_iso_right (nonempty_simpleImage_rep_iso (k := k) G Y).some.symm
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := M)
  rw [multiplicity_eq_finrank_hom] at hXY
  obtain ⟨i, hi⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero hXY)
  have := mono_of_nonzero_from_simple hi
  obtain ⟨r, -⟩ := exists_retract_of_mono i
  exact (hX.tensor_right hY).of_retract_right r

omit [BraidedCategory C] [RibbonCategory C] [F.Monoidal] [F.Additive] [G.Monoidal] [G.Additive]
  [CharZero k] in
include hcen in
/-- At a constituent of a product of the images the row of a shared class is that of the
dimensions. -/
theorem sMatrix_shared_eq {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G)
    {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    sMatrix k M (GrothendieckRing.dualClass k z) (simpleImage k F e) =
      qdim k z.rep * qdim k (simpleImage k F e).rep := by
  obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k z _).1 rfl
  have h := ((centralizes_of_shared F G hcen he hz).exactPairing z.rep (z.repᘁ : M)).of_iso_right a
  rw [sMatrix_comm, sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h,
    qdim_dualClass, mul_comm]

omit [BraidedCategory C] [RibbonCategory C] [BraidedCategory M] [RibbonCategory M]
  [Finite (SimpleClass M)] [CharZero k] in
/-- Shared classes are closed under duality. -/
theorem dualClass_mem_sharedClasses {e : SimpleClass C} (he : e ∈ sharedClasses (k := k) F G) :
    GrothendieckRing.dualClass k e ∈ sharedClasses (k := k) F G := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rw [simpleImage_dualClass, simpleImage_dualClass, he]

/-- The weight of a class in the product of the two images of the regular object. -/
noncomputable abbrev productWeight (z : SimpleClass M) : k :=
  ∑ X, ∑ Y, qdim k X.rep * qdim k Y.rep *
    (multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z : k)

open scoped Classical in
/-- The classes on whose rows both images have their dimensions. -/
noncomputable abbrev centralClasses : Finset (SimpleClass M) :=
  Finset.univ.filter fun w =>
    (∀ Z, sMatrix k M w (simpleImage k F Z) = qdim k w.rep * qdim k Z.rep) ∧
      ∀ Z, sMatrix k M w (simpleImage k G Z) = qdim k w.rep * qdim k Z.rep

open scoped Classical in
/-- The pairing of the weights with a row. -/
theorem sum_productWeight_mul_sMatrix (w : SimpleClass M) :
    ∑ z, productWeight (k := k) F G z * sMatrix k M w z =
      if w ∈ centralClasses (k := k) F G then qdim k w.rep * globalDim k C ^ 2 else 0 := by
  have hw : qdim k w.rep ≠ 0 := qdim_simple_ne_zero w.rep
  refine mul_left_cancel₀ hw ?_
  calc qdim k w.rep * ∑ z, productWeight (k := k) F G z * sMatrix k M w z
      = ∑ X, ∑ Y, qdim k X.rep * qdim k Y.rep *
          (qdim k w.rep * ∑ z, (multiplicity k ((simpleImage k F X).rep ⊗
            (simpleImage k G Y).rep) z : k) * sMatrix k M w z) := by
        simp only [productWeight, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = (∑ X, qdim k X.rep * sMatrix k M w (simpleImage k F X)) *
          ∑ Y, qdim k Y.rep * sMatrix k M w (simpleImage k G Y) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
        rw [show qdim k w.rep * ∑ z, (multiplicity k ((simpleImage k F X).rep ⊗
            (simpleImage k G Y).rep) z : k) * sMatrix k M w z =
          sMatrix k M w (simpleImage k F X) * sMatrix k M w (simpleImage k G Y) from
          (sMatrix_mul_eq_sum w _ _).trans (by congr) |>.symm]
        ring
    _ = _ := by
        rw [sum_qdim_mul_sMatrix_simpleImage F, sum_qdim_mul_sMatrix_simpleImage G]
        simp only [centralClasses, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hF : ∀ Z, sMatrix k M w (simpleImage k F Z) = qdim k w.rep * qdim k Z.rep
        · by_cases hG : ∀ Z, sMatrix k M w (simpleImage k G Z) = qdim k w.rep * qdim k Z.rep
          · rw [if_pos hF, if_pos hG, if_pos ⟨hF, hG⟩]; ring
          · simp [hG]
        · simp [hF]

open scoped Classical in
include hS hdim in
/-- The weight at a dual class, by inverting the S-matrix. -/
theorem productWeight_dualClass (x : SimpleClass M) :
    productWeight (k := k) F G (GrothendieckRing.dualClass k x) =
      ∑ w ∈ centralClasses (k := k) F G, qdim k w.rep * sMatrix k M x w := by
  have hD : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  refine mul_left_cancel₀ (pow_ne_zero 2 hD) ?_
  calc globalDim k C ^ 2 * productWeight (k := k) F G (GrothendieckRing.dualClass k x)
      = ∑ z, productWeight (k := k) F G z *
          if GrothendieckRing.dualClass k x = z then globalDim k M else 0 := by
        rw [Finset.sum_congr rfl fun z _ => mul_ite _ _ _ _, hdim]
        simp [mul_comm]
    _ = ∑ w, sMatrix k M x w * ∑ z, productWeight (k := k) F G z * sMatrix k M w z := by
        simp only [← sphericalDim_eq_globalDim (C := M) (k := k),
          ← sum_sMatrix_mul_sMatrix hS, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr (by ext; simp) fun w _ =>
          Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [sum_productWeight_mul_sMatrix F G, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring

omit [F.Monoidal] [F.Additive] [G.Monoidal] [G.Additive] [CharZero k] in
include hqF hqG hcen in
/-- The image of a shared class is central. -/
theorem simpleImage_mem_centralClasses {e : SimpleClass C}
    (he : e ∈ sharedClasses (k := k) F G) :
    simpleImage k F e ∈ centralClasses (k := k) F G := by
  classical
  simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [centralClasses, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · have h := ((hcen Z.rep e.rep).of_iso_left (nonempty_simpleImage_rep_iso (k := k) F Z).some.symm)
      |>.of_iso_right (nonempty_simpleImage_rep_iso (k := k) G e).some.symm
    rw [he, sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h.symm,
      qdim_simpleImage F hqF]
  · have h := ((hcen e.rep Z.rep).of_iso_left (nonempty_simpleImage_rep_iso (k := k) F e).some.symm)
      |>.of_iso_right (nonempty_simpleImage_rep_iso (k := k) G Z).some.symm
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) h, qdim_simpleImage G hqG]

include hqF hqG hS hdim hcen hFG in
/-- Only images of shared classes are central. -/
theorem centralClasses_eq [DecidableEq (SimpleClass M)] :
    centralClasses (k := k) F G = (sharedClasses (k := k) F G).image (simpleImage k F) := by
  classical
  have hsub : (sharedClasses (k := k) F G).image (simpleImage k F) ⊆
      centralClasses (k := k) F G :=
    Finset.image_subset_iff.2 fun e he => simpleImage_mem_centralClasses F G hqF hqG hcen he
  have hunit : GrothendieckRing.dualClass k (unitClass k M) = unitClass k M := by
    rw [← simpleImage_unitClass (k := k) F, ← simpleImage_dualClass]
    congr 1
    by_contra hne
    have h := multiplicity_unitClass (k := k) (unitClass k C) (unitClass k C)
    rw [multiplicity_congr k (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ
        (nonempty_unitClass_iso (k := k)).some) ≪≫ λ_ (𝟙_ C) ≪≫
          (nonempty_unitClass_iso (k := k)).some.symm), multiplicity_simple] at h
    simp [hne] at h
  have hweight : productWeight (k := k) F G (unitClass k M) =
      ∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2 := by
    simp only [productWeight, multiplicity_unitClass, ← simpleImage_dualClass]
    have hiff : ∀ X Y, simpleImage k F (GrothendieckRing.dualClass k X) = simpleImage k G Y ↔
        Y = GrothendieckRing.dualClass k X ∧
          GrothendieckRing.dualClass k X ∈ sharedClasses (k := k) F G := fun X Y => by
      refine ⟨fun h => ?_, fun ⟨h, h'⟩ => by
        simp only [sharedClasses, Finset.mem_filter] at h'; rw [h, h'.2]⟩
      obtain ⟨hXY, -⟩ := hFG _ Y ⟨(nonempty_simpleImage_rep_iso (k := k) F _).some.symm ≪≫
        eqToIso (congrArg SimpleClass.rep h) ≪≫ (nonempty_simpleImage_rep_iso (k := k) G Y).some⟩
      refine ⟨hXY.symm, ?_⟩
      simp only [sharedClasses, Finset.mem_filter, Finset.mem_univ, true_and]
      conv_rhs => rw [hXY]
      exact h
    simp only [hiff, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero,
      ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hD : Function.Involutive (GrothendieckRing.dualClass k (C := C)) :=
      GrothendieckRing.dualClass_dualClass k
    rw [← Equiv.sum_comp hD.toPerm]
    simp only [Function.Involutive.coe_toPerm, hD _, qdim_dualClass, ← sq]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcentral := productWeight_dualClass F G hS hdim (unitClass k M)
  rw [hunit, hweight] at hcentral
  simp only [sMatrix_unitClass_left, ← sq] at hcentral
  by_contra hne
  refine sum_qdim_sq_ne_zero (k := k)
    (Finset.sdiff_nonempty.2 fun h => hne (Finset.Subset.antisymm h hsub)) ?_
  rw [Finset.sum_sdiff_eq_sub hsub, ← hcentral,
    Finset.sum_image fun _ _ _ _ h => simpleImage_injective (k := k) F h, sub_eq_zero]
  exact Finset.sum_congr rfl fun e _ => by rw [qdim_simpleImage F hqF]

include hqF hqG hS hdim hcen hFG in
/-- The weight of a constituent of a product of the images is proportional to its dimension. -/
theorem productWeight_eq {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    productWeight (k := k) F G z =
      (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) * qdim k z.rep := by
  classical
  have h := productWeight_dualClass F G hS hdim (GrothendieckRing.dualClass k z)
  rw [GrothendieckRing.dualClass_dualClass, centralClasses_eq F G hqF hqG hS hdim hcen hFG,
    Finset.sum_image fun _ _ _ _ h => simpleImage_injective (k := k) F h] at h
  rw [h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [sMatrix_shared_eq F G hcen he hz, qdim_simpleImage F hqF]
  ring

include hqF hqG hS hdim hcen hFG in
/-- The pairing of two rows over the constituents of the products of the images. -/
theorem sum_productClasses_sMatrix_mul [DecidableEq (SimpleClass M)] (x y : SimpleClass M) :
    (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) *
        ∑ z ∈ productClasses (k := k) F G, sMatrix k M x z * sMatrix k M y z =
      globalDim k C ^ 2 * ∑ e ∈ sharedClasses (k := k) F G,
        (multiplicity k (x.rep ⊗ y.rep) (simpleImage k F e) : k) * qdim k e.rep := by
  classical
  have hzero : ∀ z, z ∉ productClasses (k := k) F G → productWeight (k := k) F G z = 0 := by
    intro z hz
    simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_not] at hz
    simp [productWeight, hz]
  calc (∑ e ∈ sharedClasses (k := k) F G, qdim k e.rep ^ 2) *
        ∑ z ∈ productClasses (k := k) F G, sMatrix k M x z * sMatrix k M y z
      = ∑ z, productWeight (k := k) F G z *
          ∑ W, (multiplicity k (x.rep ⊗ y.rep) W : k) * sMatrix k M W z := by
        rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (productClasses (k := k) F G))
          fun z _ hz => by rw [hzero z hz, zero_mul]]
        refine Finset.sum_congr rfl fun z hz => ?_
        rw [productWeight_eq F G hqF hqG hS hdim hcen hFG hz, sMatrix_comm x, sMatrix_comm y,
          sMatrix_mul_eq_sum, mul_assoc]
        congr 2
        exact Finset.sum_congr (by ext; simp) fun W _ => by rw [sMatrix_comm z]
    _ = ∑ W, (multiplicity k (x.rep ⊗ y.rep) W : k) *
          ∑ z, productWeight (k := k) F G z * sMatrix k M W z := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun W _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by
        simp only [sum_productWeight_mul_sMatrix F G, mul_ite, mul_zero,
          Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum,
          centralClasses_eq F G hqF hqG hS hdim hcen hFG]
        rw [Finset.sum_image fun _ _ _ _ h => simpleImage_injective (k := k) F h]
        exact Finset.sum_congr rfl fun e _ => by rw [qdim_simpleImage F hqF]; ring


/-- Two classes of the target are related if one occurs in the product of the other with the image
of a shared class. -/
abbrev RelatedClasses (x y : SimpleClass M) : Prop :=
  ∃ e ∈ sharedClasses (k := k) F G, multiplicity k (y.rep ⊗ (simpleImage k F e).rep) x ≠ 0

omit [BraidedCategory C] [RibbonCategory C] [RibbonCategory M] [Finite (SimpleClass M)]
  [CharZero k] in
/-- Being related is symmetric. -/
theorem RelatedClasses.symm {x y : SimpleClass M} (h : RelatedClasses (k := k) F G x y) :
    RelatedClasses (k := k) F G y x := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨GrothendieckRing.dualClass k e, dualClass_mem_sharedClasses F G he, ?_⟩
  rw [simpleImage_dualClass, congrFun (multiplicity_congr k (β_ x.rep _)) y,
    multiplicity_dualClass_tensor (simpleImage k F e) x y,
    congrFun (multiplicity_congr k (β_ (simpleImage k F e).rep y.rep)) x]
  exact h

include hqF hqG hS hdim hcen hFG in
/-- At most as many classes are pairwise unrelated as occur in the products of the images. -/
theorem card_le_of_unrelated (T : Finset (SimpleClass M))
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ RelatedClasses (k := k) F G x y) :
    T.card ≤ (productClasses (k := k) F G).card := by
  classical
  set D := GrothendieckRing.dualClass k (C := M)
  have hunit : unitClass k M ∈ productClasses (k := k) F G := by
    simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨unitClass k C, unitClass k C, ?_⟩
    rw [simpleImage_unitClass, simpleImage_unitClass, multiplicity_congr k
      (((nonempty_unitClass_iso (k := k)).some ⊗ᵢ (nonempty_unitClass_iso (k := k)).some) ≪≫
        λ_ (𝟙_ M) ≪≫ (nonempty_unitClass_iso (k := k)).some.symm), multiplicity_simple,
      if_pos (SimpleClass.mk_rep _)]
    exact one_ne_zero
  have hne : (sharedClasses (k := k) F G).Nonempty := ⟨unitClass k C, by
    simp [sharedClasses, simpleImage_unitClass]⟩
  have hli : LinearIndependent k fun (x : T) (z : productClasses (k := k) F G) =>
      sMatrix k M x.1 z.1 := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have h0 : ∀ z ∈ productClasses (k := k) F G, ∑ x : T, c x * sMatrix k M x.1 z = 0 :=
      fun z hz => by simpa using congrFun hc ⟨z, hz⟩
    have h1 : ∑ x : T, c x * ∑ z ∈ productClasses (k := k) F G,
        sMatrix k M x.1 z * sMatrix k M (D y.1) z = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun z hz => by rw [← Finset.sum_mul, h0 z hz, zero_mul]
    rw [Finset.sum_eq_single y (fun x _ hxy => ?_) (by simp)] at h1
    · exact (mul_eq_zero.1 h1).resolve_right
        (sum_sMatrix_mul_sMatrix_dualClass_ne_zero y.1 hunit
          (by rw [sMatrix_unitClass_right]; exact qdim_simple_ne_zero _))
    · refine mul_eq_zero_of_right _ ((mul_eq_zero.1 ?_).resolve_left
        (sum_qdim_sq_ne_zero hne))
      rw [sum_productClasses_sMatrix_mul F G hqF hqG hS hdim hcen hFG x.1 (D y.1),
        Finset.sum_eq_zero, mul_zero]
      intro e he
      by_contra hm
      refine hT x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)) ⟨e, he, fun h => hm ?_⟩
      rw [congrFun (multiplicity_congr k (β_ x.1.rep (D y.1).rep)) (simpleImage k F e),
        multiplicity_dualClass_tensor y.1 x.1 (simpleImage k F e), h]
      simp
  have h := hli.fintype_card_le_finrank
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at h

omit [RibbonCategory C] [BraidedCategory C] [RibbonCategory M] [G.Monoidal] [G.Additive]
  [CharZero k] in
open scoped Classical in
/-- Few classes are related to a given one. -/
theorem card_related_le (y : SimpleClass M) :
    ((Finset.univ.filter fun x => RelatedClasses (k := k) F G x y).card : ℝ) ≤
      ∑ e ∈ sharedClasses (k := k) F G, fpDim k e.rep ^ 2 := by
  have hsub : (Finset.univ.filter fun x => RelatedClasses (k := k) F G x y) ⊆
      (sharedClasses (k := k) F G).biUnion fun e => Finset.univ.filter fun x =>
        multiplicity k (y.rep ⊗ (simpleImage k F e).rep) x ≠ 0 := fun x hx => by
    simpa [RelatedClasses] using hx
  refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  set W := simpleImage k F e
  set A := Finset.univ.filter fun x => multiplicity k (y.rep ⊗ W.rep) x ≠ 0
  have hW : fpDim k W.rep = fpDim k e.rep := by
    rw [fpDim_congr k (nonempty_simpleImage_rep_iso (k := k) F e).some, fpDim_functor_obj]
  have hy : 0 < fpDim k y.rep := zero_lt_one.trans_le (one_le_fpDim_of_simple k y.rep)
  have hge : ∀ x ∈ A, fpDim k y.rep ≤ fpDim k W.rep * fpDim k x.rep := fun x hx => by
    have h : 1 ≤ multiplicity k ((GrothendieckRing.dualClass k W).rep ⊗ x.rep) y := by
      rw [multiplicity_dualClass_tensor W x y,
        congrFun (multiplicity_congr k (β_ W.rep y.rep)) x]
      exact Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hx).2
    refine le_trans ?_
      ((multiplicity_mul_fpDim_le k ((GrothendieckRing.dualClass k W).rep ⊗ x.rep) y).trans_eq ?_)
    · exact le_mul_of_one_le_left hy.le (by exact_mod_cast h)
    · obtain ⟨a⟩ := (GrothendieckRing.dualClass_eq_iff k W _).1 rfl
      rw [fpDim_tensor, ← fpDim_congr k a, fpDim_rightDual]
  have hle : ∑ x ∈ A, fpDim k x.rep ≤ fpDim k y.rep * fpDim k W.rep := by
    rw [← fpDim_tensor, fpDim_eq_sum_multiplicity k (y.rep ⊗ W.rep)]
    refine le_trans (Finset.sum_le_sum fun x hx => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) fun x _ _ => mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (one_le_fpDim_of_simple k x.rep)))
    exact le_mul_of_one_le_left (zero_le_one.trans (one_le_fpDim_of_simple k x.rep))
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hx).2)
  have hmul : (A.card : ℝ) * fpDim k y.rep ≤ fpDim k e.rep ^ 2 * fpDim k y.rep :=
    calc (A.card : ℝ) * fpDim k y.rep = ∑ _x ∈ A, fpDim k y.rep := by simp
      _ ≤ ∑ x ∈ A, fpDim k W.rep * fpDim k x.rep := Finset.sum_le_sum hge
      _ ≤ fpDim k W.rep * (fpDim k y.rep * fpDim k W.rep) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hle
            (zero_le_one.trans (one_le_fpDim_of_simple k W.rep))
      _ = fpDim k e.rep ^ 2 * fpDim k y.rep := by rw [hW]; ring
  exact le_of_mul_le_mul_right hmul hy

omit [RibbonCategory C] [RibbonCategory M] [CharZero k] in
include hFG in
/-- Few classes occur in the product of the images of two classes. -/
theorem card_constituents_le (X Y : SimpleClass C) :
    ((Finset.univ.filter fun z => multiplicity k
        ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z ≠ 0).card : ℝ) ≤
      ∑ e ∈ sharedClasses (k := k) F G, fpDim k e.rep ^ 2 := by
  classical
  set D := GrothendieckRing.dualClass k (C := C)
  have hbound : ∀ (Z : SimpleClass C) (s : SimpleClass C),
      (multiplicity k ((D Z).rep ⊗ Z.rep) s : ℝ) ≤ fpDim k s.rep := fun Z s => by
    rw [multiplicity_dualClass_tensor Z Z s]
    refine le_of_mul_le_mul_right ((multiplicity_mul_fpDim_le k _ Z).trans_eq ?_)
      (zero_lt_one.trans_le (one_le_fpDim_of_simple k Z.rep))
    rw [fpDim_tensor, mul_comm]
  calc ((Finset.univ.filter fun z => multiplicity k
        ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z ≠ 0).card : ℝ)
      ≤ (∑ z, multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z ^ 2 : ℕ) := by
        rw [Finset.card_eq_sum_ones]
        refine Nat.cast_le.2 (le_trans (Finset.sum_le_sum fun z hz => ?_)
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _)))
        exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Finset.mem_filter.1 hz).2)
    _ = (∑ s, multiplicity k ((D X).rep ⊗ X.rep) s *
          multiplicity k (G.obj ((D Y).rep ⊗ Y.rep)) (simpleImage k F s) : ℕ) := by
        refine congrArg Nat.cast ((sum_multiplicity_sq_tensor k _ _).trans ?_)
        rw [← simpleImage_dualClass, ← simpleImage_dualClass,
          multiplicity_congr k (((nonempty_simpleImage_rep_iso (k := k) F (D X)).some ⊗ᵢ
            (nonempty_simpleImage_rep_iso (k := k) F X).some) ≪≫
              Functor.Monoidal.μIso F (D X).rep X.rep),
          multiplicity_congr k (((nonempty_simpleImage_rep_iso (k := k) G (D Y)).some ⊗ᵢ
            (nonempty_simpleImage_rep_iso (k := k) G Y).some) ≪≫
              Functor.Monoidal.μIso G (D Y).rep Y.rep)]
        exact sum_multiplicity_obj (k := k) F (R := ℕ) ((D X).rep ⊗ X.rep)
          fun t => multiplicity k (G.obj ((D Y).rep ⊗ Y.rep)) t
    _ ≤ ∑ s ∈ sharedClasses (k := k) F G, fpDim k s.rep ^ 2 := by
        rw [Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ (sharedClasses (k := k) F G))]
        · refine Finset.sum_le_sum fun s hs => ?_
          rw [Nat.cast_mul, sq]
          refine mul_le_mul (hbound X s) ?_ (Nat.cast_nonneg _)
            (zero_le_one.trans (one_le_fpDim_of_simple k s.rep))
          rw [(Finset.mem_filter.1 hs).2]
          refine le_trans (le_of_eq ?_) (hbound Y s)
          have h := sum_multiplicity_obj (k := k) G (R := ℕ) ((D Y).rep ⊗ Y.rep)
            fun t => if t = simpleImage k G s then 1 else 0
          simp only [Nat.cast_id, (simpleImage_injective (k := k) G).eq_iff, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
          rw [h]
        · intro s _ hs
          rw [Nat.cast_eq_zero, mul_eq_zero]
          refine Or.inr (not_not.1 fun h => hs ?_)
          obtain ⟨s', hs', -⟩ := exists_eq_simpleImage (k := k) G h
          obtain ⟨rfl, -⟩ := hFG s s' ⟨(nonempty_simpleImage_rep_iso (k := k) F s).some.symm ≪≫
            eqToIso (congrArg SimpleClass.rep hs') ≪≫
              (nonempty_simpleImage_rep_iso (k := k) G s').some⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs'⟩

open scoped Classical in
include hqF hqG hS hdim hcen hFG in
/-- Two mutually centralizing embeddings of a ribbon fusion category `C` into a modular category of
the squared dimension, sharing only transparent objects, bound its rank by the square of the rank
of `C` times the sum of the squared Frobenius–Perron dimensions of the transparent simple objects
of `C`. -/
theorem simpleRank_le_of_centralizing_embeddings :
    (simpleRank M : ℝ) ≤
      ((simpleRank C : ℝ) *
        ∑ s : SimpleClass C with muegerCentre C s.rep, fpDim k s.rep ^ 2) ^ 2 := by
  set Φ := ∑ e ∈ sharedClasses (k := k) F G, fpDim k e.rep ^ 2
  set Ψ := ∑ s : SimpleClass C with muegerCentre C s.rep, fpDim k s.rep ^ 2
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun e _ => sq_nonneg _
  have hΦΨ : Φ ≤ Ψ := Finset.sum_le_sum_of_subset_of_nonneg (fun e he => by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ e, (hFG e e ?_).2⟩
    exact ⟨(nonempty_simpleImage_rep_iso (k := k) F e).some.symm ≪≫
      eqToIso (congrArg SimpleClass.rep (Finset.mem_filter.1 he).2) ≪≫
        (nonempty_simpleImage_rep_iso (k := k) G e).some⟩) fun e _ _ => sq_nonneg _
  have hprod : ((productClasses (k := k) F G).card : ℝ) ≤ (simpleRank C : ℝ) ^ 2 * Φ := by
    refine (Nat.cast_le.2 ((Finset.card_le_card (t := (Finset.univ : Finset (SimpleClass C ×
      SimpleClass C)).biUnion fun p => Finset.univ.filter fun z => multiplicity k
        ((simpleImage k F p.1).rep ⊗ (simpleImage k G p.2).rep) z ≠ 0) fun z hz => by
      obtain ⟨X, Y, h⟩ := (Finset.mem_filter.1 hz).2
      exact Finset.mem_biUnion.2 ⟨(X, Y), Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩).trans Finset.card_biUnion_le)).trans ?_
    rw [Nat.cast_sum]
    refine (Finset.sum_le_sum (g := fun _ => Φ) fun p _ =>
      card_constituents_le F G hFG p.1 p.2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, simpleRank,
      Nat.card_eq_fintype_card, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset (Finset (SimpleClass M))).filter fun T =>
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ RelatedClasses (k := k) F G x y)
    Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hT
  have hcover : (Finset.univ : Finset (SimpleClass M)) ⊆
      T.biUnion fun y => Finset.univ.filter fun x => RelatedClasses (k := k) F G x y :=
    fun x _ => by
    by_contra hx
    have hx' : ∀ y ∈ T, ¬ RelatedClasses (k := k) F G x y := fun y hy h =>
      hx (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)
    have hxT : x ∉ T := fun hxT => hx' x hxT ⟨unitClass k C, by
      simp [sharedClasses, simpleImage_unitClass], by
      rw [simpleImage_unitClass, multiplicity_congr k
        ((Iso.refl x.rep ⊗ᵢ (nonempty_unitClass_iso (k := k)).some) ≪≫ ρ_ x.rep),
        multiplicity_simple, if_pos (SimpleClass.mk_rep x)]
      exact one_ne_zero⟩
    have h := hmax (insert x T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a ha b hb hab => by
      rcases Finset.mem_insert.1 ha with ha' | ha' <;> rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact hx' b hb'
      · rw [hb']; exact fun h => hx' a ha' (RelatedClasses.symm F G h)
      · exact hT.2 a ha' b hb' hab⟩)
    rw [Finset.card_insert_of_notMem hxT] at h
    omega
  calc (simpleRank M : ℝ)
      ≤ ∑ y ∈ T, ((Finset.univ.filter fun x => RelatedClasses (k := k) F G x y).card : ℝ) := by
        rw [simpleRank, Nat.card_eq_fintype_card, ← Finset.card_univ]
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ T.card * Φ := by
        refine (Finset.sum_le_sum (g := fun _ => Φ) fun y _ => card_related_le F G y).trans
          (le_of_eq ?_)
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (simpleRank C : ℝ) ^ 2 * Φ * Φ := by
        refine mul_le_mul_of_nonneg_right (le_trans (Nat.cast_le.2 ?_) hprod) hΦ0
        exact card_le_of_unrelated F G hqF hqG hS hdim hcen hFG T hT.2
    _ ≤ _ := by
        rw [mul_pow, sq Ψ, mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hΦΨ hΦΨ hΦ0 (hΦ0.trans hΦΨ)) (sq_nonneg _)


end Embeddings

end Canon
