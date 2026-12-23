import Canon.Other.Proofs.Lemmas.Category.Modular.CentralizingEmbeddings
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterSymmetry
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussOrder
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible

/-!
# Rows restricting to a self-dual character on two centralizing images

Let a ribbon fusion category `C` sit twice in a modular category `M` of the squared dimension,
the images centralizing each other and sharing the unit and one invertible class `e`. For a
character `χ` of `C` fixed by duality with `χ e = -1`, the rows of the S-matrix restricting to
`χ` on both images are those of a class `x` and of `x ⊗ e`, one of which is the dual of `x`.
When a natural-number column of the S-matrix sees the products of the images as a Lagrangian
algebra does, these two classes are different.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {M : Type u'} [Category.{v'} M] [Abelian M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [RigidCategory M]
  [BraidedCategory M] [RibbonCategory M] [IsFusionCategory k M] [Finite (SimpleClass M)]
  (F G : C ⥤ M) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

/-- The row of `y` restricts to `χ` on the image of `C`. -/
abbrev RestrictsTo (χ : SimpleClass C → k) (y : SimpleClass M) : Prop :=
  ∀ Z, sMatrix k M y (simpleImage k F Z) = qdim k y.rep * χ Z

/-- The weight of a class in the products of the two images, each class counted by `χ`. -/
noncomputable abbrev characterWeight (χ : SimpleClass C → k) (z : SimpleClass M) : k :=
  ∑ X, ∑ Y, χ X * χ Y *
    (multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z : k)

variable {χ : SimpleClass C → k}
  (hχ : ∀ Z Y : SimpleClass C, χ Z * χ Y =
    ∑ W, (multiplicity k (Z.rep ⊗ Y.rep) W : k) * χ W)
  (hdual : ∀ Y, χ (GrothendieckRing.dualClass k Y) = χ Y)

include hχ hdual

omit [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful] [CharZero k]
  [RibbonCategory C] in
open scoped Classical in
/-- A character fixed by duality pairs with a row to zero unless the row restricts to it. -/
theorem sum_mul_sMatrix_simpleImage (y : SimpleClass M) :
    ∑ Z, χ Z * sMatrix k M y (simpleImage k F Z) =
      if RestrictsTo F χ y then qdim k y.rep * ∑ Z, χ Z * χ Z else 0 := by
  split_ifs with h
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Z _ => by rw [h]; ring
  · have hy : qdim k y.rep ≠ 0 := qdim_simple_ne_zero y.rep
    obtain ⟨Z, hZ⟩ := not_forall.1 h
    have key := sum_mul_eq_zero_of_mul_eq_sum (k := k) χ
      (fun W => sMatrix k M y (simpleImage k F W) / qdim k y.rep) hχ hdual (fun Z Y => ?_)
      ⟨Z, fun he => hZ (by rw [← he, mul_div_cancel₀ _ hy])⟩
    · calc ∑ Z, χ Z * sMatrix k M y (simpleImage k F Z)
          = qdim k y.rep * ∑ Z, χ Z * (sMatrix k M y (simpleImage k F Z) / qdim k y.rep) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun Z _ => by field_simp
        _ = 0 := by rw [← mul_zero (qdim k y.rep), ← key]
    · rw [div_mul_div_comm, sMatrix_mul_simpleImage F, mul_div_mul_left _ _ hy, Finset.sum_div]
      exact Finset.sum_congr (by ext; simp) fun W _ => by rw [mul_div_assoc]

omit [CharZero k] [RibbonCategory C] in
open scoped Classical in
/-- The pairing of a row with the weights of the classes. -/
theorem sum_characterWeight_mul_sMatrix (y : SimpleClass M) :
    ∑ z, characterWeight F G χ z * sMatrix k M y z =
      if RestrictsTo F χ y ∧ RestrictsTo G χ y then qdim k y.rep * (∑ Z, χ Z * χ Z) ^ 2
        else 0 := by
  have hy : qdim k y.rep ≠ 0 := qdim_simple_ne_zero y.rep
  refine mul_left_cancel₀ hy ?_
  calc qdim k y.rep * ∑ z, characterWeight F G χ z * sMatrix k M y z
      = ∑ X, ∑ Y, χ X * χ Y * (qdim k y.rep * ∑ z,
          (multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z : k) *
            sMatrix k M y z) := by
        simp only [characterWeight, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun z _ => by ring
    _ = (∑ X, χ X * sMatrix k M y (simpleImage k F X)) *
          ∑ Y, χ Y * sMatrix k M y (simpleImage k G Y) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
        rw [← sMatrix_mul_eq_sum y]
        ring
    _ = _ := by
        rw [sum_mul_sMatrix_simpleImage F hχ hdual, sum_mul_sMatrix_simpleImage G hχ hdual]
        by_cases hF : RestrictsTo F χ y
        · by_cases hG : RestrictsTo G χ y
          · rw [if_pos hF, if_pos hG, if_pos ⟨hF, hG⟩]; ring
          · simp [hG]
        · simp [hF]

variable (hqF : ∀ X : C, qdim k (F.obj X) = qdim k X)
  (hqG : ∀ X : C, qdim k (G.obj X) = qdim k X)
  (hS : IsUnit (sMatrix k M)) (hdim : globalDim k M = globalDim k C ^ 2)
  (hcen : ∀ X Y : C, Centralizes (F.obj X) (G.obj Y))
  (hFG : ∀ X Y : SimpleClass C, Nonempty (F.obj X.rep ≅ G.obj Y.rep) →
    X = Y ∧ muegerCentre C X.rep)
  {e : SimpleClass C} (he : simpleImage k F e = simpleImage k G e) (hne : e ≠ unitClass k C)
  (hshare : ∀ a ∈ sharedClasses (k := k) F G, a = unitClass k C ∨ a = e)
  (hχ1 : χ (unitClass k C) = 1) (hχe : χ e = -1) (hsum : ∑ Z, χ Z * χ Z ≠ 0)
  (hfree : ∀ X, multiplicity k ((GrothendieckRing.dualClass k X).rep ⊗ X.rep) e = 0)
  (hinv : IsInvertibleObject (simpleImage k F e).rep)

omit hχ [CharZero k] [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)] in
include hS in
/-- The rows restricting to a self-dual character are closed under duality. -/
theorem RestrictsTo.dualClass {y : SimpleClass M} (h : RestrictsTo F χ y) :
    RestrictsTo F χ (GrothendieckRing.dualClass k y) := fun Z => by
  rw [sMatrix_dualClass_left hS, ← simpleImage_dualClass, h, hdual, qdim_dualClass]

include he hne hshare in
omit hχ hdual [CharZero k] [BraidedCategory C] [RibbonCategory C] [BraidedCategory M]
  [RibbonCategory M] [Finite (SimpleClass M)] [F.Additive] [G.Additive] in
/-- The shared classes are the unit and `e`. -/
theorem sharedClasses_eq_pair [DecidableEq (SimpleClass C)] :
    sharedClasses (k := k) F G = {unitClass k C, e} := by
  ext a
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨hshare a, ?_⟩
  rintro (rfl | rfl) <;> simp [sharedClasses, he, simpleImage_unitClass]

include hFG he hne hshare hfree in
omit hχ hdual [CharZero k] [RibbonCategory C] [RibbonCategory M] in
/-- The product of the images of two classes is simple. -/
theorem sum_multiplicity_sq_simpleImage (X Y : SimpleClass C) :
    ∑ z, multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z ^ 2 = 1 := by
  classical
  have hF : ∀ X : SimpleClass C, ((GrothendieckRing.dualClass k (simpleImage k F X)).rep ⊗
      (simpleImage k F X).rep) ≅ F.obj ((GrothendieckRing.dualClass k X).rep ⊗ X.rep) :=
    fun X =>
    ((eqToIso (congrArg SimpleClass.rep (simpleImage_dualClass F X).symm) ≪≫
      (nonempty_simpleImage_rep_iso (k := k) F _).some) ⊗ᵢ
        (nonempty_simpleImage_rep_iso (k := k) F X).some) ≪≫ Functor.Monoidal.μIso F _ _
  have hG : ∀ X : SimpleClass C, ((GrothendieckRing.dualClass k (simpleImage k G X)).rep ⊗
      (simpleImage k G X).rep) ≅ G.obj ((GrothendieckRing.dualClass k X).rep ⊗ X.rep) :=
    fun X =>
    ((eqToIso (congrArg SimpleClass.rep (simpleImage_dualClass G X).symm) ≪≫
      (nonempty_simpleImage_rep_iso (k := k) G _).some) ⊗ᵢ
        (nonempty_simpleImage_rep_iso (k := k) G X).some) ≪≫ Functor.Monoidal.μIso G _ _
  rw [sum_multiplicity_sq_tensor]
  simp only [multiplicity_congr k (hF X), multiplicity_congr k (hG Y)]
  have hobj := sum_multiplicity_obj (k := k) F (R := ℕ)
    ((GrothendieckRing.dualClass k X).rep ⊗ X.rep)
    (fun W => multiplicity k (G.obj ((GrothendieckRing.dualClass k Y).rep ⊗ Y.rep)) W)
  simp only [Nat.cast_id] at hobj
  rw [hobj]
  rw [Finset.sum_eq_single (unitClass k C) (fun a _ ha => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · have h1 : ∀ Z : SimpleClass C,
        multiplicity k ((GrothendieckRing.dualClass k Z).rep ⊗ Z.rep) (unitClass k C) = 1 :=
      fun Z => by rw [multiplicity_unitClass, if_pos (GrothendieckRing.dualClass_dualClass k Z)]
    have h2 : multiplicity k (G.obj ((GrothendieckRing.dualClass k Y).rep ⊗ Y.rep))
        (simpleImage k F (unitClass k C)) = 1 := by
      have := sum_multiplicity_obj (k := k) G (R := ℕ)
        ((GrothendieckRing.dualClass k Y).rep ⊗ Y.rep)
        (fun t => if t = unitClass k M then 1 else 0)
      simp only [Nat.cast_id, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at this
      rw [simpleImage_unitClass, this, Finset.sum_eq_single (unitClass k C) (fun s _ hs =>
        if_neg fun h => hs (simpleImage_injective (k := k) G (by rw [h, simpleImage_unitClass])))
        (fun h => absurd (Finset.mem_univ _) h), if_pos (simpleImage_unitClass G), h1]
    rw [h1, h2, mul_one]
  · by_contra hne0
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne0
    obtain ⟨c, hc, hc'⟩ := exists_eq_simpleImage (k := k) G h2
    obtain ⟨rfl, -⟩ := hFG a c ⟨(nonempty_simpleImage_rep_iso (k := k) F a).some.symm ≪≫
      eqToIso (congrArg SimpleClass.rep hc) ≪≫ (nonempty_simpleImage_rep_iso G c).some⟩
    rcases hshare a (by simp [sharedClasses, hc]) with rfl | rfl
    · exact ha rfl
    · exact hc' (hfree Y)

include hdual hFG he hne hshare hχ1 hχe in
omit hχ [CharZero k] [RibbonCategory C] [BraidedCategory M] [RibbonCategory M]
  [Finite (SimpleClass M)] in
/-- The weight of the unit is two. -/
theorem characterWeight_unitClass : characterWeight F G χ (unitClass k M) = 2 := by
  classical
  have hshared := sharedClasses_eq_pair F G he hne hshare
  have hterm : ∀ X Y : SimpleClass C,
      multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) (unitClass k M) =
        if GrothendieckRing.dualClass k X ∈ sharedClasses (k := k) F G ∧
          Y = GrothendieckRing.dualClass k X then 1 else 0 := fun X Y => by
    rw [multiplicity_unitClass, ← simpleImage_dualClass]
    refine if_congr ⟨fun h => ?_, ?_⟩ rfl rfl
    · obtain ⟨hXY, -⟩ := hFG _ _ ⟨(nonempty_simpleImage_rep_iso F _).some.symm ≪≫
        eqToIso (congrArg SimpleClass.rep h) ≪≫ (nonempty_simpleImage_rep_iso G Y).some⟩
      exact ⟨by subst hXY; simpa [sharedClasses] using h, hXY.symm⟩
    · rintro ⟨h, rfl⟩
      simpa [sharedClasses] using h
  simp only [characterWeight, hterm, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one,
    mul_zero, ite_and]
  rw [Finset.sum_congr rfl fun X _ => (?_ : _ = if X ∈ sharedClasses (k := k) F G then
    χ X * χ X else 0)]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, hshared, Finset.sum_pair (Ne.symm hne), hχ1, hχe]
    norm_num
  · by_cases hX : X ∈ sharedClasses (k := k) F G
    · simp only [dualClass_mem_sharedClasses F G hX, if_true, Finset.sum_ite_eq',
        Finset.mem_univ, if_pos hX, hdual]
    · have hX' : GrothendieckRing.dualClass k X ∉ sharedClasses (k := k) F G := fun h => hX
        (by simpa [GrothendieckRing.dualClass_dualClass] using dualClass_mem_sharedClasses F G h)
      simp only [hX', if_false, Finset.sum_const_zero, if_neg hX]

include hFG he hne hshare hfree in
omit hχ hdual [CharZero k] [RibbonCategory C] in
/-- On a product of the images the rows restricting to `χ` on both are multiples of one vector. -/
theorem exists_sMatrix_eq_qdim_mul {z : SimpleClass M} (hz : z ∈ productClasses (k := k) F G) :
    ∃ c : k, ∀ y, RestrictsTo F χ y ∧ RestrictsTo G χ y →
      sMatrix k M y z = qdim k y.rep * c := by
  classical
  simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  obtain ⟨X, Y, hXY⟩ := hz
  refine ⟨χ X * χ Y, fun y hy => ?_⟩
  have hsq := sum_multiplicity_sq_simpleImage F G hFG he hne hshare hfree X Y
  set m := fun W => multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) W
  have hmz : m z = 1 := by
    have h1 : m z ^ 2 ≤ 1 := hsq ▸ Finset.single_le_sum
      (f := fun W => m W ^ 2) (fun W _ => Nat.zero_le _) (Finset.mem_univ z)
    have : m z ≤ m z ^ 2 := Nat.le_self_pow two_ne_zero _
    have : m z ≠ 0 := hXY
    omega
  have hm0 : ∀ W, W ≠ z → m W = 0 := fun W hW => by
    have h1 : m z ^ 2 + m W ^ 2 ≤ 1 := hsq ▸ by
      rw [← Finset.sum_pair (Ne.symm hW) (f := fun W => m W ^ 2)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [hmz] at h1
    simpa using h1
  have h := sMatrix_mul_eq_sum (k := k) y (simpleImage k F X) (simpleImage k G Y)
  rw [Finset.sum_eq_single z
      (fun W _ hW => by rw [show multiplicity k _ W = 0 from hm0 W hW, Nat.cast_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), show multiplicity k _ z = 1 from hmz, Nat.cast_one,
    one_mul, hy.1, hy.2] at h
  exact mul_left_cancel₀ (qdim_simple_ne_zero (k := k) y.rep) (by rw [← h]; ring)

include hdual hS hdim hqF hqG hcen hFG he hne hshare hfree in
omit hχ in
/-- Two rows restricting to `χ` on both images are those of dual classes, up to a shared class. -/
theorem dualClass_eq_or_multiplicity_ne_zero {y y' : SimpleClass M}
    (hy : RestrictsTo F χ y ∧ RestrictsTo G χ y)
    (hy' : RestrictsTo F χ y' ∧ RestrictsTo G χ y') :
    GrothendieckRing.dualClass k y = y' ∨ multiplicity k
      ((GrothendieckRing.dualClass k y).rep ⊗ (simpleImage k F e).rep) y' ≠ 0 := by
  classical
  choose c hc using fun z (hz : z ∈ productClasses (k := k) F G) =>
    exists_sMatrix_eq_qdim_mul F G (χ := χ) hFG he hne hshare hfree hz
  have hunit : unitClass k M ∈ productClasses (k := k) F G := by
    simp only [productClasses, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨unitClass k C, unitClass k C, ?_⟩
    rw [simpleImage_unitClass, simpleImage_unitClass, multiplicity_unitClass,
      if_pos dualClass_unitClass_eq]
    exact one_ne_zero
  by_contra! hno
  have hzero : ∀ a ∈ sharedClasses (k := k) F G,
      multiplicity k (y.rep ⊗ y'.rep) (simpleImage k F a) = 0 := fun a ha => by
    rcases hshare a ha with rfl | rfl
    · rw [simpleImage_unitClass, multiplicity_unitClass, if_neg hno.1]
    · rw [← GrothendieckRing.dualClass_dualClass k y, multiplicity_dualClass_tensor]
      exact hno.2
  have h := sum_productClasses_sMatrix_mul F G hqF hqG hS hdim hcen hFG y y'
  rw [Finset.sum_eq_zero (s := sharedClasses (k := k) F G)
    (f := fun a => (multiplicity k (y.rep ⊗ y'.rep) (simpleImage k F a) : k) * qdim k a.rep)
    fun a ha => by rw [hzero a ha, Nat.cast_zero, zero_mul], mul_zero] at h
  have hsh : (sharedClasses (k := k) F G).Nonempty :=
    ⟨e, by simp [sharedClasses, he]⟩
  rcases mul_eq_zero.1 h with h0 | h0
  · exact sum_qdim_sq_ne_zero hsh h0
  have hyD : RestrictsTo F χ (GrothendieckRing.dualClass k y) ∧
      RestrictsTo G χ (GrothendieckRing.dualClass k y) :=
    ⟨hy.1.dualClass F hdual hS, hy.2.dualClass G hdual hS⟩
  have h1 := sum_sMatrix_mul_sMatrix_dualClass_ne_zero (k := k) y hunit (by
    rw [sMatrix_unitClass_right]; exact qdim_simple_ne_zero _)
  refine h1 ?_
  have hy0 : qdim k y'.rep ≠ 0 := qdim_simple_ne_zero _
  refine mul_left_cancel₀ hy0 ?_
  rw [mul_zero, Finset.mul_sum, ← mul_zero (qdim k y.rep), ← h0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [hc z hz y hy, hc z hz _ hyD, hc z hz y' hy', qdim_dualClass]
  ring

include hS hdim hqF hqG hcen hFG he hne hshare hχ1 hχe hsum hfree hinv in
/-- For a column `L` of natural numbers which the S-matrix multiplies by the dimension and which
sees two images only in the product of dual classes, some row restricts to `χ` on both images,
its class `x` is not fixed by `e`, and the dual of `x` is `x` or its product with `e`. -/
theorem exists_restrictsTo_free (L : SimpleClass M → ℕ)
    (hL : ∀ y, ∑ z, (L z : k) * sMatrix k M y z = globalDim k C * L y)
    (hLimage : ∀ X Y : SimpleClass C,
      (∑ z, multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z * L z) =
        multiplicity k (X.rep ⊗ Y.rep) (unitClass k C)) :
    ∃ x : SimpleClass M, RestrictsTo F χ x ∧ RestrictsTo G χ x ∧
      multiplicity k (x.rep ⊗ (simpleImage k F e).rep) x = 0 ∧
      (GrothendieckRing.dualClass k x = x ∨
        multiplicity k (x.rep ⊗ (simpleImage k F e).rep)
          (GrothendieckRing.dualClass k x) ≠ 0) := by
  classical
  set D := GrothendieckRing.dualClass k (C := M)
  set T := fun y => RestrictsTo F χ y ∧ RestrictsTo G χ y
  have hEdual : D (simpleImage k F e) = simpleImage k F e := by
    have hmem : GrothendieckRing.dualClass k e ∈ sharedClasses (k := k) F G :=
      dualClass_mem_sharedClasses F G (by simp [sharedClasses, he])
    rcases hshare _ hmem with h | h
    · exact absurd (by
        rw [← GrothendieckRing.dualClass_dualClass k e, h, dualClass_unitClass_eq]) hne
    · exact (simpleImage_dualClass F e).symm.trans (congrArg _ h)
  -- the product with `e`
  let p : SimpleClass M → SimpleClass M := fun y =>
    haveI := hinv.simple_tensor_right y.rep
    SimpleClass.mk (y.rep ⊗ (simpleImage k F e).rep)
  have hp : ∀ y z, multiplicity k (y.rep ⊗ (simpleImage k F e).rep) z ≠ 0 ↔ p y = z :=
      fun y z => by
    have := hinv.simple_tensor_right y.rep
    rw [multiplicity_simple]
    simp [p]
  have hpp : ∀ y, p (p y) = y := fun y => by
    refine (hp _ _).1 ?_
    rw [← multiplicity_dualClass_tensor (p y) y (simpleImage k F e), multiplicity_tensor_comm,
      ← hEdual,
      ← multiplicity_rotate]
    exact (hp _ _).2 rfl
  have hψ := characterWeight_unitClass F G hdual hFG he hne hshare hχ1 hχe
  have hP := sum_characterWeight_mul_sMatrix F G hχ hdual
  -- the inverse of the S-matrix at the unit
  have hinvS : ∑ y, sMatrix k M (unitClass k M) y *
      (if T y then qdim k y.rep * (∑ Z, χ Z * χ Z) ^ 2 else 0) = 2 * globalDim k C ^ 2 := by
    rw [Finset.sum_congr rfl fun y _ => by rw [← hP y, Finset.mul_sum]]
    rw [Finset.sum_comm]
    calc ∑ z, ∑ y, sMatrix k M (unitClass k M) y * (characterWeight F G χ z * sMatrix k M y z)
        = ∑ z, characterWeight F G χ z *
            ∑ y, sMatrix k M (unitClass k M) y * sMatrix k M y z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by
          simp only [sum_sMatrix_mul_sMatrix hS, sphericalDim_eq_globalDim, dualClass_unitClass_eq,
            mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, hψ, hdim]
  have hD0 : globalDim k C ≠ 0 := globalDim_ne_zero_of_charZero k
  obtain ⟨x, hx⟩ : ∃ x, T x := by
    by_contra! hno
    simp only [hno, if_false, mul_zero, Finset.sum_const_zero] at hinvS
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hD0) hinvS.symm
  have hpair : ∀ y y', T y → T y' → D y = y' ∨ p (D y) = y' := fun y y' hy hy' =>
    (dualClass_eq_or_multiplicity_ne_zero F G hdual hqF hqG hS hdim hcen hFG he hne hshare hfree
      hy hy').imp_right (hp _ _).1
  have hDx : D x = x ∨ D x = p x := by
    rcases hpair x x hx hx with h | h
    · exact Or.inl h
    · exact Or.inr (by conv_rhs => rw [← h, hpp])
  refine ⟨x, hx.1, hx.2, ?_, hDx.imp_right fun h => (hp _ _).2 h.symm⟩
  by_contra hfix
  have hpx : p x = x := (hp _ _).1 hfix
  have hT : ∀ y, T y ↔ y = x := fun y => by
    refine ⟨fun hy => ?_, fun h => h ▸ hx⟩
    have hDx' : D x = x := hDx.elim id fun h => h.trans hpx
    rcases hpair x y hx hy with h | h <;> rw [hDx'] at h
    · exact h.symm
    · exact h.symm.trans hpx
  simp only [hT, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    sMatrix_unitClass_left] at hinvS
  -- the column `L`
  have hLpair : (L x : k) * (qdim k x.rep * (∑ Z, χ Z * χ Z) ^ 2) =
      globalDim k C * ∑ Z, χ Z * χ Z := by
    have h1 : ∑ z, characterWeight F G χ z * (L z : k) = ∑ Z, χ Z * χ Z := by
      simp only [characterWeight, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.sum_comm]
      calc ∑ Y, ∑ z, χ X * χ Y *
            (multiplicity k ((simpleImage k F X).rep ⊗ (simpleImage k G Y).rep) z : k) * (L z : k)
          = ∑ Y, χ X * χ Y * (multiplicity k (X.rep ⊗ Y.rep) (unitClass k C) : k) := by
            refine Finset.sum_congr rfl fun Y _ => ?_
            rw [← hLimage X Y, Nat.cast_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun z _ => by push_cast; ring
        _ = _ := by simp [multiplicity_unitClass, hdual]
    calc (L x : k) * (qdim k x.rep * (∑ Z, χ Z * χ Z) ^ 2)
        = ∑ y, (L y : k) * ∑ z, characterWeight F G χ z * sMatrix k M y z := by
          simp only [hP]
          simp [T] at hT
          simp [hT]
      _ = ∑ z, characterWeight F G χ z * ∑ y, (L y : k) * sMatrix k M z y := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by
            rw [sMatrix_comm y z]; ring
      _ = _ := by
          simp only [hL]
          rw [← h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
  set S := ∑ Z, χ Z * χ Z
  have hLd : (L x : k) * qdim k x.rep * S = globalDim k C :=
    mul_right_cancel₀ hsum (by linear_combination hLpair)
  have hnat : ((2 * L x ^ 2 : ℕ) : k) = ((1 : ℕ) : k) := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hD0) ?_
    push_cast
    linear_combination -(L x : k) ^ 2 * hinvS + ((L x : k) * qdim k x.rep * S + globalDim k C) * hLd
  have := Nat.cast_injective hnat
  omega

end Canon
