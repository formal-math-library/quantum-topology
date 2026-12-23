/-
A square root of every Ising class.
-/
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.QuantumSl2.TiltingGaussSum
import Canon.Lemmas.QuantumSl2.TiltingModular
import Canon.Lemmas.QuantumSl2.VerlindePositivity
import Canon.Lemmas.QuantumSl2.VerlindeTop
import Canon.Lemmas.TensorCat.FPGauss.Center
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.FPGauss.PositiveTwist
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.OrthogonalLevel.ThreeRules
import Canon.Lemmas.TensorCat.WittGroup.ClassHom
import Canon.Lemmas.TensorCat.WittGroup.FermionCentralizerClass
import Canon.Lemmas.TensorCat.WittGroup.FermionEmbedding
import Canon.Lemmas.TensorCat.WittGroup.FermionFourPowers
import Canon.Lemmas.TensorCat.WittGroup.FermionHalf

/-!
# Square roots of the Ising classes

Let `M` be the Verlinde category of quantum `sl₂` at level six and `D` the centralizer of its
fermion `W_6`.  The category `D` has the fusion rules of `SO(3)` at level three, so it is its own
reverse and the square of the class of `M` is a power of an Ising class.  The sixteenth power of
the Frobenius–Perron Gauss sum of `M` is negative, so the class of `M` is not killed by `16`; so
this power is odd and every Ising class is a square.

* `TensorCat.fpGaussSum_pow_pos_of_wittClass_pow_eq_one`: the Gauss sum of a torsion class;
* `TensorCat.LevelSix.sq_map_wittClass_eq_one`: the super Witt class of `M` has square one;
* `TensorCat.exists_sq_eq_wittClass_of_isIsingBraided`: every Ising class is a square.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumSl2
open TensorCat.NondegenerateBraidedFusionCat (wittClassHom wittClassHom_mk)

universe u

noncomputable section

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory

/-- The powers of a Witt class are represented by categories whose Gauss sums are the powers. -/
theorem exists_wittClass_eq_pow (C : NondegenerateBraidedFusionCat.{0, 0} ℂ)
    [RightRigidCategory C.Obj] : ∀ n : ℕ,
    ∃ (P : NondegenerateBraidedFusionCat.{0, 0} ℂ) (_ : RightRigidCategory P.Obj),
      P.wittClass = C.wittClass ^ (n + 1) ∧ fpGaussSum P.Obj = fpGaussSum C.Obj ^ (n + 1)
  | 0 => ⟨C, inferInstance, (pow_one _).symm, (pow_one _).symm⟩
  | n + 1 => by
    obtain ⟨P, _, hP, hG⟩ := exists_wittClass_eq_pow C n
    obtain ⟨X, hX⟩ := NondegenerateBraidedFusionCat.exists_isProduct P C
    have hXm := NondegenerateBraidedFusionCat.wittClass_eq_mul hX
    obtain ⟨T, _, hT, hb⟩ := hX
    let _ : RigidCategory X.Obj := IsMultitensor.rigidCategory ℂ X.Obj
    exact ⟨X, inferInstance, by rw [hXm, hP, ← pow_succ],
      by rw [fpGaussSum_eq_mul_of_isDeligneProduct hT hb, hG, ← pow_succ]⟩

/-- If a power of a Witt class is neutral, that power of the Frobenius–Perron Gauss sum is a
positive real number. -/
theorem fpGaussSum_pow_pos_of_wittClass_pow_eq_one (C : NondegenerateBraidedFusionCat.{0, 0} ℂ)
    [RightRigidCategory C.Obj] {n : ℕ} (h : C.wittClass ^ (n + 1) = 1) :
    ∃ r : ℝ, 0 < r ∧ fpGaussSum C.Obj ^ (n + 1) = (r : ℂ) := by
  obtain ⟨P, _, hP, hG⟩ := exists_wittClass_eq_pow C n
  rw [h, NondegenerateBraidedFusionCat.wittClass_eq_one_iff,
    NondegenerateBraidedFusionCat.isCenter_iff_isFusionCenter] at hP
  obtain ⟨A, _, _, _, _, _, _, hA, F, hF', hF, hE⟩ := hP
  let _ : RigidCategory A := IsMultitensor.rigidCategory ℂ A
  have hZ : IsFusion ℂ (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  let _ : RigidCategory (DrinfeldCenter A) := IsMultitensor.rigidCategory ℂ (DrinfeldCenter A)
  have := hF.1
  have := hF.2.1
  obtain ⟨r, hr, e⟩ := isTotallyPositive_globalDim ℂ A (globalDim ℂ A) (minpoly.aeval ℚ _)
  exact ⟨r, hr, by rw [← hG, ← fpGaussSum_eq_of_equivalence F, fpGaussSum_drinfeldCenter A, e]⟩

/-- If the simple objects of the Müger centre are the unit and a fermion `ψ`, the Müger centre is
the image of an embedding of super vector spaces. -/
theorem exists_superVec_mugerCenter {K : Type u} [Category.{0} K] [Preadditive K] [Linear ℂ K]
    [MonoidalCategory K] [BraidedCategory K] [IsFusion ℂ K] {ψ : K} (hψ : Simple ψ)
    (hψ1 : IsEmpty (ψ ≅ 𝟙_ K)) (hψψ : Nonempty (ψ ⊗ ψ ≅ 𝟙_ K))
    (hβ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ)) (hψZ : mugerCenter K ψ)
    (hall : ∀ Y : K, Simple Y → mugerCenter K Y →
      Nonempty (Y ≅ 𝟙_ K) ∨ Nonempty (Y ≅ ψ)) :
    ∃ (e : (SuperVec ℂ).1 ⥤ K) (_ : e.Braided),
      e.Additive ∧ e.Linear ℂ ∧ e.Full ∧ e.Faithful ∧ e.essImage = mugerCenter K := by
  let _ : RigidCategory K := IsMultitensor.rigidCategory ℂ _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := K)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := K)
  have := IsMultifusion.toIsSemisimple (k := ℂ) (C := K)
  let Z := mugerCenter K
  have hZf : IsFusion ℂ Z.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ Z
  let x : Z.FullSubcategory := ⟨ψ, hψZ⟩
  obtain ⟨t⟩ := hψψ
  obtain ⟨s, _, _, _, _, _, hsc⟩ := exists_superVec_embedding ℂ (ψ := x)
    ((SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) Z x).2 hψ)
    ⟨fun i => hψ1.false (Z.ι.mapIso i)⟩ ⟨Z.isoMk t⟩ (ObjectProperty.hom_ext _ hβ)
    fun Y hY _ => (hall Y.obj ((SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) Z Y).1 hY)
      Y.property).imp (fun ⟨i⟩ => ⟨Z.isoMk i⟩) (fun ⟨i⟩ => ⟨Z.isoMk i⟩)
  refine ⟨s ⋙ Z.ι, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    le_antisymm ?_ fun X hX => ?_⟩
  · rintro X ⟨V, ⟨i⟩⟩
    exact centralizer_of_iso i (s.obj V).property
  · obtain ⟨V, ⟨i⟩⟩ := hsc (⟨X, hX⟩ : Z.FullSubcategory)
      fun W _ => Centralize.of_map Z.ι ((mugerCenter_iff _).1 hX W.obj)
    exact ⟨V, ⟨Z.ι.mapIso i⟩⟩

namespace LevelSix

open VerlindeCat (weylSeq)

/-- The square root `e^{πi/16}` of `q = e^{πi/8}`. -/
def root : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (4 * (8 : ℕ)))) (Complex.exp_ne_zero _)

/-- The fourth power of the root has order eight. -/
theorem isPrimitiveRoot_root : IsPrimitiveRoot ((root : ℂ) ^ 4) 8 :=
  VerlindeCat.isPrimitiveRoot_pow_four_of_eq_exp_four_mul (by norm_num) rfl

/-- The eighth power of the root is `I`. -/
theorem root_pow_eight : (root : ℂ) ^ 8 = Complex.I := by
  rw [root, Units.val_mk0, ← Complex.exp_nat_mul,
    show ((8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (4 * (8 : ℕ))) =
      Real.pi / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

/-- The sixteenth power of the root is `-1`. -/
theorem root_pow_sixteen : (root : ℂ) ^ (2 * 8) = -1 := by
  rw [show 2 * 8 = 8 * 2 from rfl, pow_mul, root_pow_eight, Complex.I_sq]

/-- The root has order thirty-two. -/
theorem isPrimitiveRoot_root_thirtyTwo : IsPrimitiveRoot (root : ℂ) 32 := by
  have h := Complex.isPrimitiveRoot_exp 32 (by norm_num)
  rw [root, Units.val_mk0]
  convert h using 2
  push_cast
  ring

/-- The category at level six, as a non-degenerate category. -/
theorem hasTrivialMugerCenter : HasTrivialMugerCenter (VerlindeCat root) := by
  have := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  have hC : IsPremodular ℂ (VerlindeCat.twist root) :=
    ⟨inferInstance, VerlindeCat.isRibbon_twist (by norm_num) isPrimitiveRoot_root⟩
  exact ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ _ hC
    (fun X hX => IsLocallyFinite.bijective_algebraMap_end ℂ X)).1
      (VerlindeCat.isModular_twist_of_eq_exp root (by norm_num) rfl)).2

/-- The category at level six, as a member of the categories of the Witt group. -/
def category : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
  ⟨VerlindeCat root, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root, hasTrivialMugerCenter⟩

/-- The simple object `W_n` at level six. -/
abbrev obj (n : ℕ) : VerlindeCat root := weylSeq (by norm_num : 2 ≤ 8) isPrimitiveRoot_root n

/-- The dimensions are positive. -/
theorem isPositiveTwist : IsPositiveTwist (RingHom.id ℂ) (VerlindeCat.twist root) := by
  have := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  refine ⟨⟨inferInstance, VerlindeCat.isRibbon_twist (by norm_num) isPrimitiveRoot_root⟩,
    fun a => ?_⟩
  obtain ⟨d, hd, he⟩ := VerlindeCat.exists_one_le_ribbonDim_twist_of_eq_exp (s := root)
    (by norm_num : 2 ≤ 8) rfl a.out (Simple.not_isZero _)
  refine ⟨d, zero_lt_one.trans_le hd, ?_⟩
  have : Simple (𝟙_ (VerlindeCat root)) := IsFusion.simple_unit ℂ _
  rw [RingHom.id_apply, ribbonScalarDim, he]
  exact endScalar_smul_id ℂ (id_nonzero _) _

/-- The object `W_6` is a fermion with self-braiding `-1`. -/
theorem fermion :
    IsEmpty (obj 6 ≅ 𝟙_ (VerlindeCat root)) ∧ Nonempty (obj 6 ⊗ obj 6 ≅ 𝟙_ (VerlindeCat root)) ∧
      (β_ (obj 6) (obj 6)).hom = (-1 : ℂ) • 𝟙 (obj 6 ⊗ obj 6) := by
  have := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  have hpos := isPositiveTwist
  obtain ⟨e⟩ := VerlindeCat.nonempty_weylSeq_tensor_self_iso_unit (by norm_num : 2 ≤ 8)
    isPrimitiveRoot_root (m := 6) rfl
  have hθ : (VerlindeCat.twist root).hom.app (obj 6) = -𝟙 (obj 6) := by
    rw [obj, VerlindeCat.twist_hom_app_weylSeq _ _ (by norm_num), Units.val_pow_eq_pow_val,
      show 6 * (6 + 2) = 2 * 8 * 3 from rfl, pow_mul, root_pow_sixteen,
      show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_smul]
  have hs : Simple (obj 6) :=
    VerlindeCat.simple_weylSeq (by norm_num : 2 ≤ 8) isPrimitiveRoot_root 6 (by norm_num)
  have h1 : Simple (𝟙_ (VerlindeCat root)) := IsFusion.simple_unit ℂ _
  have hb1 : Function.Bijective (algebraMap ℂ (End (𝟙_ (VerlindeCat root)))) := IsFusion.unit_end
  have hp : IsRibbon (VerlindeCat.twist root) := hpos.1.2
  -- the dimension is one
  have hd : ribbonScalarDim ℂ (VerlindeCat.twist root) (obj 6) = 1 := by
    obtain ⟨r, hr, hr'⟩ := hpos.2 (SimpleClass.mk (obj 6))
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso (obj 6)
    rw [RingHom.id_apply, ribbonScalarDim_eq_of_iso ℂ _ i] at hr'
    have h2 := ribbonScalarDim_eq_of_iso ℂ (VerlindeCat.twist root) e
    rw [hp.1.ribbonScalarDim_tensor ℂ hb1, hp.1.ribbonScalarDim_unit ℂ (id_nonzero _), hr',
      ← Complex.ofReal_mul, ← Complex.ofReal_one, Complex.ofReal_inj] at h2
    rw [hr', show r = 1 by nlinarith, Complex.ofReal_one]
  have ht : twistScalar ℂ (VerlindeCat.twist root) (obj 6) = -1 := by
    rw [twistScalar, hθ, ← neg_one_smul ℂ (𝟙 (obj 6))]
    exact endScalar_smul_id ℂ (id_nonzero (obj 6)) _
  refine ⟨⟨fun i => ?_⟩, ⟨e⟩, ?_⟩
  · have h := hp.1.twistScalar_unit ℂ (id_nonzero (𝟙_ (VerlindeCat root)))
    rw [← twistScalar_eq_of_iso ℂ _ i, ht] at h
    norm_num at h
  · rw [hp.1.braiding_self_eq_twistScalar_smul
      ((exists_exactPairing_isIso_iff _).2 ⟨obj 6, ⟨e⟩, ⟨e⟩⟩) hd, ht]

/-- The class of the objects isomorphic to the fermion. -/
def fermionClass : ObjectProperty (VerlindeCat root) := fun X => Nonempty (X ≅ obj 6)

/-- An object lies in the centralizer exactly when it centralizes the fermion. -/
theorem centralizer_fermionClass_iff (X : VerlindeCat root) :
    centralizer fermionClass X ↔ Centralize X (obj 6) :=
  ⟨fun h => h _ ⟨Iso.refl _⟩, fun h _ ⟨e⟩ => h.of_iso_right e.symm⟩

/-- The objects `W_0, W_2, W_4, W_6`, in the centralizer of the fermion. -/
def evenObj (a : Fin 4) : (centralizer fermionClass).FullSubcategory :=
  ⟨obj (2 * a), (centralizer_fermionClass_iff _).2
    ((VerlindeCat.centralize_weylSeq_top_iff (by norm_num) isPrimitiveRoot_root (m := 6) rfl
      two_ne_zero root_pow_sixteen (by omega)).2 (even_two_mul _))⟩

/-- They are the simple objects of the centralizer, with the fusion rules of `SO(3)` at level
three, so the centralizer is its own reverse. -/
theorem evenObj_data :
    ∃ (_ : IsFusion ℂ (centralizer fermionClass).FullSubcategory),
      (∀ a, Simple (evenObj a)) ∧
      (∀ Z : (centralizer fermionClass).FullSubcategory, Simple Z →
        ∃ a, Nonempty (Z ≅ evenObj a)) ∧
      IsBraidedEquivalent ℂ (centralizer fermionClass).FullSubcategory
        (RevBraided (centralizer fermionClass).FullSubcategory) := by
  have hM := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  let _ : RigidCategory (VerlindeCat root) := IsMultitensor.rigidCategory ℂ _
  let K := centralizer fermionClass
  have hK : IsFusion ℂ K.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ K
  have := IsMultifusion.toIsSemisimple (k := ℂ) (C := VerlindeCat root)
  have hs : ∀ a, Simple (evenObj a) := fun a =>
    (SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) K _).2
      (VerlindeCat.simple_weylSeq (by norm_num : 2 ≤ 8) isPrimitiveRoot_root _ (by omega))
  have hsurj : ∀ Z : K.FullSubcategory, Simple Z → ∃ a, Nonempty (Z ≅ evenObj a) := by
    intro Z hZ
    obtain ⟨n, hn, ⟨e⟩⟩ := VerlindeCat.exists_weylSeq_iso_of_simple (by norm_num : 2 ≤ 8)
      isPrimitiveRoot_root Z.obj ((SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) K Z).1 hZ)
    obtain ⟨a, rfl⟩ := (VerlindeCat.centralize_weylSeq_top_iff (by norm_num) isPrimitiveRoot_root
      (m := 6) rfl two_ne_zero root_pow_sixteen (by omega)).1
        (((centralizer_fermionClass_iff _).1 Z.property).of_iso_left e)
    refine ⟨⟨a, by omega⟩, ⟨K.isoMk (e ≪≫ eqToIso ?_)⟩⟩
    rw [← two_mul]
    rfl
  refine ⟨hK, hs, hsurj, OrthogonalLevel.isBraidedEquivalent_revBraided_of_rules evenObj hs
    (fun a b ⟨e⟩ => ?_) hsurj ?_ fun a c => ?_⟩
  · have h := VerlindeCat.eq_of_nonempty_weylSeq_iso (by norm_num : 2 ≤ 8) isPrimitiveRoot_root
      _ _ (by omega) (by omega) ⟨K.ι.mapIso e⟩
    exact Fin.ext (by omega)
  · obtain ⟨e⟩ := VerlindeCat.nonempty_weylSeq_zero_iso (by norm_num : 2 ≤ 8) isPrimitiveRoot_root
    exact ⟨K.isoMk e⟩
  · rw [(LinearEquiv.ofBijective (K.ι.mapLinearMap ℂ (X := evenObj c)
      (Y := evenObj a ⊗ evenObj 1)) ⟨K.ι.map_injective, K.ι.map_surjective⟩).finrank_eq]
    exact (VerlindeCat.finrank_hom_weylSeq_tensor (by norm_num : 2 ≤ 8) isPrimitiveRoot_root 6 rfl
      (2 * a) 2 (2 * c) (by omega) (by omega) (by omega)).trans
        (if_congr (by unfold OrthogonalLevel.vectorRule; omega) rfl rfl)

/-- `W_n` does not centralize itself unless the square of its twist is one. -/
theorem not_centralize_self (n : ℕ) (hn : n ≤ 6) (hpow : ¬ 32 ∣ n * (n + 2) * 2) :
    ¬ Centralize (obj n) (obj n) := by
  intro h
  have h0 : (1 : ℕ) = Module.finrank ℂ (obj 0 ⟶ obj n ⊗ obj n) :=
    ((VerlindeCat.finrank_hom_weylSeq_tensor (by norm_num : 2 ≤ 8) isPrimitiveRoot_root 6 rfl
      n n 0 hn hn (by omega)).trans (if_pos (by omega))).symm
  obtain ⟨g, hg⟩ : ∃ g : obj 0 ⟶ obj n ⊗ obj n, g ≠ 0 := by
    by_contra! hcon
    have : Subsingleton (obj 0 ⟶ obj n ⊗ obj n) := ⟨fun a b => by rw [hcon a, hcon b]⟩
    rw [Module.finrank_zero_of_subsingleton] at h0
    exact one_ne_zero h0
  have hp := VerlindeCat.pow_eq_mul_of_centralize (by norm_num : 2 ≤ 8) isPrimitiveRoot_root
    (by omega) (by omega) (by norm_num) h hg
  rw [← pow_add, zero_mul, pow_zero, ← mul_two] at hp
  exact hpow (isPrimitiveRoot_root_thirtyTwo.dvd_of_pow_eq_one _ hp.symm)

/-- The Müger centre of the centralizer of the fermion is a copy of super vector spaces. -/
theorem exists_superVec_centralizer [IsFusion ℂ (centralizer fermionClass).FullSubcategory]
    (hs : ∀ a, Simple (evenObj a))
    (hsurj : ∀ Z : (centralizer fermionClass).FullSubcategory, Simple Z →
      ∃ a, Nonempty (Z ≅ evenObj a)) :
    ∃ (e : (SuperVec ℂ).1 ⥤ (centralizer fermionClass).FullSubcategory) (_ : e.Braided),
      e.Additive ∧ e.Linear ℂ ∧ e.Full ∧ e.Faithful ∧
        e.essImage = mugerCenter (centralizer fermionClass).FullSubcategory := by
  have hM := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  let _ : RigidCategory (VerlindeCat root) := IsMultitensor.rigidCategory ℂ _
  obtain ⟨h61, ⟨e66⟩, hβ⟩ := fermion
  let K := centralizer fermionClass
  have h3 : (evenObj 3).obj = obj 6 := rfl
  have hψZ : mugerCenter K.FullSubcategory (evenObj 3) := (mugerCenter_iff _).2 fun Y => by
    have h : Centralize Y.obj (evenObj 3).obj :=
      h3 ▸ (centralizer_fermionClass_iff _).1 Y.property
    exact (Centralize.of_map (X := Y) (Y := evenObj 3) K.ι h).symm
  refine exists_superVec_mugerCenter (hs 3) ⟨fun i => h61.false (K.ι.mapIso i)⟩ ⟨K.isoMk e66⟩
    (ObjectProperty.hom_ext _ hβ) hψZ fun Y hY hYc => ?_
  obtain ⟨a, ⟨i⟩⟩ := hsurj Y hY
  have hc := (((mugerCenter_iff _).1 hYc Y).of_iso_left i).of_iso_right i
  have hc' : Centralize (evenObj a).obj (evenObj a).obj := hc.map K.ι
  match a with
  | ⟨0, _⟩ =>
    obtain ⟨e⟩ :=
      VerlindeCat.nonempty_weylSeq_zero_iso (by norm_num : 2 ≤ 8) isPrimitiveRoot_root
    exact Or.inl ⟨i ≪≫ K.isoMk e⟩
  | ⟨1, _⟩ => exact (not_centralize_self 2 (by norm_num) (by norm_num) hc').elim
  | ⟨2, _⟩ => exact (not_centralize_self 4 (by norm_num) (by norm_num) hc').elim
  | ⟨3, _⟩ => exact Or.inr ⟨i⟩

/-- **The super Witt class of level six has square one.** -/
theorem sq_map_wittClass_eq_one (S : WittGroup.{0, 0} ℂ →* SuperWittGroup.{0, 0} ℂ)
    (hS : ∀ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
      IsSuperization ℂ C.Obj P.emb → S (WittGroup.mk C) = PresentedGroup.of P) :
    S (WittGroup.mk category) ^ 2 = 1 := by
  have hM := VerlindeCat.isFusion (by norm_num) isPrimitiveRoot_root
  let _ : RigidCategory (VerlindeCat root) := IsMultitensor.rigidCategory ℂ _
  obtain ⟨hD, hs, hsurj, hrev⟩ := evenObj_data
  obtain ⟨h61, ⟨e66⟩, hβ⟩ := fermion
  let K := centralizer fermionClass
  obtain ⟨e, _, _, _, _, _, he⟩ := exists_superVec_centralizer hs hsurj
  let D : SuperBraidedFusionCat.{0, 0} ℂ :=
    ⟨K.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      e, inferInstance, hD, inferInstance, inferInstance, inferInstance, inferInstance, he⟩
  have hd : FPdimCat ℂ (VerlindeCat root) = 2 * FPdimCat ℂ K.FullSubcategory :=
    FPdimCat_eq_two_mul_of_centralizes ℂ hasTrivialMugerCenter e66 h61 K
      fun X _ => centralizer_fermionClass_iff X
  obtain ⟨P, hP⟩ := exists_superBraidedFusionCat_isSuperization category
  rw [hS category P hP]
  let t : D.Obj ⥤ category.Obj := K.ι
  let _ : t.Braided := (inferInstance : K.ι.Braided)
  have : t.Additive := (inferInstance : K.ι.Additive)
  have : t.Linear ℂ := (inferInstance : K.ι.Linear ℂ)
  have : t.Full := (inferInstance : K.ι.Full)
  have : t.Faithful := (inferInstance : K.ι.Faithful)
  exact sq_of_superization_eq_one_of_isBraidedEquivalent_reverse category P D hP t hd hrev

/-- The Gauss sum `τ⁻` at level six is `2 [2]² (s⁻³ - s)`. -/
theorem gaussSum_twist_neg_one :
    gaussSum ℂ (VerlindeCat.twist root) (-1) =
      2 * ((root : ℂ) ^ 2 + ((root : ℂ) ^ 2)⁻¹) ^ 2 * (((root : ℂ) ^ 3)⁻¹ - root) := by
  have h16 := root_pow_sixteen
  rw [VerlindeCat.gaussSum_twist (by norm_num : 2 ≤ 8) isPrimitiveRoot_root]
  simp only [Units.val_neg, Units.val_one, zpow_neg_one, Finset.sum_range_succ,
    Finset.sum_range_zero, show (8 : ℕ) - 1 = 7 from rfl, zero_add]
  set q : ℂ := (root : ℂ) ^ 2 with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ root.ne_zero
  have hu : ((root ^ 2 : ℂˣ) : ℂ) = q := Units.val_pow_eq_pow_val _ _
  have hq8 : q ^ 8 = -1 := by rw [hq, ← pow_mul]; exact h16
  have hd : q - q⁻¹ ≠ 0 := fun h => by
    have h2 : q ^ 2 = 1 := by
      rw [sub_eq_zero] at h
      rw [sq]
      nth_rw 2 [h]
      exact mul_inv_cancel₀ hq0
    rw [show q ^ 8 = (q ^ 2) ^ 4 by ring, h2, one_pow] at hq8
    norm_num at hq8
  have key : ∀ n : ℕ, QuantumGroup.qInt (root ^ 2) (n : ℤ) = (q ^ n - (q ^ n)⁻¹) / (q - q⁻¹) :=
    fun n => by
      rw [QuantumGroup.qInt_eq_div _ (by rw [hu]; exact hd), hu, zpow_natCast, zpow_neg,
        zpow_natCast]
  have hsym : ∀ m n : ℕ, m + n = 8 →
      QuantumGroup.qInt (root ^ 2) (m : ℤ) = QuantumGroup.qInt (root ^ 2) (n : ℤ) := fun m n h => by
    have hp : q ^ m = -(q ^ n)⁻¹ := by
      rw [← inv_neg]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_neg, ← pow_add, h, hq8, neg_neg]
    rw [key, key, hp, inv_neg, inv_inv]
    ring
  have h2 : QuantumGroup.qInt (root ^ 2) ((2 : ℕ) : ℤ) = q + q⁻¹ := by
    rw [key, div_eq_iff hd]
    ring
  have h4 : QuantumGroup.qInt (root ^ 2) ((4 : ℕ) : ℤ) ^ 2 = 2 * (q + q⁻¹) ^ 2 := by
    have hq4 : q ^ 4 = Complex.I := by rw [hq, ← pow_mul]; exact root_pow_eight
    rw [key, hq4, Complex.inv_I, div_pow, div_eq_iff (pow_ne_zero _ hd)]
    field_simp
    linear_combination (4 * q ^ 4) * Complex.I_sq - 2 * hq8
  have h0 : QuantumGroup.qInt (root ^ 2) ((1 : ℕ) : ℤ) = 1 := by
    rw [key, pow_one, div_self hd]
  have e : ∀ i : ℕ, (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := fun i => by push_cast; rfl
  simp only [e, Nat.reduceAdd, Nat.reduceMul]
  rw [hsym 7 1 rfl, hsym 6 2 rfl, hsym 5 3 rfl, h0, h2, h4]
  have h1 : ∀ a b : ℕ, a = 2 * 8 + b → ((root : ℂ) ^ a)⁻¹ = -((root : ℂ) ^ b)⁻¹ := fun a b h => by
    rw [h, pow_add, h16, neg_one_mul, inv_neg]
  have hr : ((root : ℂ) ^ 15)⁻¹ = -root := inv_eq_of_mul_eq_one_right (by linear_combination -h16)
  rw [h1 48 32 rfl, h1 32 16 rfl, h1 16 0 rfl, h1 24 8 rfl, h1 35 19 rfl, h1 19 3 rfl, hr]
  simp only [pow_zero, inv_one]
  ring

/-- The sixteenth power of the Gauss sum is a negative real number. -/
theorem exists_neg_gaussSum_twist_neg_one_pow :
    ∃ r : ℝ, r < 0 ∧ gaussSum ℂ (VerlindeCat.twist root) (-1) ^ 16 = (r : ℂ) := by
  have h0 : (root : ℂ) ≠ 0 := root.ne_zero
  have h8 := root_pow_eight
  have h16 := root_pow_sixteen
  -- `x = q² + q⁻²` is a square root of two
  set x : ℂ := (root : ℂ) ^ 4 + ((root : ℂ) ^ 4)⁻¹ with hx
  have hx2 : x ^ 2 = 2 := by
    rw [hx]
    field_simp
    linear_combination h16
  obtain ⟨y, hy, hy2⟩ : ∃ y : ℝ, x = (y : ℂ) ∧ y ^ 2 = 2 := by
    have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hx2.trans h.symm) with h' | h'
    · exact ⟨Real.sqrt 2, h', Real.sq_sqrt zero_le_two⟩
    · exact ⟨-Real.sqrt 2, by rw [h', Complex.ofReal_neg],
        by rw [neg_sq, Real.sq_sqrt zero_le_two]⟩
  refine ⟨-((2 * (y + 2)) ^ 16 * (y - 2) ^ 8), neg_neg_of_pos ?_, ?_⟩
  · have h1 : y + 2 ≠ 0 := fun h => by nlinarith
    have h2 : y - 2 ≠ 0 := fun h => by nlinarith
    exact mul_pos ((by decide : Even 16).pow_pos (mul_ne_zero two_ne_zero h1))
      ((by decide : Even 8).pow_pos h2)
  have hu : ((root : ℂ) ^ 2 + ((root : ℂ) ^ 2)⁻¹) ^ 2 = x + 2 := by
    rw [hx]
    field_simp
    ring
  have hv : (((root : ℂ) ^ 3)⁻¹ - root) ^ 16 = -(x - 2) ^ 8 := by
    rw [show (16 : ℕ) = 2 * 8 from rfl, pow_mul,
      show (((root : ℂ) ^ 3)⁻¹ - root) ^ 2 = ((root : ℂ) ^ 2)⁻¹ * (x - 2) by
        rw [hx]; field_simp; ring,
      mul_pow, inv_pow, ← pow_mul, h16]
    norm_num
  rw [gaussSum_twist_neg_one, mul_pow, hv, hu, hy]
  push_cast
  ring

/-- The sixteenth power of the class of level six is not neutral. -/
theorem wittClass_pow_sixteen_ne_one : category.wittClass ^ 16 ≠ 1 := by
  intro h
  obtain ⟨r, hr, he⟩ := @fpGaussSum_pow_pos_of_wittClass_pow_eq_one category
    (VerlindeCat.rightRigidCategory root) 15 h
  obtain ⟨t, ht, ht'⟩ := exists_neg_gaussSum_twist_neg_one_pow
  have : fpGaussSum (VerlindeCat root) ^ 16 = (r : ℂ) := he
  rw [isPositiveTwist.fpGaussSum_eq, ht', Complex.ofReal_inj] at this
  linarith

end LevelSix

/-- **Every Ising class is a square.** -/
theorem exists_sq_eq_wittClass_of_isIsingBraided (I : Type 1) [Category.{0} I] [Preadditive I]
    [Linear ℂ I] [MonoidalCategory I] [BraidedCategory I] [hI : IsFusion ℂ I]
    (hI' : HasTrivialMugerCenter I) (hIsing : IsIsingBraided ℂ I) :
    ∃ y : WittGroup.{0, 0} ℂ, y ^ 2 = wittClass ℂ I hI hI' := by
  let J : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hI, hI'⟩
  have hJ : IsIsingBraided ℂ J.Obj := hIsing
  have hinj := (NondegenerateBraidedFusionCat.wittClassHom_bijective ℂ).1
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  obtain ⟨X, hX⟩ := NondegenerateBraidedFusionCat.exists_isProduct LevelSix.category
    LevelSix.category
  have hXm := NondegenerateBraidedFusionCat.wittClass_eq_mul hX
  have hXof : (WittGroup.mk X : WittGroup.{0, 0} ℂ) = WittGroup.mk LevelSix.category ^ 2 :=
    hinj (by rw [map_pow, wittClassHom_mk, wittClassHom_mk, hXm, sq])
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 ((map_of_eq_one_iff_mem_zpowers S hS hJ X).2
    (by rw [hXof, map_pow, LevelSix.sq_map_wittClass_eq_one S hS]))
  rw [hXm] at hj
  have hord := NondegenerateBraidedFusionCat.orderOf_wittClass_of_isIsingBraided (C := J) hJ
  have h16 : J.wittClass ^ (16 : ℤ) = 1 := by
    rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, zpow_natCast, ← hord, pow_orderOf_eq_one]
  rcases Int.even_or_odd j with ⟨i, rfl⟩ | hodd
  · refine absurd ?_ LevelSix.wittClass_pow_sixteen_ne_one
    rw [show (16 : ℕ) = 2 * 8 from rfl, pow_mul, sq, ← hj, ← zpow_natCast, ← zpow_mul,
      show (i + i) * ((8 : ℕ) : ℤ) = 16 * i by push_cast; ring, zpow_mul, h16, one_zpow]
  · -- the fourth power of an odd number is `1` modulo `16`
    obtain ⟨c, hc⟩ : ∃ c : ℤ, j * j ^ 3 = 1 + 16 * c := by
      obtain ⟨i, rfl⟩ := hodd
      rcases Int.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨16 * t ^ 4 + 16 * t ^ 3 + 6 * t ^ 2 + t, by ring⟩
      · exact ⟨16 * t ^ 4 + 48 * t ^ 3 + 54 * t ^ 2 + 27 * t + 5, by ring⟩
    refine ⟨WittGroup.mk LevelSix.category ^ (j ^ 3), hinj ?_⟩
    change _ = wittClassHom ℂ (WittGroup.mk J)
    rw [map_pow, map_zpow, wittClassHom_mk, wittClassHom_mk, ← zpow_natCast, ← zpow_mul,
      mul_comm (j ^ 3), zpow_mul, zpow_natCast, sq, ← hj, ← zpow_mul, hc, zpow_add, zpow_mul, h16,
      one_zpow, mul_one, zpow_one]

end TensorCat
