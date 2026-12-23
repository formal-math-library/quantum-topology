import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.HalfDimension
import Canon.Lemmas.TensorCat.IsingExistence
import Canon.Lemmas.TensorCat.WittGroup.IsingSquareRoot

/-!
# Square roots of Ising classes from fermions with self-reverse centralizers

Let `C` be a non-degenerate braided fusion category with a fermion `g` whose centralizer is braided
equivalent to its own reverse.  Then the square of the Witt class of `C` is a power of the class of
an Ising category.  If the sixteenth power of the Gauss sum of `C` is negative, the exponent is odd
and the square of the class of `C` is itself the class of an Ising category.

* `TensorCat.exists_isIsingBraided_wittClass_eq_zpow`: odd powers of Ising classes are Ising
  classes;
* `TensorCat.sq_map_wittClass_eq_one_of_fermion`: the super Witt class of `C` has square one;
* `TensorCat.exists_isIsingBraided_wittClass_eq_sq`: the class of `C` is a square root of the class
  of an Ising category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat.NondegenerateBraidedFusionCat

universe v

noncomputable section

namespace TensorCat

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory
  NondegenerateBraidedFusionCat.isFusion_obj
  SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive SuperBraidedFusionCat.linear
  SuperBraidedFusionCat.monoidalCategory SuperBraidedFusionCat.braidedCategory

/-- **Odd powers of an Ising class are Ising classes.** -/
theorem exists_isIsingBraided_wittClass_eq_zpow {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
    {I₀ : NondegenerateBraidedFusionCat.{v, v} k} (hI : IsIsingBraided k I₀.Obj) {j : ℤ}
    (hj : Odd j) :
    ∃ I : NondegenerateBraidedFusionCat.{v, v} k,
      IsIsingBraided k I.Obj ∧ I.wittClass = I₀.wittClass ^ j := by
  obtain ⟨I, h, hx⟩ := (mem_zpowers_iff_exists_isFermionFour hI (I₀.wittClass ^ j)).1
    (Subgroup.zpow_mem_zpowers _ j)
  refine ⟨I, h.isPointed_or_isIsingBraided.resolve_left fun hp => ?_, hx⟩
  -- the class of a pointed category has order dividing eight
  obtain ⟨ω, h8, hω⟩ := h.exists_hasPointedInvariant hp
  obtain ⟨L, hL, hL'⟩ := exists_hasPointedInvariant_pow hω 8
  have h1 : I₀.wittClass ^ (j * 8) = 1 := by
    rw [zpow_mul, ← hx, show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, zpow_natCast, ← hL',
      wittClass_eq_one_iff_of_hasPointedInvariant hL, h8]
  have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
  rw [orderOf_wittClass_of_isIsingBraided hI] at h2
  obtain ⟨i, rfl⟩ := hj
  omega

/-- **The super Witt class of a category with a fermion whose centralizer is its own reverse has
square one.** -/
theorem sq_map_wittClass_eq_one_of_fermion (S : WittGroup.{0, 0} ℂ →* SuperWittGroup.{0, 0} ℂ)
    (hS : ∀ (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) (P : SuperBraidedFusionCat.{0, 0} ℂ),
      IsSuperization ℂ C.Obj P.emb → S (WittGroup.mk C) = PresentedGroup.of P)
    (C : NondegenerateBraidedFusionCat.{0, 0} ℂ) {g : C.Obj} (e : g ⊗ g ≅ 𝟙_ C.Obj)
    (hg : IsEmpty (g ≅ 𝟙_ C.Obj)) (hβ : (β_ g g).hom = (-1 : ℂ) • 𝟙 (g ⊗ g))
    (P : ObjectProperty C.Obj) [IsThickMonoidal P]
    (hP : ∀ X : C.Obj, Simple X → (P X ↔ Centralize X g))
    (hrev : IsBraidedEquivalent ℂ P.FullSubcategory (RevBraided P.FullSubcategory)) :
    S (WittGroup.mk C) ^ 2 = 1 := by
  have hC := hasTrivialMugerCenter_obj C
  let _ : RigidCategory C.Obj := IsMultitensor.rigidCategory ℂ _
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C.Obj)
  have := IsMultifusion.toIsSemisimple (k := ℂ) (C := C.Obj)
  have hD : IsFusion ℂ P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory ℂ P
  have hd : FPdimCat ℂ C.Obj = 2 * FPdimCat ℂ P.FullSubcategory :=
    FPdimCat_eq_two_mul_of_centralizes ℂ hC e hg P hP
  have : Simple (𝟙_ C.Obj) := IsFusion.simple_unit ℂ _
  have hgs : Simple g := simple_of_tensorIso_unit e e
  have hPg : P g := (hP g hgs).2 ((doubleBraiding_fermion_self ℂ hβ).trans (one_smul _ _))
  -- the fermion spans the Müger centre of its centralizer
  have hgP : centralizer P g := (centralizer_iff_forall_simpleClass ℂ P g).2 fun a ha =>
    ((hP _ inferInstance).1 ha).symm
  obtain ⟨s, _, _, _, _, _, hs⟩ := exists_superVec_mugerCenter (K := P.FullSubcategory)
    (ψ := ⟨g, hPg⟩) ((SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) P _).2 hgs)
    ⟨fun i => hg.false (P.ι.mapIso i)⟩ ⟨P.isoMk e⟩ (ObjectProperty.hom_ext _ hβ)
    ((mugerCenter_iff _).2 fun Y => Centralize.of_map P.ι (hgP _ Y.property))
    fun Y hY hYc => by
      have := (SemisimpleAbelian.simple_fullSubcategory_iff (k := ℂ) P Y).1 hY
      refine or_iff_not_imp_left.2 fun h => ?_
      obtain ⟨i⟩ := FurtherProofs.EmergentFermions.nonempty_iso_of_centralizer ℂ P hC hd.le Y.obj
        g (fun Z hZ => ((mugerCenter_iff _).1 hYc ⟨Z, hZ⟩).map P.ι) hgP
        ⟨fun i => h ⟨P.isoMk i⟩⟩ hg
      exact ⟨P.isoMk i⟩
  let D : SuperBraidedFusionCat.{0, 0} ℂ :=
    ⟨P.FullSubcategory, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      s, inferInstance, hD, inferInstance, inferInstance, inferInstance, inferInstance, hs⟩
  obtain ⟨Q, hQ⟩ := exists_superBraidedFusionCat_isSuperization C
  rw [hS C Q hQ]
  let t : D.Obj ⥤ C.Obj := P.ι
  let _ : t.Braided := (inferInstance : P.ι.Braided)
  have : t.Additive := (inferInstance : P.ι.Additive)
  have : t.Linear ℂ := (inferInstance : P.ι.Linear ℂ)
  have : t.Full := (inferInstance : P.ι.Full)
  have : t.Faithful := (inferInstance : P.ι.Faithful)
  exact sq_of_superization_eq_one_of_isBraidedEquivalent_reverse C Q D hQ t hd hrev

/-- **A square root of the class of an Ising category.** Let the centralizer of a fermion in a
non-degenerate braided fusion category be braided equivalent to its own reverse, and the sixteenth
power of the Gauss sum a negative number.  Then the square of the class of the category is the
class of an Ising category. -/
theorem exists_isIsingBraided_wittClass_eq_sq (C : NondegenerateBraidedFusionCat.{0, 0} ℂ)
    [RightRigidCategory C.Obj] {g : C.Obj} (e : g ⊗ g ≅ 𝟙_ C.Obj)
    (hg : IsEmpty (g ≅ 𝟙_ C.Obj)) (hβ : (β_ g g).hom = (-1 : ℂ) • 𝟙 (g ⊗ g))
    (P : ObjectProperty C.Obj) [IsThickMonoidal P]
    (hP : ∀ X : C.Obj, Simple X → (P X ↔ Centralize X g))
    (hrev : IsBraidedEquivalent ℂ P.FullSubcategory (RevBraided P.FullSubcategory))
    (hneg : ∃ r : ℝ, r < 0 ∧ fpGaussSum C.Obj ^ 16 = (r : ℂ)) :
    ∃ I : NondegenerateBraidedFusionCat.{0, 0} ℂ,
      IsIsingBraided ℂ I.Obj ∧ I.wittClass = C.wittClass ^ 2 := by
  have hinj := (wittClassHom_bijective ℂ).1
  obtain ⟨S, hS⟩ := exists_hom_superWitt ℂ
  obtain ⟨I, _, _, _, _, _, hI, hI'⟩ := exists_isIsingBraided ℂ
  let J : NondegenerateBraidedFusionCat.{0, 0} ℂ :=
    ⟨I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hI,
      hI'.hasTrivialMugerCenter ℂ⟩
  have hJ : IsIsingBraided ℂ J.Obj := hI'
  obtain ⟨X, hX⟩ := exists_isProduct C C
  have hXm := wittClass_eq_mul hX
  have hXof : (WittGroup.mk X : WittGroup.{0, 0} ℂ) = WittGroup.mk C ^ 2 :=
    hinj (by rw [map_pow, wittClassHom_mk, wittClassHom_mk, hXm, sq])
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 ((map_of_eq_one_iff_mem_zpowers S hS hJ X).2
    (by rw [hXof, map_pow, sq_map_wittClass_eq_one_of_fermion S hS C e hg hβ P hP hrev]))
  rw [hXm, ← sq] at hj
  rcases Int.even_or_odd j with ⟨i, rfl⟩ | hodd
  · obtain ⟨t, ht, ht'⟩ := hneg
    obtain ⟨r, hr, he⟩ := fpGaussSum_pow_pos_of_wittClass_pow_eq_one C (n := 15) (by
      have h16 : J.wittClass ^ (16 : ℤ) = 1 := by
        rw [show (16 : ℤ) = ((16 : ℕ) : ℤ) from rfl, zpow_natCast,
          ← orderOf_wittClass_of_isIsingBraided hJ, pow_orderOf_eq_one]
      rw [show 15 + 1 = 2 * 8 from rfl, pow_mul, ← hj, ← zpow_natCast, ← zpow_mul,
        show (i + i) * ((8 : ℕ) : ℤ) = 16 * i by push_cast; ring, zpow_mul, h16, one_zpow])
    rw [ht', Complex.ofReal_inj] at he
    linarith
  · rw [← hj]
    exact exists_isIsingBraided_wittClass_eq_zpow hJ hodd

end TensorCat
