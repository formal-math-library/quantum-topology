/-
The centralizer of an invertible object of order two in a non-degenerate category.
-/
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.ModularExtension.SlightlyDegenerateModels
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.Lemmas.TensorCat.RelativeCenter
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading

/-!
# The centralizer of a fermion

* `TensorCat.FPdimCat_eq_two_mul_of_centralizes`: in a braided fusion category with trivial
  Müger centre, the objects that centralize an object `g` with `g ⊗ g ≅ 𝟙` other than the unit
  form a subcategory of half the dimension.
* `TensorCat.centralizer_essImage_iff_centralize_fermionLine`: the centralizer of the image of
  super vector spaces is that of the image of the odd line.
* `TensorCat.exists_fermion_of_braided`: the image of the odd line is a fermion.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

section Half

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- **The centralizer of an object of order two.** In a braided fusion category with trivial
Müger centre let `g` be an object with `g ⊗ g ≅ 𝟙` that is not the unit, and `P` a fusion
subcategory whose simple objects are those centralizing `g`.  Then the dimension of the
category is twice that of `P`. -/
theorem FPdimCat_eq_two_mul_of_centralizes (hC : HasTrivialMugerCenter C) {g : C}
    (e : g ⊗ g ≅ 𝟙_ C) (hg : IsEmpty (g ≅ 𝟙_ C)) (P : ObjectProperty C) [IsThickMonoidal P]
    [IsFusion k P.FullSubcategory]
    (hP : ∀ X : C, Simple X → (P X ↔ Centralize X g)) :
    FPdimCat k C = 2 * FPdimCat k P.FullSubcategory := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hgs : Simple g := simple_of_tensorIso_unit e e
  have : (tensorLeft g).IsEquivalence := isEquivalence_tensorLeft_of_tensorIso e e
  have hsimple : ∀ a : SimpleClass C, Simple (g ⊗ a.out) := fun a =>
    (simple_obj_iff (tensorLeft g) a.out).2 inferInstance
  have hne : ∀ a : SimpleClass C, 𝟙 (g ⊗ a.out) ≠ 0 := fun a => have := hsimple a; id_nonzero _
  have hex : ∀ a : SimpleClass C, ∃ c : k,
      (β_ g a.out).hom ≫ (β_ a.out g).hom = c • 𝟙 (g ⊗ a.out) := fun a =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k _ (hsimple a) _
  choose m hm using hex
  have hsymm : ∀ a, (β_ a.out g).hom ≫ (β_ g a.out).hom = m a • 𝟙 (a.out ⊗ g) := fun a => by
    rw [← cancel_epi (β_ g a.out).hom, reassoc_of% (hm a), Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, Category.comp_id]
  have hsq : ∀ a, m a * m a = 1 := fun a => by
    have h2 := doubleBraiding_tensor_right_of_smul (hsymm a) (hsymm a)
    have h3 : (β_ a.out (g ⊗ g)).hom ≫ (β_ (g ⊗ g) a.out).hom = 𝟙 _ :=
      (centralize_unit_right a.out).of_iso_right e.symm
    rw [h3] at h2
    have h5 : 𝟙 (a.out ⊗ (g ⊗ g)) ≠ 0 := fun h0 => by
      apply SimpleClass.id_out_ne_zero a
      let i : a.out ⊗ (g ⊗ g) ≅ a.out := whiskerLeftIso a.out e ≪≫ ρ_ a.out
      rw [← i.inv_hom_id, ← Category.id_comp i.hom, h0, zero_comp, comp_zero]
    have h4 : (m a * m a - 1) • 𝟙 (a.out ⊗ (g ⊗ g)) = 0 := by
      rw [sub_smul, ← h2, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right h5)
  have hmul : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
      m z = m x * m y := fun x y z hz => by
    have := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hz)
    obtain ⟨f, hf⟩ := exists_ne (0 : z.out ⟶ x.out ⊗ y.out)
    obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_comp_eq_id
      (exists_bicone_simple k (x.out ⊗ y.out)) hf
    have h := doubleBraiding_of_retract_of_smul ⟨f, r, hr⟩
      (doubleBraiding_tensor_right_of_smul (hm x) (hm y))
    rw [hm z] at h
    have h4 : (m z - m x * m y) • 𝟙 (g ⊗ z.out) = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right (hne z))
  have hneg : ∀ a, m a ≠ 1 → m a = -1 := fun a ha =>
    ((mul_self_eq_one_iff.1 (hsq a)).resolve_left ha)
  let deg : SimpleClass C → ℤˣ := fun a => if m a = 1 then 1 else -1
  have hdeg : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
      deg z = deg x * deg y := fun x y z hz => by
    have h2 : (-1 : k) ≠ 1 := fun h => two_ne_zero (α := k) (by linear_combination -h)
    by_cases hx : m x = 1 <;> by_cases hy : m y = 1 <;>
      simp [deg, hmul x y z hz, hx, hy, hneg x, hneg y, h2]
  let γ := Grading.ofSimpleClassDegree k deg hdeg
  have hmem : ∀ a, γ.component (deg a) a.out := fun a c hc => by
    obtain ⟨f, hf⟩ := hc
    change deg c = deg a
    rw [show c = a from by_contra fun hne => hf (SimpleClass.homOrthogonal_out.eq_zero hne f)]
  have hcent : ∀ a, Centralize a.out g ↔ m a = 1 := fun a => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : (m a - 1) • 𝟙 (g ⊗ a.out) = 0 := by
        rw [sub_smul, ← hm a, one_smul, show (β_ g a.out).hom ≫ (β_ a.out g).hom = 𝟙 _ from h.symm,
          sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (hne a))
    · exact Centralize.symm (by rw [Centralize, hm a, h, one_smul])
  have hex' : ∃ a, m a ≠ 1 := by
    by_contra hall
    push Not at hall
    have hg' : mugerCenter C g := mugerCenter_of_forall_simple k fun S hS => by
      obtain ⟨a, ⟨i⟩⟩ := SimpleClass.exists_nonempty_iso_out S hS
      exact ((hcent a).2 (hall a)).symm.of_iso_right i.symm
    obtain ⟨j⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hC g hgs hg'
    exact hg.false j
  have hfaith : γ.IsFaithful := by
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact ⟨𝟙_ C, γ.unit_mem, Simple.not_isZero _⟩
    · obtain ⟨a, ha⟩ := hex'
      refine ⟨a.out, ?_, Simple.not_isZero _⟩
      have h := hmem a
      rwa [show deg a = -1 from if_neg ha] at h
  have hdecd : ∀ a, (P a.out ↔ deg a = 1) := fun a => by
    rw [hP a.out inferInstance, hcent]
    by_cases h : m a = 1 <;> simp [deg, h]
  have hS := γ.sum_FPdim_sq_eq_one k hfaith hmem (-1)
  rw [FPdimCat_fullSubcategory k P,
    Finset.sum_congr rfl (fun a _ => if_congr (hdecd a) rfl rfl), two_mul]
  nth_rewrite 2 [← hS]
  rw [← Finset.sum_add_distrib, FPdimCat, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases Int.units_eq_one_or (deg a) with h | h <;> simp [h]

end Half

section SuperVec

variable {k : Type w} [Field k] {M : Type u} [Category.{v} M] [Preadditive M]
  [MonoidalCategory M] [BraidedCategory M]

/-- An object centralizes the image of super vector spaces exactly when it centralizes the
image of the odd line. -/
theorem centralizer_essImage_iff_centralize_fermionLine [MonoidalPreadditive M]
    (s : (SuperVec k).1 ⥤ M) [s.Braided] [s.Additive] (X : M) :
    centralizer s.essImage X ↔ Centralize X (s.obj (SuperVec.fermionLine k)) := by
  refine ⟨fun h => h _ (s.obj_mem_essImage _), fun h Y hY => ?_⟩
  obtain ⟨V, ⟨i⟩⟩ := hY
  refine Centralize.of_iso_right i ?_
  obtain ⟨J, _, a, π, ι, hd⟩ := (SuperVec.pointData k).decomp_pt V
  have hpt : ∀ b, Centralize X (s.obj ((SuperVec.pointData k).pt b)) := by
    rintro (_ | _)
    · exact (centralize_unit_right X).of_iso_right (Functor.Monoidal.εIso s)
    · exact h
  have hid : 𝟙 (X ⊗ s.obj V) = ∑ j, X ◁ s.map (π j) ≫ X ◁ s.map (ι j) := by
    rw [← whiskerLeft_id, ← s.map_id, ← hd, s.map_sum, whiskerLeft_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [s.map_comp, whiskerLeft_comp]
  change (β_ X (s.obj V)).hom ≫ (β_ (s.obj V) X).hom = 𝟙 (X ⊗ s.obj V)
  rw [← Category.id_comp ((β_ X (s.obj V)).hom ≫ (β_ (s.obj V) X).hom), hid, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, doubleBraiding_naturality_right]
  have h2 : (β_ X (s.obj ((SuperVec.pointData k).pt (a j)))).hom ≫
      (β_ (s.obj ((SuperVec.pointData k).pt (a j))) X).hom = 𝟙 _ := hpt (a j)
  rw [reassoc_of% h2]

/-- The image of the odd line under a braided additive functor is a fermion: its square is the
unit, its self-braiding is `-1`, and it is not the unit. -/
theorem exists_fermion_of_braided [CharZero k] [Linear k M] (F : (SuperVec k).1 ⥤ M) [F.Braided]
    [F.Additive] (h1 : 𝟙 (𝟙_ M) ≠ 0) :
    Nonempty (F.obj (SuperVec.fermionLine k) ⊗ F.obj (SuperVec.fermionLine k) ≅ 𝟙_ M) ∧
      (β_ (F.obj (SuperVec.fermionLine k)) (F.obj (SuperVec.fermionLine k))).hom =
        -𝟙 (F.obj (SuperVec.fermionLine k) ⊗ F.obj (SuperVec.fermionLine k)) ∧
      IsEmpty (F.obj (SuperVec.fermionLine k) ≅ 𝟙_ M) := by
  have hneg := braiding_self_eq_neg_id_of_braided F (SuperVec.fermionLine k)
    (VecG.braiding_single_sVec k)
  refine ⟨⟨Functor.Monoidal.μIso F _ _ ≪≫ F.mapIso (SuperVec.pointData k).m ≪≫
    (Functor.Monoidal.εIso F).symm⟩, hneg, ⟨fun i => ?_⟩⟩
  have hn := BraidedCategory.braiding_naturality i.hom i.hom
  have hu : (β_ (𝟙_ M) (𝟙_ M)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  rw [hneg, hu, Preadditive.neg_comp, Category.id_comp, Category.comp_id] at hn
  have h2 : (2 : k) • (i.hom ⊗ₘ i.hom) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hn]
    exact neg_add_cancel _
  have h3 : (i.hom ⊗ₘ i.hom) = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  apply h1
  have h4 : (i.inv ⊗ₘ i.inv) ≫ (i.hom ⊗ₘ i.hom) = 𝟙 (𝟙_ M ⊗ 𝟙_ M) := by
    rw [tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id]
  rw [h3, comp_zero] at h4
  rw [← (λ_ (𝟙_ M)).inv_hom_id, ← Category.id_comp (λ_ (𝟙_ M)).hom, ← h4, zero_comp, comp_zero]

end SuperVec

end TensorCat
