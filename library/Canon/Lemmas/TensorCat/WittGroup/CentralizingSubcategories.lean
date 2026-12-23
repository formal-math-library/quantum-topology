/-
Fusion subcategories with small intersection centralize each other.
-/
import Canon.Lemmas.DeligneProduct.Generation
import Canon.Lemmas.TensorCat.BosonOfFixed
import Canon.Lemmas.TensorCat.CentralizerGeneration
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SubcategoryCentralizer
import Canon.Lemmas.TensorCat.WittGroup.SuperPairs

/-!
# Subcategories over super vector spaces with trivial intersection centralize each other

Let `e : sVec ⥤ D` embed super vector spaces onto the Müger centre of a braided fusion category
and write `f` for the image of the odd line.

* `TensorCat.SuperSubcategory.hom_fermion_tensor_dual_eq_zero`: `f` is no constituent of
  `a ⊗ a*` for a simple `a`, as `f` fixes no simple object.
* `TensorCat.SuperSubcategory.simple_tensor_of_centralizing`: if `K ⊓ K'` is the Müger centre,
  the tensor product of simple objects of `K` and of `K'` is simple.
* `TensorCat.SuperSubcategory.le_centralizer_of_inf_le`: if moreover the invertible simple
  objects of `K` are transparent, every subcategory `L` with `K ⊓ L` in the Müger centre
  centralizes `K` (compare Davydov, Nikshych and Ostrik, *On the structure of the Witt group*,
  §4.3).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

universe v u

namespace TensorCat

namespace SuperSubcategory

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  (e : (SuperVec k).1 ⥤ D) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

include k in
omit [e.Linear k] [e.Full] [e.Faithful] in
/-- The image of the odd line is no constituent of `a ⊗ a*` for a simple object `a`. -/
theorem hom_fermion_tensor_dual_eq_zero (he : e.essImage = mugerCenter D) (a a' : D) [Simple a]
    [ExactPairing a a'] (g : e.obj (SuperVec.fermionLine k) ⟶ a ⊗ a') : g = 0 := by
  by_contra hg
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k e
  have hsimple : Simple (e.obj (SuperVec.fermionLine k)) := simple_of_tensor_self_iso_unit k t
  have hfa : Simple (e.obj (SuperVec.fermionLine k) ⊗ a) :=
    (IsInvertible.of_tensorIso t t).simple_tensor_left k a
  let g' : e.obj (SuperVec.fermionLine k) ⊗ a ⟶ a :=
    (tensorRightHomEquiv (e.obj (SuperVec.fermionLine k)) a a' a).symm g
  have hg' : g' ≠ 0 := fun h0 => hg (by
    rw [← (tensorRightHomEquiv (e.obj (SuperVec.fermionLine k)) a a' a).apply_symm_apply g]
    change (tensorRightHomEquiv _ _ _ a) g' = 0
    rw [h0]
    simp [tensorRightHomEquiv])
  have : IsIso g' := isIso_of_hom_simple hg'
  have hc : mugerCenter D (e.obj (SuperVec.fermionLine k)) := he ▸ e.obj_mem_essImage _
  have h1 := (braiding_self_eq_id_of_fixed k _ a t (asIso g') ((mugerCenter_iff D).1 hc _)
    ((mugerCenter_iff D).1 hc a)).1
  rw [SuperVec.braiding_map_fermionLine k e] at h1
  have h2 : Simple (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) :=
    (IsInvertible.of_tensorIso t t).simple_tensor_left k _
  refine id_nonzero (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) ?_
  have h3 : (2 : k) • 𝟙 (e.obj (SuperVec.fermionLine k) ⊗ e.obj (SuperVec.fermionLine k)) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    simp
  exact (smul_eq_zero.1 h3).resolve_left two_ne_zero

include k in
/-- If a simple object `a` has `a ⊗ a*` in the Müger centre, it is invertible. -/
theorem isInvertible_of_tensor_dual_mem (he : e.essImage = mugerCenter D) (a a' : D) [Simple a]
    [ExactPairing a a'] (h : mugerCenter D (a ⊗ a')) : IsInvertible a := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  have := IsFusion.simple_unit k D
  have hη : η_ a a' ≠ 0 := fun h0 => id_nonzero a (by
    have hz := ExactPairing.evaluation_coevaluation a a'
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    calc 𝟙 a = (λ_ a).inv ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ (ρ_ a).hom := by simp
      _ = 0 := by rw [← hz, zero_comp, comp_zero])
  have ha' : Simple a' := IsMultitensor.simple_of_exactPairing k a a'
  obtain ⟨r⟩ := nonempty_retract_of_hom_ne_zero k (η_ a a') hη
  obtain ⟨c, hc⟩ := Pivotal.exists_eq_smul_coevaluation a a'
    (IsLocallyFinite.exists_eq_smul_id_of_simple k a' inferInstance) r.i
  -- every morphism from a simple object factors through the coevaluation
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨j⟩⟩ := exists_bicone_simple k (a ⊗ a')
  have hfac : ∀ l, ∃ q : S l ⟶ 𝟙_ D, b.ι l ≫ j.inv = q ≫ r.i := by
    intro l
    have := hS l
    have hl : mugerCenter D (S l) :=
      centralizer_of_retract ⟨b.ι l ≫ j.inv, j.hom ≫ b.π l, by simp⟩ h
    rcases iso_unit_or_iso_map_fermionLine k e he hl with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · obtain ⟨c', hc'⟩ := Pivotal.exists_eq_smul_coevaluation a a'
        (IsLocallyFinite.exists_eq_smul_id_of_simple k a' inferInstance)
        (i.inv ≫ b.ι l ≫ j.inv)
      have hc0 : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact id_nonzero (𝟙_ D) (by rw [← r.retract, hc, zero_comp])
      refine ⟨(c' / c) • i.hom, ?_⟩
      rw [hc, Linear.comp_smul, Linear.smul_comp, smul_smul, mul_div_cancel₀ _ hc0,
        ← Linear.comp_smul, ← hc', Iso.hom_inv_id_assoc]
    · refine ⟨0, ?_⟩
      rw [zero_comp, ← cancel_epi i.inv, comp_zero]
      exact hom_fermion_tensor_dual_eq_zero e he a a' _
  choose q hq using hfac
  have hid : ∃ p : a ⊗ a' ⟶ 𝟙_ D, p ≫ r.i = 𝟙 _ := ⟨∑ l, j.hom ≫ b.π l ≫ q l, by
    simp only [Preadditive.sum_comp, Category.assoc, ← hq]
    simp only [← Category.assoc _ _ j.inv, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
      IsBilimit.total hb]
    simp⟩
  obtain ⟨p, hp⟩ := hid
  have hpr : p = r.r := by
    rw [← Category.comp_id p, ← r.retract, ← Category.assoc, hp, Category.id_comp]
  let iso : a ⊗ a' ≅ 𝟙_ D := ⟨r.r, r.i, hpr ▸ hp, r.retract⟩
  exact IsInvertible.of_tensorIso iso ((β_ a' a) ≪≫ iso)

include k in
/-- If `K` meets its centralizer in the Müger centre, the tensor product of a simple object of
`K` and a simple object centralizing `K` is simple. -/
theorem simple_tensor_of_centralizing (he : e.essImage = mugerCenter D) (K : ObjectProperty D)
    [IsThickMonoidal K] (hK : K ⊓ centralizer K ≤ mugerCenter D) (a b : D) [Simple a] [Simple b]
    (ha : K a) (hb : centralizer K b) (hab : 𝟙 (a ⊗ b) ≠ 0) : Simple (a ⊗ b) := by
  classical
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have := IsLocallyFinite.hasFiniteBiproducts k D
  have := IsFusion.simple_unit k D
  obtain ⟨e1⟩ := SimpleClass.nonempty_out_mk_iso (𝟙_ D)
  obtain ⟨DA⟩ := nonempty_decomposition_out k ((aᘁ : D) ⊗ a)
  obtain ⟨DB⟩ := nonempty_decomposition_out k (b ⊗ (bᘁ : D))
  have o : HomOrthogonal fun c : SimpleClass D => c.out := by
    obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ (i : SimpleClass D) (f : i.out ⟶ i.out), ∃ c : k, f = c • 𝟙 i.out :=
    fun i => IsLocallyFinite.exists_eq_smul_id_of_simple k i.out inferInstance
  have hidx : ∀ j j', DA.idx j = DB.idx j' → DA.idx j = SimpleClass.mk (𝟙_ D) := by
    intro j j' hjj
    have h1 : K (DA.idx j).out := K.prop_of_retract ⟨_, _, DA.ι_π j⟩
      (K.prop_tensor (IsThickMonoidal.prop_rightDual k K ha) ha)
    have h2 : centralizer K (DA.idx j).out := by
      rw [hjj]
      exact centralizer_of_retract ⟨_, _, DB.ι_π j'⟩
        (centralizer_tensor hb (IsThickMonoidal.prop_rightDual k (centralizer K) hb))
    rcases iso_unit_or_iso_map_fermionLine k e he (hK _ ⟨h1, h2⟩) with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · rw [← SimpleClass.mk_out (DA.idx j)]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨i⟩
    · have h3 := hom_fermion_tensor_dual_eq_zero e he a (aᘁ : D)
        (i.inv ≫ DA.ι j ≫ (β_ (aᘁ : D) a).hom)
      refine absurd ?_ (SimpleClass.id_out_ne_zero (DA.idx j))
      have h4 : DA.ι j = 0 := by
        rw [← cancel_epi i.inv, ← cancel_mono (β_ (aᘁ : D) a).hom, Category.assoc, h3, comp_zero,
          zero_comp]
      rw [← DA.ι_π j, h4, zero_comp]
  have hbij := tensorHomLinear_bijective_of_decomposition (k := k) a a b b (aᘁ : D) (bᘁ : D) o
    hs SimpleClass.id_out_ne_zero e1 DA DB hidx
  obtain ⟨i, ⟨iso⟩⟩ := (nonempty_decomposition_out k (a ⊗ b)).some.exists_iso_of_scalarEnd
    (exists_eq_smul_id_tensor_of_surjective hbij.2
      (IsLocallyFinite.exists_eq_smul_id_of_simple k a inferInstance)
      (IsLocallyFinite.exists_eq_smul_id_of_simple k b inferInstance))
    hab SimpleClass.id_out_ne_zero
  exact Simple.of_iso iso

include k in
/-- **Subcategories with trivial intersection centralize each other.**  Let `K` meet its
centralizer in the Müger centre and let its invertible simple objects be transparent.  A fusion
subcategory `L` whose intersection with `K` is in the Müger centre centralizes `K`. -/
theorem le_centralizer_of_inf_le (he : e.essImage = mugerCenter D) (K L : ObjectProperty D)
    [IsThickMonoidal K] [IsThickMonoidal L] (hK : K ⊓ centralizer K ≤ mugerCenter D)
    (hinv : ∀ a : D, Simple a → K a → IsInvertible a → mugerCenter D a)
    (hKL : K ⊓ L ≤ mugerCenter D) : L ≤ centralizer K := by
  obtain ⟨hr⟩ := IsMultitensor.rigid (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsLocallyFinite.hasKernels k D
  have := IsFusion.simple_unit k D
  intro Z hZ
  refine IsThickMonoidal.prop_of_forall_out k (centralizer K) fun c hc => ?_
  have hx : L c.out := prop_out_of_finrank_ne_zero k L
    (IsLocallyFinite.exists_eq_smul_id_of_simple k) hZ c hc
  obtain ⟨a, b, f, _, _, ha, hb, hf⟩ := exists_hom_tensor_ne_zero_of_centralizer k K c.out
    fun X hX hX' => ((mugerCenter_iff D).1 (hK X ⟨hX, hX'⟩) c.out).symm
  have : Simple (a ⊗ b) := simple_tensor_of_centralizing e he K hK a b ha hb
    fun h0 => hf (by rw [← Category.id_comp f, h0, zero_comp])
  have : IsIso f := isIso_of_hom_simple hf
  refine IsThickMonoidal.prop_of_iso (centralizer K) (asIso f) ?_
  refine centralizer_tensor ?_ hb
  -- `a ⊗ a*` is a retract of `(a ⊗ b) ⊗ (a ⊗ b)*`
  have hab : L (a ⊗ b) := IsThickMonoidal.prop_of_iso L (asIso f).symm hx
  have hη : η_ b (bᘁ : D) ≠ 0 := fun h0 => id_nonzero b (by
    have hz := ExactPairing.evaluation_coevaluation b (bᘁ : D)
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    calc 𝟙 b = (λ_ b).inv ≫ ((λ_ b).hom ≫ (ρ_ b).inv) ≫ (ρ_ b).hom := by simp
      _ = 0 := by rw [← hz, zero_comp, comp_zero])
  obtain ⟨r⟩ := nonempty_retract_of_hom_ne_zero k (η_ b (bᘁ : D)) hη
  have h1 : L ((a ⊗ b) ⊗ ((bᘁ : D) ⊗ (aᘁ : D))) :=
    L.prop_tensor hab (IsThickMonoidal.prop_rightDual k L hab)
  have h2 : L (a ⊗ (aᘁ : D)) := L.prop_of_retract
    ((Retract.ofIso (whiskerRightIso (ρ_ a).symm (aᘁ : D))).trans
      (((r.map (tensorLeft a)).map (tensorRight (aᘁ : D))).trans
        (Retract.ofIso ((whiskerRightIso (α_ a b (bᘁ : D)).symm (aᘁ : D)) ≪≫ α_ _ _ _)))) h1
  have h3 : IsInvertible a := isInvertible_of_tensor_dual_mem e he a (aᘁ : D)
    (hKL _ ⟨K.prop_tensor ha (IsThickMonoidal.prop_rightDual k K ha), h2⟩)
  exact fun Y _ => (mugerCenter_iff D).1 (hinv a inferInstance ha h3) Y

end SuperSubcategory

end TensorCat
