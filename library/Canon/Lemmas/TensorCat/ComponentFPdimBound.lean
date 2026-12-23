import Canon.Lemmas.TensorCat.RegularWeight
import Canon.Lemmas.TensorCat.UnitEndTrace.Idempotents

/-!
# The dimension of a component of an indecomposable multifusion category

Let `F : C ⥤ M` be a tensor functor from a fusion category to a multifusion category over an
algebraically closed field, with weight `w` (`TensorCat.regularWeight`), and suppose that the
unit object of `M` has no idempotent, other than zero and the identity, that acts in the same
way from the left and from the right on the image of `F`.  For a simple summand `U` of the
unit object, with diagonal component `A`, the function `w / w U` is the Frobenius–Perron
dimension of `A`, every block of the column of `U` is inhabited, and
`TensorCat.FPdimCat_component_mul_regularWeight_unit`: `FPdim A * w 𝟙 = FPdim C`.

`TensorCat.eq_FPdim_of_pos_of_mul`: a positive, multiplicative and additive function on the
objects of a fusion category is the Frobenius–Perron dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module CategoryTheory.Semisimple

universe w v u v' u'

namespace TensorCat

section Character

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D]

/-- A function on the objects of a fusion category that is additive, multiplicative, positive
on simple objects and one on the unit object is the Frobenius–Perron dimension. -/
theorem eq_FPdim_of_pos_of_mul [Fintype (SimpleClass D)] (φ : D → ℝ)
    (hiso : ∀ {X Y : D}, (X ≅ Y) → φ X = φ Y)
    (hadd : ∀ X, φ X = ∑ a : SimpleClass D, (finrank k (a.out ⟶ X) : ℝ) * φ a.out)
    (hmul : ∀ X Y, φ (X ⊗ Y) = φ X * φ Y) (hone : φ (𝟙_ D) = 1)
    (hpos : ∀ a : SimpleClass D, 0 < φ a.out) (X : D) : φ X = FPdim X := by
  have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := D)
  let d : SimpleClass D → ℝ := fun a => FPdim a.out
  let f : SimpleClass D → ℝ := fun a => φ a.out
  let N : SimpleClass D → SimpleClass D → SimpleClass D → ℝ := fun a b c =>
    (fusionCoeff k a.out b.out c.out : ℝ)
  have hd : ∀ a, 0 < d a := fun a =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
  have hne : Nonempty (SimpleClass D) := ⟨SimpleClass.unit k D⟩
  let T : SimpleClass D → SimpleClass D → ℝ := fun c b => ∑ a, d a * N a b c
  let S : ℝ := ∑ a, d a * d a
  have hT : ∀ c b, 0 < T c b := fun c b => by
    obtain ⟨a, ha⟩ := exists_fusionCoeff_ne_zero k b c
    exact Finset.sum_pos' (fun e _ => mul_nonneg (hd e).le (Nat.cast_nonneg _))
      ⟨a, Finset.mem_univ a, mul_pos (hd a) (Nat.cast_pos.2 (Nat.pos_of_ne_zero ha))⟩
  have hTd : ∀ c, ∑ b, T c b * d b = S * d c := fun c => by
    simp only [T, S, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← FrobeniusPerron.sum_fusionCoeff_mul_FPdim k a c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  have hNf : ∀ a c, ∑ b, N a b c * f b = f (SimpleClass.dual k a) * f c := fun a c => by
    change _ = φ _ * φ _
    rw [← hmul, hadd]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [N, f]
    rw [← SimpleClass.fusionCoeff_frobenius_of_split k hsplit a b c]
    rfl
  let L : ℝ := ∑ a, d a * f (SimpleClass.dual k a)
  have hTf : ∀ c, ∑ b, T c b * f b = L * f c := fun c => by
    simp only [T, L, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, ← hNf a c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  have hLS : L = S := by
    have h1 : ∀ b, ∑ c, d c * T c b = S * d b := fun b => by
      simp only [T, S, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, FrobeniusPerron.FPdim_out_mul_out k a b, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hp : 0 < ∑ c, d c * f c :=
      Finset.sum_pos (fun c _ => mul_pos (hd c) (hpos c)) Finset.univ_nonempty
    refine mul_right_cancel₀ hp.ne' ?_
    calc L * ∑ c, d c * f c = ∑ c, d c * ∑ b, T c b * f b := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [hTf c]; ring
      _ = ∑ b, (∑ c, d c * T c b) * f b := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      _ = S * ∑ c, d c * f c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [h1 b]; ring
  obtain ⟨c, -, hc⟩ := exists_eq_mul_of_pos_of_eigen T hT S f d (fun a => (hpos a).le) hd
    (fun a => hLS ▸ hTf a) hTd
  have hc1 : c = 1 := by
    have h1 := hc (SimpleClass.unit k D)
    simp only [f, d] at h1
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
    rw [hiso e, hone, FrobeniusPerron.FPdim_unit_out k, mul_one] at h1
    exact h1.symm
  rw [hadd X, FrobeniusPerron.FPdim_eq_sum_finrank_mul k X]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 := hc a
  simp only [f, d] at h2
  rw [h2, hc1, one_mul]

end Character

section Component

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {M : Type u'} [Category.{v'} M] [Preadditive M] [Linear k M] [MonoidalCategory M]
  [IsMultifusion k M] (F : C ⥤ M) [F.Monoidal] [F.Additive]
  (hF : ∀ P : M, ¬ IsZero P → ∃ a : SimpleClass C, finrank k (F.obj a.out ⟶ P) ≠ 0)
  {ι : Type*} [Fintype ι] {U : ι → M} (R : ∀ j, Retract (U j) (𝟙_ M))
  [∀ j, Simple (U j)]
  (horth : ∀ a b, a ≠ b → ((R a).r ≫ (R a).i) ≫ (R b).r ≫ (R b).i = 0)
  (hsum : ∑ j, (R j).r ≫ (R j).i = 𝟙 (𝟙_ M))
  (hconn : ∀ f : 𝟙_ M ⟶ 𝟙_ M, f ≫ f = f →
    (∀ x : C, (λ_ (F.obj x)).inv ≫ f ▷ F.obj x ≫ (λ_ (F.obj x)).hom =
      (ρ_ (F.obj x)).inv ≫ F.obj x ◁ f ≫ (ρ_ (F.obj x)).hom) → f = 0 ∨ f = 𝟙 (𝟙_ M))

omit [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] [F.Monoidal] [F.Additive] in
include k horth hsum hconn in
/-- Without a central idempotent other than zero and the identity, every block of the column
of a simple summand of the unit object holds a simple object. -/
theorem exists_componentSubcategory_out (i j : ι) :
    ∃ m : SimpleClass M,
      componentSubcategory ((R j).r ≫ (R j).i) ((R i).r ≫ (R i).i) m.out := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let := IsMultitensor.rigidCategory k M
  have := IsLocallyFinite.hasKernels k M
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  have hfinM : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let p : ι → (𝟙_ M ⟶ 𝟙_ M) := fun a => (R a).r ≫ (R a).i
  let good : ι → Prop := fun a => ∃ m : SimpleClass M, componentSubcategory (p a) (p i) m.out
  by_contra hj
  have hpp : ∀ a, p a ≫ p a = p a := fun a => by simp [p]
  have hpne : ∀ a, p a ≠ 0 := fun a h0 => id_nonzero (U a) (by
    calc 𝟙 (U a) = (R a).i ≫ p a ≫ (R a).r := by simp [p]
      _ = 0 := by rw [h0, zero_comp, comp_zero])
  have hgood : ∀ a b : ι, ∀ S : M, Simple S → componentSubcategory (p a) (p b) S →
      (good a ↔ good b) := by
    intro a b S hS hSab
    have hmk : ∀ (c : ι) (Z : M), componentSubcategory (p c) (p i) Z → ¬ IsZero Z → good c := by
      intro c Z hZ hZ0
      obtain ⟨m, hm⟩ := exists_finrank_out_ne_zero k hZ0
      exact ⟨m, prop_out_of_finrank_ne_zero k (componentSubcategory (p c) (p i)) hsM hZ m hm⟩
    have hd0 : ¬ IsZero (ᘁS) := fun h0 => Simple.not_isZero S (by
      rw [IsZero.iff_id_eq_zero]
      have hz := ExactPairing.coevaluation_evaluation (ᘁS) S
      have hid : 𝟙 ((ᘁS : M) ⊗ S) = 0 := by
        rw [← id_whiskerRight, h0.eq_of_src (𝟙 _) 0, MonoidalPreadditive.zero_whiskerRight]
      have he : η_ (ᘁS) S = 0 := by rw [← Category.comp_id (η_ (ᘁS) S), hid, comp_zero]
      rw [he, MonoidalPreadditive.whiskerLeft_zero, zero_comp] at hz
      calc 𝟙 S = (ρ_ S).inv ≫ ((ρ_ S).hom ≫ (λ_ S).inv) ≫ (λ_ S).hom := by simp
        _ = 0 := by rw [← hz, zero_comp, comp_zero])
    constructor
    · rintro ⟨n, hn⟩
      have hT := componentSubcategory_of_exactPairing_right (ᘁS) S hSab
      exact hmk b _ (componentSubcategory_tensor hT hn)
        (componentSubcategory_tensor_not_isZero (R a) hT hn hd0 (Simple.not_isZero _))
    · rintro ⟨n, hn⟩
      exact hmk a _ (componentSubcategory_tensor hSab hn)
        (componentSubcategory_tensor_not_isZero (R b) hSab hn (Simple.not_isZero _)
          (Simple.not_isZero _))
  let f : 𝟙_ M ⟶ 𝟙_ M := ∑ a ∈ Finset.univ.filter good, p a
  have hfp : ∀ b, f ≫ p b = if good b then p b else 0 := fun b => by
    simp only [f, Preadditive.sum_comp]
    rw [Finset.sum_filter, Finset.sum_eq_single b (fun a _ hab => by
      rw [show p a ≫ p b = 0 from horth a b hab, ite_self])
      (fun h => absurd (Finset.mem_univ _) h), hpp]
  have hf : f ≫ f = f := by
    conv_lhs => arg 2; simp only [f]
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun b hb => by rw [hfp, if_pos (Finset.mem_filter.1 hb).2]
  have hzero : ∀ (a b : ι) (S : M), a ≠ b → p a ▷ S = 𝟙 _ → p b ▷ S = 0 := by
    intro a b S hab h
    rw [← Category.id_comp (p b ▷ S), ← h, ← comp_whiskerRight,
      show p a ≫ p b = 0 from horth a b hab, MonoidalPreadditive.zero_whiskerRight]
  have hzero' : ∀ (a b : ι) (S : M), a ≠ b → S ◁ p a = 𝟙 _ → S ◁ p b = 0 := by
    intro a b S hab h
    rw [← Category.id_comp (S ◁ p b), ← h, ← MonoidalCategory.whiskerLeft_comp,
      show p a ≫ p b = 0 from horth a b hab, MonoidalPreadditive.whiskerLeft_zero]
  have hsimple : ∀ (S : M), Simple S → (λ_ S).inv ≫ f ▷ S ≫ (λ_ S).hom =
      (ρ_ S).inv ≫ S ◁ f ≫ (ρ_ S).hom := by
    intro S hS
    obtain ⟨⟨a, b⟩, hab, -⟩ := existsUnique_componentSubcategory p horth hsum S
    have hl : f ▷ S = if good a then 𝟙 _ else 0 := by
      simp only [f, sum_whiskerRight]
      rw [Finset.sum_filter, Finset.sum_eq_single a (fun c _ hc => by
        rw [hzero a c S hc.symm hab.1, ite_self]) (fun h => absurd (Finset.mem_univ _) h),
        hab.1]
    have hr : S ◁ f = if good b then 𝟙 _ else 0 := by
      simp only [f, whiskerLeft_sum]
      rw [Finset.sum_filter, Finset.sum_eq_single b (fun c _ hc => by
        rw [hzero' b c S hc.symm hab.2, ite_self]) (fun h => absurd (Finset.mem_univ _) h),
        hab.2]
    rw [hl, hr]
    by_cases hg : good a
    · rw [if_pos hg, if_pos ((hgood a b S hS hab).1 hg)]; simp
    · rw [if_neg hg, if_neg fun h => hg ((hgood a b S hS hab).2 h)]; simp
  have hall : ∀ Z : M, (λ_ Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom = (ρ_ Z).inv ≫ Z ◁ f ≫ (ρ_ Z).hom := by
    intro Z
    obtain ⟨E⟩ := nonempty_decomposition_out k Z
    calc (λ_ Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom
        = (∑ a, E.π a ≫ E.ι a) ≫ (λ_ Z).inv ≫ f ▷ Z ≫ (λ_ Z).hom := by
          rw [E.total, Category.id_comp]
      _ = ∑ a, E.π a ≫ ((λ_ (E.idx a).out).inv ≫ f ▷ _ ≫ (λ_ (E.idx a).out).hom) ≫ E.ι a := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun a _ => by
            rw [Category.assoc, leftUnitor_conj_naturality]
      _ = ∑ a, E.π a ≫ ((ρ_ (E.idx a).out).inv ≫ _ ◁ f ≫ (ρ_ (E.idx a).out).hom) ≫ E.ι a :=
          Finset.sum_congr rfl fun a _ => by rw [hsimple _ inferInstance]
      _ = (∑ a, E.π a ≫ E.ι a) ≫ (ρ_ Z).inv ≫ Z ◁ f ≫ (ρ_ Z).hom := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun a _ => by
            rw [Category.assoc (E.π a) (E.ι a), ← rightUnitor_conj_naturality]
      _ = _ := by rw [E.total, Category.id_comp]
  have hgi : good i := ⟨SimpleClass.mk (U i), (componentSubcategory (p i) (p i)).prop_of_iso
    (SimpleClass.nonempty_out_mk_iso (U i)).some.symm (componentSubcategory_retract (R i))⟩
  rcases hconn f hf fun x => hall _ with h | h
  · have h1 := hfp i
    rw [h, zero_comp, if_pos hgi] at h1
    exact hpne i h1.symm
  · have h1 := hfp j
    rw [h, Category.id_comp, if_neg hj] at h1
    exact hpne j h1

include hF horth hsum hconn in
/-- **The dimension of a component.**  The Frobenius–Perron dimension of the diagonal component
of a simple summand of the unit object, times the weight of the unit object, is the
Frobenius–Perron dimension of the source. -/
theorem FPdimCat_component_mul_regularWeight_unit (i : ι)
    [IsFusion k (componentSubcategory ((R i).r ≫ (R i).i) ((R i).r ≫ (R i).i)).FullSubcategory] :
    FPdimCat k (componentSubcategory ((R i).r ≫ (R i).i) ((R i).r ≫ (R i).i)).FullSubcategory *
      regularWeight k F (𝟙_ M) = FPdimCat k C := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  let := IsMultitensor.rigidCategory k M
  have := IsLocallyFinite.hasKernels k M
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  have hfinM : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let p : ι → (𝟙_ M ⟶ 𝟙_ M) := fun a => (R a).r ≫ (R a).i
  let W : M → ℝ := regularWeight k F
  have hU : ∀ a, 0 < W (U a) := fun a => regularWeight_pos k F hF (Simple.not_isZero _)
  let P : ObjectProperty M := componentSubcategory ((R i).r ≫ (R i).i) ((R i).r ≫ (R i).i)
  have hfinA : Finite (SimpleClass P.FullSubcategory) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass P.FullSubcategory) := Fintype.ofFinite _
  have hlin : ∀ X Y : P.FullSubcategory, finrank k (X ⟶ Y) = finrank k (X.obj ⟶ Y.obj) :=
    fun X Y => LinearEquiv.finrank_eq
      { toFun := fun f => f.hom
        invFun := fun f => ObjectProperty.homMk f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- the weight is the Frobenius–Perron dimension of the component
  have hφ : ∀ X : P.FullSubcategory, W X.obj = FPdim X * W (U i) := by
    intro X
    have h : W X.obj / W (U i) = FPdim X :=
      eq_FPdim_of_pos_of_mul k (fun Z : P.FullSubcategory => W Z.obj / W (U i))
        (fun e => congrArg (· / W (U i)) (regularWeight_of_iso k F (P.ι.mapIso e)))
        (fun Z => by
          rw [show W Z.obj = _ from regularWeight_map_eq_sum k F P.ι Z, Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _)
        (fun Y Z => by
          have h2 := regularWeight_mul k F hF (R i) Y.property Z.property
          have := (hU i).ne'
          field_simp
          exact h2)
        (div_self (hU i).ne')
        (fun a => div_pos (regularWeight_pos k F hF fun h => Simple.not_isZero a.out
          ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ (h.eq_of_src _ _)))) (hU i)) X
    rw [← h, div_mul_cancel₀ _ (hU i).ne']
  let D : ℝ := FPdimCat k P.FullSubcategory
  -- the blocks of the column
  have hblock : ∀ j, ∑ m ∈ Finset.univ.filter
      (fun m : SimpleClass M => componentSubcategory (p j) (p i) m.out), W m.out ^ 2 =
        D * (W (U j) * W (U i)) := by
    intro j
    obtain ⟨m₀, hm₀⟩ := exists_componentSubcategory_out k F R horth hsum hconn i j
    have hdual : componentSubcategory (p i) (p j) (ᘁ(m₀.out)) :=
      componentSubcategory_of_exactPairing_right (ᘁ(m₀.out)) m₀.out hm₀
    have hwd : W (ᘁ(m₀.out)) = W m₀.out := (regularWeight_dual k F (ᘁ(m₀.out)) m₀.out).symm
    have h1 : ∑ a : SimpleClass P.FullSubcategory, FPdim a.out * W (m₀.out ⊗ a.out.obj) =
        W m₀.out * D := by
      simp only [D, FPdimCat, finsum_eq_sum_of_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine mul_right_cancel₀ (hU i).ne' ?_
      rw [mul_assoc, regularWeight_mul k F hF (R i) hm₀ a.out.property,
        show regularWeight k F a.out.obj = _ from hφ a.out]
      ring
    have h2 : ∑ a : SimpleClass P.FullSubcategory, FPdim a.out * W (m₀.out ⊗ a.out.obj) =
        ∑ m ∈ Finset.univ.filter
          (fun m : SimpleClass M => componentSubcategory (p j) (p i) m.out),
          W m.out * (W m₀.out * W m.out / (W (U j) * W (U i))) := by
      have hexp : ∀ a : SimpleClass P.FullSubcategory, W (m₀.out ⊗ a.out.obj) =
          ∑ m ∈ Finset.univ.filter
            (fun m : SimpleClass M => componentSubcategory (p j) (p i) m.out),
            (finrank k (m.out ⟶ m₀.out ⊗ a.out.obj) : ℝ) * W m.out := by
        intro a
        rw [show W (m₀.out ⊗ a.out.obj) = _ from regularWeight_eq_sum_out k F _]
        refine (Finset.sum_subset (Finset.subset_univ _) fun m _ hm => ?_).symm
        rw [show finrank k (m.out ⟶ m₀.out ⊗ a.out.obj) = 0 from by_contra fun h => hm
          (Finset.mem_filter.2 ⟨Finset.mem_univ _,
            prop_out_of_finrank_ne_zero k (componentSubcategory (p j) (p i)) hsM
              (componentSubcategory_tensor hm₀ a.out.property) m h⟩), Nat.cast_zero, zero_mul]
      simp only [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmP : componentSubcategory (p j) (p i) m.out := (Finset.mem_filter.1 hm).2
      let Z : P.FullSubcategory := ⟨(ᘁ(m₀.out) : M) ⊗ m.out, componentSubcategory_tensor hdual hmP⟩
      have hFa : ∀ a : SimpleClass P.FullSubcategory,
          finrank k (m.out ⟶ m₀.out ⊗ a.out.obj) = finrank k (a.out ⟶ Z) := fun a => by
        rw [finrank_hom_comm_multifusion k,
          (tensorLeftHomLinearEquiv (k := k) a.out.obj (ᘁ(m₀.out)) m₀.out m.out).finrank_eq,
          hlin]
      have hZ : FPdim Z = W m₀.out * W m.out / (W (U j) * W (U i)) := by
        rw [eq_div_iff (mul_pos (hU j) (hU i)).ne']
        calc FPdim Z * (W (U j) * W (U i)) = W Z.obj * W (U j) := by rw [hφ Z]; ring
          _ = _ := by rw [← hwd]; exact regularWeight_mul k F hF (R j) hdual hmP
      rw [← hZ, FrobeniusPerron.FPdim_eq_sum_finrank_mul k Z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hFa a]; ring
    have h3 : W m₀.out ≠ 0 := (regularWeight_pos k F hF (Simple.not_isZero _)).ne'
    refine mul_left_cancel₀ h3 ?_
    calc W m₀.out * ∑ m ∈ Finset.univ.filter
          (fun m : SimpleClass M => componentSubcategory (p j) (p i) m.out), W m.out ^ 2
        = (∑ m ∈ Finset.univ.filter
          (fun m : SimpleClass M => componentSubcategory (p j) (p i) m.out),
            W m.out * (W m₀.out * W m.out / (W (U j) * W (U i)))) * (W (U j) * W (U i)) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ => by
            have := (hU j).ne'; have := (hU i).ne'
            field_simp
      _ = W m₀.out * (D * (W (U j) * W (U i))) := by rw [← h2, h1]; ring
  -- the unit object and the column
  have hone : W (𝟙_ M) = ∑ j, W (U j) := by
    have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
    let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
    let e := Fintype.equivFin ι
    let E : Decomposition U (𝟙_ M) :=
      { n := Fintype.card ι
        idx := e.symm
        ι := fun a => (R (e.symm a)).i
        π := fun a => (R (e.symm a)).r
        ι_π := fun a => (R (e.symm a)).retract
        ι_π_ne := fun a b hab => by
          have h := horth _ _ (e.symm.injective.ne hab)
          calc (R (e.symm a)).i ≫ (R (e.symm b)).r
              = (R (e.symm a)).i ≫ (((R (e.symm a)).r ≫ (R (e.symm a)).i) ≫
                  (R (e.symm b)).r ≫ (R (e.symm b)).i) ≫ (R (e.symm b)).r := by simp
            _ = 0 := by rw [h, zero_comp, comp_zero]
        total := (e.symm.sum_comp fun j => (R j).r ≫ (R j).i).trans hsum }
    have := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
    simp only [W, regularWeight_eq_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, finrank_hom_comm_multifusion k, E.finrank_hom_eq_sum, Nat.cast_sum]
    congr 1
    rw [← e.symm.sum_comp fun j => (finrank k (F.obj a.out ⟶ U j) : ℝ)]
    exact Finset.sum_congr rfl fun b _ => by
      rw [finrank_hom_comm_multifusion k]
  have hcol := sum_regularWeight_sq_column k F (R i)
  have hsplit : ∑ m ∈ Finset.univ.filter
      (fun m : SimpleClass M => componentSubcategory (𝟙 (𝟙_ M)) (p i) m.out), W m.out ^ 2 =
      ∑ j, D * (W (U j) * W (U i)) := by
    simp only [← hblock, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨a, ha, hau⟩ := existsUnique_whiskerRight_eq_id p horth hsum m.out
    rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb (hau b h.1))
      (fun h => absurd (Finset.mem_univ _) h)]
    exact if_congr ⟨fun h => ⟨ha, h.2⟩, fun h => ⟨id_whiskerRight _ _, h.2⟩⟩ rfl rfl
  refine mul_right_cancel₀ (hU i).ne' ?_
  rw [← hcol, hsplit, show regularWeight k F (𝟙_ M) = _ from hone, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end Component

end TensorCat
