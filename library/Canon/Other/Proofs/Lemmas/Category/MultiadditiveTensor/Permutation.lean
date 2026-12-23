import Canon.Other.Proofs.Lemmas.Category.Mat.Monoidal
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tensor products with the variables in another order

Tensor products of complexes along a multiadditive functor with its variables listed in another
order are isomorphic, naturally, by the sign of the odd degrees that change their order.

## Main definitions

* `CategoryTheory.Functor.tensorComplexPermutation`

## Main results

* `CategoryTheory.Functor.tensorMap_comp_permutation`
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Functor

universe v v' u u'

variable {d d₁ : ℕ} (π : Fin d₁ ≃ Fin d)

/-- The product of degrees over the pairs of places that change their order. -/
def inversionWeight (x : Fin d → ℤ) : ℤ :=
  ∑ i, ∑ i', if i' < i ∧ π i < π i' then x (π i) * x (π i') else 0

/-- Raising one degree changes the weight by the sums of degrees before it in the two orders. -/
theorem inversionWeight_add_single (x y : Fin d → ℤ) (a : Fin d₁) (ha : y (π a) = x (π a) + 1)
    (hne : ∀ j, j ≠ π a → y j = x j) :
    Even (inversionWeight π y + (∑ i ∈ Finset.Iio a, x (π i)) -
      (inversionWeight π x + ∑ j ∈ Finset.Iio (π a), x j)) := by
  have hy : ∀ i, y (π i) = x (π i) + if i = a then 1 else 0 := fun i => by
    rcases eq_or_ne i a with rfl | hi
    · rw [if_pos rfl, ha]
    · rw [if_neg hi, add_zero, hne _ (π.injective.ne hi)]
  have hw : inversionWeight π y = inversionWeight π x +
      (∑ i', if i' < a ∧ π a < π i' then x (π i') else 0) +
      ∑ i, if a < i ∧ π i < π a then x (π i) else 0 := by
    simp only [inversionWeight, hy]
    rw [← Finset.sum_add_distrib]
    conv_rhs => rw [← Finset.sum_add_distrib]
    have hpoint : ∀ i i', (if i' < i ∧ π i < π i' then
        (x (π i) + if i = a then 1 else 0) * (x (π i') + if i' = a then 1 else 0) else 0) =
        (if i' < i ∧ π i < π i' then x (π i) * x (π i') else 0) +
          (if i = a then if i' < a ∧ π a < π i' then x (π i') else 0 else 0) +
          if i' = a then if a < i ∧ π i < π a then x (π i) else 0 else 0 := by
      intro i i'
      by_cases h : i' < i ∧ π i < π i' <;> by_cases hi : i = a <;> by_cases hi' : i' = a <;>
        simp_all [add_mul, mul_add] <;> split_ifs <;> simp_all
    simp only [hpoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm (f := fun i i' => if i = a then _ else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h₁ : ∑ i ∈ Finset.Iio a, x (π i) = ∑ i, if i < a then x (π i) else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have h₂ : ∑ j ∈ Finset.Iio (π a), x j = ∑ i, if π i < π a then x (π i) else 0 := by
    rw [π.sum_comp fun j => if j < π a then x j else 0, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  refine ⟨∑ i, if i < a ∧ π a < π i then x (π i) else 0, ?_⟩
  rw [hw, h₁, h₂]
  ring_nf
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i a with h | h | h
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with h' | h' <;>
      simp [h, h', h.asymm, h'.asymm] <;> ring
  · subst h; simp
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne') with h' | h' <;>
      simp [h, h', h.asymm, h'.asymm] <;> ring

variable {C : Fin d → Type u} [∀ j, Category.{v} (C j)] [∀ j, Preadditive (C j)]
  {E : Type u'} [Category.{v'} E] [Preadditive E]
  (H : (∀ i, C (π i)) ⥤ E) [H.IsMultiadditive] (F : (∀ j, C j) ⥤ E) [F.IsMultiadditive]

/-- The objects at the places in the other order. -/
abbrev permEval (C : Fin d → Type u) [∀ j, Category.{v} (C j)] :
    (∀ j, C j) ⥤ ∀ i, C (π i) :=
  Functor.pi' fun i => Pi.eval C (π i)

variable (K : ∀ j, CochainComplex (Mat_ (C j)) ℤ)

/-- The complexes in the other order. -/
abbrev permComplexes (i : Fin d₁) : CochainComplex (Mat_ (C (π i))) ℤ :=
  K (π i)

variable [∀ j, Finite (Σ s, ((K j).X s).ι)]

/-- The summands in one order as those in the other. -/
def permEquiv (r : ℤ) :
    ((F.tensorComplex K).X r).ι ≃ ((H.tensorComplex (permComplexes π K)).X r).ι :=
  Equiv.subtypeEquiv (Equiv.piCongrLeft (fun j => Σ s, ((K j).X s).ι) π).symm fun x => by
    simp only [Equiv.piCongrLeft_symm_apply]
    exact iff_of_eq (congrArg (· = r) (π.sum_comp fun j => (x j).1).symm)

variable {K}

/-- The sign at a family of summands. -/
def permSign (x : ∀ j, Σ s, ((K j).X s).ι) : ℤˣ :=
  (inversionWeight π fun j => (x j).1).negOnePow

/-- A commutative square with signs on its sides that cancel, or vanishing. -/
theorem units_smul_square {A B B' D : E} {e : A ⟶ B} {g : B ⟶ D} {g' : A ⟶ B'} {e' : B' ⟶ D}
    (h : e ≫ g = g' ≫ e') {u v u' v' : ℤˣ} (hs : g' = 0 ∨ u * v = v' * u') :
    (u • e) ≫ (v • g) = (v' • g') ≫ (u' • e') := by
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, h]
  rcases hs with rfl | hs
  · simp
  · exact congrArg (· • _) (congrArg Units.val ((mul_comm v u).trans (hs.trans (mul_comm v' u'))))

/-- An isomorphism times a sign. -/
def unitsSmulIso {X Y : E} (u : ℤˣ) (e : X ≅ Y) : X ≅ Y where
  hom := u • e.hom
  inv := u • e.inv
  hom_inv_id := by
    rw [Units.smul_def, Preadditive.zsmul_comp, Units.smul_def, Preadditive.comp_zsmul, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, e.hom_inv_id]
  inv_hom_id := by
    rw [Units.smul_def, Preadditive.zsmul_comp, Units.smul_def, Preadditive.comp_zsmul, smul_smul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, e.inv_hom_id]

/-- An entry of the permutation: the natural transformation with its sign. -/
def permApp (α : permEval π C ⋙ H ≅ F) (x : ∀ j, Σ s, ((K j).X s).ι) :
    F.obj (tensorSummand K x) ≅ H.obj (tensorSummand (permComplexes π K) fun i => x (π i)) :=
  unitsSmulIso (permSign π x) (α.symm.app (tensorSummand K x))

variable {H F}

theorem tensorEntry_perm (α : permEval π C ⋙ H ≅ F) (x y : ∀ j, Σ s, ((K j).X s).ι) :
    (permApp π H F α x).hom ≫
        H.tensorEntry (permComplexes π K) (fun i => x (π i)) (fun i => y (π i)) =
      F.tensorEntry K x y ≫ (permApp π H F α y).hom := by
  rw [tensorEntry, tensorEntry, Preadditive.comp_sum, Preadditive.sum_comp, ← π.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfam : (α.symm.app (tensorSummand K x)).hom ≫
      H.map (tensorFamily (permComplexes π K) a (fun i => x (π i)) (fun i => y (π i)) : _ ⟶ _) =
      F.map (tensorFamily K (π a) x y : _ ⟶ _) ≫ (α.symm.app (tensorSummand K y)).hom := by
    refine Eq.trans ?_ (α.inv.naturality
      (tensorFamily K (π a) x y : tensorSummand K x ⟶ tensorSummand K y)).symm
    refine congrArg (α.inv.app (tensorSummand K x) ≫ ·) (congrArg H.map (funext fun i => ?_))
    show (if i = a then _ else _) = if π i = π a then _ else _
    by_cases h : i = a
    · exact (if_pos h).trans (if_pos (congrArg π h)).symm
    · exact (if_neg h).trans (if_neg fun e => h (π.injective e)).symm
  refine units_smul_square hfam ?_
  obtain ⟨hs, hrest⟩ | h0 := F.eq_or_map_tensorFamily_eq_zero (x := x) (y := y) (π a)
  · refine .inr ?_
    simp only [permSign, ← Int.negOnePow_add]
    refine (Int.negOnePow_eq_iff _ _).2 ?_
    have := inversionWeight_add_single π (fun j => (x j).1) (fun j => (y j).1) a hs.symm
      fun j hj => congrArg Sigma.fst (hrest j hj).symm
    obtain ⟨m, hm⟩ := this
    refine ⟨(∑ i ∈ Finset.Iio a, (x (π i)).1) - (∑ j ∈ Finset.Iio (π a), (x j).1) - m, ?_⟩
    omega
  · exact .inl h0

variable (H F) (K) in
/-- Tensoring with the variables in another order. -/
def tensorComplexPermutation (α : permEval π C ⋙ H ≅ F) :
    F.tensorComplex K ≅ H.tensorComplex (permComplexes π K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => Mat_.reindexIso (M := (F.tensorComplex K).X r)
      (N := (H.tensorComplex (permComplexes π K)).X r) (permEquiv π H F K r)
      fun x => permApp π H F α x.1)
    (by
      rintro r _ (rfl : r + 1 = _)
      refine Mat_.hom_ext _ _ fun z x => ?_
      obtain ⟨z', rfl⟩ := (permEquiv π H F K (r + 1)).surjective x
      refine (Mat_.reindex_comp_apply _ _ _ z _).trans (Eq.trans ?_
        (Mat_.comp_reindex_apply _ _ _ z z').symm)
      exact (congrArg (_ ≫ ·) (H.tensorComplex_d_apply _ r _ _)).trans
        ((tensorEntry_perm π α z.1 z'.1).trans
          (congrArg (· ≫ _) (F.tensorComplex_d_apply _ r z z')).symm))

/-- The permutation is natural in chain maps. -/
theorem tensorMap_comp_permutation {L : ∀ j, CochainComplex (Mat_ (C j)) ℤ}
    [∀ j, Finite (Σ s, ((L j).X s).ι)] (α : permEval π C ⋙ H ≅ F) (f : ∀ j, K j ⟶ L j) :
    F.tensorMap f ≫ (tensorComplexPermutation π H F L α).hom =
      (tensorComplexPermutation π H F K α).hom ≫ H.tensorMap fun i => f (π i) := by
  refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun z x => ?_
  obtain ⟨z', rfl⟩ := (permEquiv π H F L r).surjective x
  refine (Mat_.comp_reindex_apply _ _ _ z z').trans (Eq.trans ?_
    (Mat_.reindex_comp_apply _ _ _ z _).symm)
  have hnat : F.mapEntry K L f z.1 z'.1 ≫ (α.symm.app (tensorSummand L z'.1)).hom =
      (α.symm.app (tensorSummand K z.1)).hom ≫
        H.mapEntry (permComplexes π K) (permComplexes π L) (fun i => f (π i))
          (fun i => z.1 (π i)) (fun i => z'.1 (π i)) :=
    α.inv.naturality (fun j => HomologicalComplex.homEntry (f j) (z.1 j) (z'.1 j) :
      tensorSummand K z.1 ⟶ tensorSummand L z'.1)
  show F.mapEntry K L f z.1 z'.1 ≫ (permSign π z'.1 • (α.symm.app (tensorSummand L z'.1)).hom) =
    (permSign π z.1 • (α.symm.app (tensorSummand K z.1)).hom) ≫
      H.mapEntry (permComplexes π K) (permComplexes π L) (fun i => f (π i))
        (fun i => z.1 (π i)) (fun i => z'.1 (π i))
  rw [← one_smul ℤˣ (F.mapEntry K L f z.1 z'.1), ← one_smul ℤˣ
    (H.mapEntry (permComplexes π K) (permComplexes π L) (fun i => f (π i))
      (fun i => z.1 (π i)) (fun i => z'.1 (π i)))]
  refine (units_smul_square hnat.symm ?_).symm
  rcases F.eq_or_mapEntry_eq_zero f z.1 z'.1 with hdeg | h0
  · refine .inr ?_
    rw [permSign, permSign, show (fun j => (z'.1 j).1) = fun j => (z.1 j).1 from funext hdeg,
      mul_comm]
  · exact .inl h0

end CategoryTheory.Functor

end
