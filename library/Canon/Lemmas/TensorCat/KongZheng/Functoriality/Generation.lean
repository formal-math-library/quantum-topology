/-
A class of objects of a multifusion category that contains the central objects and joins all
components of the unit object is everything.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Connected

/-!
# Generation of a multifusion category by central objects and connecting objects

* `TensorCat.forall_mem_of_forget_of_scalar`: a class of objects of a multifusion category that
  is closed under retracts, finite sums, products and duals, contains the objects underlying
  central objects and is commuted with only by scalar endomorphisms of the unit object contains
  every object.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace TensorCat

open DrinfeldCenter (forget)

section Component

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

omit [MonoidalPreadditive C] in
/-- The piece of an object between two components of the unit object splits off. -/
theorem exists_component_retract [IsIdempotentComplete C] (i j : UnitComponent C) (X : C) :
    ∃ (Y : C) (a : Y ⟶ X) (b : X ⟶ Y), a ≫ b = 𝟙 Y ∧
      b ≫ a = unitLeftMul i.idem X ≫ unitRightMul j.idem X ∧
        unitLeftMul i.idem Y = 𝟙 Y ∧ unitRightMul j.idem Y = 𝟙 Y := by
  have hLR : unitRightMul j.idem X ≫ unitLeftMul i.idem X =
      unitLeftMul i.idem X ≫ unitRightMul j.idem X :=
    (unitLeftMul_naturality i.idem (unitRightMul j.idem X)).symm
  have hLL : unitLeftMul i.idem X ≫ unitLeftMul i.idem X = unitLeftMul i.idem X := by
    rw [← unitLeftMul_comp, i.idem_comp_idem]
  have hRR : unitRightMul j.idem X ≫ unitRightMul j.idem X = unitRightMul j.idem X := by
    rw [← unitRightMul_comp, j.idem_comp_idem]
  let p := unitLeftMul i.idem X ≫ unitRightMul j.idem X
  have hp : p ≫ p = p := by
    simp only [p, Category.assoc, reassoc_of% hLR, hRR, reassoc_of% hLL]
  obtain ⟨Y, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split X p hp
  have ha : a ≫ p = a := by rw [← hba, reassoc_of% hab]
  refine ⟨Y, a, b, hab, hba, ?_, ?_⟩
  · have h : a ≫ unitLeftMul i.idem X = a := by
      conv_lhs => rw [← ha]
      simp only [p, Category.assoc, hLR, reassoc_of% hLL]
      exact ha
    rw [← unitLeftMul_naturality] at h
    have h' := congrArg (fun t => t ≫ b) h
    simpa [hab] using h'
  · have h : a ≫ unitRightMul j.idem X = a := by
      conv_lhs => rw [← ha]
      simp only [p, Category.assoc, hRR]
      exact ha
    rw [← unitRightMul_naturality] at h
    have h' := congrArg (fun t => t ≫ b) h
    simpa [hab] using h'

end Component

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsAlgClosed k]
  [IsMultifusion k C]

/-- When the left multiplication by a component fixes an object, an endomorphism of the unit
object acts on it from the left by its scalar on that component. -/
theorem exists_smul_unitMul (c : UnitComponent C) (e : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ t : k, (∀ Y : C, unitLeftMul c.idem Y = 𝟙 Y → unitLeftMul e Y = t • 𝟙 Y) ∧
      ∀ Y : C, unitRightMul c.idem Y = 𝟙 Y → unitRightMul e Y = t • 𝟙 Y := by
  obtain ⟨t, ht⟩ := Column.exists_comp_idem_eq_smul k c e
  refine ⟨t, fun Y hY => ?_, fun Y hY => ?_⟩
  · calc unitLeftMul e Y = unitLeftMul e Y ≫ unitLeftMul c.idem Y := by rw [hY, Category.comp_id]
      _ = t • unitLeftMul c.idem Y := by
        rw [← unitLeftMul_comp, ht]
        simp [unitLeftMul, MonoidalLinear.smul_whiskerRight]
      _ = t • 𝟙 Y := by rw [hY]
  · calc unitRightMul e Y = unitRightMul e Y ≫ unitRightMul c.idem Y := by
          rw [hY, Category.comp_id]
      _ = t • unitRightMul c.idem Y := by
        rw [← unitRightMul_comp, ht]
        simp [unitRightMul, MonoidalLinear.whiskerLeft_smul]
      _ = t • 𝟙 Y := by rw [hY]

variable {S : ObjectProperty C}
  (hretract : ∀ {X Y : C} (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → S Y → S X)
  (htensor : ∀ {X Y : C}, S X → S Y → S (X ⊗ Y))
  (hforget : ∀ Z : DrinfeldCenter C, S ((forget C).obj Z))

include k hretract htensor hforget in
/-- One nonzero object of a component in the class puts the whole component in it. -/
theorem mem_of_component (i j : UnitComponent C) {W V : C} (hW : S W) (hW0 : ¬IsZero W)
    (hWi : unitLeftMul i.idem W = 𝟙 W) (hWj : unitRightMul j.idem W = 𝟙 W)
    (hVi : unitLeftMul i.idem V = 𝟙 V) (hVj : unitRightMul j.idem V = 𝟙 V) : S V := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hη : i.idem ≫ η_ W Wᘁ = η_ W Wᘁ := by
    rw [← coevaluation_unitLeftMul, hWi, id_whiskerRight, Category.comp_id]
  have hη0 : η_ W Wᘁ ≠ 0 := fun h => hW0 ((IsZero.iff_id_eq_zero W).2
    (eq_zero_of_coevaluation_whiskerRight W Wᘁ _ (by rw [h, zero_comp])))
  obtain ⟨r, hr⟩ := exists_comp_eq_idem k i _ hη hη0
  -- the dual of `W` lies in the components `j` on the left
  have hW' : unitLeftMul j.idem Wᘁ = 𝟙 (Wᘁ) := by
    refine (sub_eq_zero.1 (eq_zero_of_coevaluation_whiskerLeft W Wᘁ _ ?_)).symm
    rw [show W ◁ (𝟙 (Wᘁ) - unitLeftMul j.idem Wᘁ) = W ◁ 𝟙 (Wᘁ) - W ◁ unitLeftMul j.idem Wᘁ from
        (tensorLeft W).map_sub, Preadditive.comp_sub, MonoidalCategory.whiskerLeft_id,
      ← unitRightMul_whiskerRight, hWj, id_whiskerRight, sub_self]
  have hdiag : S (Wᘁ ⊗ V) := by
    obtain ⟨Y, a, b, hab⟩ := MoritaCentre.exists_retract_forget_of_unitMul_eq k
      (V := Wᘁ ⊗ V) fun e => by
        obtain ⟨t, htl, htr⟩ := exists_smul_unitMul k j e
        rw [unitLeftMul_tensorObj, unitRightMul_tensorObj, htl _ hW', htr _ hVj,
          MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, id_whiskerRight,
          MonoidalCategory.whiskerLeft_id]
    exact hretract a b hab (hforget Y)
  refine hretract ((λ_ V).inv ≫ η_ W Wᘁ ▷ V ≫ (α_ W Wᘁ V).hom)
    ((α_ W Wᘁ V).inv ≫ r ▷ V ≫ (λ_ V).hom) ?_ (htensor hW hdiag)
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, hr]
  exact hVi

variable (hsum : ∀ [HasFiniteBiproducts C] {n : ℕ} (V : Fin n → C), (∀ a, S (V a)) → S (⨁ V))
  (hunit : S (𝟙_ C))
  (hdual : ∀ X : C, S X → ∃ X' : C, Nonempty (ExactPairing X' X) ∧ S X')
  (hscalar : ∀ e : 𝟙_ C ⟶ 𝟙_ C, (∀ X, S X → unitLeftMul e X = unitRightMul e X) →
    ∃ t : k, e = t • 𝟙 _)

omit [MonoidalLinear k C] in
include htensor hunit hdual hscalar in
/-- Any two components of the unit object are joined by an object of the class. -/
theorem exists_mem_unitMul_ne_zero (a b : UnitComponent C) :
    ∃ d : C, S d ∧ unitLeftMul a.idem d ≫ unitRightMul b.idem d ≠ 0 := by
  classical
  obtain ⟨n, c, horth, hsum', hall⟩ := exists_fin_unitComponent k (C := C)
  obtain ⟨a', ha⟩ := hall a
  obtain ⟨b', hb⟩ := hall b
  let T : Finset (Fin n) := Finset.univ.filter fun i =>
    ∃ d : C, S d ∧ unitLeftMul a.idem d ≫ unitRightMul (c i).idem d ≠ 0
  have haa : a' ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, 𝟙_ C, hunit, by
    rw [← ha, unitLeftMul_tensorUnit, unitRightMul_tensorUnit, (c a').idem_comp_idem]
    exact (c a').idem_ne_zero⟩
  -- what is joined to `a` is not joined to the rest
  have hout : ∀ i ∈ T, ∀ j ∉ T, ∀ x : C, S x →
      unitLeftMul (c i).idem x ≫ unitRightMul (c j).idem x = 0 ∧
        unitLeftMul (c j).idem x ≫ unitRightMul (c i).idem x = 0 := by
    intro i hi j hj x hx
    obtain ⟨d, hdS, hd⟩ := (Finset.mem_filter.1 hi).2
    refine ⟨by_contra fun hne => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, d ⊗ x,
        htensor hdS hx, unitMul_tensorObj_ne_zero k a (c i) (c j) hd hne⟩),
      by_contra fun hne => ?_⟩
    obtain ⟨x', ⟨hx'⟩, hx'S⟩ := hdual x hx
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, d ⊗ x', htensor hdS hx'S,
      unitMul_tensorObj_ne_zero k a (c i) (c j) hd (unitMul_dual_ne_zero _ _ hne)⟩)
  let r : 𝟙_ C ⟶ 𝟙_ C := ∑ i ∈ T, (c i).idem
  obtain ⟨t, ht⟩ := hscalar r fun x hx => by
    have h1 : 𝟙 x = unitRightMul (∑ i, (c i).idem) x := by rw [hsum']; simp [unitRightMul]
    have h2 : 𝟙 x = unitLeftMul (∑ i, (c i).idem) x := by rw [hsum']; simp [unitLeftMul]
    calc unitLeftMul r x = unitLeftMul r x ≫ unitRightMul (∑ i, (c i).idem) x := by
          rw [← h1, Category.comp_id]
      _ = ∑ i ∈ T, ∑ j ∈ T, unitLeftMul (c i).idem x ≫ unitRightMul (c j).idem x := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          exact (Finset.sum_subset (Finset.subset_univ T) fun j _ hj =>
            (hout i hi j hj x hx).1).symm
      _ = unitLeftMul (∑ i, (c i).idem) x ≫ unitRightMul r x := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Finset.sum_subset (Finset.subset_univ T) fun i _ hi => (hout j hj i hi x hx).2
      _ = unitRightMul r x := by rw [← h2, Category.id_comp]
  have hr : ∀ i, r ≫ (c i).idem = if i ∈ T then (c i).idem else 0 := fun i => by
    simp only [r, Preadditive.sum_comp]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem i h fun j _ hj => horth j i hj, (c i).idem_comp_idem]
    · exact Finset.sum_eq_zero fun j hj => horth j i fun e => h (e ▸ hj)
  have hbT : b' ∈ T := by
    by_contra hbT
    have ha1 := hr a'
    have hb1 := hr b'
    rw [if_pos haa, ht, Linear.smul_comp, Category.id_comp] at ha1
    rw [if_neg hbT, ht, Linear.smul_comp, Category.id_comp] at hb1
    rcases smul_eq_zero.1 hb1 with h | h
    · exact (c a').idem_ne_zero (by rw [← ha1, h, zero_smul])
    · exact (c b').idem_ne_zero h
  rw [← hb]
  exact (Finset.mem_filter.1 hbT).2

include hretract htensor hforget hsum hunit hdual hscalar in
/-- **Generation.** Let a class of objects of a multifusion category be closed under retracts,
finite sums, products and duals and contain the unit object and the objects underlying central
objects. If only the scalar endomorphisms of the unit object act on it in the same way from
both sides, it contains every object. -/
theorem forall_mem_of_forget_of_scalar (X : C) : S X := by
  classical
  have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨n, c, -, hone, -⟩ := exists_fin_unitComponent k (C := C)
  choose Y a b hab hba hYl hYr using fun ij : Fin n × Fin n =>
    exists_component_retract (c ij.1) (c ij.2) X
  have hY : ∀ ij, S (Y ij) := fun ij => by
    by_cases h0 : IsZero (Y ij)
    · exact hretract 0 0 (h0.eq_of_src _ _) hunit
    obtain ⟨d, hd, hne⟩ :=
      exists_mem_unitMul_ne_zero k htensor hunit hdual hscalar (c ij.1) (c ij.2)
    obtain ⟨W, a', b', hab', hba', hWl, hWr⟩ := exists_component_retract (c ij.1) (c ij.2) d
    refine mem_of_component k hretract htensor hforget _ _ (hretract a' b' hab' hd) (fun hW => ?_)
      hWl hWr (hYl ij) (hYr ij)
    exact hne (by rw [← hba', hW.eq_of_tgt b' 0, zero_comp])
  let e := finProdFinEquiv (m := n) (n := n)
  refine hretract (biproduct.lift fun l => b (e.symm l)) (biproduct.desc fun l => a (e.symm l)) ?_
    (hsum (fun l => Y (e.symm l)) fun l => hY _)
  rw [biproduct.lift_desc, e.symm.sum_comp (fun ij => b ij ≫ a ij)]
  simp only [hba, Fintype.sum_prod_type, ← Preadditive.comp_sum, ← unitRightMul_sum, hone]
  simp only [← Preadditive.sum_comp, ← unitLeftMul_sum, hone]
  simp [unitLeftMul, unitRightMul]

end TensorCat
