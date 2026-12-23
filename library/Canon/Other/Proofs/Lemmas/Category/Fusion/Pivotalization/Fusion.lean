import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Fusion.FourthDual
import Canon.Other.Proofs.Lemmas.Category.Fusion.Pivotalization.Linear
import Canon.Other.Proofs.Lemmas.Category.RegularSemisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Abelian
import Canon.Other.Proofs.Lemmas.Category.Center.Semisimple
import Canon.Other.Proofs.Lemmas.Category.SquaredNorm

/-!
# The pivotalization is a spherical fusion category

Away from characteristic two the pivotalization of a fusion category over an algebraically
closed field is a spherical fusion category. Each simple object of the fusion category has two
structures, of
opposite signs, so the global dimension is doubled.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon.Pivotalization

open PivotalCategory (pivotalIso)

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- A pivotal category is rigid: the right dual, turned round by the pivotal isomorphism, is also
a left dual. -/
noncomputable instance instRigidCategory : RigidCategory (Pivotalization k C) where
  rightDual X := RightRigidCategory.rightDual X
  leftDual X :=
    { leftDual := Xᘁ
      exact := exactPairingCongrRight (pivotalIso X) }

/-- The canonical pivotal structure is spherical. -/
instance instIsSpherical : IsSpherical (Pivotalization k C) :=
  ⟨fun {X} f => by
    refine hom_ext ?_
    suffices h : leftQuantumTrace (f.hom ≫ X.iso.hom) = rightQuantumTrace (X.iso.inv ≫ f.hom) by
      simp only [catTrace, rightCatTrace, rightQuantumTrace, leftQuantumTrace] at h ⊢
      simp only [comp_hom, whiskerLeft_hom, whiskerRight_hom, coevaluation_hom, evaluation_hom,
        rightDual_obj]
      exact h
    rw [leftQuantumTrace_eq_fourthDualComponent k (f.hom ≫ X.iso.hom),
      ← rightQuantumTrace_doubleDual (X.iso.inv ≫ f.hom)]
    congr 1
    rw [f.comm, Iso.inv_comp_eq, ← X.iso_comp_component, Category.assoc]
    simp only [← comp_rightAdjointMate]
    simp⟩

theorem leftQuantumTrace_pivotalIso_hom (X : Pivotalization k C) :
    (leftQuantumTrace (pivotalIso X).hom).hom = leftQuantumTrace X.iso.hom := by
  simp [leftQuantumTrace]
  rfl

theorem rightQuantumTrace_pivotalIso_inv_hom (X : Pivotalization k C) :
    (rightQuantumTrace (pivotalIso X).inv).hom = rightQuantumTrace X.iso.inv := by
  simp [rightQuantumTrace]
  rfl

/-- The same object with the opposite sign. -/
@[simps obj]
noncomputable def negObj (X : Pivotalization k C) : Pivotalization k C where
  obj := X.obj
  iso := { hom := -X.iso.hom, inv := -X.iso.inv }
  iso_comp := by
    have h : ∀ {A B : C} (f : A ⟶ B), (-f)ᘁ = -(fᘁ) := fun f => eq_neg_of_add_eq_zero_left (by
      rw [← rightAdjointMate_add, neg_add_cancel, rightAdjointMate_zero])
    change _ = (fourthDualComponent k X.obj).hom
    simp [h, X.iso_comp_component]

/-- Only the zero morphism goes from an object with simple underlying object to the object of
opposite sign. -/
theorem eq_zero_of_negObj [IsAlgClosed k] [NeZero (2 : k)] {X : Pivotalization k C} [Simple X.obj]
    (f : X ⟶ negObj X) : f = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : X.obj ⟶ X.obj, g = f.hom := ⟨f.hom, rfl⟩
  have h : g ≫ (-X.iso.hom) = X.iso.hom ≫ (gᘁ)ᘁ := hg ▸ f.comm
  obtain ⟨c, rfl⟩ : ∃ c : k, g = c • 𝟙 X.obj := ⟨endScalar k g, (endScalar_smul_id g).symm⟩
  simp only [rightAdjointMate_smul, rightAdjointMate_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id, smul_neg] at h
  have h' : (2 * c) • X.iso.hom = 0 := by
    rw [mul_smul, two_smul]
    exact neg_eq_iff_add_eq_zero.1 h
  have hne : X.iso.hom ≠ 0 := fun h0 => id_nonzero X.obj (by rw [← X.iso.hom_inv_id, h0, zero_comp])
  refine hom_ext (hg.symm.trans ?_)
  rw [(mul_eq_zero.1 ((smul_eq_zero.1 h').resolve_right hne)).resolve_left two_ne_zero,
    zero_smul]
  rfl

/-- A non-zero morphism of underlying objects gives a non-zero morphism from the object or from
the one of opposite sign. -/
theorem exists_hom_ne_zero {X Y : Pivotalization k C} (f : X.obj ⟶ Y.obj)
    (hf : f ≠ 0) : (∃ g : X ⟶ Y, g ≠ 0) ∨ ∃ g : negObj X ⟶ Y, g ≠ 0 := by
  by_cases h : f + doubleDualConj X Y f = 0
  · refine .inr ⟨⟨f, ?_⟩, fun e => hf (congrArg Hom.hom e)⟩
    have h' := doubleDualConj_apply f ▸ eq_neg_of_add_eq_zero_right h
    change f ≫ Y.iso.hom = (-X.iso.hom) ≫ (fᘁ)ᘁ
    rw [← Category.assoc, Iso.comp_inv_eq] at h'
    rw [Preadditive.neg_comp, h']
    simp
  · exact .inl ⟨⟨f + doubleDualConj X Y f, doubleDualConj_eq_self_iff.1 (by
      rw [map_add, doubleDualConj_doubleDualConj, add_comm])⟩, fun e => h (congrArg Hom.hom e)⟩

/-- Every morphism has a generalised inverse: average one of the underlying morphism. -/
theorem exists_generalisedInverse [NeZero (2 : k)] {X Y : Pivotalization k C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  obtain ⟨g, hg⟩ := Canon.exists_generalisedInverse f.hom
  have hg' : f.hom ≫ doubleDualConj Y X g ≫ f.hom = f.hom := by
    conv_lhs => rw [← doubleDualConj_hom f]
    rw [← doubleDualConj_comp, ← doubleDualConj_comp, hg, doubleDualConj_hom]
  refine ⟨⟨(2 : k)⁻¹ • (g + doubleDualConj Y X g), doubleDualConj_eq_self_iff.1 ?_⟩, hom_ext ?_⟩
  · rw [map_smul, map_add, doubleDualConj_doubleDualConj, add_comm]
  · simp only [comp_hom, Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul,
      Preadditive.comp_add, hg, hg']
    rw [← two_smul k f.hom, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

variable [NeZero (2 : k)]

/-- Away from characteristic two the pivotalization is abelian. -/
noncomputable instance instAbelian : Abelian (Pivotalization k C) :=
  abelianOfGeneralisedInverse _ exists_generalisedInverse

/-- The pivotalization is semisimple. -/
instance instIsSemisimpleCategory : IsSemisimpleCategory (Pivotalization k C) :=
  isSemisimpleCategory_of_generalisedInverse k exists_generalisedInverse

variable [IsAlgClosed k]

/-- An object with simple underlying object is simple. -/
theorem simple_of_simple_obj (X : Pivotalization k C) [Simple X.obj] : Simple X := by
  refine simple_of_idempotents (fun h => id_nonzero X.obj (congrArg Hom.hom h)) fun e he => ?_
  have h := endScalar_comp (k := k) (X := X.obj) e.hom e.hom
  rw [show e.hom ≫ e.hom = e.hom from congrArg Hom.hom he] at h
  obtain h0 | h1 : endScalar k (X := X.obj) e.hom = 0 ∨ endScalar k (X := X.obj) e.hom = 1 := by
    by_cases h0 : endScalar k (X := X.obj) e.hom = 0
    · exact .inl h0
    · exact .inr (mul_right_eq_self₀.1 h.symm |>.resolve_right h0)
  · exact .inl (hom_ext ((endScalar_eq_iff.1 h0).trans (zero_smul k _)))
  · exact .inr (hom_ext ((endScalar_eq_iff.1 h1).trans (one_smul k _)))

omit [NeZero (2 : k)] in
/-- Every simple object of the fusion category has a square root of the isomorphism with its
fourth dual. -/
theorem exists_obj_eq (S : C) [Simple S] :
    ∃ ψ : S ≅ (Sᘁ)ᘁ, ψ.hom ≫ ((ψ.hom)ᘁ)ᘁ = (fourthDualComponent k S).hom := by
  obtain ⟨ψ⟩ := nonempty_doubleDual_iso k S
  let u : S ⟶ S := ψ.hom ≫ ((ψ.hom)ᘁ)ᘁ ≫ (fourthDualComponent k S).inv
  have hu : ψ.hom ≫ ((ψ.hom)ᘁ)ᘁ = endScalar k u • (fourthDualComponent k S).hom := by
    rw [← Category.id_comp (fourthDualComponent k S).hom, ← Linear.smul_comp, endScalar_smul_id]
    simp [u]
  have hu0 : endScalar k u ≠ 0 := fun h0 => id_nonzero S <| by
    rw [h0, zero_smul] at hu
    have := congrArg (fun f => f ≫ ((ψ.inv)ᘁ)ᘁ ≫ ψ.inv) hu
    have hone : (((ψ.hom)ᘁ)ᘁ) ≫ ((ψ.inv)ᘁ)ᘁ = 𝟙 _ := by
      rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ψ.hom_inv_id, rightAdjointMate_id,
        rightAdjointMate_id]
    simpa [reassoc_of% hone] using this
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (endScalar k u)⁻¹ two_pos
  have ha0 : a ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at ha
    exact hu0 (inv_eq_zero.1 ha.symm)
  refine ⟨⟨a • ψ.hom, a⁻¹ • ψ.inv, by simp [smul_smul, ha0], by simp [smul_smul, ha0]⟩, ?_⟩
  simp only [rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hu]
  rw [← mul_assoc, ← sq, ha, inv_mul_cancel₀ hu0, one_smul]

/-- A simple object has exactly two square roots of the isomorphism with its fourth dual, and
they differ by the sign. -/
theorem exists_two_squareRoots (X : C) [Simple X] :
    ∃ ψ : X ≅ (Xᘁ)ᘁ, ψ.hom ≠ -ψ.hom ∧ ∀ φ : X ≅ (Xᘁ)ᘁ,
      φ.hom ≫ ((φ.hom)ᘁ)ᘁ = (fourthDualIso k).hom.hom.app X ↔
        φ.hom = ψ.hom ∨ φ.hom = -ψ.hom := by
  obtain ⟨ψ, hψ⟩ := exists_obj_eq (k := k) X
  have hne : ψ.hom ≠ 0 := fun h =>
    id_nonzero X (by rw [← ψ.hom_inv_id, h, zero_comp])
  have hsq : ∀ c : k, (c • ψ.hom) ≫ (((c • ψ.hom)ᘁ)ᘁ) =
      (c * c) • (fourthDualComponent k X).hom := fun c => by
    simp only [rightAdjointMate_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, hψ]
  refine ⟨ψ, fun h => hne ?_, fun φ => ?_⟩
  · have h2 : (2 : k) • ψ.hom = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  obtain ⟨c, hc⟩ : ∃ c : k, φ.hom = c • ψ.hom :=
    ⟨endScalar k (φ.hom ≫ ψ.inv), by
      rw [← Category.id_comp ψ.hom, ← Linear.smul_comp, endScalar_smul_id, Category.assoc,
        ψ.inv_hom_id, Category.comp_id]⟩
  have hg : (fourthDualComponent k X).hom ≠ 0 := fun h =>
    id_nonzero X (by rw [← (fourthDualComponent k X).hom_inv_id, h, zero_comp])
  have hinj : ∀ a b : k, a • ψ.hom = b • ψ.hom ↔ a = b := fun a b =>
    ⟨fun h => sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, sub_self])).resolve_right hne),
      fun h => by rw [h]⟩
  change φ.hom ≫ ((φ.hom)ᘁ)ᘁ = (fourthDualComponent k X).hom ↔ _
  rw [hc, hsq]
  conv_rhs => rw [← one_smul k ψ.hom, ← neg_smul, smul_smul, mul_one, hinj, hinj]
  rw [← mul_self_eq_one_iff]
  refine ⟨fun h => ?_, fun h => by rw [h, one_smul]⟩
  exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, h, one_smul, sub_self])).resolve_right hg)

/-- The simple classes of the pivotalization are those of the fusion category, each twice. -/
theorem exists_bijective_simpleClass :
    ∃ (L : SimpleClass C × Bool → Pivotalization k C) (_ : ∀ p, Simple (L p)),
      (∀ p, (L p).obj = p.1.rep) ∧ Function.Bijective fun p => SimpleClass.mk (L p) := by
  choose ψ hψ using fun s : SimpleClass C => exists_obj_eq (k := k) s.rep
  let P : SimpleClass C → Pivotalization k C := fun s => ⟨s.rep, ψ s, hψ s⟩
  let L : SimpleClass C × Bool → Pivotalization k C := fun p =>
    bif p.2 then negObj (P p.1) else P p.1
  have hobj : ∀ p, (L p).obj = p.1.rep := by rintro ⟨s, (_ | _)⟩ <;> rfl
  have hP : ∀ s, Simple (P s).obj := fun s => inferInstanceAs (Simple s.rep)
  have hS : ∀ p, Simple (L p) := fun p =>
    have : Simple (L p).obj := by rw [hobj]; infer_instance
    simple_of_simple_obj _
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  refine ⟨L, hS, hobj, ?_, fun c => ?_⟩
  · rintro ⟨s, a⟩ ⟨t, b⟩ h
    obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
    obtain rfl : s = t := SimpleClass.eq_of_iso
      (eqToIso (hobj (s, a)).symm ≪≫
        { hom := e.hom.hom
          inv := e.inv.hom
          hom_inv_id := congrArg Hom.hom e.hom_inv_id
          inv_hom_id := congrArg Hom.hom e.inv_hom_id } ≪≫ eqToIso (hobj (t, b)))
    by_contra hne
    have := hP s
    have key : ∀ e : P s ≅ negObj (P s), False := fun e =>
      have := simple_of_simple_obj (P s)
      id_nonzero (P s) (by rw [← e.hom_inv_id, eq_zero_of_negObj e.hom, zero_comp])
    cases a <;> cases b <;> first | exact hne rfl | exact key e | exact key e.symm
  · obtain ⟨Q, hQ, rfl⟩ := c.mk_surjective
    obtain ⟨S, _, r, hr⟩ := exists_simple_retract_comp_ne_zero (f := 𝟙 Q.obj)
      fun h => id_nonzero Q (hom_ext h)
    rw [Category.comp_id] at hr
    obtain ⟨e⟩ := SimpleClass.rep_mk S
    have hf : e.hom ≫ r.i ≠ 0 := fun h => hr (by rw [← cancel_epi e.hom, h, comp_zero])
    obtain ⟨g, hg⟩ | ⟨g, hg⟩ := exists_hom_ne_zero (X := P (SimpleClass.mk S)) (Y := Q) _ hf
    · have : Simple (P (SimpleClass.mk S)) := hS (_, false)
      have := isIso_of_hom_simple hg
      exact ⟨(SimpleClass.mk S, false), SimpleClass.mk_eq_mk_iff.2 ⟨asIso g⟩⟩
    · have : Simple (negObj (P (SimpleClass.mk S))) := hS (_, true)
      have := isIso_of_hom_simple hg
      exact ⟨(SimpleClass.mk S, true), SimpleClass.mk_eq_mk_iff.2 ⟨asIso g⟩⟩

/-- The pivotalization is a fusion category. -/
instance instIsFusionCategory : IsFusionCategory k (Pivotalization k C) where
  finiteDimensional_hom _ _ := inferInstance
  finite_simpleClass := by
    have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
    obtain ⟨L, hS, -, hb⟩ := exists_bijective_simpleClass (k := k) (C := C)
    exact Finite.of_surjective _ hb.2
  finrank_end_unit := by
    refine finrank_eq_one (𝟙 _) (fun h => ?_) fun f =>
      ⟨endScalar k (X := 𝟙_ C) f.hom, hom_ext (endScalar_smul_id (X := 𝟙_ C) f.hom)⟩
    exact (zero_ne_one : (0 : k) ≠ 1) ((HasScalarEnd_o.bijective_smul_id (X := 𝟙_ C)).1
      (by simp [show (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 from congrArg Hom.hom h]))

theorem endScalar_unit (f : 𝟙_ (Pivotalization k C) ⟶ 𝟙_ (Pivotalization k C)) :
    endScalar k f = endScalar k (X := 𝟙_ C) f.hom :=
  endScalar_eq_iff.2 (hom_ext (endScalar_smul_id (X := 𝟙_ C) f.hom).symm)

/-- The squared norm of a simple object is that of its underlying object. -/
theorem squaredNorm_eq_obj (X : Pivotalization k C) [Simple X] [Simple X.obj] :
    squaredNorm k X = squaredNorm k X.obj := by
  rw [squaredNorm_eq k X (pivotalIso X), squaredNorm_eq k X.obj X.iso, squaredNormOf,
    squaredNormOf, endScalar_unit, endScalar_unit, leftQuantumTrace_pivotalIso_hom,
    rightQuantumTrace_pivotalIso_inv_hom]

/-- The global dimension of the pivotalization is twice that of the fusion category. -/
theorem globalDim_eq : globalDim k (Pivotalization k C) = 2 * globalDim k C := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  have : Finite (SimpleClass (Pivotalization k C)) :=
    IsMultifusionCategory.finite_simpleClass (k := k)
  let := Fintype.ofFinite (SimpleClass (Pivotalization k C))
  obtain ⟨L, hS, hobj, hb⟩ := exists_bijective_simpleClass (k := k) (C := C)
  have hterm : ∀ p, squaredNorm k (SimpleClass.mk (L p)).rep = squaredNorm k p.1.rep := fun p => by
    obtain ⟨e⟩ := SimpleClass.rep_mk (L p)
    have : Simple (L p).obj := by rw [hobj]; infer_instance
    rw [squaredNorm_congr k e, squaredNorm_eq_obj]
    exact squaredNorm_congr k (eqToIso (hobj p))
  rw [globalDim, globalDim, Finset.mul_sum]
  refine (hb.sum_comp fun c => squaredNorm k c.rep).symm.trans ?_
  simp only [hterm, Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

end Canon.Pivotalization
