import Canon.Other.Proofs.Category.Fusion.Component.Rigid
import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Canon.Other.Proofs.Lemmas.Category.Fusion.GlobalDimPositive
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Exists
import Canon.Other.Proofs.Lemmas.Category.HomFinrank
import Canon.Other.Proofs.Lemmas.Category.Rigidity.Deformation
import Canon.Other.Proofs.Lemmas.Category.SquaredNorm
import Mathlib.Algebra.Polynomial.Roots

/-!
# Natural cocycles of multifusion categories

For a simple summand `𝟙_i` of the unit, the products of the values at `𝟙_i` of the two traces of
the simple objects add up to the global dimension of the component category `C_ii`. In
characteristic zero this is not zero, so some weighted loop of the simple objects is invertible
and natural cocycles are coboundaries.
-/

open CategoryTheory MonoidalCategory ExactPairing Module

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusionCategory k C]

namespace UnitComponent

variable (U : UnitComponent C)

omit [MonoidalPreadditive C] [RigidCategory C] in
/-- A retraction of the inclusion of a simple summand of the unit is determined. -/
theorem eq_retraction {r : 𝟙_ C ⟶ U.obj} (hr : U.ι ≫ r = 𝟙 U.obj) : r = U.retraction := by
  have h := HomFinrank.unit_end_comm (r ≫ U.ι) (U.retraction ≫ U.ι)
  simp only [Category.assoc, reassoc_of% U.ι_retraction, reassoc_of% hr] at h
  exact (cancel_mono U.ι).1 h

include k in
theorem hasScalarEnd [Module.Finite k (U.obj ⟶ U.obj)] : HasScalarEnd_o k U.obj :=
  haveI : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  HasScalarEnd_o.of_finrank k (finrank_endomorphism_simple_eq_one k U.obj)

variable [HasScalarEnd_o k U.obj]

/-- The value of an endomorphism of the unit at a simple summand. -/
noncomputable def value : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k where
  toFun f := endScalar k (U.ι ≫ f ≫ U.retraction)
  map_add' f g := by simp
  map_smul' r f := by simp

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsMultifusionCategory k C] in
theorem value_smul (f : 𝟙_ C ⟶ 𝟙_ C) :
    U.ι ≫ f ≫ U.retraction = U.value k f • 𝟙 U.obj :=
  (endScalar_smul_id _).symm

variable {k U}

omit [HasScalarEnd_o k U.obj] [RigidCategory C] in
theorem idempotent_whiskerRight_of_ne_zero {X Y : C} [Simple X] {η : 𝟙_ C ⟶ X ⊗ Y}
    (h : U.ι ≫ η ≠ 0) : (U.retraction ≫ U.ι) ▷ X = 𝟙 _ := by
  have : Simple (𝟙_ C ⊗ X) := Simple.of_iso (λ_ X)
  refine (idempotent_of_simple _ ((U.retraction ≫ U.ι) ▷ X) ?_).resolve_left fun h0 => h ?_
  · rw [← comp_whiskerRight, Category.assoc, reassoc_of% U.ι_retraction]
  · have he : (U.retraction ≫ U.ι) ≫ η = 0 := by
      calc (U.retraction ≫ U.ι) ≫ η
          = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η ≫ (U.retraction ≫ U.ι) ▷ (X ⊗ Y) ≫
              (λ_ (X ⊗ Y)).hom := by
            rw [whisker_exchange_assoc, leftUnitor_naturality, unitors_equal,
              rightUnitor_naturality_assoc]
            simp [unitors_inv_equal]
        _ = 0 := by rw [whiskerRight_tensor, h0]; simp
    rw [← Category.id_comp η, ← Category.assoc]
    calc _ = U.ι ≫ (U.retraction ≫ U.ι) ≫ η := by simp [reassoc_of% U.ι_retraction]
      _ = 0 := by rw [he, Limits.comp_zero]

omit [HasScalarEnd_o k U.obj] [RigidCategory C] in
theorem whiskerLeft_idempotent_of_ne_zero {X Y : C} [Simple X] {ε : Y ⊗ X ⟶ 𝟙_ C}
    (h : ε ≫ U.retraction ≠ 0) : X ◁ (U.retraction ≫ U.ι) = 𝟙 _ := by
  have : Simple (X ⊗ 𝟙_ C) := Simple.of_iso (ρ_ X)
  refine (idempotent_of_simple _ (X ◁ (U.retraction ≫ U.ι)) ?_).resolve_left fun h0 => h ?_
  · rw [← MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% U.ι_retraction]
  · have he : ε ≫ (U.retraction ≫ U.ι) = 0 := by
      calc ε ≫ (U.retraction ≫ U.ι)
          = (ρ_ (Y ⊗ X)).inv ≫ (Y ⊗ X) ◁ (U.retraction ≫ U.ι) ≫ ε ▷ 𝟙_ C ≫
              (ρ_ (𝟙_ C)).hom := by
            rw [whisker_exchange_assoc, ← unitors_equal, leftUnitor_naturality, unitors_equal,
              rightUnitor_naturality_assoc]
            simp
        _ = 0 := by rw [tensor_whiskerLeft, h0]; simp
    rw [← cancel_mono U.ι, Category.assoc, he, Limits.zero_comp]

variable (k U)

/-- The products of the values at a summand of the unit of the two traces of the simple objects add
up to a non-zero scalar. -/
theorem sum_value_mul_value_ne_zero [CharZero k] [Fintype (SimpleClass C)]
    (ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.rep)ᘁ)ᘁ) :
    ∑ s, U.value k (rightQuantumTrace (ψ s).inv) * U.value k (leftQuantumTrace (ψ s).hom) ≠ 0 := by
  classical
  have : IsFusionCategory k U.prop.FullSubcategory := U.isFusionCategory k
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := U.prop.FullSubcategory)
  let := Fintype.ofFinite (SimpleClass U.prop.FullSubcategory)
  rw [← Finset.sum_filter_of_ne (p := fun s : SimpleClass C => U.prop s.rep) fun s _ hs => ?_]
  swap
  · refine (U.prop_iff _).2 ⟨idempotent_whiskerRight_of_ne_zero (η := η_ s.rep (s.rep)ᘁ)
      fun h => ?_, whiskerLeft_idempotent_of_ne_zero (ε := ε_ s.rep (s.rep)ᘁ) fun h => ?_⟩
    · refine hs (mul_eq_zero_of_right _ ?_)
      simp [value, leftQuantumTrace, reassoc_of% h, endScalar_eq_iff]
    · refine hs (mul_eq_zero_of_left ?_ _)
      simp [value, rightQuantumTrace, h, endScalar_eq_iff]
  let X : ∀ s : SimpleClass C, U.prop s.rep → U.prop.FullSubcategory := fun s h => ⟨s.rep, h⟩
  have hX : ∀ s h, Simple (X s h) := fun s h =>
    (simple_fullSubcategory_iff U.prop).2 (inferInstanceAs (Simple s.rep))
  have key : ∀ (s : SimpleClass C) (h : U.prop s.rep),
      squaredNorm k (SimpleClass.mk (X s h)).rep =
        U.value k (rightQuantumTrace (ψ s).inv) * U.value k (leftQuantumTrace (ψ s).hom) :=
    fun s h => by
    rw [squaredNorm_congr k (SimpleClass.rep_mk (X s h)).some, mul_comm,
      squaredNorm_eq k (X s h) (U.prop.isoMk (ψ s)), squaredNormOf]
    congr 1
    · refine endScalar_eq_iff.2 (ObjectProperty.hom_ext _ ?_)
      refine Eq.trans ?_ (U.value_smul k (leftQuantumTrace (ψ s).hom))
      change (U.ι ≫ η_ s.rep (s.rep)ᘁ) ≫ (ψ s).hom ▷ _ ≫ ε_ _ _ ≫ U.retraction = _
      simp [leftQuantumTrace]
    · refine endScalar_eq_iff.2 (ObjectProperty.hom_ext _ ?_)
      refine Eq.trans ?_ (U.value_smul k (rightQuantumTrace (ψ s).inv))
      change (U.ι ≫ η_ _ _) ≫ _ ◁ (ψ s).inv ≫ ε_ s.rep (s.rep)ᘁ ≫ U.retraction = _
      simp [rightQuantumTrace]
  rw [Finset.sum_bij (t := Finset.univ) (g := fun t => squaredNorm k (t : SimpleClass
      U.prop.FullSubcategory).rep)
    (fun s hs => SimpleClass.mk (X s (Finset.mem_filter.1 hs).2)) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb h => ?_) (fun t _ => ?_) fun s hs => (key s (Finset.mem_filter.1 hs).2).symm]
  · convert globalDim_ne_zero_of_charZero k (C := U.prop.FullSubcategory) using 1
    rw [globalDim]
  · obtain ⟨e⟩ := SimpleClass.mk_eq_mk_iff.1 h
    exact SimpleClass.eq_of_iso (U.prop.ι.mapIso e)
  · have : Simple t.rep.obj := (simple_fullSubcategory_iff U.prop).1 inferInstance
    obtain ⟨e⟩ := SimpleClass.rep_mk t.rep.obj
    have h : U.prop (SimpleClass.mk t.rep.obj).rep := U.prop.prop_of_iso e.symm t.rep.property
    refine ⟨SimpleClass.mk t.rep.obj, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, ?_⟩
    conv_rhs => rw [← SimpleClass.mk_rep t]
    exact SimpleClass.mk_eq_mk_iff.2 ⟨U.prop.isoMk e⟩

end UnitComponent

include k in
/-- Some weighted loop of the simple objects of a multifusion category is an automorphism of the
unit, in characteristic zero. -/
theorem exists_isIso_weightedLoop [CharZero k] [Fintype (SimpleClass C)]
    (ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.rep)ᘁ)ᘁ) :
    ∃ τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k,
      IsIso (∑ s, τ (rightQuantumTrace (ψ s).inv) • leftQuantumTrace (ψ s).hom) := by
  classical
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  obtain ⟨n, f, hf, b, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimpleCategory.isSemisimpleObject (𝟙_ C)
  let p : ∀ j, 𝟙_ C ⟶ f j := fun j => e.hom ≫ b.π j
  let i : ∀ j, f j ⟶ 𝟙_ C := fun j => b.ι j ≫ e.inv
  have hip : ∀ j, i j ≫ p j = 𝟙 (f j) := fun j => by simp [i, p]
  have horth : ∀ j l, j ≠ l → i j ≫ p l = 0 := fun j l h => by
    simp [i, p, Limits.bicone_ι_π_ne b h]
  have htot : ∑ j, p j ≫ i j = 𝟙 (𝟙_ C) := by
    have := congrArg (fun x => e.hom ≫ x ≫ e.inv) (Limits.IsBilimit.total hb)
    simpa [i, p, Preadditive.comp_sum, Preadditive.sum_comp] using this
  let U : Fin n → UnitComponent C := fun j =>
    { obj := f j
      ι := i j
      indecomposable := @indecomposable_of_simple _ _ _ _ _ (hf j)
      split := IsSplitMono.mk' ⟨p j, hip j⟩ }
  have : ∀ j, HasScalarEnd_o k (U j).obj := fun j =>
    have := IsMultifusionCategory.finiteDimensional_hom (k := k) (U j).obj (U j).obj
    (U j).hasScalarEnd k
  have hp : ∀ j, (U j).retraction = p j := fun j => ((U j).eq_retraction (hip j)).symm
  let R : Fin n → Fin n → k := fun j l =>
    ∑ s, (U l).value k (rightQuantumTrace (ψ s).inv) * (U j).value k (leftQuantumTrace (ψ s).hom)
  let P : Fin n → Polynomial k := fun j => ∑ l, Polynomial.C (R j l) * Polynomial.X ^ (l : ℕ)
  have hP : (∏ j, P j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ hj => by
    refine (U j).sum_value_mul_value_ne_zero k ψ (?_ : R j j = 0)
    have h := congrArg (Polynomial.coeff · (j : ℕ)) hj
    simpa [P, Polynomial.finsetSum_coeff, Fin.val_inj] using h
  obtain ⟨t, ht⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk k))
  let τ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] k := ∑ l : Fin n, t ^ (l : ℕ) • (U l).value k
  refine ⟨τ, ?_⟩
  let E : 𝟙_ C ⟶ 𝟙_ C := ∑ s, τ (rightQuantumTrace (ψ s).inv) • leftQuantumTrace (ψ s).hom
  let c : Fin n → k := fun j => (U j).value k E
  have hc : ∀ j, c j ≠ 0 := fun j => by
    have hj : c j = (P j).eval t := by
      simp only [c, E, τ, P, R, map_sum, LinearMap.map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => by ring
    rw [hj]
    exact fun h => ht (by rw [Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) h])
  have hd : ∀ j l, j ≠ l → i j ≫ E ≫ p l = 0 := fun j l h => by
    have := HomFinrank.unit_end_comm E (p l ≫ i l)
    calc i j ≫ E ≫ p l = i j ≫ (E ≫ p l ≫ i l) ≫ p l := by simp [hip]
      _ = 0 := by rw [this]; simp [reassoc_of% horth j l h]
  have hE : E = ∑ j, c j • (p j ≫ i j) := by
    calc E = (∑ j, p j ≫ i j) ≫ E ≫ ∑ l, p l ≫ i l := by simp [htot]
      _ = ∑ j, ∑ l, p j ≫ (i j ≫ E ≫ p l) ≫ i l := by
        simp [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_eq_single j (fun l _ h => by simp [hd j l (Ne.symm h)]) (by simp),
          ← hp j, show i j ≫ E ≫ (U j).retraction = c j • 𝟙 (f j) from (U j).value_smul k E]
        simp
  have hmul : ∀ a b : Fin n → k, (∑ j, a j • (p j ≫ i j)) ≫ ∑ j, b j • (p j ≫ i j) =
      ∑ j, (a j * b j) • (p j ≫ i j) := fun a b => by
    rw [Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Preadditive.comp_sum,
      Finset.sum_eq_single j (fun l _ h => by simp [reassoc_of% horth j l (Ne.symm h)]) (by simp)]
    simp [reassoc_of% hip j, smul_smul, mul_comm]
  refine ⟨⟨∑ j, (c j)⁻¹ • (p j ≫ i j), ?_, ?_⟩⟩
  all_goals
    rw [show (∑ s, τ (rightQuantumTrace (ψ s).inv) • leftQuantumTrace (ψ s).hom) = _ from hE,
      hmul, ← htot]
    exact Finset.sum_congr rfl fun j _ => by simp [hc j]

include k in
/-- Natural cocycles of a multifusion category in characteristic zero are coboundaries. -/
theorem exists_eq_associatorCoboundary_of_isMultifusionCategory [CharZero k]
    (f : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (hn : IsNaturalTriple f)
    (hf : IsAssociatorCocycle f) :
    ∃ g, IsNaturalPair g ∧ f = associatorCoboundary g := by
  have := IsMultifusionCategory.finite_simpleClass (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have : IsSemisimpleCategory C := IsMultifusionCategory.toIsSemisimpleCategory k
  let ψ : ∀ s : SimpleClass C, s.rep ≅ ((s.rep)ᘁ)ᘁ := fun s =>
    (nonempty_doubleDual_iso k s.rep).some
  obtain ⟨τ, hτ⟩ := exists_isIso_weightedLoop k ψ
  exact exists_eq_associatorCoboundary (ψ := ψ)
    (δ := fun s => τ (rightQuantumTrace (ψ s).inv))
    (isSplittingFamily_rep_equiv k (Equiv.refl (SimpleClass C))) τ (fun _ => rfl) hτ hn hf

include k in
/-- Formal deformations of a multifusion category in characteristic zero are trivial. -/
theorem FormalDeformation.isTrivial_of_isMultifusionCategory [CharZero k]
    (D : FormalDeformation C) : D.IsTrivial :=
  isTrivial_of_cocycle (exists_eq_associatorCoboundary_of_isMultifusionCategory k) D

end Canon
