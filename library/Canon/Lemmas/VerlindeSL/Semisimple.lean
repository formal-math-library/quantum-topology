/-
The Verlinde categories are semisimple, with simple objects the classes of the indecomposable
tilting comodules of non-zero quantum dimension, and locally finite abelian.
-/
import Canon.Lemmas.CategoryTheory.HasFiniteBiproducts
import Canon.Lemmas.Comodule.Biproduct
import Canon.Lemmas.Comodule.Retract
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.IsotypicDecomposition
import Canon.Lemmas.VerlindeSL.TensorSquare
import Canon.Lemmas.VerlindeSL.TiltingModules.Characterization

/-!
# Semisimplicity of the Verlinde categories

* `VerlindeSL.Ver.isSemisimple`: for every `q` and `n`, every object of the Verlinde category is a
  direct sum of finitely many simple objects.
* `VerlindeSL.Ver.simple_obj`, `VerlindeSL.Ver.isZero_obj_iff`,
  `VerlindeSL.Ver.exists_iso_obj_of_simple`: the simple objects are, up to isomorphism, the
  classes of the tilting comodules of non-zero quantum dimension with no idempotent
  endomorphisms other than `0` and the identity; the class of such a comodule of quantum
  dimension zero is a zero object. In particular the unit object is simple
  (`VerlindeSL.Ver.simple_unit`), and so is the vector object when `q ^ 2 ≠ 1` and its quantum
  dimension is not zero (`VerlindeSL.Ver.simple_vector`).
* `VerlindeSL.Ver.isLocallyFinite`: for every `q` and `n` the Verlinde category is a locally
  finite `ℂ`-linear abelian category: it is abelian, its spaces of morphisms are finite
  dimensional and its objects have finite length.
* `VerlindeSL.Ver.hasFiniteBiproducts`: the biproducts of the Verlinde category are the classes of
  the direct sums of comodules (`VerlindeSL.Ver.exists_isBilimit_obj_prod`).

The endomorphisms of the unit object and, for `q ^ 2 ≠ 1`, of the vector object are the scalars
(`VerlindeSL.exists_eq_smul_id_vectorComodule`), and for `n ≥ 2` there are no non-zero morphisms
between the two, their degrees being different (`VerlindeSL.Ver.eq_zero_of_unit_vector`).

Semisimplicity is the argument of Etingof and Ostrik for the quotient of a category by the
negligible morphisms of a trace. Idempotent endomorphisms of tilting comodules split, so every
tilting comodule is a direct sum of comodules without non-trivial idempotents
(`SemisimpleAbelian.exists_decomposition_of_finrank_le`); the quantum trace vanishes on nilpotent
endomorphisms (`VerlindeSL.tiltingTrace_eq_zero_of_isNilpotent`), so a morphism between two such
comodules that is not an isomorphism is negligible (`CategoryTheory.map_eq_zero_of_not_isIso`),
and their classes form a Schur class (`VerlindeSL.Ver.isIso_of_isIndecomposableClass`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-! ### The unit object and the vector object -/

/-- The diagonal matrix coefficient `φ_jj` acts on the vector comodule by multiplying the `m`-th
coordinate by `c q` if `m = j` and by `c` otherwise. -/
theorem act_rCoeff_diag_vectorComodule_apply {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) (j : Fin n)
    (v : Fin n → ℂ) (m : Fin n) :
    FDComod.act (OqSL.rCoeff q hc j j) (OqSL.vectorComodule q n) v m =
      c * (if j = m then (q : ℂ) else 1) * v m := by
  have h : (LinearMap.proj m : (Fin n → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      FDComod.act (OqSL.rCoeff q hc j j) (OqSL.vectorComodule q n) =
      (c * (if j = m then (q : ℂ) else 1)) • (LinearMap.proj m : (Fin n → ℂ) →ₗ[ℂ] ℂ) := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun l => ?_
    rw [Pi.basisFun_apply, LinearMap.comp_apply, act_rCoeff_diag_vectorComodule_single]
    simp only [LinearMap.proj_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlm : l = m
    · subst hlm
      rfl
    · rw [Pi.single_eq_of_ne (Ne.symm hlm), mul_zero, mul_zero]
  exact LinearMap.congr_fun h v

/-- An endomorphism of the vector comodule has no off-diagonal entries when `q ^ 2 ≠ 1`. -/
theorem toLinearMap_single_off_diag (hq : (q : ℂ) ^ 2 ≠ 1)
    (h : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n) {l m : Fin n} (hlm : l ≠ m) :
    FDComod.Hom.toLinearMap h (Pi.single l 1) m = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => (Fin.elim0 (h0 ▸ l))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) hn
  have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', zero_mul] at hc'
    exact zero_ne_one hc'
  have hq1 : (q : ℂ) ≠ 1 := fun h1 => hq (by rw [h1, one_pow])
  have hk := LinearMap.congr_fun (FDComod.act_comm (OqSL.rCoeff q hc' l l) h) (Pi.single l 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, act_rCoeff_diag_vectorComodule_single hc',
    if_pos rfl, map_smul] at hk
  have hk' := congrFun hk m
  rw [act_rCoeff_diag_vectorComodule_apply hc', if_neg hlm, Pi.smul_apply, smul_eq_mul,
    mul_one] at hk'
  have h0 : c * ((q : ℂ) - 1) * FDComod.Hom.toLinearMap h (Pi.single l 1) m = 0 := by
    linear_combination hk'
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 (mul_ne_zero hc0 (sub_ne_zero.2 hq1))
  · exact h1

/-- When `q ^ 2 ≠ 1`, every endomorphism of the vector comodule of `O_q(SL_n)` is a scalar
multiple of the identity. -/
theorem exists_eq_smul_id_vectorComodule (hq : (q : ℂ) ^ 2 ≠ 1)
    (h : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n) :
    ∃ c : ℂ, h = c • 𝟙 (OqSL.vectorComodule q n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, ?_⟩
    apply FDComod.hom_ext
    refine LinearMap.ext fun v => ?_
    exact Subsingleton.elim (α := Fin 0 → ℂ) _ _
  · refine ⟨FDComod.Hom.toLinearMap h (Pi.single ⟨0, hn⟩ 1) ⟨0, hn⟩, ?_⟩
    apply FDComod.hom_ext
    refine (Pi.basisFun ℂ (Fin n)).ext fun l => ?_
    rw [Pi.basisFun_apply, FDComod.toLinearMap_smul, FDComod.toLinearMap_id]
    funext m
    rw [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hlm : l = m
    · subst hlm
      rw [Pi.single_eq_same, mul_one]
      exact toLinearMap_single_diag_eq hq h l ⟨0, hn⟩
    · rw [Pi.single_eq_of_ne (Ne.symm hlm), mul_zero]
      exact toLinearMap_single_off_diag hq h hlm

/-- When `q ^ 2 ≠ 1`, every endomorphism of the vector object of the Verlinde category is a scalar
multiple of the identity. -/
theorem Ver.exists_eq_smul_id_vector (hq : (q : ℂ) ^ 2 ≠ 1)
    (f : (negligibleIdeal q n).quotientFunctor.obj
        ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ ⟶
      (negligibleIdeal q n).quotientFunctor.obj
        ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩) :
    ∃ c : ℂ, f = c • 𝟙 _ := by
  obtain ⟨a, rfl⟩ := Ver.quotientFunctor_map_surjective _ _ f
  obtain ⟨c, hc⟩ := exists_eq_smul_id_vectorComodule hq a.hom
  refine ⟨c, ?_⟩
  have ha : a = c • 𝟙 (⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ :
      (tilting q n).FullSubcategory) := by
    ext
    exact hc
  conv_lhs => rw [ha]
  exact ((negligibleIdeal q n).quotientFunctor.map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- For `n ≥ 2` the generator of the cyclic group `ℤ/n` is not the neutral element. -/
theorem ofAdd_one_ne_one (hn : 2 ≤ n) : Multiplicative.ofAdd (1 : ZMod n) ≠ 1 := fun h1 => by
  have h2 : (1 : ZMod n) = 0 := h1
  have h3 : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one, h2]
  have h5 := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 n).1 h3)
  omega

/-- For `n ≥ 2` there are no non-zero morphisms between the unit object and the vector object of
the Verlinde category: they have different degrees. -/
theorem Ver.eq_zero_of_unit_vector (hn : 2 ≤ n) :
    (∀ f : 𝟙_ (negligibleIdeal q n).Quotient ⟶ (negligibleIdeal q n).quotientFunctor.obj
        ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩, f = 0) ∧
    (∀ f : (negligibleIdeal q n).quotientFunctor.obj
        ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ ⟶
          𝟙_ (negligibleIdeal q n).Quotient, f = 0) := by
  have : NeZero n := ⟨by omega⟩
  have hne := ofAdd_one_ne_one hn
  exact ⟨fun f => (grading q n).eq_zero_of_ne hne.symm (grading q n).unit_mem
      grading_component_vector f,
    fun f => (grading q n).eq_zero_of_ne hne grading_component_vector (grading q n).unit_mem f⟩

/-- The endomorphisms of the unit object of the Verlinde category are the scalars. -/
theorem Ver.bijective_algebraMap_end_unit :
    Function.Bijective (algebraMap ℂ (End (𝟙_ (negligibleIdeal q n).Quotient))) := by
  refine ⟨fun a b hab => ?_, fun f => ?_⟩
  · by_contra hne
    have hab' : a • 𝟙 (𝟙_ (negligibleIdeal q n).Quotient) = b • 𝟙 _ := hab
    have h0 : (a - b) • 𝟙 (𝟙_ (negligibleIdeal q n).Quotient) = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 hab'
    have h1 : 𝟙 (𝟙_ (negligibleIdeal q n).Quotient) = 0 := by
      rw [← one_smul ℂ (𝟙 (𝟙_ (negligibleIdeal q n).Quotient)),
        ← inv_mul_cancel₀ (sub_ne_zero.2 hne), mul_smul, h0, smul_zero]
    exact Ver.id_unit_ne_zero h1
  · obtain ⟨c, hc⟩ := Ver.exists_eq_smul_id_unit f
    exact ⟨c, hc.symm⟩

/-! ### Semisimplicity -/

/-- The morphisms between two tilting comodules form a finite-dimensional space. -/
instance finite_hom_tilting (X Y : (tilting q n).FullSubcategory) : Module.Finite ℂ (X ⟶ Y) :=
  have : Module.Finite ℂ (X.obj ⟶ Y.obj) :=
    inferInstanceAs (Module.Finite ℂ (FDComod.homSubmodule X.obj Y.obj))
  Module.Finite.equiv (InducedCategory.homLinearEquiv (R := ℂ)).symm

/-- The quantum trace of a nilpotent endomorphism of a tilting comodule vanishes: the action of
the pivot commutes with the endomorphism. -/
theorem tiltingTrace_eq_zero_of_isNilpotent (X : (tilting q n).FullSubcategory) (ν : End X)
    (hν : IsNilpotent ν) : tiltingTrace X ν = 0 := by
  obtain ⟨N, hN⟩ := hν
  have hpow : ∀ m : ℕ, FDComod.Hom.toLinearMap (show X ⟶ X from ν ^ m).hom =
      (FDComod.Hom.toLinearMap (show X ⟶ X from ν).hom) ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ, pow_succ, ← ih]
      rfl
  have h1 : (FDComod.Hom.toLinearMap (show X ⟶ X from ν).hom) ^ N = 0 := by
    rw [← hpow, hN]
    rfl
  have h2 : Commute (pivotMap X.obj) (FDComod.Hom.toLinearMap (show X ⟶ X from ν).hom) :=
    pivotMap_comp _
  have h3 : IsNilpotent (pivotMap X.obj * FDComod.Hom.toLinearMap (show X ⟶ X from ν).hom) :=
    h2.isNilpotent_mul_left ⟨N, h1⟩
  exact (LinearMap.isNilpotent_trace_of_isNilpotent h3).eq_zero

/-- Idempotent endomorphisms of tilting comodules split: the image of an idempotent is a retract
of a tilting comodule. -/
instance isIdempotentComplete_tilting : IsIdempotentComplete (tilting q n).FullSubcategory where
  idempotents_split X e he := by
    have he' : e.hom ≫ e.hom = e.hom := congrArg InducedCategory.Hom.hom he
    refine ⟨⟨FDComod.image e.hom he', tilting_of_retract
      ⟨FDComod.imageι e.hom he', FDComod.imageπ e.hom he', FDComod.imageι_π e.hom he'⟩
      X.property⟩, ObjectProperty.homMk (FDComod.imageι e.hom he'),
      ObjectProperty.homMk (FDComod.imageπ e.hom he'), ?_, ?_⟩
    · ext
      exact FDComod.imageι_π e.hom he'
    · ext
      exact FDComod.imageπ_ι e.hom he'

/-- A morphism `f` of tilting comodules vanishes in the Verlinde category exactly when the
quantum trace of `f ≫ g` vanishes for every morphism `g` in the opposite direction. -/
theorem Ver.quotientFunctor_map_eq_zero_iff_forall {X Y : (tilting q n).FullSubcategory}
    (f : X ⟶ Y) :
    (negligibleIdeal q n).quotientFunctor.map f = 0 ↔ ∀ g : Y ⟶ X, tiltingTrace X (f ≫ g) = 0 :=
  (Ver.quotientFunctor_map_eq_zero_iff f).trans (mem_negligibleIdeal_iff_forall_comp f)

/-- A morphism between tilting comodules with no idempotent endomorphisms other than `0` and the
identity that is not an isomorphism vanishes in the Verlinde category. -/
theorem Ver.quotientFunctor_map_eq_zero_of_not_isIso {X Y : (tilting q n).FullSubcategory}
    (hX₀ : 𝟙 X ≠ 0) (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (hY : ∀ e : Y ⟶ Y, e ≫ e = e → e = 0 ∨ e = 𝟙 Y) (f : X ⟶ Y) (hf : ¬ IsIso f) :
    (negligibleIdeal q n).quotientFunctor.map f = 0 :=
  map_eq_zero_of_not_isIso (k := ℂ) (negligibleIdeal q n).quotientFunctor
    (fun X => tiltingTrace X) tiltingTrace_eq_zero_of_isNilpotent
    Ver.quotientFunctor_map_eq_zero_iff_forall hX₀ hX hY f hf

/-- Every endomorphism of the class in the Verlinde category of a tilting comodule with non-zero
identity and no idempotent endomorphisms other than `0` and the identity is a scalar multiple of
the identity. -/
theorem Ver.exists_eq_smul_id_obj {X : (tilting q n).FullSubcategory} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X)
    (φ : (negligibleIdeal q n).quotientFunctor.obj X ⟶
      (negligibleIdeal q n).quotientFunctor.obj X) :
    ∃ c : ℂ, φ = c • 𝟙 ((negligibleIdeal q n).quotientFunctor.obj X) :=
  exists_eq_smul_id_map_obj (k := ℂ) (negligibleIdeal q n).quotientFunctor
    (fun X => tiltingTrace X) tiltingTrace_eq_zero_of_isNilpotent
    Ver.quotientFunctor_map_eq_zero_iff_forall Ver.quotientFunctor_map_surjective hX₀ hX φ

/-- The class in the Verlinde category of a tilting comodule with non-zero identity and no
idempotent endomorphisms other than `0` and the identity is a zero object exactly when the
quantum dimension of the comodule vanishes. -/
theorem Ver.isZero_obj_iff {X : (tilting q n).FullSubcategory} (hX₀ : 𝟙 X ≠ 0)
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) :
    IsZero ((negligibleIdeal q n).quotientFunctor.obj X) ↔ tiltingTrace X (𝟙 X) = 0 := by
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
  exact map_id_eq_zero_iff (k := ℂ) (negligibleIdeal q n).quotientFunctor
    (fun X => tiltingTrace X) tiltingTrace_eq_zero_of_isNilpotent
    Ver.quotientFunctor_map_eq_zero_iff_forall hX₀ hX

/-- The objects of the Verlinde category that are classes of tilting comodules with non-zero
identity and no idempotent endomorphisms other than `0` and the identity. -/
def Ver.IsIndecomposableClass (S : (negligibleIdeal q n).Quotient) : Prop :=
  ∃ X : (tilting q n).FullSubcategory, 𝟙 X ≠ 0 ∧ (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧
    (negligibleIdeal q n).quotientFunctor.obj X = S

/-- The classes of tilting comodules without non-trivial idempotents form a Schur class: a
non-zero morphism between two of them is an isomorphism. -/
theorem Ver.isIso_of_isIndecomposableClass {S T : (negligibleIdeal q n).Quotient}
    (hS : Ver.IsIndecomposableClass S) (hT : Ver.IsIndecomposableClass T) (t : S ⟶ T)
    (ht : t ≠ 0) : IsIso t := by
  obtain ⟨X, hX₀, hX, rfl⟩ := hS
  obtain ⟨Y, _, hY, rfl⟩ := hT
  obtain ⟨f, rfl⟩ := Ver.quotientFunctor_map_surjective X Y t
  by_contra hni
  exact ht (Ver.quotientFunctor_map_eq_zero_of_not_isIso hX₀ hX hY f fun h => hni inferInstance)

/-- Every object of the Verlinde category is a direct sum of finitely many classes of tilting
comodules without non-trivial idempotents. -/
theorem Ver.exists_bicone_isIndecomposableClass (X : (negligibleIdeal q n).Quotient) :
    ∃ (m : ℕ) (S : Fin m → (negligibleIdeal q n).Quotient) (b : Bicone S),
      (∀ a, Ver.IsIndecomposableClass (S a)) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := by
  obtain ⟨X', rfl⟩ := (negligibleIdeal q n).quotientFunctor_obj_surjective X
  obtain ⟨α, _, S, ι, π, hS, h1, h2, h3⟩ :=
    SemisimpleAbelian.exists_decomposition_of_finrank_le ℂ _ X' inferInstance le_rfl
  obtain ⟨m, c, b, hb, hpt⟩ := SemisimpleAbelian.exists_bicone_of_decomposition
    (fun a => (negligibleIdeal q n).quotientFunctor.obj (S a))
    (fun a => (negligibleIdeal q n).quotientFunctor.map (ι a))
    (fun a => (negligibleIdeal q n).quotientFunctor.map (π a))
    (fun a => by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id])
    (fun a a' h => by rw [← Functor.map_comp, h2 a a' h, Functor.map_zero])
    (by
      simp only [← Functor.map_comp]
      rw [← Functor.map_sum, h3, CategoryTheory.Functor.map_id])
  exact ⟨m, fun j => (negligibleIdeal q n).quotientFunctor.obj (S (c j)), b,
    fun j => ⟨S (c j), (hS (c j)).1, (hS (c j)).2, rfl⟩, hb, ⟨eqToIso hpt.symm⟩⟩

/-- The Verlinde category is semisimple: every object is a direct sum of finitely many simple
objects. -/
theorem Ver.isSemisimple : TensorCat.IsSemisimple (negligibleIdeal q n).Quotient :=
  SemisimpleAbelian.isSemisimple_of_schur _ Ver.IsIndecomposableClass
    (fun hS hT t ht => Ver.isIso_of_isIndecomposableClass hS hT t ht)
    Ver.exists_bicone_isIndecomposableClass

/-- The class in the Verlinde category of a tilting comodule of non-zero quantum dimension with
no idempotent endomorphisms other than `0` and the identity is a simple object. -/
theorem Ver.simple_obj {X : (tilting q n).FullSubcategory}
    (hX : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (htr : tiltingTrace X (𝟙 X) ≠ 0) :
    Simple ((negligibleIdeal q n).quotientFunctor.obj X) := by
  have hX₀ : 𝟙 X ≠ 0 := fun h => htr (by rw [h, map_zero])
  exact SemisimpleAbelian.simple_of_schur Ver.IsIndecomposableClass
    (fun hS hT t ht => Ver.isIso_of_isIndecomposableClass hS hT t ht)
    (SemisimpleAbelian.exists_cover_of_forall_bicone _ Ver.exists_bicone_isIndecomposableClass)
    ⟨X, hX₀, hX, rfl⟩ fun h0 => htr ((Ver.isZero_obj_iff hX₀ hX).1 h0)

/-- Every simple object of the Verlinde category is isomorphic to the class of a tilting comodule
of non-zero quantum dimension with no idempotent endomorphisms other than `0` and the
identity. -/
theorem Ver.exists_iso_obj_of_simple (S : (negligibleIdeal q n).Quotient) [Simple S] :
    ∃ X : (tilting q n).FullSubcategory, (∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) ∧
      tiltingTrace X (𝟙 X) ≠ 0 ∧ Nonempty ((negligibleIdeal q n).quotientFunctor.obj X ≅ S) := by
  obtain ⟨A, ⟨X, hX₀, hX, rfl⟩, ⟨φ⟩⟩ := SemisimpleAbelian.exists_iso_of_simple
    Ver.IsIndecomposableClass (fun hS hT t ht => Ver.isIso_of_isIndecomposableClass hS hT t ht)
    (SemisimpleAbelian.exists_cover_of_forall_bicone _ Ver.exists_bicone_isIndecomposableClass) S
  refine ⟨X, hX, fun h0 => ?_, ⟨φ⟩⟩
  exact Simple.not_isZero S (((Ver.isZero_obj_iff hX₀ hX).2 h0).of_iso φ.symm)

/-- Every endomorphism of the unit comodule, as a tilting comodule, is a scalar multiple of the
identity. -/
theorem exists_eq_smul_id_tilting_unit
    (a : 𝟙_ (tilting q n).FullSubcategory ⟶ 𝟙_ (tilting q n).FullSubcategory) :
    ∃ c : ℂ, a = c • 𝟙 (𝟙_ (tilting q n).FullSubcategory) := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = FDComod.Hom.toLinearMap a.hom (1 : ℂ) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  ext
  apply FDComod.hom_ext
  apply LinearMap.ext_ring
  change FDComod.Hom.toLinearMap a.hom (1 : ℂ) = c • (1 : ℂ)
  rw [smul_eq_mul, mul_one, hc]

/-- The unit object of the Verlinde category is simple. -/
theorem Ver.simple_unit : Simple (𝟙_ (negligibleIdeal q n).Quotient) :=
  Ver.simple_obj (X := 𝟙_ (tilting q n).FullSubcategory)
    (eq_zero_or_eq_id_of_forall_eq_smul_id (k := ℂ) exists_eq_smul_id_tilting_unit)
    (by rw [tiltingTrace_id_unit]; exact one_ne_zero)

/-- When `q ^ 2 ≠ 1` and the quantum dimension `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule
is not zero, the vector object of the Verlinde category is simple. -/
theorem Ver.simple_vector (hq : (q : ℂ) ^ 2 ≠ 1) (h : ∑ i, pivotWeight q n i ≠ 0) :
    Simple ((negligibleIdeal q n).quotientFunctor.obj
      ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩) := by
  refine Ver.simple_obj (eq_zero_or_eq_id_of_forall_eq_smul_id (k := ℂ) fun f => ?_) ?_
  · obtain ⟨c, hc⟩ := exists_eq_smul_id_vectorComodule hq f.hom
    exact ⟨c, by ext; exact hc⟩
  · rw [tiltingTrace_id_vector]
    exact h

/-! ### Direct sums and local finiteness -/

/-- The zero comodule is tilting: it is a retract of the unit comodule. -/
theorem tilting_zero : tilting q n (FDComod.zero ℂ (OqSL ℂ q n).1) :=
  tilting_of_retract ⟨0, 0, FDComod.isZero_zero.eq_of_src _ _⟩ (tilting_unit q n)

instance hasBinaryBiproducts_tilting : HasBinaryBiproducts (tilting q n).FullSubcategory :=
  ⟨fun X Y => hasBinaryBiproduct_fullSubcategory (tilting q n)
    (FDComod.prodBicone X.obj Y.obj) (FDComod.prodBiconeIsBilimit X.obj Y.obj)
    (tilting_biprod _ (FDComod.prodBiconeIsBilimit X.obj Y.obj) X.property Y.property)⟩

instance hasZeroObject_tilting : HasZeroObject (tilting q n).FullSubcategory :=
  ⟨⟨⟨FDComod.zero ℂ (OqSL ℂ q n).1, tilting_zero⟩, by
    rw [IsZero.iff_id_eq_zero]
    ext
    exact (IsZero.iff_id_eq_zero _).1 FDComod.isZero_zero⟩⟩

/-- The class in the Verlinde category of the direct sum of two tilting comodules is a biproduct
of their classes. -/
theorem Ver.exists_isBilimit_obj_prod (X Y : (tilting q n).FullSubcategory) :
    ∃ (Z : (tilting q n).FullSubcategory)
      (b : BinaryBicone ((negligibleIdeal q n).quotientFunctor.obj X)
        ((negligibleIdeal q n).quotientFunctor.obj Y)),
      Z.obj = FDComod.prod X.obj Y.obj ∧ b.pt = (negligibleIdeal q n).quotientFunctor.obj Z ∧
        Nonempty b.IsBilimit := by
  have hZ : tilting q n (FDComod.prod X.obj Y.obj) :=
    tilting_biprod _ (FDComod.prodBiconeIsBilimit X.obj Y.obj) X.property Y.property
  let b' : BinaryBicone X Y :=
    { pt := ⟨FDComod.prod X.obj Y.obj, hZ⟩
      fst := ObjectProperty.homMk (FDComod.prodFst X.obj Y.obj)
      snd := ObjectProperty.homMk (FDComod.prodSnd X.obj Y.obj)
      inl := ObjectProperty.homMk (FDComod.prodInl X.obj Y.obj)
      inr := ObjectProperty.homMk (FDComod.prodInr X.obj Y.obj)
      inl_fst := by ext; exact (FDComod.prodBicone X.obj Y.obj).inl_fst
      inl_snd := by ext; exact (FDComod.prodBicone X.obj Y.obj).inl_snd
      inr_fst := by ext; exact (FDComod.prodBicone X.obj Y.obj).inr_fst
      inr_snd := by ext; exact (FDComod.prodBicone X.obj Y.obj).inr_snd }
  have hb' : b'.fst ≫ b'.inl + b'.snd ≫ b'.inr = 𝟙 b'.pt := by
    ext
    exact IsBilimit.binary_total (FDComod.prodBiconeIsBilimit X.obj Y.obj)
  refine ⟨⟨FDComod.prod X.obj Y.obj, hZ⟩,
    (negligibleIdeal q n).quotientFunctor.mapBinaryBicone b', rfl, rfl,
    ⟨isBinaryBilimitOfTotal _ ?_⟩⟩
  change (negligibleIdeal q n).quotientFunctor.map b'.fst ≫
      (negligibleIdeal q n).quotientFunctor.map b'.inl +
    (negligibleIdeal q n).quotientFunctor.map b'.snd ≫
      (negligibleIdeal q n).quotientFunctor.map b'.inr = 𝟙 _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, hb',
    CategoryTheory.Functor.map_id]

/-- The Verlinde category has finite biproducts. -/
instance Ver.hasFiniteBiproducts : HasFiniteBiproducts (negligibleIdeal q n).Quotient :=
  hasFiniteBiproducts_of_surjective (negligibleIdeal q n).quotientFunctor
    (negligibleIdeal q n).quotientFunctor_obj_surjective

/-- The morphisms between two objects of the Verlinde category form a finite-dimensional
space. -/
instance Ver.finite_hom (S T : (negligibleIdeal q n).Quotient) : Module.Finite ℂ (S ⟶ T) := by
  obtain ⟨X, rfl⟩ := (negligibleIdeal q n).quotientFunctor_obj_surjective S
  obtain ⟨Y, rfl⟩ := (negligibleIdeal q n).quotientFunctor_obj_surjective T
  exact Module.Finite.of_surjective
    ((negligibleIdeal q n).quotientFunctor.mapLinearMap ℂ (X := X) (Y := Y))
    (Ver.quotientFunctor_map_surjective X Y)

/-- The Verlinde category is a locally finite `ℂ`-linear abelian category: it is abelian, its
spaces of morphisms are finite dimensional and its objects have finite length. -/
theorem Ver.isLocallyFinite : TensorCat.IsLocallyFinite ℂ (negligibleIdeal q n).Quotient :=
  SemisimpleAbelian.isLocallyFinite_of_schur ℂ Ver.IsIndecomposableClass
    (fun hS hT t ht => Ver.isIso_of_isIndecomposableClass hS hT t ht)
    (fun S T _ _ => Ver.finite_hom S T) Ver.exists_bicone_isIndecomposableClass

end VerlindeSL
