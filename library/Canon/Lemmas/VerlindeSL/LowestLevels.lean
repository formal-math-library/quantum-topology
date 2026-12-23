/-
The Verlinde categories of lowest level: those of level 0, and of level 1 for `SL_2`, are the
categories of vector spaces and of twisted `ℤ/2`-graded vector spaces.
-/
import Canon.Lemmas.TensorCat.UnitSums
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.OrderTwo
import Canon.Lemmas.VerlindeSL.RetractPower
import Canon.Lemmas.VerlindeSL.VectorSelfDual
import Canon.Lemmas.VerlindeSL.VectorSpaces
import Canon.TensorCat.CocycleTwist

/-!
# The Verlinde categories of lowest level

Level `0` is the case where `q ^ 2` has order `n ≥ 2` (`Canon.Lemmas.VerlindeSL.VectorSpaces`).

* `VerlindeSL.grading_isFaithful_iff`: for `n ≥ 2` the grading by `ℤ/n` is faithful exactly when the
  quantum dimension of the vector comodule is not zero, which excludes level `0`.

Level `1` for `SL_2` is the case where `q ^ 4 + q ^ 2 + 1 = 0`.

* `VerlindeSL.Ver.exists_bicone_unit_vector`: at level `1` every object of the Verlinde category of
  `SL_2` is a direct sum of finitely many copies of the unit object and of the vector object.
* `VerlindeSL.Ver.whiskerRight_comp_leftUnitor`: at level `1` for `SL_2`, the two ways of
  contracting two of the three factors of the tensor cube of the vector object `V` along a
  morphism `V ⊗ V ⟶ 𝟙` differ by the sign `-(q + q⁻¹)`, the invariant that tells the two
  associativity constraints on `ℤ/2`-graded vector spaces apart. It is computed from the zigzag
  `-q⁻¹` of the evaluation `cap` and the coevaluation `cup` of the vector comodule, and from
  `cap ≫ cup`, which is the scalar `1 + q⁻²` modulo negligible morphisms
  (`VerlindeSL.quotient_cap_comp_cup`).
* `VerlindeSL.Ver.exists_isTensorEquivalent_vecG`: at level `1` for `SL_2` the Verlinde category
  is tensor equivalent to `VecG` for the group `ℤ/2` and the normalized 3-cocycle with the value
  `-(q + q⁻¹)` on the generators: the non-trivial cocycle when `q` is a primitive sixth root of
  unity, the trivial one when `q` is a primitive cube root of unity. This is an instance of
  `PointedCenter.exists_isTensorEquivalent_vecG_zmod_two`. So the category is a fusion category
  (`VerlindeSL.Ver.isFusion_of_pow_four_add`).
* `VerlindeSL.Ver.exists_isTensorEquivalent_vecG_twist`: the same for the twist of the Verlinde
  category of `SL_2` at level `1` by a normalized 3-cocycle `ω` of `ℤ/2`, where the value on the
  generators is `-(q + q⁻¹)` divided by that of `ω`
  (`VerlindeSL.Ver.twist_whiskerRight_comp_leftUnitor`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup TensorCat

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-! ### Level `0` -/

/-- For `n ≥ 2` the grading of the Verlinde category is faithful exactly when the quantum
dimension of the vector comodule is not zero: at level `0` every object is a direct sum of copies of
the unit object, so only the degree `1` occurs. -/
theorem grading_isFaithful_iff [NeZero n] (hn : 2 ≤ n)
    (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2)) :
    (grading q n).IsFaithful ↔ ∑ i, pivotWeight q n i ≠ 0 := by
  refine ⟨fun hf h => ?_, grading_isFaithful⟩
  obtain ⟨X, hX, hX0⟩ := hf (Multiplicative.ofAdd 1)
  obtain ⟨m, b, rfl, ⟨hb⟩⟩ :=
    Ver.exists_bicone_unit hn ((sum_pivotWeight_eq_zero_iff_orderOf hn hq).1 h) X
  refine hX0 ?_
  rw [IsZero.iff_id_eq_zero, ← IsBilimit.total hb]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [(grading q n).eq_zero_of_ne (ofAdd_one_ne_one hn).symm (grading q n).unit_mem hX (b.ι j),
    comp_zero]

/-! ### Level `1` for `SL_2` -/

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the square of `q` is not `1`. -/
theorem sq_ne_one_of_pow_four_add (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) : (q : ℂ) ^ 2 ≠ 1 := by
  intro h1
  have h4 : (q : ℂ) ^ 4 = 1 := by
    calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h1, one_pow]
  rw [h4, h1] at hq
  norm_num at hq

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the quantum dimension `q + q⁻¹` of the vector comodule of
`SL_2` is not zero. -/
theorem sum_pivotWeight_two_ne_zero (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    ∑ i, pivotWeight q 2 i ≠ 0 := by
  have hq2 : (q : ℂ) ^ 2 ≠ -1 := by
    intro h1
    have h4 : (q : ℂ) ^ 4 = 1 := by
      calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h1]; norm_num
    rw [h4, h1] at hq
    norm_num at hq
  rw [Fin.sum_univ_two]
  simp only [pivotWeight]
  intro h0
  apply hq2
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  norm_num at h0
  field_simp at h0
  linear_combination h0

/-- Level `1` for `SL_2`: when `q ^ 4 + q ^ 2 + 1 = 0`, every object of the Verlinde category of
`SL_2` is a direct sum of finitely many copies of the unit object and of the vector object. -/
theorem Ver.exists_bicone_unit_vector (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (X : (negligibleIdeal q 2).Quotient) :
    ∃ (m₀ m₁ : ℕ) (b : Bicone (Sum.elim (fun _ : Fin m₀ => 𝟙_ (negligibleIdeal q 2).Quotient)
        (fun _ : Fin m₁ => (negligibleIdeal q 2).quotientFunctor.obj
          ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩))),
      b.pt = X ∧ Nonempty b.IsBilimit := by
  have hq1 := sq_ne_one_of_pow_four_add hq
  have hq2 : orderOf (q ^ 2) = 0 ∨ 2 ≤ orderOf (q ^ 2) := by
    have h : orderOf (q ^ 2) ≠ 1 := fun h =>
      hq1 (by rw [← Units.val_pow_eq_pow_val, orderOf_eq_one_iff.1 h, Units.val_one])
    omega
  have hsum := sum_pivotWeight_two_ne_zero hq
  set V := (negligibleIdeal q 2).quotientFunctor.obj
    ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ with hVdef
  let S : Bool → (negligibleIdeal q 2).Quotient := fun b => cond b V (𝟙_ _)
  have h1 : 𝟙 (𝟙_ (negligibleIdeal q 2).Quotient) ∈ sumFactorsThrough S (𝟙_ _) (𝟙_ _) :=
    id_mem_sumFactorsThrough (S := S) false
  have hV : 𝟙 V ∈ sumFactorsThrough S V V := id_mem_sumFactorsThrough (S := S) true
  have hS : ∀ a b, 𝟙 (S a ⊗ S b) ∈ sumFactorsThrough S (S a ⊗ S b) (S a ⊗ S b) := by
    intro a b
    cases a <;> cases b
    · exact id_mem_sumFactorsThrough_of_iso (λ_ (𝟙_ (negligibleIdeal q 2).Quotient)) h1
    · exact id_mem_sumFactorsThrough_of_iso (λ_ V) hV
    · exact id_mem_sumFactorsThrough_of_iso (ρ_ V) hV
    · obtain ⟨e⟩ := Ver.nonempty_vector_tensor_vector_iso_unit hq
      exact id_mem_sumFactorsThrough_of_iso e h1
  have hVne : 𝟙 V ≠ 0 := fun h0 =>
    hsum (Ver.isZero_vector_iff.1 ((IsZero.iff_id_eq_zero V).2 h0))
  exact exists_bicone_of_id_mem_sumFactorsThrough_pair (k := ℂ)
    (fun f => Ver.exists_eq_smul_id_unit f) (Ver.exists_eq_smul_id_vector hq1)
    Ver.id_unit_ne_zero hVne (Ver.eq_zero_of_unit_vector le_rfl).1
    (Ver.eq_zero_of_unit_vector le_rfl).2
    (id_mem_sumFactorsThrough_quotient two_ne_zero hq2 h1 hS hV X)

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the scalar `1 + q ^ (-2)` is not zero. -/
theorem one_add_inv_sq_ne_zero (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    (1 + (↑q⁻¹ : ℂ) ^ 2) ≠ 0 := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hqi : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
  rw [hqi]
  intro h0
  have h1 : (q : ℂ) ^ 2 = -1 := by
    field_simp at h0
    linear_combination h0
  have h4 : (q : ℂ) ^ 4 = 1 := by
    calc (q : ℂ) ^ 4 = ((q : ℂ) ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h1]; norm_num
  rw [h4, h1] at hq
  norm_num at hq

/-- When `q ^ 4 + q ^ 2 + 1 = 0`, the evaluation followed by the coevaluation of the vector
comodule of `O_q(SL_2)` is the scalar `1 + q ^ (-2)` modulo negligible morphisms. -/
theorem quotient_cap_comp_cup (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    (negligibleIdeal q 2).quotientFunctor.map
        ((ObjectProperty.homMk (cap q) :
            (⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ :
              (tilting q 2).FullSubcategory) ⊗
              ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⟶ 𝟙_ _) ≫
          ObjectProperty.homMk (cup q)) =
      (1 + (↑q⁻¹ : ℂ) ^ 2) • 𝟙 _ := by
  have hc := one_add_inv_sq_ne_zero hq
  set tV : (tilting q 2).FullSubcategory :=
    ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ with htV
  let ev : tV ⊗ tV ⟶ 𝟙_ (tilting q 2).FullSubcategory := ObjectProperty.homMk (cap q)
  let coev : 𝟙_ (tilting q 2).FullSubcategory ⟶ tV ⊗ tV := ObjectProperty.homMk (cup q)
  have h1 : 𝟙 (tV ⊗ tV) - (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ • (ev ≫ coev) ∈
      (negligibleIdeal q 2).hom _ _ := by
    rw [mem_negligibleIdeal_iff_forall_comp]
    intro g
    exact quantumTrace_symProj_comp_eq_zero hq g.hom
  have h3 := (Ver.quotientFunctor_map_eq_iff _ _).2 h1
  rw [(negligibleIdeal q 2).quotientFunctor.map_smul, CategoryTheory.Functor.map_id] at h3
  change (negligibleIdeal q 2).quotientFunctor.map (ev ≫ coev) = _
  rw [h3, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Level `1` for `SL_2`: when `q ^ 4 + q ^ 2 + 1 = 0`, the two ways of contracting two of the
three factors of the tensor cube of the vector object `V` of the Verlinde category along a
morphism `f : V ⊗ V ⟶ 𝟙` differ by the scalar `-(q + q⁻¹)`, which is `1` or `-1`. As the objects
of the category are the direct sums of copies of `𝟙` and `V`, with `V ⊗ V ≅ 𝟙`, this scalar is
the class of the associativity constraint among the `3`-cocycles of `ℤ/2`. -/
theorem Ver.whiskerRight_comp_leftUnitor (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (f : (negligibleIdeal q 2).quotientFunctor.obj
          ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⊗
        (negligibleIdeal q 2).quotientFunctor.obj
          ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⟶
      𝟙_ (negligibleIdeal q 2).Quotient) :
    (f ▷ (negligibleIdeal q 2).quotientFunctor.obj
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩) ≫ (λ_ _).hom =
      (-((q : ℂ) + (q : ℂ)⁻¹)) • ((α_ _ _ _).hom ≫
        ((negligibleIdeal q 2).quotientFunctor.obj
          ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ◁ f) ≫ (ρ_ _).hom) := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hqi : (↑q⁻¹ : ℂ) = (q : ℂ)⁻¹ := by simp
  have hδ := one_add_inv_sq_ne_zero hq
  have hz0 : ((⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ :
        (tilting q 2).FullSubcategory) ◁ ObjectProperty.homMk (cup q)) ≫ (α_ _ _ _).inv ≫
        ((ObjectProperty.homMk (cap q) :
            (⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ :
              (tilting q 2).FullSubcategory) ⊗
              ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⟶ 𝟙_ _) ▷ _) ≫
          (λ_ _).hom = (-(↑q⁻¹ : ℂ)) • (ρ_ _).hom := by
    ext
    exact whiskerLeft_cup_comp_cap_whiskerRight q
  have hz := congrArg (negligibleIdeal q 2).quotientFunctor.map hz0
  rw [(negligibleIdeal q 2).quotientFunctor.map_smul] at hz
  have h := whiskerRight_comp_leftUnitor_eq_smul (k := ℂ)
    (fun g => Ver.exists_eq_smul_id_unit (q := q) (n := 2) g)
    ((negligibleIdeal q 2).quotientFunctor.map (ObjectProperty.homMk (cap q) :
      (⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ : (tilting q 2).FullSubcategory) ⊗
        ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩ ⟶ 𝟙_ _))
    ((negligibleIdeal q 2).quotientFunctor.map (ObjectProperty.homMk (cup q)))
    hδ (((negligibleIdeal q 2).quotientFunctor.map_comp _ _).symm.trans (quotient_cap_comp_cup hq))
    hz f
  have e : (1 + (↑q⁻¹ : ℂ) ^ 2)⁻¹ * (-(↑q⁻¹ : ℂ)) = -((q : ℂ) + (q : ℂ)⁻¹) := by
    rw [hqi] at hδ ⊢
    rw [inv_mul_eq_iff_eq_mul₀ hδ]
    field_simp
    linear_combination hq
  rw [e] at h
  exact h

/-- Level `1` for `SL_2`: when `q ^ 4 + q ^ 2 + 1 = 0`, the Verlinde category of `SL_2` is tensor
equivalent to `VecG` for the group `ℤ/2` and the 3-cocycle that takes the value `-(q + q⁻¹)`, which
is `1` or `-1`, on the generators and the value `1` on all other triples. So the cocycle is the
non-trivial one when `q + q⁻¹ = 1`, that is when `q` is a primitive sixth root of unity, and the
trivial one when `q + q⁻¹ = -1`, that is when `q` is a primitive cube root of unity. -/
theorem Ver.exists_isTensorEquivalent_vecG (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    ∃ ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ,
      (∀ a b c : Multiplicative (ZMod 2), ((ω.1 a b c : ℂˣ) : ℂ) =
        if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
        then -((q : ℂ) + (q : ℂ)⁻¹) else 1) ∧
      IsTensorEquivalent ℂ (negligibleIdeal q 2).Quotient (VecG ℂ ω) := by
  obtain ⟨φ⟩ := Ver.nonempty_vector_tensor_vector_iso_unit hq
  exact PointedCenter.exists_isTensorEquivalent_vecG_zmod_two _ φ Ver.exists_eq_smul_id_unit
    (Ver.exists_eq_smul_id_vector (sq_ne_one_of_pow_four_add hq)) Ver.id_unit_ne_zero
    (fun h0 => sum_pivotWeight_two_ne_zero hq
      (Ver.isZero_vector_iff.1 ((IsZero.iff_id_eq_zero _).2 h0)))
    (Ver.eq_zero_of_unit_vector le_rfl).1 (Ver.eq_zero_of_unit_vector le_rfl).2
    (Ver.exists_bicone_unit_vector hq) _ (Ver.whiskerRight_comp_leftUnitor hq)

/-- Level `1` for `SL_2`: when `q ^ 4 + q ^ 2 + 1 = 0`, the Verlinde category of `SL_2` is a
fusion category. -/
theorem Ver.isFusion_of_pow_four_add (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    IsFusion ℂ (negligibleIdeal q 2).Quotient := by
  obtain ⟨ω, -, h⟩ := Ver.exists_isTensorEquivalent_vecG hq
  exact h.symm.isFusion

/-- Level `1` for `SL_2`, in the twist of the Verlinde category by a normalized 3-cocycle `ω` of
`ℤ/2`: the two ways of contracting two of the three factors of the tensor cube of the vector
object `V` along a morphism `f : V ⊗ V ⟶ 𝟙` differ by the scalar `-(q + q⁻¹)` divided by the
value of `ω` on the triple of generators. -/
theorem Ver.twist_whiskerRight_comp_leftUnitor (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) (V : ((grading q 2).Twist ω hω.1).1)
    (hV : V = (negligibleIdeal q 2).quotientFunctor.obj
      ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩)
    (f : V ⊗ V ⟶ 𝟙_ ((grading q 2).Twist ω hω.1).1) :
    f ▷ V ≫ (λ_ V).hom =
      (-((q : ℂ) + (q : ℂ)⁻¹) *
          ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))⁻¹ : ℂˣ)) •
        ((α_ V V V).hom ≫ V ◁ f ≫ (ρ_ V).hom) := by
  subst hV
  let W : (Ver q 2).1 := (negligibleIdeal q 2).quotientFunctor.obj
    ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩
  let f' : W ⊗ W ⟶ 𝟙_ (Ver q 2).1 := f
  have hp : (grading q 2).proj (Multiplicative.ofAdd 1) W = 𝟙 W := by
    rw [(grading q 2).proj_of_mem grading_component_vector, if_pos rfl]
  have hα := Twist.associator_hom_of_proj_eq_id (grading q 2).proj
    (grading q 2).degrees (grading q 2).proj_comp_proj (grading q 2).sum_degrees_proj ω hp hp hp
  have hl : Twist.scale (grading q 2).proj (grading q 2).degrees
      (fun a => (((ω 1 1 a)⁻¹ : ℂˣ) : ℂ)) W = 𝟙 W :=
    Twist.scale_eq_id _ _ (grading q 2).sum_degrees_proj _
      (fun a => by rw [hω.2, inv_one, Units.val_one]) W
  have hr : Twist.scale (grading q 2).proj (grading q 2).degrees
      (fun a => ((ω a 1 1 : ℂˣ) : ℂ)) W = 𝟙 W :=
    Twist.scale_eq_id _ _ (grading q 2).sum_degrees_proj _
      (fun a => by rw [hω.2, Units.val_one]) W
  change (f' ▷ W) ≫ (λ_ W).hom ≫ Twist.scale (grading q 2).proj (grading q 2).degrees
      (fun a => (((ω 1 1 a)⁻¹ : ℂˣ) : ℂ)) W =
    (-((q : ℂ) + (q : ℂ)⁻¹) *
        ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))⁻¹ : ℂˣ)) •
      ((Twist.associator (grading q 2).proj (grading q 2).degrees
        (grading q 2).proj_comp_proj (grading q 2).sum_degrees_proj ω W W W).hom ≫ (W ◁ f') ≫
        (ρ_ W).hom ≫ Twist.scale (grading q 2).proj (grading q 2).degrees
          (fun a => ((ω a 1 1 : ℂˣ) : ℂ)) W)
  have h : (f' ▷ W) ≫ (λ_ W).hom =
      (-((q : ℂ) + (q : ℂ)⁻¹)) • ((α_ W W W).hom ≫ (W ◁ f') ≫ (ρ_ W).hom) :=
    Ver.whiskerRight_comp_leftUnitor hq f'
  rw [hl, hr, Category.comp_id, Category.comp_id, hα, h, Linear.smul_comp, smul_smul, mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Level `1` for `SL_2`: when `q ^ 4 + q ^ 2 + 1 = 0`, the twist of the Verlinde category of
`SL_2` by a normalized 3-cocycle `ω` of `ℤ/2` is tensor equivalent to `VecG` for the group `ℤ/2` and
the 3-cocycle that takes on the generators the value `-(q + q⁻¹)` divided by that of `ω`, and the
value `1` on all other triples. -/
theorem Ver.exists_isTensorEquivalent_vecG_twist (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) :
    ∃ ω' : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ,
      (∀ a b c : Multiplicative (ZMod 2), ((ω'.1 a b c : ℂˣ) : ℂ) =
        if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
        then -((q : ℂ) + (q : ℂ)⁻¹) * ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd 1))⁻¹ : ℂˣ) else 1) ∧
      IsTensorEquivalent ℂ ((grading q 2).Twist ω hω.1).1 (VecG ℂ ω') := by
  obtain ⟨φ⟩ := Ver.nonempty_vector_tensor_vector_iso_unit hq
  have : HasFiniteBiproducts ((grading q 2).Twist ω hω.1).1 :=
    Ver.hasFiniteBiproducts (q := q) (n := 2)
  -- the vector object and its properties, read in the twist
  let V : ((grading q 2).Twist ω hω.1).1 := (negligibleIdeal q 2).quotientFunctor.obj
    ⟨OqSL.vectorComodule q 2, tilting_vectorComodule q 2⟩
  have φ' : V ⊗ V ≅ 𝟙_ ((grading q 2).Twist ω hω.1).1 := φ
  have h₁ : ∀ f : 𝟙_ ((grading q 2).Twist ω hω.1).1 ⟶ 𝟙_ ((grading q 2).Twist ω hω.1).1,
      ∃ c : ℂ, f = c • 𝟙 (𝟙_ ((grading q 2).Twist ω hω.1).1) := Ver.exists_eq_smul_id_unit
  have hV : ∀ f : V ⟶ V, ∃ c : ℂ, f = c • 𝟙 V :=
    Ver.exists_eq_smul_id_vector (sq_ne_one_of_pow_four_add hq)
  have h₁' : 𝟙 (𝟙_ ((grading q 2).Twist ω hω.1).1) ≠ 0 := Ver.id_unit_ne_zero
  have hV' : 𝟙 V ≠ 0 := fun h0 => sum_pivotWeight_two_ne_zero hq
    (Ver.isZero_vector_iff.1 ((IsZero.iff_id_eq_zero _).2 h0))
  have h₁V : ∀ f : 𝟙_ ((grading q 2).Twist ω hω.1).1 ⟶ V, f = 0 :=
    (Ver.eq_zero_of_unit_vector le_rfl).1
  have hV₁ : ∀ f : V ⟶ 𝟙_ ((grading q 2).Twist ω hω.1).1, f = 0 :=
    (Ver.eq_zero_of_unit_vector le_rfl).2
  have hsum : ∀ Y : ((grading q 2).Twist ω hω.1).1, ∃ (m₀ m₁ : ℕ)
      (b : Bicone (Sum.elim (fun _ : Fin m₀ => 𝟙_ ((grading q 2).Twist ω hω.1).1)
        (fun _ : Fin m₁ => V))), b.pt = Y ∧ Nonempty b.IsBilimit :=
    Ver.exists_bicone_unit_vector hq
  exact PointedCenter.exists_isTensorEquivalent_vecG_zmod_two V φ' h₁ hV h₁' hV' h₁V hV₁ hsum _
    (Ver.twist_whiskerRight_comp_leftUnitor hq ω hω V rfl)

end VerlindeSL
