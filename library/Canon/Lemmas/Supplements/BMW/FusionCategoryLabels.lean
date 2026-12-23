/-
The fusion graph of an orthogonal or symplectic group and its fusion category.
-/
import Canon.Lemmas.BMW.FusionAlcove
import Canon.Lemmas.BMW.MarkovModel.RootOfUnity
import Canon.Lemmas.FurtherTheory.AssociatedFusionSets

/-!
# The fusion graph is that of the fusion category

At `q = exp (π i / ℓ)` the Kauffman relations with the parameter of an orthogonal or symplectic
group have a semisimple quotient with finitely many simple objects.  The diagrams with weights in
the alcove label them, the edges of the fusion graph give the tensor products with the generator,
and the levels of the graph the constituents of its tensor powers.

## Main definitions

* `Supplements.FusionLabels.HasFusion`: the groups with a fusion category at `exp (π i / ℓ)`.
* `Supplements.FusionLabels.IsFusionLabelling`: the diagrams of the alcove label the simple
  objects, with the edges of the fusion graph as tensor products.

## Main results

* `Supplements.FusionLabels.exists_isFusionLabelling`: every such quotient is so labelled.
* `Supplements.FusionLabels.IsFusionLabelling.mem_fusionLevel_iff`: the levels of the graph.
* `Supplements.FusionLabels.exists_fusionCategory`: there is such a quotient.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl TubaWenzl
  BWMAlgebra FurtherTheory.AssociatedFusion

namespace Supplements.FusionLabels

universe v u

section Labelling

variable {D : Type u} [Category.{v} D] [Abelian D] [MonoidalCategory D] {V : D} {t : ClassicalGroup}
  {ℓ : ℕ} {X : YoungDiagram → D}

/-- The diagrams with weights in the alcove label the simple objects, the empty one the unit object
and the one box the object `V`, and the edges of the fusion graph give the tensor products
with `V`. -/
structure IsFusionLabelling (t : ClassicalGroup) (ℓ : ℕ) (V : D) (X : YoungDiagram → D) : Prop where
  unit : Nonempty (X ⊥ ≅ 𝟙_ D)
  vector : Nonempty (X oneBox ≅ V)
  simple : ∀ x, IsAlcoveDiagram t ℓ x → Simple (X x)
  existsUnique : ∀ Z : D, Simple Z → ∃! x, IsAlcoveDiagram t ℓ x ∧ Nonempty (Z ≅ X x)
  tensor : ∀ x, IsAlcoveDiagram t ℓ x → ∃ _ : HasBiproduct fun y : {y // FusionAdj t ℓ x y} => X y,
    Nonempty (X x ⊗ V ≅ ⨁ fun y : {y // FusionAdj t ℓ x y} => X y)

/-- A labelling by a set of diagrams with the one-box rule, read through a permutation of the
diagrams that carries the fusion graph to that rule. -/
theorem exists_of_equiv {S : Set YoungDiagram} (h : HasMarkedLabels S V)
    (σ : YoungDiagram ≃ YoungDiagram) (h0 : σ ⊥ = ⊥) (h1 : σ oneBox = oneBox)
    (hS : ∀ x, σ x ∈ S ↔ IsAlcoveDiagram t ℓ x)
    (hadj : ∀ x y, FusionAdj t ℓ x y ↔ σ x ∈ S ∧ σ y ∈ S ∧ Adjacent (σ x) (σ y)) :
    ∃ X, IsFusionLabelling t ℓ V X := by
  obtain ⟨Y, ⟨-, -, ⟨e0⟩, hs, hu, hr⟩, ⟨e1⟩⟩ := h
  refine ⟨fun x => Y (σ x), ⟨eqToIso (congrArg Y h0) ≪≫ e0.symm⟩, ⟨eqToIso (congrArg Y h1) ≪≫ e1⟩,
    fun x hx => hs _ ((hS x).2 hx), fun Z hZ => ?_, fun x hx => ?_⟩
  · obtain ⟨y, ⟨hy, ⟨e⟩⟩, hy'⟩ := hu Z hZ
    refine ⟨σ.symm y, ⟨(hS _).1 (by simpa using hy), ⟨e ≪≫ eqToIso (congrArg Y (by simp))⟩⟩, ?_⟩
    rintro x ⟨hx, hxe⟩
    exact (σ.eq_symm_apply).2 (hy' _ ⟨(hS x).2 hx, hxe⟩)
  · obtain ⟨hb, ⟨e⟩⟩ := hr (σ x) ((hS x).2 hx)
    let g : {y // FusionAdj t ℓ x y} ≃ {y // y ∈ S ∧ Adjacent (σ x) y} :=
      σ.subtypeEquiv fun y => by rw [hadj]; exact and_iff_right ((hS x).2 hx)
    have : Finite {y // y ∈ S ∧ Adjacent (σ x) y} :=
      ((YoungDiagram.finite_setOf_oneBox (σ x)).subset fun y hy => hy.2).to_subtype
    have : Finite {y // FusionAdj t ℓ x y} := Finite.of_equiv _ g.symm
    have : HasFiniteBiproducts D := Abelian.hasFiniteBiproducts
    exact ⟨inferInstance, ⟨(whiskerLeftIso _ e1.symm ≪≫ e) ≪≫
      (biproduct.whiskerEquiv g fun y => Iso.refl _).symm⟩⟩

/-- The edges of the fusion graph have no direction. -/
theorem fusionAdj_symm {x y : YoungDiagram} : FusionAdj t ℓ x y → FusionAdj t ℓ y x := by
  have hs : ∀ {S : Set YoungDiagram} {x y : YoungDiagram},
      IsOneBoxStep S x y → IsOneBoxStep S y x := fun ⟨hx, hy, h⟩ => ⟨hy, hx, h.symm⟩
  rcases t with ⟨_ | _, m, _⟩
  · rintro (h | ⟨x', y', hx, hy, h⟩)
    · exact Or.inl (hs h)
    · exact Or.inr ⟨y', x', hy, hx, hs h⟩
  · simp only [FusionAdj]
    split_ifs
    · exact hs
    · exact hs

/-- The edges of the fusion graph join diagrams with weights in the alcove. -/
theorem isAlcoveDiagram_of_fusionAdj (h0 : IsAlcoveDiagram t ℓ ⊥) {x y : YoungDiagram}
    (h : FusionAdj t ℓ x y) : IsAlcoveDiagram t ℓ x := by
  have hrow : ∀ {x z : YoungDiagram}, (∀ j, x.colLen (j + 1) = z.colLen (j + 1)) → ∀ i,
      x.rowLen i ≤ z.rowLen i ∨ (z.colLen 0 ≤ i ∧ i < x.colLen 0) := by
    intro x z h i
    by_contra hn
    have h1 : (i, z.rowLen i) ∈ x := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
    have h2 : i < x.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    have h3 : 0 < z.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (by omega))
    obtain ⟨j, hj⟩ : ∃ j, z.rowLen i = j + 1 := ⟨z.rowLen i - 1, by omega⟩
    rw [hj] at h1
    have h4 : i < x.colLen (j + 1) := YoungDiagram.mem_iff_lt_colLen.1 h1
    rw [h j] at h4
    have h5 : j + 1 < z.rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h4)
    omega
  rcases t with ⟨_ | _, m, _⟩
  · obtain ⟨-, h0⟩ := h0
    rcases h with ⟨hx, -, -⟩ | ⟨z, _, ⟨hz, hj⟩, -, hx, -, -⟩
    · simp only [orthogonalLabels, Set.mem_ofPred_eq] at hx
      have hr : ∀ i, restrictedRow m x i ≤ x.rowLen i := fun i => by
        unfold restrictedRow
        split_ifs <;> omega
      have hr0 := hr 0
      have hr1 := hr 1
      exact ⟨by omega, by omega⟩
    · simp only [orthogonalLabels, Set.mem_ofPred_eq] at hx
      have hr : ∀ i, restrictedRow m x i ≤ z.rowLen i := fun i => by
        have := hrow hj i
        unfold restrictedRow
        split_ifs <;> omega
      have hr0 := hr 0
      have hr1 := hr 1
      have h1 : x.colLen 1 = z.colLen 1 := hj 0
      have h2 := z.colLen_anti 0 1 (Nat.zero_le 1)
      exact ⟨by omega, by omega⟩
  · by_cases he : Even ℓ
    · simp only [FusionAdj, IsAlcoveDiagram, if_pos he] at h h0 ⊢
      obtain ⟨hx, -, -⟩ := h
      simp only [symplecticLabels, Set.mem_ofPred_eq] at hx
      omega
    · simp only [FusionAdj, IsAlcoveDiagram, if_neg he] at h h0 ⊢
      obtain ⟨hx, -, -⟩ := h
      simp only [orthoSymplecticLabels, Set.mem_ofPred_eq, YoungDiagram.colLen_transpose,
        YoungDiagram.rowLen_transpose] at hx
      omega

/-- **The levels of the fusion graph are the constituents of the tensor powers.** -/
theorem IsFusionLabelling.mem_fusionLevel_iff [MonoidalPreadditive D] [ExactPairing V V]
    (h : IsFusionLabelling t ℓ V X) (h0 : IsAlcoveDiagram t ℓ ⊥) (n : ℕ) {x : YoungDiagram}
    (hx : IsAlcoveDiagram t ℓ x) : x ∈ fusionLevel t ℓ n ↔ ∃ f : X x ⟶ lpow V n, f ≠ 0 := by
  have := h.simple x hx
  induction n generalizing x with
  | zero =>
    obtain ⟨e⟩ := h.unit
    have := h.simple ⊥ h0
    constructor
    · rintro rfl
      exact ⟨e.hom, fun h => id_nonzero (X ⊥) (by rw [← e.hom_inv_id, h, zero_comp])⟩
    · rintro ⟨f, hf⟩
      have := isIso_of_hom_simple (f := f ≫ e.inv) fun h => hf (by
        rw [← Category.comp_id f, ← e.inv_hom_id, ← Category.assoc, h, zero_comp])
      exact (h.existsUnique _ ‹Simple (X x)›).unique ⟨hx, ⟨Iso.refl _⟩⟩ ⟨h0, ⟨asIso (f ≫ e.inv)⟩⟩
  | succ n ih =>
    obtain ⟨hb, ⟨e⟩⟩ := h.tensor x hx
    have hz : ∀ g : X x ⊗ V ⟶ lpow V n, tensorRightHomEquiv _ V V _ g = 0 ↔ g = 0 := fun g => by
      rw [← (tensorRightHomEquiv (X x) V V (lpow V n)).apply_eq_iff_eq (x := g)]
      simp [tensorRightHomEquiv]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hya := isAlcoveDiagram_of_fusionAdj h0 hyx
      obtain ⟨f, hf⟩ := (ih hya (h.simple y hya)).1 hy
      exact ⟨_, (hz (e.hom ≫ biproduct.π _ ⟨y, fusionAdj_symm hyx⟩ ≫ f)).not.2 fun h =>
        hf (zero_of_epi_comp _ (zero_of_epi_comp _ h))⟩
    · rintro ⟨f, hf⟩
      obtain ⟨g, rfl⟩ := (tensorRightHomEquiv (X x) V V (lpow V n)).surjective f
      rw [Ne, hz] at hf
      by_contra hn
      refine hf ?_
      rw [← cancel_epi e.inv, comp_zero]
      refine biproduct.hom_ext' _ _ fun y => ?_
      by_contra hy
      have := isAlcoveDiagram_of_fusionAdj h0 (fusionAdj_symm y.2)
      exact hn ⟨y, (ih this (h.simple y this)).2 ⟨_, fun h => hy (h.trans comp_zero.symm)⟩,
        fusionAdj_symm y.2⟩

end Labelling

/-- The group `O(m)` with `3 ≤ m < ℓ` or `Sp(2 k)` with `2 k + 2 < ℓ`: the groups that have a
fusion category at `exp (π i / ℓ)`. -/
def HasFusion (t : ClassicalGroup) (ℓ : ℕ) : Prop :=
  (∃ m, 3 ≤ m ∧ m < ℓ ∧ t = .orthogonal m) ∨
    ∃ k, 1 ≤ k ∧ 2 * k + 2 < ℓ ∧ t = .symplectic (2 * k)

section Parameters

variable {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ}

/-- The empty diagram has its weight in the alcove. -/
theorem isAlcoveDiagram_bot (ht : HasFusion t ℓ) : IsAlcoveDiagram t ℓ ⊥ := by
  rcases ht with ⟨m, hm, hl, rfl⟩ | ⟨k, hk, hl, rfl⟩
  · have h : ∀ i, restrictedRow m ⊥ i = 0 := fun i => by
      simp [restrictedRow, YoungDiagram.colLen_bot]
    exact ⟨by simp [YoungDiagram.colLen_bot], by rw [h, h]; omega⟩
  · refine ⟨by simp [YoungDiagram.colLen_bot], ?_⟩
    simp only [YoungDiagram.rowLen_bot]
    split_ifs <;> omega

/-- The parameter of `O(m)`. -/
theorem coe_parameter_orthogonal (m : ℕ) (q : ℂˣ) :
    ((ClassicalGroup.orthogonal m).parameter q : ℂ) = (q : ℂ) ^ (m - 1) :=
  Units.val_pow_eq_pow_val q (m - 1)

/-- The parameter of `Sp(2 k)`. -/
theorem coe_parameter_symplectic (k : ℕ) (q : ℂˣ) :
    ((ClassicalGroup.symplectic (2 * k)).parameter q : ℂ) = -(q : ℂ) ^ (2 * k + 1) :=
  congrArg Neg.neg (Units.val_pow_eq_pow_val q (2 * k + 1))

/-- The square of the root of unity has order `ℓ`. -/
theorem isPrimitiveRoot_sq (ht : HasFusion t ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) : IsPrimitiveRoot ((q : ℂ) ^ 2) ℓ := by
  have := Complex.isPrimitiveRoot_exp ℓ
    (by rcases ht with ⟨m, hm, hl, -⟩ | ⟨k, hk, hl, -⟩ <;> omega)
  rwa [hq, ← Complex.exp_nat_mul, Nat.cast_two, ← mul_div_assoc, ← mul_assoc]

/-- The value of a loop at these parameters is not zero. -/
theorem loop_ne_zero (ht : HasFusion t ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (hr : r = t.parameter q) :
    1 + ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹) ≠ 0 := by
  rw [exp_pi_mul_I_div] at hq
  have hden := pow_sub_inv_eq hq 1
  rw [pow_one, Nat.cast_one, mul_one] at hden
  have hloop : ∀ j : ℕ,
      ((q : ℂ) ^ j - ((q : ℂ) ^ j)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹) =
        ((Real.sin (Real.pi / ℓ * j) / Real.sin (Real.pi / ℓ) : ℝ) : ℂ) := fun j => by
    rw [pow_sub_inv_eq hq, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero),
      Complex.ofReal_div]
  rcases ht with ⟨m, hm, hl, rfl⟩ | ⟨k, hk, hl, rfl⟩
  · have hr' : (r : ℂ) = (q : ℂ) ^ (m - 1) := hr ▸ coe_parameter_orthogonal m q
    have hgt := (sine_ratio_facts (ℓ := ℓ) (j := m - 1) (by omega) (by omega)).1
    rw [hr', hloop, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.2 (by linarith)
  · have hr' : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1) := hr ▸ coe_parameter_symplectic k q
    have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : 2 * (k : ℝ) + 2 < ℓ := by exact_mod_cast hl
    set θ := Real.pi / ℓ with hθ
    have hθ0 : 0 < θ := by positivity
    have hπ : θ * ℓ = Real.pi := div_mul_cancel₀ _ hℓ.ne'
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by nlinarith)
    have h := Real.sin_sub_sin (θ * (2 * k + 1 : ℕ)) θ
    have h1 : 0 < Real.sin ((θ * (2 * k + 1 : ℕ) - θ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by push_cast; nlinarith) (by push_cast; nlinarith)
    have h2 : 0 < Real.cos ((θ * (2 * k + 1 : ℕ) + θ) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
    have h3 : 1 < Real.sin (θ * (2 * k + 1 : ℕ)) / Real.sin θ :=
      (one_lt_div hs).2 (by nlinarith [mul_pos h1 h2])
    rw [hr', inv_neg, neg_sub_neg, ← neg_sub, neg_div, hloop, ← Complex.ofReal_one,
      ← sub_eq_add_neg, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.2 (by linarith)

end Parameters

section Labels

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ}

/-- **The labels of the fusion category.** -/
theorem exists_isFusionLabelling (ht : HasFusion t ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (hr : r = t.parameter q)
    (hK : IsKauffmanQuotient ℂ V ((q : ℂ) - (q : ℂ)⁻¹) r
      (1 + ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹))) :
    ∃ X, IsFusionLabelling t ℓ V X := by
  have hd := loop_ne_zero ht hq hr
  have hp := isPrimitiveRoot_sq ht hq
  rcases ht with ⟨m, hm, hl, rfl⟩ | ⟨k, hk, hl, rfl⟩
  · have hr' : (r : ℂ) = (q : ℂ) ^ (m - 1) := hr ▸ coe_parameter_orthogonal m q
    refine exists_of_equiv (exists_marked_orthogonal (N := m) (M := ℓ + 2 - m) hK hd
      (one_pow 2) ?_ ?_ ?_ hm (by omega)) (hookSwap m ℓ) ?_ ?_
      (fun x => hookSwap_mem_completedLabels_iff hm hl) fun x y => fusionAdj_orthogonal_iff hm hl
    · rwa [one_mul, show m + (ℓ + 2 - m) - 2 = ℓ by omega]
    · rw [one_mul, one_mul, hr']
    · intro _
      rw [one_mul, show m + (ℓ + 2 - m) - 2 = ℓ by omega, hq, ← Complex.exp_nat_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by omega)), Complex.exp_pi_mul_I]
    · exact hookSwap_eq_self hm
        ⟨by simp [YoungDiagram.colLen_bot], by simp [YoungDiagram.rowLen_bot]⟩
    · obtain ⟨a, b, c, d⟩ := lengths_oneBox
      exact hookSwap_eq_self hm ⟨by omega, by omega⟩
  · have hr' : (r : ℂ) = -(q : ℂ) ^ (2 * k + 1) := hr ▸ coe_parameter_symplectic k q
    have hS : ∀ x, IsAlcoveDiagram (.symplectic (2 * k)) ℓ x ↔ 2 * x.colLen 0 ≤ 2 * k ∧
        if Even ℓ then 2 * x.rowLen 0 + 2 * k < ℓ else x.rowLen 0 + x.rowLen 1 + 2 * k ≤ ℓ :=
      fun _ => Iff.rfl
    have hF : ∀ x y, FusionAdj (.symplectic (2 * k)) ℓ x y ↔
        if Even ℓ then IsOneBoxStep (symplecticLabels (2 * k / 2) ((ℓ - 2 * k) / 2 - 1)) x y
        else IsOneBoxStep (orthoSymplecticLabels (ℓ - 2 * k) (2 * k / 2))
          x.transpose y.transpose :=
      fun _ _ => Iff.rfl
    rcases Nat.even_or_odd' ℓ with ⟨j, rfl | rfl⟩
    · refine exists_of_equiv (exists_marked_symplectic (N := k) (M := j - k - 1) hK hd
        (by rwa [show 2 * (k + (j - k - 1) + 1) = 2 * j by omega]) hr' hk (by omega))
        (.refl _) rfl rfl (fun x => ?_) fun x y => ?_
      · rw [hS, if_pos (even_two_mul j), Equiv.refl_apply]
        exact and_congr (by omega) (by omega)
      · rw [hF, if_pos (even_two_mul j), show 2 * k / 2 = k by omega,
          show (2 * j - 2 * k) / 2 - 1 = j - k - 1 by omega]
        exact Iff.rfl
    · have h1 : oneBox.transpose = oneBox := by
        obtain ⟨a, b, c, d⟩ := lengths_oneBox
        have h : ∀ i j : ℕ, (i, j) ∈ oneBox → i = 0 ∧ j = 0 := fun i j hij => by
          have h1 := YoungDiagram.mem_iff_lt_colLen.1 hij
          have h2 := YoungDiagram.mem_iff_lt_rowLen.1 hij
          have h3 := YoungDiagram.colLen_anti oneBox 0 j (Nat.zero_le j)
          have h4 := YoungDiagram.rowLen_anti oneBox 0 i (Nat.zero_le i)
          omega
        refine SetLike.ext fun ⟨i, j⟩ =>
          YoungDiagram.mem_transpose.trans ⟨fun hc => ?_, fun hc => ?_⟩
        · obtain ⟨rfl, rfl⟩ := h j i hc
          exact hc
        · obtain ⟨rfl, rfl⟩ := h i j hc
          exact hc
      refine exists_of_equiv (exists_marked_symplectic_odd (N := k) (M := 2 * j + 1 - 2 * k) hK hd
        (by rwa [show 2 * j + 1 - 2 * k + 2 * k = 2 * j + 1 by omega]) ⟨j - k, by omega⟩
        hr' hk) YoungDiagram.transposeOrderIso.toEquiv YoungDiagram.transposeOrderIso.map_bot h1
        (fun x => ?_) fun x y => ?_
      · rw [hS, if_neg (by simp)]
        change x.transpose ∈ orthoSymplecticLabels _ _ ↔ _
        simp only [orthoSymplecticLabels, Set.mem_ofPred_eq, YoungDiagram.colLen_transpose,
          YoungDiagram.rowLen_transpose]
        omega
      · rw [hF, if_neg (by simp), show 2 * k / 2 = k by omega]
        exact Iff.rfl

end Labels

/-- **The fusion category exists.** -/
theorem exists_quotient {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ} (ht : HasFusion t ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (hr : r = t.parameter q) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C),
      IsKauffmanQuotient ℂ V ((q : ℂ) - (q : ℂ)⁻¹) r
        (1 + ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) := by
  have hd := loop_ne_zero ht hq hr
  have hp := isPrimitiveRoot_sq ht hq
  rcases ht with ⟨m, hm, hl, rfl⟩ | ⟨k, hk, hl, rfl⟩
  · have hr' : (r : ℂ) = familyValue true m q := hr ▸ coe_parameter_orthogonal m q
    rw [hr'] at hd ⊢
    exact exists_isKauffmanQuotient_family hp (by omega) (by omega) hd
  · have hr' : (r : ℂ) = familyValue false k q := hr ▸ coe_parameter_symplectic k q
    rw [hr'] at hd ⊢
    exact exists_isKauffmanQuotient_family hp (by omega) (by omega) hd

/-- **The fusion category of a group.** -/
theorem exists_fusionCategory {t : ClassicalGroup} {ℓ : ℕ} {q r : ℂˣ} (ht : HasFusion t ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ)) (hr : r = t.parameter q) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C) (X : YoungDiagram → C),
      IsKauffmanQuotient ℂ V ((q : ℂ) - (q : ℂ)⁻¹) r
        (1 + ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹)) ∧ IsFusionLabelling t ℓ V X ∧
      ∀ n x, IsAlcoveDiagram t ℓ x → (x ∈ fusionLevel t ℓ n ↔ ∃ f : X x ⟶ lpow V n, f ≠ 0) := by
  obtain ⟨C, _, _, _, _, _, _, _, _, _, V, hK⟩ := exists_quotient.{v, u} ht hq hr
  obtain ⟨X, hX⟩ := exists_isFusionLabelling ht hq hr hK
  obtain ⟨p, -⟩ := hK.exists_pairing
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, V, X, hK, hX, fun n x =>
      hX.mem_fusionLevel_iff (isAlcoveDiagram_bot ht) n⟩

end Supplements.FusionLabels
