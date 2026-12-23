/-
The simple current of the Verlinde category.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveRotate
import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.VerlindeSL.ComplementDual

/-!
# The simple current of the Verlinde category

Let `q ^ 2` have order `l > n ≥ 2`, let the Verlinde category be braided with braiding
`γ (t - (1 + t) e)` of the vector object with itself, and let `J` be the object of the row of
length `l - n`.  Tensoring with `J` rotates the alcove diagrams: the double braiding of `J` with
the vector object is a scalar, so on `J ⊗ T μ ⊗ X` it separates the steps as on `T μ ⊗ X`.

## Main results

* `VerlindeSL.Ver.inclR_comp_doubleBraiding`: the double braiding on an inclusion of a step.
* `VerlindeSL.Ver.current`: the object `J`.
* `VerlindeSL.Ver.nonempty_current_tensor_iso`: `J ⊗ T μ ≅ T (rotate μ)`.
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup KazhdanWenzl YoungDiagram

namespace TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- If the double braiding of `J` with `X` is a scalar, that of `J ⊗ A` with `X` is this scalar
times that of `A` with `X`. -/
theorem doubleBraiding_tensor_of_scalar {J A X : C} {a : k}
    (hJ : (β_ J X).hom ≫ (β_ X J).hom = a • 𝟙 (J ⊗ X)) :
    (β_ (J ⊗ A) X).hom ≫ (β_ X (J ⊗ A)).hom =
      a • ((α_ J A X).hom ≫ J ◁ ((β_ A X).hom ≫ (β_ X A).hom) ≫ (α_ J A X).inv) := by
  have h := congrArg (fun z => z ▷ A) hJ
  simp only [comp_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight] at h
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_comp]

end TensorCat

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ} [BraidedCategory (Ver q n).1]
  {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- The scalar of the double braiding on a step. -/
noncomputable abbrev stepScalar (q : ℂˣ) (γ : ℂ) {m : ℕ} (μ : Alc n l m) (ν : Alc n l (m + 1)) : ℂ :=
  γ ^ (2 * m) * ((q : ℂ) ^ 2) ^ ((m : ℤ) + addedContent n μ ν)

/-- The double braiding after the inclusion of a step is the scalar of the step. -/
theorem Ver.inclR_comp_doubleBraiding (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n))
    {m : ℕ} {μ : Alc n l m} {ν : Alc n l (m + 1)} (h : Alc.edge n l m μ ν) :
    P.inclR μ ν ≫ (β_ (P.T m μ) (Ver.vectorObj q n)).hom ≫
        (β_ (Ver.vectorObj q n) (P.T m μ)).hom =
      stepScalar q γ μ ν • P.inclR μ ν := by
  classical
  rw [← Category.comp_id (β_ (Ver.vectorObj q n) (P.T m μ)).hom, ← P.sum_projR_inclR μ,
    Preadditive.comp_sum, Preadditive.comp_sum, Preadditive.comp_sum, Finset.sum_eq_single ν]
  · rw [← Category.assoc (β_ _ _).hom (P.projR μ ν), ← Category.assoc (β_ _ _).hom,
      Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ h, Linear.smul_comp, Linear.comp_smul,
      ← Category.assoc, P.inclR_projR μ ν h, Category.id_comp]
  · intro i _ hi
    by_cases he : Alc.edge n l m μ i
    · rw [← Category.assoc (β_ _ _).hom (P.projR μ i), ← Category.assoc (β_ _ _).hom,
        Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ he, Linear.smul_comp, Linear.comp_smul,
        ← Category.assoc, P.hom_eq_zero (Ne.symm hi) (P.inclR μ ν ≫ P.projR μ i), zero_comp,
        smul_zero]
    · simp [P.projR_eq_zero μ i he]
  · exact fun h' => absurd (Finset.mem_univ ν) h'

/-- The object of the row of length `l - n`. -/
abbrev Ver.current (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l))
    (hn : 2 ≤ n) : (Ver q n).1 :=
  P.T (l - n + 0) (Alc.rotate hn P.root)

/-- The double braiding of `J` with the vector object is a scalar. -/
theorem Ver.doubleBraiding_current (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n)) :
    (β_ (Ver.current P hn) (Ver.vectorObj q n)).hom ≫
        (β_ (Ver.vectorObj q n) (Ver.current P hn)).hom =
      (γ ^ (2 * (l - n)) * ((q : ℂ) ^ 2) ^ (((l - n : ℕ) : ℤ) + -1)) • 𝟙 _ := by
  have h0 : ∀ i, P.root.1.1.rowLen i = 0 := fun i => by
    by_contra h
    have h2 : P.root.1.1 = ⊥ := eq_bot_of_card_eq_zero P.root.1.2.1
    exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  rw [← Category.comp_id (β_ (Ver.vectorObj q n) (Ver.current P hn)).hom,
    ← P.sum_projR_inclR (Alc.rotate hn P.root), Preadditive.comp_sum, Preadditive.comp_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases he : Alc.edge n l (l - n + 0) (Alc.rotate hn P.root) ν
  swap
  · simp [P.projR_eq_zero _ ν he]
  obtain ⟨r, hr, hrow, hc⟩ := Alc.exists_row_of_edge he
  have hr1 : r = 1 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos r with h | h
    · have h1 : ν.1.1.rowLen 0 ≤ ν.1.1.rowLen (n - 1) + (l - n) := ν.2
      simp only [hrow, Alc.rowLen_rotate, h0] at h1
      split_ifs at h1 <;> omega
    · have h1 := ν.1.1.rowLen_anti (r - 1) r (Nat.sub_le _ _)
      simp only [hrow, Alc.rowLen_rotate, h0] at h1
      split_ifs at h1 <;> omega
  have hc1 : addedContent n (Alc.rotate hn P.root) ν = -1 := by
    rw [hc, hr1, Alc.rowLen_rotate, if_pos (by omega), if_neg (by omega), h0]
    rfl
  have h1 := congrArg (fun z => z ≫ P.inclR (Alc.rotate hn P.root) ν)
    (Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ he)
  simp only [Category.assoc, Linear.smul_comp, hc1, Nat.add_zero] at h1
  exact h1

/-- **Tensoring with `J` rotates the diagrams.** -/
theorem Ver.nonempty_current_tensor_iso (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (γ : ℂ) (hγ : γ ≠ 0) (hβ : (β_ (Ver.vectorObj q n) (Ver.vectorObj q n)).hom =
      γ • ((q : ℂ) ^ 2 • 𝟙 (Ver.vectorObj q n ⊗ Ver.vectorObj q n) -
        (1 + (q : ℂ) ^ 2) • Ver.squareAntisym q n)) :
    ∀ (m : ℕ) (μ : Alc n l m),
      Nonempty (Ver.current P hn ⊗ P.T m μ ≅ P.T (l - n + m) (Alc.rotate hn μ)) := by
  classical
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have hF : TensorCat.IsFusion ℂ (Ver q n).1 := Ver.isFusion q n hn (by omega)
  intro m
  induction m with
  | zero =>
    intro μ
    rw [P.root_unique μ]
    exact ⟨whiskerLeftIso _ P.unitIso ≪≫ ρ_ _⟩
  | succ m ih =>
    intro ν
    obtain ⟨⟨⟨μ, h⟩, -⟩⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl (m + 1) ν
    obtain ⟨r, hr, hrow, hc⟩ := Alc.exists_row_of_edge h
    obtain ⟨e⟩ := ih μ
    obtain ⟨-, hkey⟩ := Alc.edge_rotate hn hr hrow
    let g : P.T (l - n + m) (Alc.rotate hn μ) ⊗ (Ver.vectorObj q n) ⟶ (Ver.current P hn) ⊗ P.T (m + 1) ν :=
      e.inv ▷ (Ver.vectorObj q n) ≫ (α_ _ _ _).hom ≫ (Ver.current P hn) ◁ P.projR μ ν
    let s : (Ver.current P hn) ⊗ P.T (m + 1) ν ⟶ P.T (l - n + m) (Alc.rotate hn μ) ⊗ (Ver.vectorObj q n) :=
      (Ver.current P hn) ◁ P.inclR μ ν ≫ (α_ _ _ _).inv ≫ e.hom ▷ (Ver.vectorObj q n)
    have hsg : s ≫ g = 𝟙 _ := by
      simp only [g, s, Category.assoc, hom_inv_whiskerRight_assoc, Iso.inv_hom_id_assoc,
        ← whiskerLeft_comp, P.inclR_projR μ ν h, whiskerLeft_id]
    set aJ : ℂ := γ ^ (2 * (l - n)) * ((q : ℂ) ^ 2) ^ (((l - n : ℕ) : ℤ) + -1)
    have hM : (β_ (P.T _ (Alc.rotate hn μ)) (Ver.vectorObj q n)).hom ≫ (β_ (Ver.vectorObj q n) (P.T _ (Alc.rotate hn μ))).hom ≫ g =
        (aJ * stepScalar q γ μ ν) • g := by
      have h1 := TensorCat.doubleBraiding_tensor_of_scalar (A := P.T m μ)
        (Ver.doubleBraiding_current (P := P) hn hl hnl hidem γ hβ)
      simp only [g]
      rw [← BraidedCategory.braiding_naturality_right_assoc,
        ← BraidedCategory.braiding_naturality_left_assoc, ← Category.assoc (β_ _ _).hom, h1]
      simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id_assoc,
        ← whiskerLeft_comp, Ver.doubleBraiding_comp_projR hn hl hnl hidem γ hβ h,
        MonoidalLinear.whiskerLeft_smul, smul_smul]
      rfl
    -- only the rotated step contributes
    have hother : ∀ κ', κ' ≠ Alc.rotate hn ν → P.inclR (Alc.rotate hn μ) κ' ≫ g = 0 := by
      intro κ' hne
      by_cases he : Alc.edge n l _ (Alc.rotate hn μ) κ'
      swap
      · rw [P.inclR_eq_zero _ κ' he, zero_comp]
      by_contra h0
      obtain ⟨r', hr', hrow', hc'⟩ := Alc.exists_row_of_edge he
      have h1 := Ver.inclR_comp_doubleBraiding hn hl hnl hidem γ hβ he
      have h2 : (stepScalar q γ (Alc.rotate hn μ) κ' - aJ * stepScalar q γ μ ν) •
          (P.inclR (Alc.rotate hn μ) κ' ≫ g) = 0 := by
        rw [sub_smul, ← Linear.smul_comp, ← h1, Category.assoc, Category.assoc, hM,
          Linear.comp_smul, sub_self]
      have h3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right h0)
      have hdvd : (l : ℤ) ∣ addedContent n (Alc.rotate hn μ) κ' - (addedContent n μ ν - 1) := by
        refine (Int.natCast_dvd_natCast.2 hl.symm.dvd).trans ?_
        rw [orderOf_dvd_iff_zpow_eq_one]
        apply Units.ext
        rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_one]
        have ht : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
        simp only [stepScalar, aJ] at h3
        rw [mul_mul_mul_comm, ← pow_add, ← zpow_add₀ ht, ← mul_add] at h3
        have h4 := mul_left_cancel₀ (pow_ne_zero _ hγ) h3
        rw [show addedContent n (Alc.rotate hn μ) κ' - (addedContent n μ ν - 1) =
          (((l - n + m : ℕ) : ℤ) + addedContent n (Alc.rotate hn μ) κ') -
            ((((l - n : ℕ) : ℤ) + -1) + ((m : ℤ) + addedContent n μ ν)) by push_cast; ring,
          zpow_sub₀ ht, h4, div_self (zpow_ne_zero _ ht)]
      set r₀ := if r = n - 1 then 0 else r + 1 with hr₀
      have hr₀n : r₀ < n := by rw [hr₀]; split_ifs <;> omega
      rw [hc', hc] at hdvd
      have heq : r' = r₀ := by
        refine (Alc.rotate hn μ).row_eq_of_dvd hnl.le hr' hr₀n ?_
        have e1 : ((Alc.rotate hn μ).1.1.rowLen r₀ : ℤ) - r₀ =
            ((μ.1.1.rowLen r : ℤ) - r - 1) + if r = n - 1 then (l : ℤ) else 0 := by
          rw [hr₀, Alc.rowLen_rotate]
          by_cases hrl : r = n - 1
          · subst hrl
            simp only [if_pos]
            rw [if_pos (by omega)]
            omega
          · simp only [if_neg hrl, Nat.add_sub_cancel]
            rw [if_pos (by omega), if_neg (by omega)]
            omega
        have hl' : (l : ℤ) ∣ if r = n - 1 then (l : ℤ) else 0 := by
          split_ifs
          · exact dvd_refl _
          · exact dvd_zero _
        have h5 := dvd_sub hdvd hl'
        have e2 : (((Alc.rotate hn μ).1.1.rowLen r' : ℤ) - r') -
            (((Alc.rotate hn μ).1.1.rowLen r₀ : ℤ) - r₀) =
            ((((Alc.rotate hn μ).1.1.rowLen r' : ℤ) - r') -
              (((μ.1.1.rowLen r : ℤ) - r) - 1)) - if r = n - 1 then (l : ℤ) else 0 := by
          rw [e1]
          ring
        exact e2 ▸ h5
      exact hne (Alc.ext (eq_of_forall_rowLen fun i => by rw [hrow', hkey, heq]))
    obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : Alc n l (l - n + m + 1), κ₀ = Alc.rotate hn ν := ⟨_, rfl⟩
    have hfac : (s ≫ P.projR (Alc.rotate hn μ) κ₀) ≫ (P.inclR (Alc.rotate hn μ) κ₀ ≫ g) = 𝟙 _ := by
      rw [← hsg]
      conv_rhs => rw [← Category.id_comp g, ← P.sum_projR_inclR (Alc.rotate hn μ),
        Preadditive.sum_comp, Preadditive.comp_sum]
      rw [Finset.sum_eq_single κ₀]
      · simp only [Category.assoc]
      · intro κ' _ hne
        simp only [Category.assoc, hother κ' (by rw [← hκ₀]; exact hne), comp_zero]
      · exact fun h' => absurd (Finset.mem_univ _) h'
    obtain ⟨c, hc1⟩ := P.scalar (l - n + m + 1) κ₀
      ((P.inclR (Alc.rotate hn μ) κ₀ ≫ g) ≫ (s ≫ P.projR (Alc.rotate hn μ) κ₀))
    set u := s ≫ P.projR (Alc.rotate hn μ) κ₀
    set v := P.inclR (Alc.rotate hn μ) κ₀ ≫ g
    have hcc : c = 1 := by
      have hv : v = c • v := by
        calc v = v ≫ (u ≫ v) := by rw [hfac, Category.comp_id]
          _ = (v ≫ u) ≫ v := (Category.assoc _ _ _).symm
          _ = c • v := by rw [hc1, Linear.smul_comp, Category.id_comp]
      by_contra hne
      have h0 : (c - 1) • v = 0 := by rw [sub_smul, one_smul, ← hv, sub_self]
      have hv0 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hne)
      have hz : IsZero ((Ver.current P hn) ⊗ P.T (m + 1) ν) := by
        rw [IsZero.iff_id_eq_zero, ← hfac, hv0, comp_zero]
      exact TensorCat.not_isZero_tensor_of_isFusion ℂ
        (fun h' => P.ne_zero _ _ ((IsZero.iff_id_eq_zero _).1 h'))
        (fun h' => P.ne_zero _ _ ((IsZero.iff_id_eq_zero _).1 h')) hz
    subst hκ₀
    exact ⟨⟨u, v, hfac, by rw [hc1, hcc, one_smul]; rfl⟩⟩

end VerlindeSL
