/-
The second map of a model of the surgery triangle with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.HatSettings
import Canon.Lemmas.RefinedNotions.SignedTriangle.LevelMatrices
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.CountLevels
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.RectangleHomotopy
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.SurgeryModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Triples

/-!
# The second map of the surgery triangle with signs

In a model of the surgery triangle with signs the tops are cycles with product zero, and the signed
number of triangles from each generator to its copy is a unit.  Then, on sets of generators that
correspond under the triangles at the tops, the second map is bijective on homology as soon as the
first complex is exact.  So the exact triangle holds over the integers where its third group
vanishes.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.IsSurgeryModel.exists_bijective`: the second map.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FurtherProofs.FloerNaturality
open scoped ENNReal Manifold

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {M : MultiDiagram 4} {m : Fin M.k} {Δ : MultiAnalyticData M}
  {J : Fin 4 → Fin 4 → M.PathOn} {θ : M.Generator 1 2} {θ' : M.Generator 2 3}
  {g : M.Generator 0 1 ⊕ M.Generator 0 3 ≃ M.Generator 0 2} {e : ℕ}
  {c : Fin e → Circle → M.Surface} {Q K : Set M.Surface} {circ : M.Surface → Fin M.d}
  {lo hi : M.Surface → ℝ}
  {ch : M.Surface → OpenPartialHomeomorph (univ : Set M.Surface) ℂ}
  {q : M.Surface → ZMod 4 → M.Surface} {z : Finset M.Surface} {O : Set M.PathOn}
  {χ : ClassCharacter M.Surface M.d}

/-- **The second map of the surgery triangle** is bijective on homology where the first complex is
exact, for sets of generators that correspond under the triangles at the tops. -/
theorem SignRule.IsSurgeryModel.exists_bijective
    (H : ((absoluteRule M.Surface M.d).twist χ).IsSurgeryModel m Δ J θ θ' g)
    (T : TriangleModel Δ c Q K circ lo hi ch q z O θ θ' g) (hk : M.k = 1) (hM : M.IsAdmissible)
    {S₁ : Set (M.Generator 0 1)} {S₂ : Set (M.Generator 0 2)} {S₃ : Set (M.Generator 0 3)}
    (h₁₂ : ∀ x v, Nonempty (M.TriClass x θ v) → (x ∈ S₁ ↔ v ∈ S₂))
    (h₂₃ : ∀ v y, Nonempty (M.TriClass v θ' y) → (v ∈ S₂ ↔ y ∈ S₃))
    (hS₁ : IsClassClosed (M.pair 0 1 (by decide)) S₁)
    (hS₂ : IsClassClosed (M.pair 0 2 (by decide)) S₂)
    (hS₃ : IsClassClosed (M.pair 0 3 (by decide)) S₃)
    (h0 : Function.Exact (((absoluteRule M.Surface M.d).twist χ).differential m (J 0 1) S₁)
      (((absoluteRule M.Surface M.d).twist χ).differential m (J 0 1) S₁)) :
    ∃ K, Δ.IsRegularFamily 3 J 0 2 3 K ∧
      let σ := (absoluteRule M.Surface M.d).twist χ
      let f := matrixMap fun (v : S₂) (y : S₃) => σ.triangles m K v.1 θ' y.1
      (∀ b, σ.differential m (J 0 2) S₂ b = 0 →
        f b ∈ LinearMap.range (σ.differential m (J 0 3) S₃) →
          b ∈ LinearMap.range (σ.differential m (J 0 2) S₂)) ∧
      ∀ c, σ.differential m (J 0 3) S₃ c = 0 →
        ∃ b, σ.differential m (J 0 2) S₂ b = 0 ∧ f b = c := by
  classical
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have : Finite (M.Generator 0 1) := (M.pair 0 1 (by decide)).finite_generator
  have : Finite (M.Generator 0 2) := (M.pair 0 2 (by decide)).finite_generator
  have : Finite (M.Generator 0 3) := (M.pair 0 3 (by decide)).finite_generator
  obtain ⟨K₁, hK₁, hu₁⟩ := H.first
  obtain ⟨K₂, hK₂, hu₂⟩ := H.second
  obtain ⟨K₃, hK₃, h3⟩ := H.product
  have h01 := H.path 0 1 (by decide)
  have h12 := H.path 1 2 (by decide)
  have h02 := H.path 0 2 (by decide)
  have h23 := H.path 2 3 (by decide)
  have h13 := H.path 1 3 (by decide)
  have h03 := H.path 0 3 (by decide)
  obtain ⟨K₄, hK₄⟩ := IsBlock.exists_isFamilyOver Δ (by decide) (by decide) (by decide) h01 h13 h03
  obtain ⟨μ, r, hr, hassoc⟩ := exists_assoc_rectClass χ H.path hK₁ hK₂ hK₃ hK₄ m hk
  obtain ⟨A, hA, hrect⟩ := M.exists_isLevelSystem_rectangles T.notMem T.vanishes
  refine ⟨K₂, hK₂, ?_⟩
  have hσ : ((absoluteRule M.Surface M.d).twist χ).IsLawful m := isLawful_twist_absoluteRule χ m
  have hcyc₁ := H.cycle₁₂
  have hcyc₂ := H.cycle₂₃
  generalize hσ' : (absoluteRule M.Surface M.d).twist χ = σ at *
  -- the generators that correspond
  have e₁ (x : M.Generator 0 1) : x ∈ S₁ ↔ g (Sum.inl x) ∈ S₂ :=
    h₁₂ _ _ (SignRule.nonempty_triClass_of_triangles_ne_zero (hu₁ x).ne_zero)
  have e₂ (y : M.Generator 0 3) : y ∈ S₃ ↔ g (Sum.inr y) ∈ S₂ :=
    (h₂₃ _ _ (SignRule.nonempty_triClass_of_triangles_ne_zero (hu₂ y).ne_zero)).symm
  let E : S₁ ⊕ S₃ ≃ S₂ := ((Equiv.sumCongr (Equiv.subtypeEquivRight e₁)
    (Equiv.subtypeEquivRight e₂)).trans (Equiv.subtypeSum (p := fun u => g u ∈ S₂)).symm).trans
      (g.subtypeEquiv fun _ => Iff.rfl : {u // g u ∈ S₂} ≃ S₂)
  have hE₁ (x : S₁) : (E (Sum.inl x)).1 = g (Sum.inl x.1) := rfl
  have hE₂ (y : S₃) : (E (Sum.inr y)).1 = g (Sum.inr y.1) := rfl
  have l₁ := fun x => T.level₁ A hA x
  have l₂ := fun y => T.level₂ A hA y
  have cl : IsClassClosed (M.pair 1 2 (by decide)) univ := fun _ _ _ => Iff.rfl
  have cl' : IsClassClosed (M.pair 2 3 (by decide)) univ := fun _ _ _ => Iff.rfl
  have P₁ := isProductSetting_hat (m := m) hk hM hS₁ cl hS₂
  have P₂ := isProductSetting_hat (m := m) hk hM hS₂ cl' hS₃
  refine bijective_of_levels E (fun v => A 0 2 v.1) (f₁ := fun x v => σ.triangles m K₁ x.1 θ v.1)
    (h := fun x y => r x.1 θ θ' y.1) h0 (fun x v => ?_) (fun x v => ?_) (fun v y => ?_)
    (fun x y => ?_) (fun x => hu₁ x) (fun x x' hne h => ?_) (fun y => hu₂ y) (fun y y' hne h => ?_)
    (fun y x h => ?_) fun x y h => ?_
  · rw [SignRule.finsum_coe_eq (f := fun y => σ.discs m (J 0 2) x.1 y * σ.discs m (J 0 2) y v.1)
      fun y hy => (SignRule.mem_iff_of_discs_ne_zero hS₂ (left_ne_zero_of_mul hy)).1 x.2]
    exact hσ.square hk h02 P₁.top x.2 v.2
  · have key := hσ.leibniz P₁ h01 h12 h02 hK₁ x.2 (mem_univ θ) v.2
    simp only [hcyc₁, zero_mul, finsum_zero, mul_zero, add_zero] at key
    rwa [← SignRule.finsum_coe_eq (S := S₁) fun x' hx' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₁ (left_ne_zero_of_mul hx')).1 x.2,
      ← SignRule.finsum_coe_eq (S := S₂) fun v' hv' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₂ (right_ne_zero_of_mul hv')).2 v.2] at key
  · have key := hσ.leibniz P₂ h02 h23 h03 hK₂ v.2 (mem_univ θ') y.2
    simp only [hcyc₂, zero_mul, finsum_zero, mul_zero, add_zero] at key
    rwa [← SignRule.finsum_coe_eq (S := S₂) fun v' hv' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₂ (left_ne_zero_of_mul hv')).1 v.2,
      ← SignRule.finsum_coe_eq (S := S₃) fun y' hy' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₃ (right_ne_zero_of_mul hy')).2 y.2] at key
  · have key := hassoc x.1 θ θ' y.1 (hasRectangleAntichain_of_isAdmissible hM (by decide)
      (by decide) (by decide) (by decide) _ _ _ _)
    simp only [h3, hcyc₁, hcyc₂, zero_mul, finsum_zero, mul_zero, add_zero] at key
    rw [← SignRule.finsum_coe_eq (S := S₂) fun v hv => (h₁₂ _ _
        (SignRule.nonempty_triClass_of_triangles_ne_zero (left_ne_zero_of_mul hv))).1 x.2,
      ← SignRule.finsum_coe_eq (S := S₁) fun x' hx' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₁ (left_ne_zero_of_mul hx')).1 x.2,
      ← SignRule.finsum_coe_eq (S := S₃) fun y' hy' =>
        (SignRule.mem_iff_of_discs_ne_zero hS₃ (right_ne_zero_of_mul hy')).2 y.2] at key
    rw [add_right_comm]
    exact key
  · obtain ⟨-, _, -, hL⟩ := hK₁
    rcases level_lt_or_windows_of_triangles T hA hk (by decide) (by decide) hL h with h | h
    · exact h.trans_eq (l₁ x.1).symm
    · obtain ⟨s, s', hs, hs', hw⟩ := h
      exact (hne (Subtype.ext (Sum.inl_injective
        (T.eq_of_sameWindows (x := Sum.inl x.1) (y := Sum.inl x'.1) hs hs' hw)).symm)).elim
  · obtain ⟨-, _, -, hL⟩ := hK₂
    rcases level_lt_or_windows_of_triangles T hA hk (by decide) (by decide) hL h with h | h
    · have := l₂ y'.1
      rw [hE₂, hE₂] at *
      linarith
    · obtain ⟨s, s', hs, hs', hw⟩ := h
      exact (hne (Subtype.ext (Sum.inr_injective (T.eq_of_sameWindows (x := Sum.inr y'.1)
        (y := Sum.inr y.1) hs' hs fun p hp => (hw p hp).symm)))).elim
  · rcases level_lt_or_windows_of_discs T hA hk (by decide) h02.path h with h | h
    · exact h
    · obtain ⟨s, s', hs, hs', hw⟩ := h
      obtain ⟨s₁, hs₁⟩ := exists_reading x.1
      refine (Sum.inl_ne_inr (T.eq_of_sameWindows (x := Sum.inl x.1) (y := Sum.inr y.1) hs₁ hs
        fun p hp => ?_)).elim
      rw [T.windows (Sum.inl x.1) s₁ s' hs₁ hs' p hp, hw p hp]
  · obtain ⟨R, hR, hR'⟩ := hr _ _ _ _ h
    have := hrect 0 1 2 3 (by decide) (by decide) (by decide) x.1 θ θ' y.1 R
      (fun m' => Subsingleton.elim m m' ▸ hR) fun p hp => hR' p (T.notMem p hp)
    have := l₁ x.1
    have := l₂ y.1
    rw [hE₁, hE₂]
    linarith

end RefinedNotions.SignedNaturality
